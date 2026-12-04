module

public import PaperLib.AlgebraicTopology.SimplicialSet.CyclicNerve.ConjugacyTrace
public import Mathlib.AlgebraicTopology.SimplicialSet.Op
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

import TauCeti.Data.Fin.Basic

/-!
# Dihedral Symmetries, Opposite-Simplicial Duality, and Reflection Fixed Points

For a monoid `M` equipped with an involutive anti-automorphism `ι : M → M` (captured by
`PaperLib.Monoid.IsInvolutiveAntiAut ι`, with canonical instances `Inv.inv` on any group `G`, `id`
on any commutative monoid, and `star` on any `[StarMul M]`), the origin-anchored reversal
`PaperLib.Monoid.cyclicReversal ι n` sends `(a₀, a₁, …, aₙ)` to `(ι(a₀), ι(aₙ), …, ι(a₁))`.

## Main definitions

* `PaperLib.Monoid.IsInvolutiveAntiAut`,
  `PaperLib.Monoid.mulEquivMulOppositeOfIsInvolutiveAntiAut`: involutive anti-automorphisms of
  monoids and their opposite-monoid equivalences.
* `PaperLib.Monoid.cyclicReversal`, `PaperLib.Monoid.cyclicReversalPerm`,
  `PaperLib.Group.cyclicReversal`: origin-anchored reversal and its group specialization.
* `PaperLib.Monoid.cyclicDihedralHom`, `PaperLib.Monoid.cyclicDihedralRepresentation`: levelwise
  `DihedralGroup (n + 1)` action on cyclic simplices and its linearized permutation representation
  over any semiring `k`.
* `PaperLib.Monoid.cyclicNerveOpIso`: canonical isomorphism of simplicial sets
  `B^cyc_•(M) ≅ (B^cyc_•(M))ᵒᵖ`.

## Main results

* `PaperLib.Monoid.cyclicReversal_apply_mod`,
  `PaperLib.Monoid.cyclicHolonomy_cyclicReversal_inv`,
  `PaperLib.Representation.cyclicTrace_cyclicReversal_inv`: modular coordinate evaluation and
  holonomy/contragredient trace duality.
* `PaperLib.Monoid.cyclicReversal_cyclicRotation_cyclicReversal`,
  `PaperLib.Monoid.cyclicDihedralHom_injective`: dihedral conjugation relation
  `r_{ι, n} ∘ tₙ ∘ r_{ι, n} = tₙ⁻¹` and faithfulness of the dihedral action for `2 ≤ n` on any
  nontrivial group.
* `PaperLib.Monoid.hochschildFace_rev_cyclicReversal`,
  `PaperLib.Monoid.cyclicDegeneracy_rev_cyclicReversal`: opposite-simplicial face and degeneracy
  compatibility.
* `PaperLib.Monoid.card_fixedPoints_sr_of_odd`,
  `PaperLib.Monoid.card_fixedPoints_sr_of_even_of_even`,
  `PaperLib.Monoid.card_fixedPoints_sr_of_even_of_odd`: exact parity `Nat.card` reflection
  fixed-point counts (unconditionally without `[Finite M]`).
* `PaperLib.Monoid.exists_isInvolutiveAntiAut_multiplicativeInt`,
  `PaperLib.Monoid.not_isInvolutiveAntiAut_id_perm_fin_three`: concrete positive and negative
  examples.

## References

* J.-L. Loday, *Homologies diédrale et quaternionique*, Adv. Math. 66 (1987), 119–148.
  DOI: `10.1016/0001-8708(87)90032-6`.
* Z. Fiedorowicz and J.-L. Loday, *Crossed simplicial groups and their associated homology*,
  Trans. Amer. Math. Soc. 326 (1991), 57–87. DOI: `10.1090/s0002-9947-1991-0998125-4`.
* J.-L. Loday, *Cyclic Homology*, Grundlehren der mathematischen Wissenschaften 301,
  Springer-Verlag, Berlin, 1992. DOI: `10.1007/978-3-662-21739-9`.
-/

public section

universe u v

open CategoryTheory Opposite
open scoped Simplicial

namespace PaperLib.Monoid

/-! ### Involutive anti-automorphisms and origin-anchored reversal -/

section AntiAut

/-- A self-map `ι : M → M` on a monoid `M` is an involutive anti-automorphism if `ι (ι x) = x`,
`ι 1 = 1`, and `ι (x * y) = ι y * ι x` for all `x, y : M`. -/
def IsInvolutiveAntiAut {M : Type u} [Monoid M] (ι : M → M) : Prop :=
  Function.Involutive ι ∧ ι 1 = 1 ∧ ∀ x y : M, ι (x * y) = ι y * ι x

/-- Characterization of `PaperLib.Monoid.IsInvolutiveAntiAut ι` by involutivity, preservation of
`1`, and multiplication reversal. -/
theorem isInvolutiveAntiAut_iff {M : Type u} [Monoid M] {ι : M → M} :
    IsInvolutiveAntiAut ι ↔
      Function.Involutive ι ∧ ι 1 = 1 ∧ ∀ x y : M, ι (x * y) = ι y * ι x := Iff.rfl

/-- Group inversion `g ↦ g⁻¹` is an involutive anti-automorphism on every group `G`. -/
theorem isInvolutiveAntiAut_inv (G : Type u) [Group G] :
    IsInvolutiveAntiAut (Inv.inv : G → G) :=
  ⟨inv_involutive, inv_one, mul_inv_rev⟩

/-- The identity map `id : M → M` is an involutive anti-automorphism if and only if multiplication
on `M` is commutative. -/
theorem isInvolutiveAntiAut_id_iff {M : Type u} [Monoid M] :
    IsInvolutiveAntiAut (id : M → M) ↔ ∀ x y : M, x * y = y * x := by
  rw [isInvolutiveAntiAut_iff]
  dsimp only [Function.Involutive, id_eq]
  exact ⟨fun h x y ↦ (h.2.2 y x).symm, fun h ↦ ⟨fun _ ↦ rfl, rfl, fun x y ↦ (h y x).symm⟩⟩

/-- On any commutative monoid `M`, the identity map is an involutive anti-automorphism. -/
theorem isInvolutiveAntiAut_id (M : Type u) [CommMonoid M] :
    IsInvolutiveAntiAut (id : M → M) :=
  isInvolutiveAntiAut_id_iff.mpr mul_comm

/-- On any monoid `M` equipped with `[StarMul M]`, `star : M → M` is an involutive
anti-automorphism. -/
theorem isInvolutiveAntiAut_star (M : Type u) [Monoid M] [StarMul M] :
    IsInvolutiveAntiAut (star : M → M) :=
  ⟨star_involutive, star_one M, star_mul⟩

/-- Every involutive anti-automorphism `ι` of `M` packages into a multiplicative equivalence
`M ≃* Mᵐᵒᵖ` sending `x` to `MulOpposite.op (ι x)`. -/
def mulEquivMulOppositeOfIsInvolutiveAntiAut {M : Type u} [Monoid M] {ι : M → M}
    (hι : IsInvolutiveAntiAut ι) : M ≃* Mᵐᵒᵖ where
  toFun x := MulOpposite.op (ι x)
  invFun y := ι y.unop
  left_inv x := hι.1 x
  right_inv y := MulOpposite.unop_injective (hι.1 y.unop)
  map_mul' x y := MulOpposite.unop_injective (hι.2.2 x y)

/-- Evaluating `PaperLib.Monoid.mulEquivMulOppositeOfIsInvolutiveAntiAut hι` at `x` yields
`MulOpposite.op (ι x)`. -/
@[simp, grind =]
theorem mulEquivMulOppositeOfIsInvolutiveAntiAut_apply {M : Type u} [Monoid M] {ι : M → M}
    (hι : IsInvolutiveAntiAut ι) (x : M) :
    mulEquivMulOppositeOfIsInvolutiveAntiAut hι x = MulOpposite.op (ι x) := (rfl)

/-- Evaluating `(PaperLib.Monoid.mulEquivMulOppositeOfIsInvolutiveAntiAut hι).symm` at `y` yields
`ι y.unop`. -/
@[simp, grind =]
theorem mulEquivMulOppositeOfIsInvolutiveAntiAut_symm_apply {M : Type u} [Monoid M] {ι : M → M}
    (hι : IsInvolutiveAntiAut ι) (y : Mᵐᵒᵖ) :
    (mulEquivMulOppositeOfIsInvolutiveAntiAut hι).symm y = ι y.unop := (rfl)

/-- On `Multiplicative ℤ`, group inversion is a non-identity involutive anti-automorphism. -/
theorem exists_isInvolutiveAntiAut_multiplicativeInt :
    ∃ ι : Multiplicative ℤ → Multiplicative ℤ, ι ≠ id ∧ IsInvolutiveAntiAut ι := by
  refine ⟨Inv.inv, fun h ↦ ?_, isInvolutiveAntiAut_inv (Multiplicative ℤ)⟩
  have h2 : (-1 : ℤ) = 1 := Multiplicative.ofAdd.injective (congrFun h (.ofAdd 1))
  omega

/-- On the non-abelian group `Equiv.Perm (Fin 3)`, the identity map is not an involutive
anti-automorphism. -/
theorem not_isInvolutiveAntiAut_id_perm_fin_three :
    ¬ IsInvolutiveAntiAut (id : Equiv.Perm (Fin 3) → Equiv.Perm (Fin 3)) := by
  rw [isInvolutiveAntiAut_id_iff]
  intro hcomm
  have h0 := Equiv.Perm.ext_iff.mp (hcomm (Equiv.swap 0 1) (Equiv.swap 1 2)) 0
  revert h0
  decide

end AntiAut

section Reversal

/-- The degree-`n` origin-anchored reversal `r_{ι, n} : (Fin (n + 1) → M) → (Fin (n + 1) → M)`
sending `(a₀, a₁, …, aₙ)` to `(ι(a₀), ι(aₙ), …, ι(a₁))`. -/
@[expose] def cyclicReversal {M : Type u} (ι : M → M) (n : ℕ) (a : Fin (n + 1) → M) :
    Fin (n + 1) → M :=
  Fin.cons (ι (a 0)) (fun k : Fin n ↦ ι (a k.rev.succ))

/-- Definitional equation for `PaperLib.Monoid.cyclicReversal ι n a`. -/
theorem cyclicReversal_def {M : Type u} (ι : M → M) (n : ℕ) (a : Fin (n + 1) → M) :
    cyclicReversal ι n a = Fin.cons (ι (a 0)) (fun k : Fin n ↦ ι (a k.rev.succ)) := rfl

/-- Coordinate `0` of `PaperLib.Monoid.cyclicReversal ι n a` is `ι (a 0)`. -/
@[simp, grind =]
theorem cyclicReversal_zero {M : Type u} (ι : M → M) (n : ℕ) (a : Fin (n + 1) → M) :
    cyclicReversal ι n a 0 = ι (a 0) := rfl

/-- Coordinate `k.succ` of `PaperLib.Monoid.cyclicReversal ι n a` is `ι (a k.rev.succ)`. -/
@[simp, grind =]
theorem cyclicReversal_succ {M : Type u} (ι : M → M) (n : ℕ) (a : Fin (n + 1) → M) (k : Fin n) :
    cyclicReversal ι n a k.succ = ι (a k.rev.succ) := rfl

/-- Modular coordinate formula for `PaperLib.Monoid.cyclicReversal`: coordinate `k` evaluates `ι`
at index `-k mod (n + 1)`. -/
theorem cyclicReversal_apply_mod {M : Type u} (ι : M → M) (n : ℕ) (a : Fin (n + 1) → M)
    (k : Fin (n + 1)) :
    cyclicReversal ι n a k =
      ι (a ⟨(n + 1 - k.val) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩) := by
  cases k using Fin.cases with
  | zero => simp
  | succ k =>
    have hk := k.isLt
    rw [cyclicReversal_succ]
    refine congrArg (ι ∘ a) (Fin.ext ?_)
    dsimp only
    rw [Fin.val_succ, Fin.val_succ, Fin.val_rev, Nat.mod_eq_of_lt (by omega)]
    omega

/-- When `ι : M → M` is involutive, `PaperLib.Monoid.cyclicReversal ι n` is an involution on
`Fin (n + 1) → M`. -/
theorem cyclicReversal_involutive {M : Type u} {ι : M → M} (hι : Function.Involutive ι) (n : ℕ) :
    Function.Involutive (cyclicReversal ι n) := fun a ↦ by
  funext k
  cases k using Fin.cases <;> simp [hι _]

/-- Applying `PaperLib.Monoid.cyclicReversal ι n` twice to `a` returns `a` when `ι` is
involutive. -/
@[simp, grind =]
theorem cyclicReversal_cyclicReversal {M : Type u} {ι : M → M} (hι : Function.Involutive ι)
    (n : ℕ) (a : Fin (n + 1) → M) :
    cyclicReversal ι n (cyclicReversal ι n a) = a :=
  cyclicReversal_involutive hι n a

/-- Bundled involutive permutation on `Fin (n + 1) → M` induced by `PaperLib.Monoid.cyclicReversal`
for an involution `ι : M → M`. -/
@[expose] def cyclicReversalPerm {M : Type u} {ι : M → M} (hι : Function.Involutive ι) (n : ℕ) :
    Equiv.Perm (Fin (n + 1) → M) where
  toFun := cyclicReversal ι n
  invFun := cyclicReversal ι n
  left_inv := cyclicReversal_involutive hι n
  right_inv := cyclicReversal_involutive hι n

/-- Evaluating `PaperLib.Monoid.cyclicReversalPerm hι n` on `a` gives
`PaperLib.Monoid.cyclicReversal ι n a`. -/
@[simp, grind =]
theorem cyclicReversalPerm_apply {M : Type u} {ι : M → M} (hι : Function.Involutive ι) (n : ℕ)
    (a : Fin (n + 1) → M) : cyclicReversalPerm hι n a = cyclicReversal ι n a := rfl

/-- `PaperLib.Monoid.cyclicReversalPerm hι n` is its own equivalence inverse. -/
@[simp, grind =]
theorem cyclicReversalPerm_symm {M : Type u} {ι : M → M} (hι : Function.Involutive ι) (n : ℕ) :
    (cyclicReversalPerm hι n).symm = cyclicReversalPerm hι n := rfl

/-- `PaperLib.Monoid.cyclicReversalPerm hι n` is its own group inverse in `Equiv.Perm`. -/
@[simp, grind =]
theorem cyclicReversalPerm_inv {M : Type u} {ι : M → M} (hι : Function.Involutive ι) (n : ℕ) :
    (cyclicReversalPerm hι n)⁻¹ = cyclicReversalPerm hι n := rfl

/-- `PaperLib.Monoid.cyclicReversalPerm hι n` squares to `1` in `Equiv.Perm (Fin (n + 1) → M)`. -/
@[simp, grind =]
theorem cyclicReversalPerm_sq {M : Type u} {ι : M → M} (hι : Function.Involutive ι) (n : ℕ) :
    cyclicReversalPerm hι n ^ 2 = 1 := by
  ext a k
  exact congrFun (cyclicReversal_involutive hι n a) k

/-- On any group `G`, origin-anchored inversion `PaperLib.Monoid.cyclicReversal Inv.inv n` sends
the ordered holonomy `μₙ(b)` to `(b 0)⁻¹ * (μₙ(b))⁻¹ * b 0`. -/
theorem cyclicHolonomy_cyclicReversal_inv {G : Type u} [Group G] (n : ℕ)
    (b : Fin (n + 1) → G) :
    cyclicHolonomy (cyclicReversal Inv.inv n b) =
      (b 0)⁻¹ * (cyclicHolonomy b)⁻¹ * b 0 :=
  cyclicHolonomy_cons_inv_rev b

end Reversal

end PaperLib.Monoid

namespace PaperLib.Group

/-- Group specialization `rₙ` of origin-anchored reversal on `Fin (n + 1) → G`, acting by
`(b₀, b₁, …, bₙ) ↦ (b₀⁻¹, bₙ⁻¹, …, b₁⁻¹)`. -/
@[expose] def cyclicReversal (G : Type u) [Group G] (n : ℕ) :
    Equiv.Perm (Fin (n + 1) → G) :=
  Monoid.cyclicReversalPerm inv_involutive n

/-- Definitional equation for `PaperLib.Group.cyclicReversal G n` via
`PaperLib.Monoid.cyclicReversalPerm`. -/
theorem cyclicReversal_def (G : Type u) [Group G] (n : ℕ) :
    cyclicReversal G n = Monoid.cyclicReversalPerm inv_involutive n := rfl

/-- Evaluating `PaperLib.Group.cyclicReversal G n` on `b` gives
`PaperLib.Monoid.cyclicReversal Inv.inv n b`. -/
@[simp, grind =]
theorem cyclicReversal_apply {G : Type u} [Group G] (n : ℕ) (b : Fin (n + 1) → G) :
    cyclicReversal G n b = Monoid.cyclicReversal Inv.inv n b := rfl

/-- `PaperLib.Group.cyclicReversal G n` is its own equivalence inverse. -/
@[simp, grind =]
theorem cyclicReversal_symm (G : Type u) [Group G] (n : ℕ) :
    (cyclicReversal G n).symm = cyclicReversal G n := rfl

end PaperLib.Group

namespace PaperLib.Representation

/-- Contragredient trace duality via `PaperLib.Monoid.cyclicReversal`: for a group representation
`ρ : Representation k G V` on a finite free `k`-module `V`, pulling back `cyclicTrace ρ n` along
`PaperLib.Monoid.cyclicReversal Inv.inv n` yields `cyclicTrace ρ.dual n`. -/
theorem cyclicTrace_cyclicReversal_inv {k G V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    [Module.Free k V] [Module.Finite k V] [Group G]
    (ρ : Representation k G V) (n : ℕ) (b : Fin (n + 1) → G) :
    cyclicTrace ρ n (Monoid.cyclicReversal Inv.inv n b) = cyclicTrace ρ.dual n b :=
  cyclicTrace_cons_inv_rev ρ n b

end PaperLib.Representation

namespace PaperLib.Monoid

/-! ### Dihedral group action, linearized permutation representation, and faithfulness -/

section DihedralAction

/-- Fundamental dihedral conjugation identity `r_{ι, n}(tₙ(r_{ι, n}(a))) = tₙ⁻¹(a)` for any
involution `ι : M → M`. -/
theorem cyclicReversal_cyclicRotation_cyclicReversal {M : Type u} {ι : M → M}
    (hι : Function.Involutive ι) (n : ℕ) (a : Fin (n + 1) → M) :
    cyclicReversal ι n (cyclicRotation M n (cyclicReversal ι n a)) =
      (cyclicRotation M n).symm a := by
  rcases n with _ | n
  · funext k
    obtain rfl : k = (0 : Fin 1) := Fin.fin_one_eq_zero k
    have hlast : (Fin.last 0 : Fin 1) = 0 := Fin.fin_one_eq_zero _
    rw [cyclicReversal_zero, cyclicRotation_zero_apply, hlast, cyclicReversal_zero, hι]
    exact (hlast ▸ cyclicRotation_symm_last_apply a).symm
  · funext k
    cases k using Fin.cases with
    | zero =>
      rw [cyclicReversal_zero, cyclicRotation_zero_apply, ← Fin.succ_last,
        cyclicReversal_succ, Fin.rev_last, hι,
        ← cyclicRotation_symm_castSucc_apply a 0, Fin.castSucc_zero]
    | succ k =>
      rw [cyclicReversal_succ]
      induction k using Fin.lastCases with
      | last =>
        rw [Fin.rev_last, cyclicRotation_succ_apply, Fin.castSucc_zero, cyclicReversal_zero, hι,
          Fin.succ_last, cyclicRotation_symm_last_apply]
      | cast j =>
        rw [Fin.rev_castSucc, cyclicRotation_succ_apply, ← Fin.succ_castSucc,
          cyclicReversal_succ, hι, Fin.rev_castSucc, Fin.rev_rev,
          ← Fin.castSucc_succ, cyclicRotation_symm_castSucc_apply]

/-- Dihedral relation `r_{ι, n} * tₙ * r_{ι, n} = tₙ⁻¹` in `Equiv.Perm (Fin (n + 1) → M)`. -/
theorem cyclicReversalPerm_mul_cyclicRotation_mul_self {M : Type u} {ι : M → M}
    (hι : Function.Involutive ι) (n : ℕ) :
    cyclicReversalPerm hι n * cyclicRotation M n * cyclicReversalPerm hι n =
      (cyclicRotation M n)⁻¹ := by
  ext a k
  exact congrFun (cyclicReversal_cyclicRotation_cyclicReversal hι n a) k

private theorem cyclicReversalPerm_mul_cyclicRotation_pow {M : Type u} {ι : M → M}
    (hι : Function.Involutive ι) (n : ℕ) :
    ∀ m : ℕ,
      cyclicReversalPerm hι n * (cyclicRotation M n ^ m) * cyclicReversalPerm hι n =
        (cyclicRotation M n)⁻¹ ^ m
  | 0 => by rw [pow_zero, pow_zero, mul_one, ← sq, cyclicReversalPerm_sq]
  | m + 1 => by
    have hsq : cyclicReversalPerm hι n * cyclicReversalPerm hι n = 1 := by
      rw [← sq, cyclicReversalPerm_sq]
    calc
      cyclicReversalPerm hι n * (cyclicRotation M n ^ (m + 1)) * cyclicReversalPerm hι n
          = (cyclicReversalPerm hι n * cyclicRotation M n ^ m * cyclicReversalPerm hι n) *
              (cyclicReversalPerm hι n * cyclicRotation M n * cyclicReversalPerm hι n) := by
              rw [pow_succ]
              simp only [mul_assoc]
              rw [← mul_assoc (cyclicReversalPerm hι n) (cyclicReversalPerm hι n), hsq, one_mul]
      _ = (cyclicRotation M n)⁻¹ ^ m * (cyclicRotation M n)⁻¹ := by
            rw [cyclicReversalPerm_mul_cyclicRotation_pow hι n m,
              cyclicReversalPerm_mul_cyclicRotation_mul_self]
      _ = (cyclicRotation M n)⁻¹ ^ (m + 1) := (pow_succ _ _).symm

private theorem cyclicReversalPerm_mul_cyclicRotationHom_mul_self {M : Type u} {ι : M → M}
    (hι : Function.Involutive ι) (n : ℕ) (r : ZMod (n + 1)) :
    cyclicReversalPerm hι n * cyclicRotationHom M n (Multiplicative.ofAdd r) *
        cyclicReversalPerm hι n =
      cyclicRotationHom M n (Multiplicative.ofAdd (-r)) := by
  have h1 : (cyclicRotationHom M n (Multiplicative.ofAdd r))⁻¹ =
      cyclicRotationHom M n (Multiplicative.ofAdd (-r)) := by rw [← map_inv, ofAdd_neg]
  rw [← h1, cyclicRotationHom_ofAdd_apply, cyclicReversalPerm_mul_cyclicRotation_pow, inv_pow]

/-- Group homomorphism `DihedralGroup (n + 1) →* Equiv.Perm (Fin (n + 1) → M)` sending rotations
`DihedralGroup.r r` to `tₙ^r` and reflections `DihedralGroup.sr r` to `r_{ι, n} * tₙ^r`. -/
@[expose] def cyclicDihedralHom {M : Type u} {ι : M → M} (hι : Function.Involutive ι) (n : ℕ) :
    DihedralGroup (n + 1) →* Equiv.Perm (Fin (n + 1) → M) where
  toFun g := match g with
    | DihedralGroup.r r => cyclicRotationHom M n (Multiplicative.ofAdd r)
    | DihedralGroup.sr r =>
        cyclicReversalPerm hι n * cyclicRotationHom M n (Multiplicative.ofAdd r)
  map_one' := by
    change cyclicRotationHom M n (Multiplicative.ofAdd 0) = 1
    rw [ofAdd_zero, map_one]
  map_mul' x y := by
    have hsq : cyclicReversalPerm hι n * cyclicReversalPerm hι n = 1 := by
      rw [← sq, cyclicReversalPerm_sq]
    rcases x with i | i <;> rcases y with j | j
    · change cyclicRotationHom M n (Multiplicative.ofAdd (i + j)) = _
      rw [ofAdd_add, map_mul]
    · change cyclicReversalPerm hι n * cyclicRotationHom M n (Multiplicative.ofAdd (j - i)) =
        cyclicRotationHom M n (Multiplicative.ofAdd i) *
          (cyclicReversalPerm hι n * cyclicRotationHom M n (Multiplicative.ofAdd j))
      rw [← one_mul (cyclicRotationHom M n (Multiplicative.ofAdd i) * _), ← hsq,
        show (cyclicReversalPerm hι n * cyclicReversalPerm hι n) *
          (cyclicRotationHom M n (Multiplicative.ofAdd i) *
            (cyclicReversalPerm hι n * cyclicRotationHom M n (Multiplicative.ofAdd j))) =
          cyclicReversalPerm hι n *
            ((cyclicReversalPerm hι n * cyclicRotationHom M n (Multiplicative.ofAdd i) *
              cyclicReversalPerm hι n) *
              cyclicRotationHom M n (Multiplicative.ofAdd j)) by simp only [mul_assoc],
        cyclicReversalPerm_mul_cyclicRotationHom_mul_self, ← map_mul, ← ofAdd_add, neg_add_eq_sub]
    · change cyclicReversalPerm hι n * cyclicRotationHom M n (Multiplicative.ofAdd (i + j)) = _
      rw [mul_assoc, ← map_mul, ← ofAdd_add]
    · change cyclicRotationHom M n (Multiplicative.ofAdd (j - i)) =
        cyclicReversalPerm hι n * cyclicRotationHom M n (Multiplicative.ofAdd i) *
          (cyclicReversalPerm hι n * cyclicRotationHom M n (Multiplicative.ofAdd j))
      rw [← mul_assoc, cyclicReversalPerm_mul_cyclicRotationHom_mul_self, ← map_mul, ← ofAdd_add,
        neg_add_eq_sub]

/-- Definitional formula for `PaperLib.Monoid.cyclicDihedralHom hι n g`. -/
theorem cyclicDihedralHom_def {M : Type u} {ι : M → M} (hι : Function.Involutive ι) (n : ℕ)
    (g : DihedralGroup (n + 1)) :
    cyclicDihedralHom hι n g =
      match g with
      | DihedralGroup.r r => cyclicRotationHom M n (Multiplicative.ofAdd r)
      | DihedralGroup.sr r =>
          cyclicReversalPerm hι n * cyclicRotationHom M n (Multiplicative.ofAdd r) :=
  rfl

/-- On rotations `DihedralGroup.r r`, `PaperLib.Monoid.cyclicDihedralHom hι n` acts as
`PaperLib.Monoid.cyclicRotationHom M n (Multiplicative.ofAdd r)`. -/
@[simp, grind =]
theorem cyclicDihedralHom_r {M : Type u} {ι : M → M} (hι : Function.Involutive ι) (n : ℕ)
    (r : ZMod (n + 1)) :
    cyclicDihedralHom hι n (DihedralGroup.r r) =
      cyclicRotationHom M n (Multiplicative.ofAdd r) := rfl

/-- On reflections `DihedralGroup.sr r`, `PaperLib.Monoid.cyclicDihedralHom hι n` acts as
`cyclicReversalPerm hι n * cyclicRotationHom M n (Multiplicative.ofAdd r)`. -/
@[simp, grind =]
theorem cyclicDihedralHom_sr {M : Type u} {ι : M → M} (hι : Function.Involutive ι) (n : ℕ)
    (r : ZMod (n + 1)) :
    cyclicDihedralHom hι n (DihedralGroup.sr r) =
      cyclicReversalPerm hι n * cyclicRotationHom M n (Multiplicative.ofAdd r) := rfl

/-- Linearized `k`-linear permutation representation of `DihedralGroup (n + 1)` on the free module
`MonoidAlgebra k (Fin (n + 1) → M)` over any semiring `k`. -/
noncomputable def cyclicDihedralRepresentation (k : Type v) [Semiring k] {M : Type u} {ι : M → M}
    (hι : Function.Involutive ι) (n : ℕ) :
    Representation k (DihedralGroup (n + 1)) (MonoidAlgebra k (Fin (n + 1) → M)) :=
  @Representation.ofMulAction k _ (DihedralGroup (n + 1)) _ (Fin (n + 1) → M)
    (MulAction.compHom (Fin (n + 1) → M) (cyclicDihedralHom hι n))

/-- Definitional formula for `PaperLib.Monoid.cyclicDihedralRepresentation k hι n` via
`Representation.ofMulAction`. -/
theorem cyclicDihedralRepresentation_def (k : Type v) [Semiring k] {M : Type u} {ι : M → M}
    (hι : Function.Involutive ι) (n : ℕ) :
    cyclicDihedralRepresentation k hι n =
      @Representation.ofMulAction k _ (DihedralGroup (n + 1)) _ (Fin (n + 1) → M)
        (MulAction.compHom (Fin (n + 1) → M) (cyclicDihedralHom hι n)) :=
  (rfl)

/-- On a basis element `MonoidAlgebra.single a c`,
`PaperLib.Monoid.cyclicDihedralRepresentation k hι n g` permutes the index by
`PaperLib.Monoid.cyclicDihedralHom hι n g`. -/
@[simp]
theorem cyclicDihedralRepresentation_single (k : Type v) [Semiring k] {M : Type u} {ι : M → M}
    (hι : Function.Involutive ι) (n : ℕ) (g : DihedralGroup (n + 1)) (a : Fin (n + 1) → M)
    (c : k) :
    cyclicDihedralRepresentation k hι n g (MonoidAlgebra.single a c) =
      MonoidAlgebra.single (cyclicDihedralHom hι n g a) c := by
  let _ : MulAction (DihedralGroup (n + 1)) (Fin (n + 1) → M) :=
    MulAction.compHom (Fin (n + 1) → M) (cyclicDihedralHom hι n)
  exact Representation.ofMulAction_single g a c

end DihedralAction

/-! ### Opposite-simplicial compatibility and isomorphism `B^cyc(M) ≅ (B^cyc(M))ᵒᵖ` -/

section OpSimplicial

private def natReversal {M : Type u} (ι : M → M) (n : ℕ) (b : ℕ → M) (k : ℕ) : M :=
  if k = 0 then ι (b 0) else ι (b (n + 1 - k))

private theorem cyclicReversal_comp_val {M : Type u} (ι : M → M) (n : ℕ) (b : ℕ → M) :
    cyclicReversal ι n (fun k : Fin (n + 1) ↦ b k) =
      fun k : Fin (n + 1) ↦ natReversal ι n b k := by
  funext k
  cases k using Fin.cases with
  | zero => simp [natReversal]
  | succ k =>
    have hk := k.isLt
    simp only [cyclicReversal_succ, Fin.val_succ, Fin.val_rev, natReversal,
      Nat.add_one_ne_zero, ↓reduceIte]
    exact congrArg (ι ∘ b) (by omega)

/-- Reversed face identity `d_{n + 1 - i}(r_{ι, n + 1}(a)) = r_{ι, n}(dᵢ(a))` for any involutive
anti-automorphism `ι : M → M`. -/
theorem hochschildFace_rev_cyclicReversal {M : Type u} [Monoid M] {ι : M → M}
    (hι : IsInvolutiveAntiAut ι) {n : ℕ} (i : Fin (n + 2)) (a : Fin (n + 2) → M) :
    TauCeti.hochschildFace i.rev (cyclicReversal ι (n + 1) a) =
      cyclicReversal ι n (TauCeti.hochschildFace i a) := by
  obtain ⟨_, _, hmul⟩ := hι
  obtain ⟨b, hb⟩ := Fin.val_injective.surjective_comp_right' (fun _ : ℕ ↦ a 0) a
  obtain rfl : a = fun k : Fin _ ↦ b k := hb.symm
  induction i using Fin.cases with
  | zero =>
    rw [Fin.rev_zero, ← Fin.castSucc_zero, TauCeti.hochschildFace_last,
      hochschildFace_castSucc_comp_val, Fin.val_zero, cyclicReversal_comp_val,
      cyclicReversal_comp_val (b := fun t ↦
        if t < 0 then b t else if t = 0 then b t * b (t + 1) else b (t + 1))]
    funext k
    cases k using Fin.cases with
    | zero =>
      simp only [Fin.cons_zero, natReversal, Fin.val_last, Nat.add_one_ne_zero, ↓reduceIte,
        Nat.add_sub_cancel_left, Fin.val_zero, lt_self_iff_false, zero_add]
      exact (hmul _ _).symm
    | succ k =>
      have hk := k.isLt
      simp only [Fin.cons_succ, Fin.val_succ, Fin.val_castSucc, natReversal,
        Nat.add_one_ne_zero, ↓reduceIte]
      split_ifs <;> first | omega | (exact congrArg (ι ∘ b) (by omega))
  | succ i =>
    rw [Fin.rev_succ, cyclicReversal_comp_val, hochschildFace_castSucc_comp_val]
    induction i using Fin.lastCases with
    | last =>
      rw [Fin.succ_last, Fin.rev_last, Fin.val_zero, TauCeti.hochschildFace_last]
      funext k
      cases k using Fin.cases with
      | zero =>
        simp only [Fin.val_zero, lt_self_iff_false, ↓reduceIte, zero_add, natReversal,
          Nat.one_ne_zero, cyclicReversal_zero, Fin.cons_zero, Fin.val_last]
        have hsub : n + 2 - 1 = n + 1 := by omega
        rw [hsub]
        exact (hmul _ _).symm
      | succ k =>
        have hk := k.isLt
        simp only [Fin.val_succ, Nat.not_lt_zero, Nat.add_one_ne_zero, ↓reduceIte,
          natReversal, cyclicReversal_succ, Fin.cons_succ, Fin.val_rev, Fin.val_castSucc]
        exact congrArg (ι ∘ b) (by omega)
    | cast j =>
      rw [Fin.succ_castSucc, hochschildFace_castSucc_comp_val,
        cyclicReversal_comp_val (b := fun t ↦
          if t < (j.succ : ℕ) then b t
          else if t = (j.succ : ℕ) then b t * b (t + 1) else b (t + 1))]
      funext k
      have hj := j.isLt
      have hk := k.isLt
      simp only [natReversal, Fin.val_rev, Fin.val_castSucc, Fin.val_succ,
        Nat.add_one_ne_zero, ↓reduceIte]
      split_ifs <;>
        first
          | omega | rfl | (exact congrArg (ι ∘ b) (by omega))
          | (rw [← hmul]
             exact congrArg ι (congrArg₂ (· * ·)
               (congrArg b (by omega)) (congrArg b (by omega))))

/-- Reversed degeneracy identity `s_{n - j}(r_{ι, n}(b)) = r_{ι, n + 1}(sⱼ(b))` for any involutive
anti-automorphism `ι : M → M`. -/
theorem cyclicDegeneracy_rev_cyclicReversal {M : Type u} [Monoid M] {ι : M → M}
    (hι : IsInvolutiveAntiAut ι) {n : ℕ} (j : Fin (n + 1)) (b : Fin (n + 1) → M) :
    cyclicDegeneracy j.rev (cyclicReversal ι n b) =
      cyclicReversal ι (n + 1) (cyclicDegeneracy j b) := by
  obtain ⟨_, hone, _⟩ := hι
  obtain ⟨c, hc⟩ := Fin.val_injective.surjective_comp_right' (fun _ : ℕ ↦ b 0) b
  obtain rfl : b = fun k : Fin _ ↦ c k := hc.symm
  rw [cyclicReversal_comp_val, cyclicDegeneracy_comp_val, cyclicDegeneracy_comp_val,
    cyclicReversal_comp_val (b := fun t ↦
      if t < (j : ℕ) + 1 then c t else if t = (j : ℕ) + 1 then 1 else c (t - 1))]
  funext k
  have hj := j.isLt
  have hk := k.isLt
  simp only [natReversal, Fin.val_rev]
  split_ifs <;> first | omega | exact hone.symm | (exact congrArg (ι ∘ c) (by omega))

private noncomputable def cyclicNerveOpHomApp (M : Type u) [Monoid M] (ι : M → M)
    (X : SimplexCategoryᵒᵖ) : (cyclicNerve M).obj X ⟶ (cyclicNerve M).op.obj X :=
  TypeCat.ofHom fun a ↦ (@SSet.opObjEquiv (cyclicNerve M) X).symm (cyclicReversal ι X.unop.len a)

private noncomputable def cyclicNerveOpInvApp (M : Type u) [Monoid M] (ι : M → M)
    (X : SimplexCategoryᵒᵖ) : (cyclicNerve M).op.obj X ⟶ (cyclicNerve M).obj X :=
  TypeCat.ofHom fun x ↦ cyclicReversal ι X.unop.len (@SSet.opObjEquiv (cyclicNerve M) X x)

private theorem cyclicNerveOpHomApp_comp_invApp {M : Type u} [Monoid M] {ι : M → M}
    (hι : Function.Involutive ι) (X : SimplexCategoryᵒᵖ) :
    cyclicNerveOpHomApp M ι X ≫ cyclicNerveOpInvApp M ι X = 𝟙 _ :=
  ConcreteCategory.hom_ext _ _ fun a ↦
    (congrArg (cyclicReversal ι X.unop.len)
      ((@SSet.opObjEquiv (cyclicNerve M) X).apply_symm_apply
        (cyclicReversal ι X.unop.len a))).trans
      (cyclicReversal_involutive hι X.unop.len a)

private theorem cyclicNerveOpInvApp_comp_homApp {M : Type u} [Monoid M] {ι : M → M}
    (hι : Function.Involutive ι) (X : SimplexCategoryᵒᵖ) :
    cyclicNerveOpInvApp M ι X ≫ cyclicNerveOpHomApp M ι X = 𝟙 _ :=
  ConcreteCategory.hom_ext _ _ fun x ↦
    (congrArg (@SSet.opObjEquiv (cyclicNerve M) X).symm
      (cyclicReversal_involutive hι X.unop.len (@SSet.opObjEquiv (cyclicNerve M) X x))).trans
      ((@SSet.opObjEquiv (cyclicNerve M) X).symm_apply_apply x)

private theorem cyclicNerveOpHomApp_naturality {M : Type u} [Monoid M] {ι : M → M}
    (hι : IsInvolutiveAntiAut ι) {x y : SimplexCategory} (f : x ⟶ y) :
    (cyclicNerve M).map f.op ≫ cyclicNerveOpHomApp M ι (op x) =
      cyclicNerveOpHomApp M ι (op y) ≫ (cyclicNerve M).op.map f.op := by
  let W : MorphismProperty SimplexCategory := fun x y f ↦
    (cyclicNerve M).map f.op ≫ cyclicNerveOpHomApp M ι (op x) =
      cyclicNerveOpHomApp M ι (op y) ≫ (cyclicNerve M).op.map f.op
  have hmult : W.IsMultiplicative := {
    id_mem x := by simp [W]
    comp_mem {x y z} f₁ f₂ hf₁ hf₂ := by
      change (cyclicNerve M).map (f₁ ≫ f₂).op ≫ cyclicNerveOpHomApp M ι (op x) =
        cyclicNerveOpHomApp M ι (op z) ≫ (cyclicNerve M).op.map (f₁ ≫ f₂).op
      rw [op_comp, Functor.map_comp, Functor.map_comp, Category.assoc, hf₁, ← Category.assoc,
        hf₂, Category.assoc] }
  have hW : W = ⊤ := SimplexCategory.morphismProperty_eq_top W
    (fun {n} i ↦ ConcreteCategory.hom_ext _ _ fun a ↦
      (@SSet.opObjEquiv (cyclicNerve M) (op ⦋n⦌)).injective <| by
        have hLHS := ((@SSet.opObjEquiv (cyclicNerve M) (op ⦋n⦌)).apply_symm_apply
          (cyclicReversal ι n ((cyclicNerve M).δ i a))).trans
          (congrArg (cyclicReversal ι n) (cyclicNerve_δ M i a))
        have hRHS : (@SSet.opObjEquiv (cyclicNerve M) (op ⦋n⦌))
            (((cyclicNerve M).op.δ i) ((cyclicNerveOpHomApp M ι (op ⦋n + 1⦌)) a)) =
            TauCeti.hochschildFace i.rev (cyclicReversal ι (n + 1) a) := by
          rw [SSet.op_δ, Equiv.apply_symm_apply]
          exact (congrArg (fun z ↦ (cyclicNerve M).δ i.rev z)
            ((@SSet.opObjEquiv (cyclicNerve M) (op ⦋n + 1⦌)).apply_symm_apply
              (cyclicReversal ι (n + 1) a))).trans
            (cyclicNerve_δ M i.rev (cyclicReversal ι (n + 1) a))
        exact hLHS.trans (hochschildFace_rev_cyclicReversal hι i a).symm |>.trans hRHS.symm)
    (fun {n} i ↦ ConcreteCategory.hom_ext _ _ fun b ↦
      (@SSet.opObjEquiv (cyclicNerve M) (op ⦋n + 1⦌)).injective <| by
        have hLHS := ((@SSet.opObjEquiv (cyclicNerve M) (op ⦋n + 1⦌)).apply_symm_apply
          (cyclicReversal ι (n + 1) ((cyclicNerve M).σ i b))).trans
          (congrArg (cyclicReversal ι (n + 1)) (cyclicNerve_σ M i b))
        have hRHS : (@SSet.opObjEquiv (cyclicNerve M) (op ⦋n + 1⦌))
            (((cyclicNerve M).op.σ i) ((cyclicNerveOpHomApp M ι (op ⦋n⦌)) b)) =
            cyclicDegeneracy i.rev (cyclicReversal ι n b) := by
          rw [SSet.op_σ, Equiv.apply_symm_apply]
          exact (congrArg (fun z ↦ (cyclicNerve M).σ i.rev z)
            ((@SSet.opObjEquiv (cyclicNerve M) (op ⦋n⦌)).apply_symm_apply
              (cyclicReversal ι n b))).trans
            (cyclicNerve_σ M i.rev (cyclicReversal ι n b))
        exact hLHS.trans (cyclicDegeneracy_rev_cyclicReversal hι i b).symm |>.trans hRHS.symm)
  exact (hW ▸ trivial : W f)

/-- Canonical isomorphism of simplicial sets `cyclicNerve M ≅ (cyclicNerve M).op` induced across
all degrees `n ≥ 0` by the origin-anchored reversal `PaperLib.Monoid.cyclicReversal ι n` of an
involutive anti-automorphism `ι : M → M`. -/
noncomputable def cyclicNerveOpIso {M : Type u} [Monoid M] {ι : M → M}
    (hι : IsInvolutiveAntiAut ι) :
    cyclicNerve M ≅ (cyclicNerve M).op :=
  NatIso.ofComponents
    (fun X ↦
      { hom := cyclicNerveOpHomApp M ι X
        inv := cyclicNerveOpInvApp M ι X
        hom_inv_id := cyclicNerveOpHomApp_comp_invApp hι.1 X
        inv_hom_id := cyclicNerveOpInvApp_comp_homApp hι.1 X })
    (fun {_ _} g ↦ cyclicNerveOpHomApp_naturality hι g.unop)

/-- Under `SSet.opObjEquiv`, the degree-`n` forward component of `PaperLib.Monoid.cyclicNerveOpIso`
acts as `PaperLib.Monoid.cyclicReversal ι n`. -/
@[simp]
theorem opObjEquiv_cyclicNerveOpIso_hom_app_mk {M : Type u} [Monoid M] {ι : M → M}
    (hι : IsInvolutiveAntiAut ι) (n : ℕ) (a : Fin (n + 1) → M) :
    SSet.opObjEquiv ((cyclicNerveOpIso hι).hom.app (Opposite.op ⦋n⦌) a) = cyclicReversal ι n a := by
  exact (@SSet.opObjEquiv (cyclicNerve M) (op ⦋n⦌)).apply_symm_apply (cyclicReversal ι n a)

/-- In degree `n`, the inverse component of `PaperLib.Monoid.cyclicNerveOpIso hι` acts as
`PaperLib.Monoid.cyclicReversal ι n ∘ SSet.opObjEquiv`. -/
@[simp]
theorem cyclicNerveOpIso_inv_app_mk {M : Type u} [Monoid M] {ι : M → M}
    (hι : IsInvolutiveAntiAut ι) (n : ℕ) (x : (cyclicNerve M).op _⦋n⦌) :
    (cyclicNerveOpIso hι).inv.app (Opposite.op ⦋n⦌) x = cyclicReversal ι n (SSet.opObjEquiv x) := by
  rfl

end OpSimplicial

/-! ### Reflection fixed-point counts and dihedral faithfulness -/

section ReflectionFixedPoints

private def zmodReflectPerm (n : ℕ) (r : ZMod (n + 1)) : Equiv.Perm (ZMod (n + 1)) where
  toFun x := -x - r
  invFun x := -x - r
  left_inv x := by ring
  right_inv x := by ring

private def finReflectPerm (n : ℕ) (r : ZMod (n + 1)) : Equiv.Perm (Fin (n + 1)) :=
  (ZMod.finEquiv (n + 1)).toEquiv.trans
    ((zmodReflectPerm n r).trans (ZMod.finEquiv (n + 1)).toEquiv.symm)

private theorem finReflectPerm_involutive (n : ℕ) (r : ZMod (n + 1)) :
    Function.Involutive (finReflectPerm n r) := fun k ↦ by
  let e := (ZMod.finEquiv (n + 1)).toEquiv
  apply e.injective
  change e (e.symm (-(e (e.symm (-(e k) - r))) - r)) = e k
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  ring

private theorem cyclicDihedralHom_sr_apply {M : Type u} {ι : M → M}
    (hι : Function.Involutive ι) (n : ℕ) (r : ZMod (n + 1)) (b : Fin (n + 1) → M)
    (k : Fin (n + 1)) :
    cyclicDihedralHom hι n (DihedralGroup.sr r) b k = ι (b (finReflectPerm n r k)) := by
  rw [cyclicDihedralHom_sr, Equiv.Perm.mul_apply, cyclicRotationHom_ofAdd_apply,
    cyclicReversalPerm_apply, cyclicReversal_apply_mod, cyclicRotation_pow_apply,
    Function.comp_apply]
  refine congrArg (ι ∘ b) ?_
  apply (finRotate (n + 1) ^ r.val).injective
  rw [Equiv.apply_symm_apply]
  let e := (ZMod.finEquiv (n + 1)).toEquiv
  apply e.injective
  have he : ∀ j : Fin (n + 1), e j = (j.val : ZMod (n + 1)) := fun j ↦
    (ZMod.natCast_zmod_val (e j)).symm
  have hL : e ⟨(n + 1 - k.val) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ =
      -((k.val : ZMod (n + 1))) := by
    rw [he, ZMod.natCast_mod, Nat.cast_sub (Nat.le_of_lt k.isLt), ZMod.natCast_self, zero_sub]
  have hR : e ((finRotate (n + 1) ^ r.val) (finReflectPerm n r k)) =
      -((k.val : ZMod (n + 1))) := by
    rw [he, Fin.coe_finRotate_pow, ZMod.natCast_mod, Nat.cast_add, ← he]
    have hfk : e (finReflectPerm n r k) = -((k.val : ZMod (n + 1))) - r := by
      rw [← he k]
      exact e.apply_symm_apply (-(e k) - r)
    rw [hfk, ZMod.natCast_zmod_val]
    ring
  exact hL.trans hR.symm

private def invRebuild {n : ℕ} {M : Type u} {σ : Equiv.Perm (Fin (n + 1))}
    (hσ : Function.Involutive σ) (ι : M → M)
    (p : ({k : Fin (n + 1) // σ k = k} → {x : M // ι x = x}) ×
      ({k : Fin (n + 1) // k < σ k} → M))
    (k : Fin (n + 1)) : M :=
  if hlt : k < σ k then p.2 ⟨k, hlt⟩
  else if heq : σ k = k then (p.1 ⟨k, heq⟩).1
  else ι (p.2 ⟨σ k, by have hgt := lt_of_le_of_ne (le_of_not_gt hlt) heq; rwa [hσ k]⟩)

private theorem invRebuild_of_lt {n : ℕ} {M : Type u} {σ : Equiv.Perm (Fin (n + 1))}
    (hσ : Function.Involutive σ) (ι : M → M)
    (p : ({k : Fin (n + 1) // σ k = k} → {x : M // ι x = x}) × ({k : Fin (n + 1) // k < σ k} → M))
    {k : Fin (n + 1)} (hlt : k < σ k) : invRebuild hσ ι p k = p.2 ⟨k, hlt⟩ := by
  simp only [invRebuild, hlt, ↓reduceDIte]

private theorem invRebuild_of_eq {n : ℕ} {M : Type u} {σ : Equiv.Perm (Fin (n + 1))}
    (hσ : Function.Involutive σ) (ι : M → M)
    (p : ({k : Fin (n + 1) // σ k = k} → {x : M // ι x = x}) × ({k : Fin (n + 1) // k < σ k} → M))
    {k : Fin (n + 1)} (heq : σ k = k) : invRebuild hσ ι p k = (p.1 ⟨k, heq⟩).1 := by
  simp only [invRebuild, heq, lt_irrefl, ↓reduceDIte]

private theorem invRebuild_of_gt {n : ℕ} {M : Type u} {σ : Equiv.Perm (Fin (n + 1))}
    (hσ : Function.Involutive σ) (ι : M → M)
    (p : ({k : Fin (n + 1) // σ k = k} → {x : M // ι x = x}) × ({k : Fin (n + 1) // k < σ k} → M))
    {k : Fin (n + 1)} (hgt : σ k < k) : invRebuild hσ ι p k = ι (p.2 ⟨σ k, by rwa [hσ k]⟩) := by
  simp only [invRebuild, not_lt_of_gt hgt, ne_of_lt hgt, ↓reduceDIte]

private def fixedPointsInvolutionEquiv {n : ℕ} {M : Type u}
    {σ : Equiv.Perm (Fin (n + 1))} (hσ : Function.Involutive σ)
    {ι : M → M} (hι : Function.Involutive ι) :
    {b : Fin (n + 1) → M // ∀ k, ι (b (σ k)) = b k} ≃
      ({k : Fin (n + 1) // σ k = k} → {x : M // ι x = x}) ×
        ({k : Fin (n + 1) // k < σ k} → M) where
  toFun b := (fun k ↦ ⟨b.1 k.1, by have h := b.2 k.1; rwa [k.2] at h⟩, fun k ↦ b.1 k.1)
  invFun p :=
    ⟨invRebuild hσ ι p, fun k ↦ by
      rcases lt_trichotomy k (σ k) with hlt | heq | hgt
      · have hgt' : σ (σ k) < σ k := by rwa [hσ k]
        rw [invRebuild_of_gt hσ ι p hgt', invRebuild_of_lt hσ ι p hlt,
          show (⟨σ (σ k), by rwa [hσ (σ k)]⟩ : {j : Fin (n + 1) // j < σ j}) = ⟨k, hlt⟩ from
            Subtype.ext (hσ k), hι]
      · have heq' : σ k = k := heq.symm
        have heq_sk : σ (σ k) = σ k := congrArg σ heq'
        rw [invRebuild_of_eq hσ ι p heq_sk, invRebuild_of_eq hσ ι p heq',
          show (⟨σ k, heq_sk⟩ : {j : Fin (n + 1) // σ j = j}) = ⟨k, heq'⟩ from
            Subtype.ext heq', (p.1 ⟨k, heq'⟩).2]
      · have hlt' : σ k < σ (σ k) := by rwa [hσ k]
        rw [invRebuild_of_lt hσ ι p hlt', invRebuild_of_gt hσ ι p hgt]⟩
  left_inv b := by
    ext k
    dsimp only
    rcases lt_trichotomy k (σ k) with hlt | heq | hgt
    · exact invRebuild_of_lt hσ ι _ hlt
    · exact invRebuild_of_eq hσ ι _ heq.symm
    · rw [invRebuild_of_gt hσ ι _ hgt]
      exact b.2 k
  right_inv p := by
    ext k
    · exact invRebuild_of_eq hσ ι p k.2
    · exact invRebuild_of_lt hσ ι p k.2

private theorem card_fin_eq_card_fix_add_two_mul_lower {n : ℕ} {σ : Equiv.Perm (Fin (n + 1))}
    (hσ : Function.Involutive σ) :
    n + 1 = Fintype.card {k : Fin (n + 1) // σ k = k} +
      2 * Fintype.card {k : Fin (n + 1) // k < σ k} := by
  have hbij : {k : Fin (n + 1) // σ k < k} ≃ {k : Fin (n + 1) // k < σ k} :=
    { toFun := fun k ↦ ⟨σ k.1, by have hk := k.2; rwa [hσ k.1]⟩
      invFun := fun k ↦ ⟨σ k.1, by have hk := k.2; rwa [hσ k.1]⟩
      left_inv := fun k ↦ Subtype.ext (hσ k.1)
      right_inv := fun k ↦ Subtype.ext (hσ k.1) }
  have huniv : (Finset.univ : Finset (Fin (n + 1))) =
      Finset.univ.filter (fun k ↦ σ k = k) ∪
        (Finset.univ.filter (fun k ↦ k < σ k) ∪ Finset.univ.filter (fun k ↦ σ k < k)) := by
    ext k
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    rcases lt_trichotomy k (σ k) with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr h)
  have hdisj1 : Disjoint (Finset.univ.filter (fun k : Fin (n + 1) ↦ k < σ k))
      (Finset.univ.filter (fun k ↦ σ k < k)) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2
  have hdisj2 : Disjoint (Finset.univ.filter (fun k : Fin (n + 1) ↦ σ k = k))
      (Finset.univ.filter (fun k ↦ k < σ k) ∪ Finset.univ.filter (fun k ↦ σ k < k)) := by
    rw [Finset.disjoint_union_right]
    exact ⟨Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ (ne_of_lt h2) h1.symm,
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ (ne_of_lt h2) h1⟩
  have hcard := congrArg Finset.card huniv
  rw [Finset.card_fin, Finset.card_union_of_disjoint hdisj2,
    Finset.card_union_of_disjoint hdisj1, ← Fintype.card_subtype, ← Fintype.card_subtype,
    ← Fintype.card_subtype, Fintype.card_congr hbij, ← two_mul] at hcard
  exact hcard

private theorem card_fix_finReflectPerm_eq_card_fix_zmod (n : ℕ) (r : ZMod (n + 1)) :
    Fintype.card {k : Fin (n + 1) // finReflectPerm n r k = k} =
      Fintype.card {x : ZMod (n + 1) // -x - r = x} :=
  let e := (ZMod.finEquiv (n + 1)).toEquiv
  Fintype.card_congr
    { toFun := fun k ↦
        ⟨e k.1, by
          have hk : e (e.symm (-(e k.1) - r)) = e k.1 := congrArg e k.2
          rwa [Equiv.apply_symm_apply] at hk⟩
      invFun := fun x ↦
        ⟨e.symm x.1, by
          change e.symm (-(e (e.symm x.1)) - r) = e.symm x.1
          rw [Equiv.apply_symm_apply, x.2]⟩
      left_inv := fun k ↦ Subtype.ext (e.symm_apply_apply k.1)
      right_inv := fun x ↦ Subtype.ext (e.apply_symm_apply x.1) }

private theorem card_fix_zmod_of_odd {n : ℕ} (hn : Odd (n + 1)) (r : ZMod (n + 1)) :
    Fintype.card {x : ZMod (n + 1) // -x - r = x} = 1 := by
  let u := ZMod.unitOfCoprime 2 (Nat.prime_two.coprime_iff_not_dvd.mpr hn.not_two_dvd_nat)
  have hu : ∀ x : ZMod (n + 1),
      -x - r = x ↔ x = -((u⁻¹ : (ZMod (n + 1))ˣ) : ZMod (n + 1)) * r := fun x ↦ by
    have h1 : -x - r = x ↔ (u : ZMod (n + 1)) * x = -r := by
      change -x - r = x ↔ (2 : ZMod (n + 1)) * x = -r
      exact ⟨fun h ↦ by linear_combination -h, fun h ↦ by linear_combination -h⟩
    rw [h1]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rw [← one_mul x, ← Units.inv_mul u, mul_assoc, h]
      ring
    · rw [h, ← mul_assoc, show (u : ZMod (n + 1)) * -((u⁻¹ : (ZMod (n + 1))ˣ) : ZMod (n + 1)) =
        -((u : ZMod (n + 1)) * (u⁻¹ : (ZMod (n + 1))ˣ)) by ring, Units.mul_inv, neg_one_mul]
  rw [Fintype.card_eq_one_iff]
  exact ⟨⟨-((u⁻¹ : (ZMod (n + 1))ˣ) : ZMod (n + 1)) * r, (hu _).mpr rfl⟩,
    fun y ↦ Subtype.ext ((hu y.1).mp y.2)⟩

private theorem card_fix_zmod_of_even_of_odd {n : ℕ} (hn : Even (n + 1)) {r : ZMod (n + 1)}
    (hr : Odd r.val) :
    Fintype.card {x : ZMod (n + 1) // -x - r = x} = 0 := by
  rw [Fintype.card_eq_zero_iff]
  refine ⟨fun ⟨x, hx⟩ ↦ ?_⟩
  have hsum : ((2 * x.val + r.val : ℕ) : ZMod (n + 1)) = 0 := by
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    linear_combination -hx
  obtain ⟨q, hq⟩ := (ZMod.natCast_eq_zero_iff _ _).mp hsum
  obtain ⟨m, hm⟩ := hn
  obtain ⟨t, ht⟩ := hr
  have h1 : (2 * x.val + r.val) % 2 = 1 := by omega
  have h2 : ((n + 1) * q) % 2 = 0 := by
    have hn2 : n + 1 = 2 * m := by omega
    rw [hn2, mul_assoc, Nat.mul_mod_right]
  omega

private theorem card_fix_zmod_of_even_of_even {n : ℕ} (hn : Even (n + 1)) {r : ZMod (n + 1)}
    (hr : Even r.val) :
    Fintype.card {x : ZMod (n + 1) // -x - r = x} = 2 := by
  obtain ⟨m, hm⟩ := hn
  obtain ⟨t, ht⟩ := hr
  have ht_lt : t < m := by have := r.val_lt; omega
  let a : ℕ := if t = 0 then 0 else m - t
  have ha_lt : a < m := by dsimp [a]; split_ifs <;> omega
  let x₀ : ZMod (n + 1) := (a : ℕ)
  let x₁ : ZMod (n + 1) := (a + m : ℕ)
  have hx_ne : x₀ ≠ x₁ := fun heq ↦ by
    have hv := congrArg ZMod.val heq
    dsimp [x₀, x₁] at hv
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at hv
    omega
  have hfix : ∀ x : ZMod (n + 1), -x - r = x ↔ x = x₀ ∨ x = x₁ := fun x ↦ by
    refine ⟨fun hx ↦ ?_, ?_⟩
    · have hsum : ((2 * x.val + r.val : ℕ) : ZMod (n + 1)) = 0 := by
        push_cast
        rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
        linear_combination -hx
      obtain ⟨q, hq⟩ := (ZMod.natCast_eq_zero_iff _ _).mp hsum
      have hxv := x.val_lt
      have _hrv := r.val_lt
      have hq_lt : q < 3 := by
        by_contra hq3
        have hge := Nat.mul_le_mul_left (n + 1) (show 3 ≤ q by omega)
        omega
      have hx_cases : x.val = a ∨ x.val = a + m := by
        dsimp [a]
        split_ifs <;> (interval_cases q <;> omega)
      exact hx_cases.imp (fun h ↦ by rw [← ZMod.natCast_zmod_val x, h])
        (fun h ↦ by rw [← ZMod.natCast_zmod_val x, h])
    · have hcheck : ∀ c k : ℕ, 2 * c + r.val = (n + 1) * k →
          -(c : ZMod (n + 1)) - r = (c : ZMod (n + 1)) := fun c k h2 ↦ by
        have hz : ((2 * c + r.val : ℕ) : ZMod (n + 1)) = 0 := by
          rw [h2, Nat.cast_mul, ZMod.natCast_self, zero_mul]
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val] at hz
        linear_combination -hz
      rintro (rfl | rfl)
      · refine hcheck a (if t = 0 then 0 else 1) ?_
        dsimp [a]
        split_ifs <;> omega
      · refine hcheck (a + m) (if t = 0 then 1 else 2) ?_
        dsimp [a]
        split_ifs <;> omega
  have huniv : (Finset.univ : Finset {x : ZMod (n + 1) // -x - r = x}) =
      {⟨x₀, (hfix x₀).mpr (Or.inl rfl)⟩, ⟨x₁, (hfix x₁).mpr (Or.inr rfl)⟩} := by
    ext ⟨x, hx⟩
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
      true_iff]
    exact (hfix x).mp hx
  rw [Fintype.card, huniv, Finset.card_pair (fun h ↦ hx_ne (Subtype.mk.inj h))]

private theorem card_fixedPoints_sr_eq_pow {M : Type u} {ι : M → M} (hι : Function.Involutive ι)
    (n : ℕ) (r : ZMod (n + 1)) :
    Nat.card {b : Fin (n + 1) → M // cyclicDihedralHom hι n (DihedralGroup.sr r) b = b} =
      Nat.card {x : M // ι x = x} ^ Fintype.card {x : ZMod (n + 1) // -x - r = x} *
        Nat.card M ^ ((n + 1 - Fintype.card {x : ZMod (n + 1) // -x - r = x}) / 2) := by
  have hsub : {b : Fin (n + 1) → M // cyclicDihedralHom hι n (DihedralGroup.sr r) b = b} ≃
      {b : Fin (n + 1) → M // ∀ k, ι (b (finReflectPerm n r k)) = b k} :=
    Equiv.subtypeEquivRight fun b ↦ by
      rw [funext_iff]
      exact forall_congr' fun k ↦ by rw [cyclicDihedralHom_sr_apply]
  have hpart := card_fin_eq_card_fix_add_two_mul_lower (finReflectPerm_involutive n r)
  rw [card_fix_finReflectPerm_eq_card_fix_zmod] at hpart
  have hlower : Fintype.card {k : Fin (n + 1) // k < finReflectPerm n r k} =
      (n + 1 - Fintype.card {x : ZMod (n + 1) // -x - r = x}) / 2 := by omega
  rw [Nat.card_congr (hsub.trans (fixedPointsInvolutionEquiv (finReflectPerm_involutive n r) hι)),
    Nat.card_prod, Nat.card_fun, Nat.card_fun,
    Nat.card_eq_fintype_card (α := {k : Fin (n + 1) // finReflectPerm n r k = k}),
    Nat.card_eq_fintype_card (α := {k : Fin (n + 1) // k < finReflectPerm n r k}),
    card_fix_finReflectPerm_eq_card_fix_zmod, hlower]

/-- Exact reflection fixed-point count when `n + 1` is odd: the reflection `DihedralGroup.sr r`
fixes `Nat.card {x : M // ι x = x} * Nat.card M ^ (n / 2)` simplices in `Fin (n + 1) → M`. -/
theorem card_fixedPoints_sr_of_odd {M : Type u} {ι : M → M} (hι : Function.Involutive ι)
    {n : ℕ} (hn : Odd (n + 1)) (r : ZMod (n + 1)) :
    Nat.card {b : Fin (n + 1) → M // cyclicDihedralHom hι n (DihedralGroup.sr r) b = b} =
      Nat.card {x : M // ι x = x} * Nat.card M ^ (n / 2) := by
  rw [card_fixedPoints_sr_eq_pow hι n r, card_fix_zmod_of_odd hn r, pow_one, Nat.add_sub_cancel]

/-- Exact reflection fixed-point count when `n + 1` is even and `r.val` is even: the reflection
`DihedralGroup.sr r` fixes `Nat.card {x : M // ι x = x} ^ 2 * Nat.card M ^ ((n - 1) / 2)` simplices
in `Fin (n + 1) → M`. -/
theorem card_fixedPoints_sr_of_even_of_even {M : Type u} {ι : M → M}
    (hι : Function.Involutive ι) {n : ℕ} (hn : Even (n + 1)) {r : ZMod (n + 1)}
    (hr : Even r.val) :
    Nat.card {b : Fin (n + 1) → M // cyclicDihedralHom hι n (DihedralGroup.sr r) b = b} =
      Nat.card {x : M // ι x = x} ^ 2 * Nat.card M ^ ((n - 1) / 2) := by
  rw [card_fixedPoints_sr_eq_pow hι n r, card_fix_zmod_of_even_of_even hn hr]
  obtain ⟨m, hm⟩ := hn
  rw [show (n + 1 - 2) / 2 = (n - 1) / 2 by omega]

/-- Exact reflection fixed-point count when `n + 1` is even and `r.val` is odd: the reflection
`DihedralGroup.sr r` fixes `Nat.card M ^ ((n + 1) / 2)` simplices in `Fin (n + 1) → M`. -/
theorem card_fixedPoints_sr_of_even_of_odd {M : Type u} {ι : M → M}
    (hι : Function.Involutive ι) {n : ℕ} (hn : Even (n + 1)) {r : ZMod (n + 1)}
    (hr : Odd r.val) :
    Nat.card {b : Fin (n + 1) → M // cyclicDihedralHom hι n (DihedralGroup.sr r) b = b} =
      Nat.card M ^ ((n + 1) / 2) := by
  rw [card_fixedPoints_sr_eq_pow hι n r, card_fix_zmod_of_even_of_odd hn hr, pow_zero, one_mul,
    Nat.sub_zero]

private theorem exists_finReflectPerm_ne {n : ℕ} (hn : 2 ≤ n) (r : ZMod (n + 1)) :
    ∃ k : Fin (n + 1), finReflectPerm n r k ≠ k := by
  by_contra h
  push Not at h
  have hcard : Fintype.card {k : Fin (n + 1) // finReflectPerm n r k = k} = n + 1 := by
    rw [Fintype.card_subtype, Finset.filter_true_of_mem (fun k _ ↦ h k), Finset.card_fin]
  rw [card_fix_finReflectPerm_eq_card_fix_zmod] at hcard
  rcases Nat.even_or_odd' (n + 1) with ⟨m, hm | hm⟩
  · have hev : Even (n + 1) := ⟨m, by omega⟩
    rcases Nat.even_or_odd' r.val with ⟨t, ht | ht⟩
    · rw [card_fix_zmod_of_even_of_even hev ⟨t, by omega⟩] at hcard
      omega
    · rw [card_fix_zmod_of_even_of_odd hev ⟨t, by omega⟩] at hcard
      omega
  · rw [card_fix_zmod_of_odd ⟨m, by omega⟩] at hcard
    omega

/-- For every nontrivial group `G` and every degree `2 ≤ n`, the dihedral action
`PaperLib.Monoid.cyclicDihedralHom (inv_involutive (G := G)) n` of `DihedralGroup (n + 1)` on
`Fin (n + 1) → G` is faithful. -/
theorem cyclicDihedralHom_injective {G : Type u} [Group G] [Nontrivial G] {n : ℕ} (hn : 2 ≤ n) :
    Function.Injective (cyclicDihedralHom (inv_involutive (G := G)) n) := by
  rw [injective_iff_map_eq_one]
  rintro (r | r) h
  · rw [cyclicDihedralHom_r] at h
    have hr := cyclicRotationHom_injective (M := G) n (h.trans (map_one _).symm)
    rw [Multiplicative.ofAdd.injective hr, DihedralGroup.r_zero]
  · exfalso
    obtain ⟨k, hk⟩ := exists_finReflectPerm_ne hn r
    obtain ⟨g, hg⟩ := exists_ne (1 : G)
    let a : Fin (n + 1) → G := fun j ↦ if j = finReflectPerm n r k then g else 1
    have heval := congrArg (fun σ : Equiv.Perm (Fin (n + 1) → G) ↦ σ a k) h
    dsimp only [Equiv.Perm.one_apply] at heval
    rw [cyclicDihedralHom_sr_apply] at heval
    simp only [a, ↓reduceIte, show k ≠ finReflectPerm n r k from hk.symm] at heval
    exact hg (inv_eq_one.mp heval)

end ReflectionFixedPoints

end PaperLib.Monoid
