module

public import PaperLib.Algebra.AffineMonoid.Basic
public import PaperLib.Algebra.AffineMonoid.Gordan
public import PaperLib.Algebra.AffineMonoid.HilbertBasis
public import Mathlib.Algebra.Group.Finsupp
public import Mathlib.Data.Finsupp.MonomialOrder
public import Mathlib.Data.Set.Card

import PaperLib.Algebra.Group.MonoidModule.Intersection
import Mathlib.Algebra.Group.Submonoid.Finsupp
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import TauCeti.Algebra.Group.Submonoid.Finiteness

/-!
# Quotients of Affine Semigroups, Positive Integer Cones, and C-Semigroups

This module develops quotients of additive submonoids by positive integers, positive integer cones,
and `𝒞`-semigroups in `Fin p → ℕ`.

## Main declarations

- `AddSubmonoid.nsmulQuotient`: the quotient submonoid `{x : M | d • x ∈ S}` for any additive
  commutative monoid `M` and `d : ℕ`, with `nsmulQuotient_def`, `mem_nsmulQuotient_iff`,
  `le_nsmulQuotient`, `nsmulQuotient_one`, `nsmulQuotient_nsmulQuotient`, `nsmulQuotient_inf`,
  and `nsmulQuotient_eq_self_of_nsmulSaturated`.
- `AddSubmonoid.nsmulQuotientRelSubmonoid`, `AddSubmonoid.nsmulQuotientProjHom`,
  `AddSubmonoid.closure_image_hilbertBasis_nsmulQuotientRelSubmonoid`,
  `AddSubmonoid.FG.nsmulQuotient`: finite generation of `S.nsmulQuotient d` for finitely
  generated `S ≤ Fin p → ℕ` via Gordan's lemma on `(M | -d I_p) (λ, x)^t = 0` and projection of
  its Hilbert basis.
- `AffineAddMonoid.natToRat`, `AffineAddMonoid.natToInt`, `AddSubmonoid.IsPosIntCone`,
  `AddSubmonoid.FG.nsmulSaturation_isPosIntCone`,
  `AddSubmonoid.FG.nsmulSaturation_eq_latticePoints_hull`,
  `AddSubmonoid.isPosIntCone_iff_exists_finite_eq_latticePoints`: positive integer cones in
  `Fin p → ℕ` and their equivalence with lattice points of finitely generated rational cones.
- `AddSubmonoid.IsCSemigroup`, `AddSubmonoid.IsCSemigroup.fg`,
  `AddSubmonoid.IsCSemigroup.nsmulSaturation_eq`,
  `AddSubmonoid.IsCSemigroup.nsmulQuotient`: `𝒞`-semigroups, automatic finite generation,
  recovery of the ambient cone as saturation, and closure under positive integer quotients.
-/

@[expose] public section

/-! ### Quotients and Intersections of Affine Submonoids -/

section Quotients

namespace AddSubmonoid

section General

variable {M : Type*} [AddCommMonoid M]

/-- The quotient of an additive submonoid `S ≤ M` by a natural number `d`, consisting of all
elements `x : M` such that `d • x ∈ S`. -/
def nsmulQuotient (S : AddSubmonoid M) (d : ℕ) : AddSubmonoid M where
  carrier := {x : M | d • x ∈ S}
  zero_mem' := by simp
  add_mem' hx hy := by
    change d • (_ + _) ∈ S
    rw [nsmul_add]
    exact S.add_mem hx hy

/-- Definitional unfolding of `AddSubmonoid.nsmulQuotient`. -/
lemma nsmulQuotient_def (S : AddSubmonoid M) (d : ℕ) :
    S.nsmulQuotient d =
      { carrier := {x : M | d • x ∈ S}
        zero_mem' := by simp
        add_mem' := fun hx hy ↦ by
          change d • (_ + _) ∈ S
          rw [nsmul_add]
          exact S.add_mem hx hy } :=
  rfl

/-- An element belongs to `S.nsmulQuotient d` if and only if `d • x ∈ S`. -/
@[simp, grind =]
lemma mem_nsmulQuotient_iff {S : AddSubmonoid M} {d : ℕ} {x : M} :
    x ∈ S.nsmulQuotient d ↔ d • x ∈ S :=
  Iff.rfl

/-- The quotient of any submonoid by `0` is `⊤`. -/
@[simp]
lemma nsmulQuotient_zero (S : AddSubmonoid M) : S.nsmulQuotient 0 = ⊤ := by ext x; simp

/-- Any additive submonoid `S` is contained in its quotient `S.nsmulQuotient d` for `0 < d`. -/
theorem le_nsmulQuotient {S : AddSubmonoid M} {d : ℕ} (_ : 0 < d) :
    S ≤ S.nsmulQuotient d := fun _ hx ↦ S.nsmul_mem hx d

/-- The quotient of `S` by `1` equals `S`. -/
@[simp]
lemma nsmulQuotient_one (S : AddSubmonoid M) : S.nsmulQuotient 1 = S := by ext x; simp

/-- Iterated quotients satisfy `(S.nsmulQuotient a).nsmulQuotient b = S.nsmulQuotient (a * b)`. -/
theorem nsmulQuotient_nsmulQuotient (S : AddSubmonoid M) (a b : ℕ) :
    (S.nsmulQuotient a).nsmulQuotient b = S.nsmulQuotient (a * b) := by
  ext x; simp only [mem_nsmulQuotient_iff, ← mul_nsmul']

/-- Quotients commute with binary intersections. -/
theorem nsmulQuotient_inf (S T : AddSubmonoid M) (d : ℕ) :
    (S ⊓ T).nsmulQuotient d = S.nsmulQuotient d ⊓ T.nsmulQuotient d := by ext x; simp

/-- Quotients are monotone in the submonoid. -/
@[gcongr]
theorem nsmulQuotient_mono {S T : AddSubmonoid M} (hST : S ≤ T) (d : ℕ) :
    S.nsmulQuotient d ≤ T.nsmulQuotient d := fun _ hx ↦ hST hx

/-- If `S` is `NSMulSaturated` and `0 < d`, then `S.nsmulQuotient d = S`. -/
theorem nsmulQuotient_eq_self_of_nsmulSaturated {S : AddSubmonoid M} (hS : S.NSMulSaturated)
    {d : ℕ} (hd : 0 < d) : S.nsmulQuotient d = S := by
  refine le_antisymm (fun x hx ↦ ?_) (le_nsmulQuotient hd)
  rcases hS (mem_nsmulQuotient_iff.mp hx) with h0 | hxS
  · exact absurd h0 hd.ne'
  · exact hxS

/-- For `0 < d`, `S.nsmulQuotient d` is contained in `S.nsmulSaturation`. -/
theorem nsmulQuotient_le_nsmulSaturation {S : AddSubmonoid M} {d : ℕ} (hd : 0 < d) :
    S.nsmulQuotient d ≤ S.nsmulSaturation := fun _ hx ↦
  mem_nsmulSaturation.mpr ⟨d, hd, mem_nsmulQuotient_iff.mp hx⟩

/-- For `0 < d`, the positive-multiple saturation of `S.nsmulQuotient d` equals `S.nsmulSaturation`.
-/
@[simp]
theorem nsmulSaturation_nsmulQuotient (S : AddSubmonoid M) {d : ℕ} (hd : 0 < d) :
    (S.nsmulQuotient d).nsmulSaturation = S.nsmulSaturation :=
  le_antisymm ((nsmulSaturation_le_iff_le nsmulSaturated_nsmulSaturation).mpr
    (nsmulQuotient_le_nsmulSaturation hd)) (nsmulSaturation_mono (le_nsmulQuotient hd))

end General

section QuotientAlgorithm

/-- Coordinate linear equations `(M | -d I_p) (λ, x)^t = 0` associated to a family of generators
`a : Fin q → (Fin p → ℕ)` and a multiplier `d : ℕ`. -/
def nsmulQuotientEqHom {p q : ℕ} (a : Fin q → (Fin p → ℕ)) (d : ℕ) :
    Fin p → ((Fin q → ℕ) × (Fin p → ℕ) →+ ℤ) :=
  fun i ↦
    { toFun := fun v ↦ (∑ j : Fin q, (v.1 j : ℤ) * (a j i : ℤ)) - (d : ℤ) * (v.2 i : ℤ)
      map_zero' := by simp
      map_add' := fun u v ↦ by
        simp only [Prod.fst_add, Pi.add_apply, Nat.cast_add, add_mul, Finset.sum_add_distrib,
          Prod.snd_add, mul_add]
        ring }

/-- Definitional unfolding of `AddSubmonoid.nsmulQuotientEqHom`. -/
lemma nsmulQuotientEqHom_def {p q : ℕ} (a : Fin q → (Fin p → ℕ)) (d : ℕ) :
    nsmulQuotientEqHom a d = fun i : Fin p ↦
      { toFun := fun v ↦ (∑ j : Fin q, (v.1 j : ℤ) * (a j i : ℤ)) - (d : ℤ) * (v.2 i : ℤ)
        map_zero' := by simp
        map_add' := fun u v ↦ by
          simp only [Prod.fst_add, Pi.add_apply, Nat.cast_add, add_mul, Finset.sum_add_distrib,
            Prod.snd_add, mul_add]
          ring } := rfl

/-- Evaluation of `AddSubmonoid.nsmulQuotientEqHom`. -/
@[simp, grind =]
lemma nsmulQuotientEqHom_apply {p q : ℕ} (a : Fin q → (Fin p → ℕ)) (d : ℕ) (i : Fin p)
    (v : (Fin q → ℕ) × (Fin p → ℕ)) :
    nsmulQuotientEqHom a d i v = (∑ j : Fin q, (v.1 j : ℤ) * (a j i : ℤ)) - (d : ℤ) * (v.2 i : ℤ) :=
  rfl

/-- The nonnegative integer solution submonoid `{(λ, x) : (Fin q → ℕ) × (Fin p → ℕ) |
∑ j, λ j • a j = d • x}` for the quotient of `closure (range a)` by `d`. -/
def nsmulQuotientRelSubmonoid {p q : ℕ} (a : Fin q → (Fin p → ℕ)) (d : ℕ) :
    AddSubmonoid ((Fin q → ℕ) × (Fin p → ℕ)) :=
  AddMonoidHom.linearSystemSubmonoid (nsmulQuotientEqHom a d)
    (Fin.elim0 : Fin 0 → ((Fin q → ℕ) × (Fin p → ℕ) →+ ℤ))

/-- Definitional unfolding of `AddSubmonoid.nsmulQuotientRelSubmonoid`. -/
lemma nsmulQuotientRelSubmonoid_def {p q : ℕ} (a : Fin q → (Fin p → ℕ)) (d : ℕ) :
    nsmulQuotientRelSubmonoid a d =
      AddMonoidHom.linearSystemSubmonoid (nsmulQuotientEqHom a d)
        (Fin.elim0 : Fin 0 → ((Fin q → ℕ) × (Fin p → ℕ) →+ ℤ)) := rfl

/-- An element `(lam, x)` belongs to `nsmulQuotientRelSubmonoid a d` if and only if
`∑ j, lam j • a j = d • x`. -/
@[simp, grind =]
lemma mem_nsmulQuotientRelSubmonoid_iff {p q : ℕ} {a : Fin q → (Fin p → ℕ)} {d : ℕ}
    {v : (Fin q → ℕ) × (Fin p → ℕ)} :
    v ∈ nsmulQuotientRelSubmonoid a d ↔ (∑ j : Fin q, v.1 j • a j) = d • v.2 := by
  rw [nsmulQuotientRelSubmonoid_def, AddMonoidHom.mem_linearSystemSubmonoid_iff]
  refine ⟨fun ⟨hψ, _⟩ ↦ funext fun i ↦ ?_, fun h ↦ ⟨fun i ↦ ?_, fun i ↦ i.elim0⟩⟩
  · have hi := hψ i; rw [nsmulQuotientEqHom_apply, sub_eq_zero] at hi
    have hnat : (∑ j : Fin q, v.1 j * a j i) = d * v.2 i := by exact_mod_cast hi
    simpa [Finset.sum_apply] using hnat
  · rw [nsmulQuotientEqHom_apply, sub_eq_zero]
    have hi := congr_fun h i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hi
    exact_mod_cast hi

/-- By Gordan's lemma (`AddMonoidHom.fg_linearSystemSubmonoid`), `nsmulQuotientRelSubmonoid a d`
is finitely generated. -/
theorem fg_nsmulQuotientRelSubmonoid {p q : ℕ} (a : Fin q → (Fin p → ℕ)) (d : ℕ) :
    (nsmulQuotientRelSubmonoid a d).FG :=
  AddMonoidHom.fg_linearSystemSubmonoid _ _

private instance instSubsingletonAddUnitsPiNat {p : ℕ} : Subsingleton (AddUnits (Fin p → ℕ)) :=
  (AddCommMonoid.subsingleton_addUnits_iff (Fin p → ℕ)).mpr fun _ _ hxy ↦
    funext fun i ↦ Nat.eq_zero_of_add_eq_zero_right (congr_fun hxy i)

/-- Finite generation instance on `nsmulQuotientRelSubmonoid a d`. -/
scoped instance instAddMonoidFGNsmulQuotientRelSubmonoid {p q : ℕ} (a : Fin q → (Fin p → ℕ))
    (d : ℕ) : AddMonoid.FG (nsmulQuotientRelSubmonoid a d) :=
  (AddMonoid.fg_iff_addSubmonoid_fg _).mpr (fg_nsmulQuotientRelSubmonoid a d)

/-- Projection of `nsmulQuotientRelSubmonoid a d` onto the `x : Fin p → ℕ` coordinates. -/
def nsmulQuotientProjHom {p q : ℕ} (a : Fin q → (Fin p → ℕ)) (d : ℕ) :
    nsmulQuotientRelSubmonoid a d →+ (Fin p → ℕ) :=
  (AddMonoidHom.snd (Fin q → ℕ) (Fin p → ℕ)).comp (nsmulQuotientRelSubmonoid a d).subtype

/-- Definitional unfolding of `AddSubmonoid.nsmulQuotientProjHom`. -/
lemma nsmulQuotientProjHom_def {p q : ℕ} (a : Fin q → (Fin p → ℕ)) (d : ℕ) :
    nsmulQuotientProjHom a d =
      (AddMonoidHom.snd (Fin q → ℕ) (Fin p → ℕ)).comp (nsmulQuotientRelSubmonoid a d).subtype :=
  rfl

/-- Evaluation of `AddSubmonoid.nsmulQuotientProjHom`. -/
@[simp, grind =]
lemma nsmulQuotientProjHom_apply {p q : ℕ} (a : Fin q → (Fin p → ℕ)) (d : ℕ)
    (v : nsmulQuotientRelSubmonoid a d) : nsmulQuotientProjHom a d v = v.1.2 := rfl

/-- **Correctness of the quotient generator algorithm**: if `S ≤ Fin p → ℕ` is generated by
`Set.range a`, then `S.nsmulQuotient d` is generated by the projection of the Hilbert basis of
`nsmulQuotientRelSubmonoid a d` onto `Fin p → ℕ`. -/
theorem closure_image_hilbertBasis_nsmulQuotientRelSubmonoid {p q : ℕ}
    {S : AddSubmonoid (Fin p → ℕ)} {a : Fin q → (Fin p → ℕ)}
    (hS : closure (Set.range a) = S) (d : ℕ) :
    closure ((nsmulQuotientProjHom a d) ''
        (AffineAddMonoid.hilbertBasis (nsmulQuotientRelSubmonoid a d) :
          Set (nsmulQuotientRelSubmonoid a d))) = S.nsmulQuotient d := by
  have himg :
      closure ((nsmulQuotientProjHom a d) ''
          (AffineAddMonoid.hilbertBasis (nsmulQuotientRelSubmonoid a d) :
            Set (nsmulQuotientRelSubmonoid a d))) =
        AddMonoidHom.mrange (nsmulQuotientProjHom a d) := by
    rw [← AddMonoidHom.map_mclosure,
      AffineAddMonoid.closure_hilbertBasis (nsmulQuotientRelSubmonoid a d),
      ← AddMonoidHom.mrange_eq_map]
  rw [himg]
  ext x
  rw [AddMonoidHom.mem_mrange, mem_nsmulQuotient_iff]
  constructor
  · rintro ⟨⟨⟨lam, y⟩, hv⟩, rfl⟩
    have hrel := mem_nsmulQuotientRelSubmonoid_iff.mp hv
    dsimp only [nsmulQuotientProjHom_apply] at *
    rw [← hrel, ← hS]
    exact AddSubmonoid.sum_mem _ fun j _ ↦ nsmul_mem (subset_closure (Set.mem_range_self j)) (lam j)
  · intro hx
    rw [← hS, mem_closure_range_iff_of_fintype] at hx
    obtain ⟨lam, hlam⟩ := hx
    exact ⟨⟨(lam, x), mem_nsmulQuotientRelSubmonoid_iff.mpr hlam.symm⟩, rfl⟩

private lemma exists_fin_range_closure_eq {M : Type*} [AddCommMonoid M] {S : AddSubmonoid M}
    (hS : S.FG) : ∃ (q : ℕ) (a : Fin q → M), closure (Set.range a) = S := by
  classical
  obtain ⟨T, hT⟩ := isAddFG_iff.mp hS
  let e : Fin T.card ≃ T := T.equivFin.symm
  refine ⟨T.card, fun j ↦ (e j).1, ?_⟩
  rw [← hT]; congr 1; ext x
  exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ (e j).2, fun hx ↦ ⟨e.symm ⟨x, hx⟩, by simp⟩⟩

/-- **Finite generation of positive integer quotients**: for any finitely generated additive
submonoid `S ≤ Fin p → ℕ` and `d : ℕ`, `S.nsmulQuotient d` is finitely generated. -/
theorem FG.nsmulQuotient {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)} (hS : S.FG) (d : ℕ) :
    (S.nsmulQuotient d).FG := by
  classical
  obtain ⟨q, a, ha⟩ := exists_fin_range_closure_eq hS
  rw [← closure_image_hilbertBasis_nsmulQuotientRelSubmonoid ha d]
  exact isAddFG_iff.mpr ⟨((AffineAddMonoid.hilbertBasis _).image (nsmulQuotientProjHom a d)),
    by simp⟩

end QuotientAlgorithm

end AddSubmonoid

end Quotients

/-! ### Positive Integer Cones and C-Semigroups -/

section ConesAndCSemigroups

namespace AffineAddMonoid

/-- Canonical embedding of `Fin p → ℕ` into `Fin p → ℚ`. -/
def natToRat {p : ℕ} : (Fin p → ℕ) →+ (Fin p → ℚ) where
  toFun x i := (x i : ℚ)
  map_zero' := by ext i; simp
  map_add' x y := by ext i; simp

/-- Definitional unfolding of `AffineAddMonoid.natToRat`. -/
lemma natToRat_def {p : ℕ} :
    (natToRat : (Fin p → ℕ) →+ (Fin p → ℚ)) =
      { toFun := fun x i ↦ (x i : ℚ)
        map_zero' := by ext i; simp
        map_add' := fun x y ↦ by ext i; simp } := rfl

/-- Evaluation of `AffineAddMonoid.natToRat`. -/
@[simp, grind =]
lemma natToRat_apply {p : ℕ} (x : Fin p → ℕ) (i : Fin p) : natToRat x i = (x i : ℚ) := rfl

/-- `AffineAddMonoid.natToRat` is injective. -/
theorem natToRat_injective {p : ℕ} : Function.Injective (natToRat (p := p)) := fun _ _ h ↦
  funext fun i ↦ Nat.cast_injective (congr_fun h i)

/-- Canonical embedding of `Fin p → ℕ` into `Fin p → ℤ`. -/
def natToInt {p : ℕ} : (Fin p → ℕ) →+ (Fin p → ℤ) where
  toFun x i := (x i : ℤ)
  map_zero' := by ext i; simp
  map_add' x y := by ext i; simp

/-- Definitional unfolding of `AffineAddMonoid.natToInt`. -/
lemma natToInt_def {p : ℕ} :
    (natToInt : (Fin p → ℕ) →+ (Fin p → ℤ)) =
      { toFun := fun x i ↦ (x i : ℤ)
        map_zero' := by ext i; simp
        map_add' := fun x y ↦ by ext i; simp } := rfl

/-- Evaluation of `AffineAddMonoid.natToInt`. -/
@[simp, grind =]
lemma natToInt_apply {p : ℕ} (x : Fin p → ℕ) (i : Fin p) : natToInt x i = (x i : ℤ) := rfl

/-- `AffineAddMonoid.natToInt` is injective. -/
theorem natToInt_injective {p : ℕ} : Function.Injective (natToInt (p := p)) := fun _ _ h ↦
  funext fun i ↦ Nat.cast_injective (congr_fun h i)

end AffineAddMonoid

namespace AddSubmonoid

section PosIntCone

variable {p : ℕ}

/-- A submonoid `C ≤ Fin p → ℕ` is a *positive integer cone* if it is finitely generated and
saturated under positive natural multiples (`NSMulSaturated`). -/
def IsPosIntCone (C : AddSubmonoid (Fin p → ℕ)) : Prop := C.FG ∧ C.NSMulSaturated

/-- Definitional unfolding of `AddSubmonoid.IsPosIntCone`. -/
lemma isPosIntCone_def (C : AddSubmonoid (Fin p → ℕ)) :
    C.IsPosIntCone ↔ C.FG ∧ C.NSMulSaturated := Iff.rfl

/-- Characterization of `AddSubmonoid.IsPosIntCone`. -/
@[grind =]
lemma isPosIntCone_iff {C : AddSubmonoid (Fin p → ℕ)} :
    C.IsPosIntCone ↔ C.FG ∧ C.NSMulSaturated := Iff.rfl

/-- A positive integer cone is finitely generated. -/
theorem IsPosIntCone.fg {C : AddSubmonoid (Fin p → ℕ)} (hC : C.IsPosIntCone) : C.FG := hC.1

/-- A positive integer cone is `NSMulSaturated`. -/
theorem IsPosIntCone.nsmulSaturated {C : AddSubmonoid (Fin p → ℕ)} (hC : C.IsPosIntCone) :
    C.NSMulSaturated := hC.2

/-- The whole orthant `⊤ : AddSubmonoid (Fin p → ℕ)` is a positive integer cone. -/
theorem IsPosIntCone.top : (⊤ : AddSubmonoid (Fin p → ℕ)).IsPosIntCone :=
  ⟨AddMonoid.FG.fg_top, fun _ _ _ ↦ Or.inr (mem_top _)⟩

/-- The intersection of two positive integer cones in `Fin p → ℕ` is a positive integer cone. -/
theorem IsPosIntCone.inf {C D : AddSubmonoid (Fin p → ℕ)} (hC : C.IsPosIntCone)
    (hD : D.IsPosIntCone) : (C ⊓ D).IsPosIntCone := by
  refine ⟨PaperLib.AddSubmonoid.FG.inf hC.fg hD.fg, fun n x hx ↦ ?_⟩
  rw [mem_inf] at hx
  rcases hC.nsmulSaturated hx.1 with rfl | hxC
  · exact Or.inl rfl
  · rcases hD.nsmulSaturated hx.2 with rfl | hxD
    · exact Or.inl rfl
    · exact Or.inr ⟨hxC, hxD⟩

/-- By Gordan's lemma (`AddSubmonoid.FG.nsmulSaturation` in `Fin p → ℤ`), the positive-multiple
saturation of any finitely generated submonoid `S ≤ Fin p → ℕ` is a positive integer cone. -/
theorem FG.nsmulSaturation_isPosIntCone {S : AddSubmonoid (Fin p → ℕ)} (hS : S.FG) :
    S.nsmulSaturation.IsPosIntCone := by
  refine ⟨?_, nsmulSaturated_nsmulSaturation⟩
  let S_Z : AddSubmonoid (Fin p → ℤ) := S.map AffineAddMonoid.natToInt
  have hSZ_sat_fg : S_Z.nsmulSaturation.FG := FG.nsmulSaturation (hS.map AffineAddMonoid.natToInt)
  have hcomap : S_Z.nsmulSaturation.comap AffineAddMonoid.natToInt = S.nsmulSaturation := by
    ext x
    simp only [mem_comap, mem_nsmulSaturation, S_Z, mem_map]
    constructor
    · rintro ⟨n, hn, s, hs, hns⟩
      have heq : s = n • x := AffineAddMonoid.natToInt_injective (by
        have hmul : AffineAddMonoid.natToInt s = AffineAddMonoid.natToInt (n • x) := by
          simpa only [map_nsmul] using hns
        exact hmul)
      exact ⟨n, hn, heq ▸ hs⟩
    · rintro ⟨n, hn, hx⟩
      exact ⟨n, hn, n • x, hx, map_nsmul _ n x⟩
  rw [← hcomap]
  exact FG.comap hSZ_sat_fg AffineAddMonoid.natToInt

/-- For any generating set `A` of `S ≤ Fin p → ℕ`, `S.nsmulSaturation` equals the lattice-point
submonoid of the pointed `ℚ`-cone generated by `natToRat '' A`. -/
theorem FG.nsmulSaturation_eq_latticePoints_hull {S : AddSubmonoid (Fin p → ℕ)}
    {A : Set (Fin p → ℕ)} (hA : closure A = S) :
    S.nsmulSaturation =
      (PointedCone.hull ℚ (AffineAddMonoid.natToRat '' A)).latticePoints
        AffineAddMonoid.natToRat := by
  let K : PointedCone ℚ (Fin p → ℚ) := PointedCone.hull ℚ (AffineAddMonoid.natToRat '' A)
  ext x
  rw [mem_nsmulSaturation, PointedCone.mem_latticePoints]
  constructor
  · rintro ⟨n, hn, hnx⟩
    have hle : S ≤ K.toAddSubmonoid.comap AffineAddMonoid.natToRat := by
      rw [← hA, closure_le]
      exact fun a ha ↦ PointedCone.subset_hull ⟨a, ha, rfl⟩
    have hmem : AffineAddMonoid.natToRat (n • x) ∈ K := hle hnx
    rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ] at hmem
    exact (K.smul_mem_iff (by exact_mod_cast hn)).mp hmem
  · intro hx
    obtain ⟨c, hcsupp, hc0, hcsum⟩ := PointedCone.mem_hull_set.mp hx
    let D : ℕ := ∏ v ∈ c.support, (c v).den
    have hDpos : 0 < D := Finset.prod_pos fun v _ ↦ (c v).den_pos
    have hex : ∀ v ∈ c.support, ∃ a ∈ A, ∃ k : ℕ,
        AffineAddMonoid.natToRat a = v ∧ (D : ℚ) * c v = k := by
      intro v hv
      obtain ⟨a, ha, rfl⟩ := hcsupp hv
      obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem (fun y ↦ (c y).den) hv
      refine ⟨a, ha, (c (AffineAddMonoid.natToRat a)).num.toNat * m, rfl, ?_⟩
      have hnum : ((c (AffineAddMonoid.natToRat a)).num.toNat : ℚ) =
          (c (AffineAddMonoid.natToRat a)).num := by
        exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr (hc0 _))
      have hD_eq : (D : ℚ) = ((c (AffineAddMonoid.natToRat a)).den : ℚ) * m := by
        exact_mod_cast hm
      calc
        (D : ℚ) * c (AffineAddMonoid.natToRat a)
            = (((c (AffineAddMonoid.natToRat a)).den : ℚ) * m) *
                c (AffineAddMonoid.natToRat a) := by rw [hD_eq]
        _ = (c (AffineAddMonoid.natToRat a) * (c (AffineAddMonoid.natToRat a)).den) * m := by ring
        _ = (c (AffineAddMonoid.natToRat a)).num * m := by rw [Rat.mul_den_eq_num]
        _ = ((c (AffineAddMonoid.natToRat a)).num.toNat : ℚ) * m := by rw [hnum]
        _ = (((c (AffineAddMonoid.natToRat a)).num.toNat * m : ℕ) : ℚ) := by push_cast; rfl
    choose! a haA k harat hDc using hex
    let sSum : Fin p → ℕ := ∑ v ∈ c.support, k v • a v
    have hsSum : sSum ∈ S := by
      rw [← hA]
      exact AddSubmonoid.sum_mem _ fun v hv ↦ nsmul_mem (subset_closure (haA v hv)) (k v)
    have hrat_eq : AffineAddMonoid.natToRat (D • x) = AffineAddMonoid.natToRat sSum := by
      rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ]
      have hsum : AffineAddMonoid.natToRat sSum = (D : ℚ) • c.sum (fun v r ↦ r • v) := by
        dsimp only [sSum]
        rw [map_sum, Finsupp.sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun v hv ↦ ?_
        rw [map_nsmul, harat v hv, smul_smul, hDc v hv, Nat.cast_smul_eq_nsmul]
      rw [hsum, hcsum]
    exact ⟨D, hDpos, (AffineAddMonoid.natToRat_injective hrat_eq).symm ▸ hsSum⟩

/-- A submonoid `C ≤ Fin p → ℕ` is a positive integer cone if and only if it equals the lattice
points of the pointed `ℚ`-cone generated by `natToRat '' A` for some finite subset
`A ⊆ Fin p → ℕ`. -/
theorem isPosIntCone_iff_exists_finite_eq_latticePoints {C : AddSubmonoid (Fin p → ℕ)} :
    C.IsPosIntCone ↔ ∃ A : Set (Fin p → ℕ), A.Finite ∧
      C = (PointedCone.hull ℚ (AffineAddMonoid.natToRat '' A)).latticePoints
        AffineAddMonoid.natToRat := by
  classical
  constructor
  · intro hC
    obtain ⟨T, hT⟩ := isAddFG_iff.mp hC.fg
    refine ⟨(T : Set (Fin p → ℕ)), T.finite_toSet, ?_⟩
    rw [← nsmulSaturation_eq_self hC.nsmulSaturated]
    exact FG.nsmulSaturation_eq_latticePoints_hull hT
  · rintro ⟨A, hAfin, rfl⟩
    have hFG : ((PointedCone.hull ℚ (AffineAddMonoid.natToRat '' A)).latticePoints
        AffineAddMonoid.natToRat).FG := by
      have himg :
          AffineAddMonoid.natToRat '' A = ↑(hAfin.toFinset.image AffineAddMonoid.natToRat) := by
        simp
      rw [himg]
      exact PointedCone.fg_latticePoints_hull_finset _ AffineAddMonoid.natToRat
    refine ⟨hFG, fun n x hx ↦ ?_⟩
    by_cases hn : n = 0
    · exact Or.inl hn
    · exact Or.inr ((PointedCone.nsmul_mem_latticePoints_iff _ AffineAddMonoid.natToRat
        (Nat.pos_of_ne_zero hn) x).mp hx)

end PosIntCone

section CSemigroupDef

variable {p : ℕ}

/-- A submonoid `S ≤ Fin p → ℕ` is a *`𝒞`-semigroup* (with ambient cone `C`) if `C` is a positive
integer cone, `S ≤ C`, and `C \ S` is finite. -/
def IsCSemigroup (S C : AddSubmonoid (Fin p → ℕ)) : Prop :=
  C.IsPosIntCone ∧ S ≤ C ∧ ((C : Set (Fin p → ℕ)) \ S).Finite

/-- Definitional unfolding of `AddSubmonoid.IsCSemigroup`. -/
lemma isCSemigroup_def (S C : AddSubmonoid (Fin p → ℕ)) :
    S.IsCSemigroup C ↔ C.IsPosIntCone ∧ S ≤ C ∧ ((C : Set (Fin p → ℕ)) \ S).Finite := Iff.rfl

/-- Characterization of `AddSubmonoid.IsCSemigroup`. -/
@[grind =]
lemma isCSemigroup_iff {S C : AddSubmonoid (Fin p → ℕ)} :
    S.IsCSemigroup C ↔ C.IsPosIntCone ∧ S ≤ C ∧ ((C : Set (Fin p → ℕ)) \ S).Finite := Iff.rfl

/-- The ambient cone `C` of a `𝒞`-semigroup `S` is a positive integer cone. -/
theorem IsCSemigroup.isPosIntCone {S C : AddSubmonoid (Fin p → ℕ)} (hCS : S.IsCSemigroup C) :
    C.IsPosIntCone := hCS.1

/-- A `𝒞`-semigroup `S` is contained in its ambient cone `C`. -/
theorem IsCSemigroup.le {S C : AddSubmonoid (Fin p → ℕ)} (hCS : S.IsCSemigroup C) : S ≤ C := hCS.2.1

/-- The complement `(C : Set _) \ S` of a `𝒞`-semigroup is finite. -/
theorem IsCSemigroup.finite_sdiff {S C : AddSubmonoid (Fin p → ℕ)} (hCS : S.IsCSemigroup C) :
    ((C : Set (Fin p → ℕ)) \ S).Finite := hCS.2.2

/-- Any positive integer cone `C` is a `𝒞`-semigroup with respect to itself. -/
theorem IsPosIntCone.isCSemigroup_self {C : AddSubmonoid (Fin p → ℕ)} (hC : C.IsPosIntCone) :
    C.IsCSemigroup C := ⟨hC, le_rfl, by simp⟩

/-- The intersection of two `𝒞`-semigroups for the same cone `C` is a `𝒞`-semigroup for `C`. -/
theorem IsCSemigroup.inf {S₁ S₂ C : AddSubmonoid (Fin p → ℕ)} (h₁ : S₁.IsCSemigroup C)
    (h₂ : S₂.IsCSemigroup C) : (S₁ ⊓ S₂).IsCSemigroup C := by
  refine ⟨h₁.isPosIntCone, inf_le_left.trans h₁.le,
    (h₁.finite_sdiff.union h₂.finite_sdiff).subset ?_⟩
  rintro x ⟨hxC, hxnot⟩
  by_cases hx1 : x ∈ S₁
  · exact Or.inr ⟨hxC, fun hx2 ↦ hxnot ⟨hx1, hx2⟩⟩
  · exact Or.inl ⟨hxC, hx1⟩

private lemma mem_closure_iff_exists_list_sum {M : Type*} [AddCommMonoid M] {s : Set M} {x : M} :
    x ∈ closure s ↔ ∃ l : List M, (∀ g ∈ l, g ∈ s) ∧ l.sum = x := by
  refine ⟨fun hx ↦ ?_,
    fun ⟨l, hl, hsum⟩ ↦ hsum ▸ list_sum_mem _ fun g hg ↦ subset_closure (hl g hg)⟩
  induction hx using closure_induction with
  | mem g hg => exact ⟨[g], by simp [hg]⟩
  | zero => exact ⟨[], by simp⟩
  | add _ _ _ _ ih₁ ih₂ =>
    obtain ⟨l₁, h₁, rfl⟩ := ih₁; obtain ⟨l₂, h₂, rfl⟩ := ih₂
    exact ⟨l₁ ++ l₂, fun g hg ↦ (List.mem_append.mp hg).elim (h₁ g) (h₂ g), by simp⟩

private lemma exists_split_of_le_sum_closure {p : ℕ} {G : Finset (Fin p → ℕ)}
    {C : AddSubmonoid (Fin p → ℕ)} (hGC : (G : Set (Fin p → ℕ)) ⊆ C) {M D : ℕ}
    (hMpos : 0 < M) (hGD : ∀ g ∈ G, ∑ i : Fin p, g i ≤ D) :
    ∀ l : List (Fin p → ℕ), (∀ g ∈ l, g ∈ G) → M ≤ ∑ i : Fin p, l.sum i →
      ∃ u ∈ C, ∃ v ∈ C, l.sum = u + v ∧ M ≤ (∑ i : Fin p, u i) ∧
        (∑ i : Fin p, u i) < M + D := by
  intro l hl hM
  induction l with
  | nil => simp only [List.sum_nil, Pi.zero_apply, Finset.sum_const_zero] at hM; omega
  | cons g t ih =>
    have hgG : g ∈ G := hl g (by simp)
    have htG : ∀ y ∈ t, y ∈ G := fun y hy ↦ hl y (by simp [hy])
    by_cases htM : M ≤ ∑ i : Fin p, t.sum i
    · obtain ⟨u, huC, v, hvC, huv, hu1, hu2⟩ := ih htG htM
      exact ⟨u, huC, g + v, C.add_mem (hGC hgG) hvC, by rw [List.sum_cons, huv]; abel, hu1, hu2⟩
    · refine ⟨g + t.sum, C.add_mem (hGC hgG) (C.list_sum_mem fun y hy ↦ hGC (htG y hy)),
        0, C.zero_mem, by simp, by simpa [List.sum_cons] using hM, ?_⟩
      have hgD : ∑ i : Fin p, g i ≤ D := hGD g hgG
      have hsum : ∑ i : Fin p, (g + t.sum) i = (∑ i : Fin p, g i) + ∑ i : Fin p, t.sum i := by
        simp [Finset.sum_add_distrib]
      omega

/-- Every `𝒞`-semigroup `S` is finitely generated. -/
theorem IsCSemigroup.fg {p : ℕ} {S C : AddSubmonoid (Fin p → ℕ)} (hCS : S.IsCSemigroup C) :
    S.FG := by
  classical
  obtain ⟨G₀, hG₀⟩ := isAddFG_iff.mp hCS.isPosIntCone.fg
  let δ : (Fin p → ℕ) →+ ℕ :=
    { toFun := fun x ↦ ∑ i : Fin p, x i
      map_zero' := by simp
      map_add' := fun x y ↦ by simp [Finset.sum_add_distrib] }
  let H : Finset (Fin p → ℕ) := hCS.finite_sdiff.toFinset
  let M : ℕ := H.sup δ + 1
  let D : ℕ := max 1 (G₀.sup δ)
  have hMpos : 0 < M := by dsimp [M]; omega
  have hGD : ∀ g ∈ G₀, ∑ i : Fin p, g i ≤ D := fun g hg ↦
    le_trans (Finset.le_sup (f := δ) hg) (le_max_right _ _)
  have hlarge : ∀ z ∈ C, M ≤ δ z → z ∈ S := fun z hzC hzM ↦ by
    by_contra hzS
    have hle : δ z ≤ H.sup δ :=
      Finset.le_sup (f := δ) (hCS.finite_sdiff.mem_toFinset.mpr ⟨hzC, hzS⟩)
    omega
  let B : ℕ := 2 * M + D
  let S₀ : Set (Fin p → ℕ) := {s ∈ S | δ s < B}
  have hS₀_fin : S₀.Finite := by
    have hsub : S₀ ⊆ {s : Fin p → ℕ | ∀ i : Fin p, s i < B} := fun s hs i ↦
      lt_of_le_of_lt (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)) hs.2
    let f : (Fin p → Fin B) → (Fin p → ℕ) := fun x i ↦ (x i).1
    have hrange : {s : Fin p → ℕ | ∀ i : Fin p, s i < B} ⊆ Set.range f := fun s hs ↦
      ⟨fun i ↦ ⟨s i, hs i⟩, rfl⟩
    exact ((Set.finite_range f).subset hrange).subset hsub
  have hclosure_eq : closure S₀ = S := by
    refine le_antisymm (closure_le.mpr fun s hs ↦ hs.1) fun x hxS ↦ ?_
    have hstrong : ∀ n : ℕ, ∀ y ∈ S, δ y ≤ n → y ∈ closure S₀ := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro y hyS hyn
        by_cases hyB : δ y < B
        · exact subset_closure ⟨hyS, hyB⟩
        · have hyC : y ∈ C := hCS.le hyS
          rw [← hG₀, mem_closure_iff_exists_list_sum] at hyC
          obtain ⟨l, hlG, hly⟩ := hyC
          have hGC : (G₀ : Set (Fin p → ℕ)) ⊆ C := fun g hg ↦ hG₀ ▸ subset_closure hg
          have hMy : M ≤ δ l.sum := by rw [hly]; dsimp [B] at hyB; omega
          obtain ⟨u, huC, v, hvC, huv, hu1, hu2⟩ :=
            exists_split_of_le_sum_closure hGC hMpos hGD l hlG hMy
          have huS : u ∈ S := hlarge u huC hu1
          have hdu_eq : δ u = ∑ i : Fin p, u i := rfl
          have hsum_uv : δ y = δ u + δ v := by rw [← map_add, ← huv, hly]
          have hvM : M ≤ δ v := by dsimp [B] at hyB; omega
          have hvS : v ∈ S := hlarge v hvC hvM
          have hdu_lt : δ u < n := by omega
          have hdv_lt : δ v < n := by omega
          rw [← hly, huv]
          exact add_mem (ih (δ u) hdu_lt u huS le_rfl) (ih (δ v) hdv_lt v hvS le_rfl)
    exact hstrong (δ x) x hxS le_rfl
  exact (fg_iff _).mpr ⟨S₀, hclosure_eq, hS₀_fin⟩

/-- For any `𝒞`-semigroup `S` with ambient cone `C`, the positive-multiple saturation of `S`
equals `C`. -/
theorem IsCSemigroup.nsmulSaturation_eq {p : ℕ} {S C : AddSubmonoid (Fin p → ℕ)}
    (hCS : S.IsCSemigroup C) : S.nsmulSaturation = C := by
  refine le_antisymm ((nsmulSaturation_le_iff_le hCS.isPosIntCone.nsmulSaturated).mpr hCS.le) ?_
  intro x hxC
  by_cases hx0 : x = 0
  · subst hx0; exact zero_mem _
  · have hinj : Function.Injective (fun k : ℕ ↦ (k + 1) • x) := by
      intro a b hab
      obtain ⟨i, hi⟩ : ∃ i : Fin p, x i ≠ 0 := by
        by_contra! hzero; exact hx0 (funext hzero)
      have hmul : (a + 1) * x i = (b + 1) * x i := by simpa using congr_fun hab i
      have hEq : a + 1 = b + 1 := Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hi) hmul
      omega
    obtain ⟨y, ⟨k, rfl⟩, hy⟩ :=
      ((Set.infinite_range_of_injective hinj).sdiff hCS.finite_sdiff).nonempty
    have hkxS : (k + 1) • x ∈ S := by
      by_contra hnot; exact hy ⟨C.nsmul_mem hxC (k + 1), hnot⟩
    exact mem_nsmulSaturation.mpr ⟨k + 1, Nat.succ_pos k, hkxS⟩

/-- Every positive integer quotient `S.nsmulQuotient d` (`0 < d`) of a `𝒞`-semigroup `S` is again
a `𝒞`-semigroup with the same ambient cone `C`. -/
theorem IsCSemigroup.nsmulQuotient {p : ℕ} {S C : AddSubmonoid (Fin p → ℕ)}
    (hCS : S.IsCSemigroup C) {d : ℕ} (hd : 0 < d) :
    (S.nsmulQuotient d).IsCSemigroup C :=
  ⟨hCS.isPosIntCone, (nsmulQuotient_le_nsmulSaturation hd).trans hCS.nsmulSaturation_eq.le,
    hCS.finite_sdiff.subset (Set.sdiff_subset_sdiff_right (le_nsmulQuotient hd))⟩

end CSemigroupDef

end AddSubmonoid

end ConesAndCSemigroups
