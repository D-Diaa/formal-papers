module

public import PaperLib.AlgebraicGeometry.ThetaFunction.Characteristic
public import PaperLib.LinearAlgebra.BilinearForm.Transvection
public import PaperLib.LinearAlgebra.BilinearForm.WittExtension
public import PaperLib.LinearAlgebra.BilinearForm.SymplecticModule
public import Mathlib.Algebra.GroupWithZero.Subgroup

import Mathlib.Data.Fintype.BigOperators
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Integral Quadratic Refinements, Transvection Stabilizers, and Primitive Orbit Transitivity

Quadratic refinements `q : M → ZMod 2` of alternating bilinear forms
`B : LinearMap.BilinForm ℤ M` over `ℤ`, radical-quotient descent to `hB.quotientKer`,
symplectic transvection transformation laws, mod-`2` theta-characteristic / Arf invariant
bridge and normal forms on `stdSymplecticBilin g`, stabilizer separation, non-invariance for
`g ≥ 2`, primitive orbit transitivity and invariant subgroup classification for `g ≥ 3`, and
`g = 1` sharpness witnesses, proved under standard Lean axioms.

## Main declarations

- `PaperLib.LinearMap.BilinForm.IsQuadraticRefinement`, `IsQuadraticRefinement.kerHom`,
  `IsQuadraticRefinement.subHom`, `IsQuadraticRefinement.subQuotientKerHom`,
  `IsQuadraticRefinement.add_hom`, `IsQuadraticRefinement.descendQuotientKer`,
  `IsQuadraticRefinement.descends_quotientKer_iff`.
- `PaperLib.LinearMap.BilinForm.symplecticQuadStabilizer`, `IsAlt.symplecticTransvectionElem`,
  `IsQuadraticRefinement.map_symplecticTransvection`,
  `IsQuadraticRefinement.symplecticTransvectionElem_mem_quadStabilizer_iff`,
  `IsQuadraticRefinement.transvection_one_mem_quadStabilizer_iff_of_odd`.
- `PaperLib.LinearMap.BilinForm.stdSymplecticBilin`, `isAlt_stdSymplecticBilin`,
  `isPerfPair_stdSymplecticBilin`, `stdSymplecticMod2`, `stdQuadraticRefinement`,
  `stdSymplecticChar`, `stdSymplecticArf`, `exists_isometryGroup_comp_normalForm`,
  `exists_isometryGroup_comp_eq_normalFormZero`, `exists_isometryGroup_comp_eq_normalFormOne`.
- `PaperLib.LinearMap.BilinForm.symplecticQuadStabilizer_ne_of_ne`,
  `PaperLib.LinearMap.BilinForm.symplecticQuadStabilizer_eq_of_le`,
  `PaperLib.LinearMap.BilinForm.symplecticQuadStabilizer_ne_top_of_two_le`,
  `PaperLib.LinearMap.BilinForm.stdSymplectic_exists_mem_quadStabilizer_apply_eq`,
  `PaperLib.LinearMap.BilinForm.addSubgroup_eq_zsmul_top_of_symplecticQuadStabilizer_invariant`,
  `PaperLib.LinearMap.BilinForm.symplecticQuadStabilizer_odd_one_eq_top`,
  `PaperLib.LinearMap.BilinForm.exists_invariant_addSubgroup_ne_smul_top_one`.

## References

- C. Arf, *Untersuchungen über quadratische Formen in Körpern der Charakteristik 2 (Teil I)*,
  J. Reine Angew. Math. 183 (1941), 148–167.
- D. Johnson, *Spin Structures and Quadratic Forms on Surfaces*, J. London Math. Soc. (2) 22
  (1980), 365–373.
- M.-A. Knus, *Quadratic and Hermitian Forms over Rings*, Grundlehren 294, Springer, 1991.
-/

public section

namespace PaperLib

namespace LinearMap.BilinForm

open scoped Pointwise
open _root_.LinearMap (BilinForm)
open _root_.LinearMap.BilinForm (mem_isometryGroup_iff
  symplecticTransvection_mem_isometryGroup symplecticTransvection_apply)

/-! ### Part 1: Integral Quadratic Refinements and Radical Quotient Descent -/

section Basic
variable {M : Type*} [AddCommGroup M]

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by fin_cases a <;> rfl
private lemma zmod2_neg_eq_self (a : ZMod 2) : -a = a := by fin_cases a <;> rfl
private lemma zmod2_mul_self (a : ZMod 2) : a * a = a := by fin_cases a <;> rfl
private lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> [exact Or.inl rfl; exact Or.inr rfl]

/-- A map `q : M → ZMod 2` is a *quadratic refinement* of a `ℤ`-bilinear form `B` on `M` if
`q (x + y) = q x + q y + (B x y : ZMod 2)` for all `x, y : M`. -/
@[expose] def IsQuadraticRefinement (B : BilinForm ℤ M) (q : M → ZMod 2) : Prop :=
  ∀ x y : M, q (x + y) = q x + q y + (B x y : ZMod 2)

theorem isQuadraticRefinement_def (B : BilinForm ℤ M) (q : M → ZMod 2) :
    IsQuadraticRefinement B q = (∀ x y : M, q (x + y) = q x + q y + (B x y : ZMod 2)) := rfl
@[grind =] theorem isQuadraticRefinement_iff
    (B : BilinForm ℤ M) (q : M → ZMod 2) :
    IsQuadraticRefinement B q ↔ ∀ x y : M, q (x + y) = q x + q y + (B x y : ZMod 2) := Iff.rfl

namespace IsQuadraticRefinement
variable {B : BilinForm ℤ M} {q q₁ q₂ : M → ZMod 2}

theorem map_add (hq : IsQuadraticRefinement B q) (x y : M) :
    q (x + y) = q x + q y + (B x y : ZMod 2) := hq x y

/-- Every quadratic refinement vanishes at `0`. -/
theorem map_zero (hq : IsQuadraticRefinement B q) : q 0 = 0 := by
  have h := hq 0 0
  simp only [add_zero, _root_.LinearMap.map_zero₂, Int.cast_zero, zmod2_add_self] at h; exact h

/-- For alternating `B`, every quadratic refinement satisfies `q (-x) = q x`. -/
theorem map_neg (hB : B.IsAlt) (hq : IsQuadraticRefinement B q) (x : M) : q (-x) = q x := by
  have h := hq x (-x)
  rw [add_neg_cancel, hq.map_zero, _root_.map_neg, hB x, neg_zero, Int.cast_zero, add_zero] at h
  have h2 := congrArg (q x + ·) h
  rw [add_zero, ← add_assoc, zmod2_add_self, zero_add] at h2; exact h2.symm

/-- Subtraction formula for a quadratic refinement of an alternating bilinear form. -/
theorem map_sub (hB : B.IsAlt) (hq : IsQuadraticRefinement B q) (x y : M) :
    q (x - y) = q x + q y + (B x y : ZMod 2) := by
  rw [sub_eq_add_neg, hq x (-y), hq.map_neg hB y, _root_.map_neg, Int.cast_neg, zmod2_neg_eq_self]

/-- Natural scalar multiplication formula `q (n • x) = (n : ZMod 2) * q x` for alternating `B`. -/
theorem map_nsmul (hB : B.IsAlt) (hq : IsQuadraticRefinement B q) (n : ℕ) (x : M) :
    q (n • x) = (n : ZMod 2) * q x := by
  induction n with
  | zero => simp [hq.map_zero]
  | succ n ih =>
    rw [succ_nsmul, hq (n • x) x, ih, _root_.map_nsmul, _root_.LinearMap.smul_apply, hB x,
      smul_zero, Int.cast_zero, add_zero, Nat.cast_succ, add_mul, one_mul]

/-- Integer scalar multiplication formula `q (n • x) = (n : ZMod 2) * q x` for alternating `B`. -/
theorem map_zsmul (hB : B.IsAlt) (hq : IsQuadraticRefinement B q) (n : ℤ) (x : M) :
    q (n • x) = (n : ZMod 2) * q x := by
  cases n with
  | ofNat k => simpa using hq.map_nsmul hB k x
  | negSucc k =>
    rw [negSucc_zsmul, hq.map_neg hB, hq.map_nsmul hB (k + 1) x, Int.cast_negSucc,
      zmod2_neg_eq_self, Nat.cast_add, Nat.cast_one]

/-- Precomposing a quadratic refinement with a self-isometry yields a quadratic refinement. -/
theorem comp_isometry (hq : IsQuadraticRefinement B q) {g : M ≃ₗ[ℤ] M}
    (hg : g ∈ B.isometryGroup) : IsQuadraticRefinement B (fun x ↦ q (g x)) := fun x y ↦ by
  dsimp only; rw [_root_.map_add, hq (g x) (g y), mem_isometryGroup_iff.mp hg x y]

/-- The restriction of a quadratic refinement `q` to `LinearMap.ker B` is an `AddMonoidHom`. -/
@[expose] def kerHom (hq : IsQuadraticRefinement B q) : _root_.LinearMap.ker B →+ ZMod 2 where
  toFun x := q x.1
  map_zero' := hq.map_zero
  map_add' x y := by
    rw [Submodule.coe_add, hq x.1 y.1, _root_.LinearMap.mem_ker.mp x.2, _root_.LinearMap.zero_apply,
      Int.cast_zero, add_zero]

theorem kerHom_def (hq : IsQuadraticRefinement B q) (x : _root_.LinearMap.ker B) :
    hq.kerHom x = q x.1 := rfl
@[simp, grind =] theorem kerHom_apply (hq : IsQuadraticRefinement B q)
    (x : _root_.LinearMap.ker B) : hq.kerHom x = q x.1 := rfl

/-- The difference `q₁ - q₂` of two quadratic refinements of `B` is an `AddMonoidHom`. -/
@[expose] def subHom (hq₁ : IsQuadraticRefinement B q₁) (hq₂ : IsQuadraticRefinement B q₂) :
    M →+ ZMod 2 where
  toFun x := q₁ x - q₂ x
  map_zero' := by rw [hq₁.map_zero, hq₂.map_zero, sub_self]
  map_add' x y := by rw [hq₁ x y, hq₂ x y]; ring

theorem subHom_def (hq₁ : IsQuadraticRefinement B q₁)
    (hq₂ : IsQuadraticRefinement B q₂) (x : M) :
    hq₁.subHom hq₂ x = q₁ x - q₂ x := rfl
@[simp, grind =] theorem subHom_apply (hq₁ : IsQuadraticRefinement B q₁)
    (hq₂ : IsQuadraticRefinement B q₂) (x : M) : hq₁.subHom hq₂ x = q₁ x - q₂ x := rfl

/-- When `q₁, q₂` agree on `LinearMap.ker B`, `q₁ - q₂` descends to
`(M ⧸ LinearMap.ker B) →+ ZMod 2`. -/
@[expose] def subQuotientKerHom (hq₁ : IsQuadraticRefinement B q₁)
    (hq₂ : IsQuadraticRefinement B q₂) (hker : ∀ x ∈ _root_.LinearMap.ker B, q₁ x = q₂ x) :
    (M ⧸ _root_.LinearMap.ker B) →+ ZMod 2 :=
  QuotientAddGroup.lift (_root_.LinearMap.ker B).toAddSubgroup (hq₁.subHom hq₂) fun x hx ↦ by
    simp [hker x hx]

theorem subQuotientKerHom_def (hq₁ : IsQuadraticRefinement B q₁)
    (hq₂ : IsQuadraticRefinement B q₂)
    (hker : ∀ x ∈ _root_.LinearMap.ker B, q₁ x = q₂ x) :
    hq₁.subQuotientKerHom hq₂ hker =
      QuotientAddGroup.lift (_root_.LinearMap.ker B).toAddSubgroup (hq₁.subHom hq₂) fun x hx ↦ by
        simp [hker x hx] := rfl
@[simp, grind =] theorem subQuotientKerHom_mk (hq₁ : IsQuadraticRefinement B q₁)
    (hq₂ : IsQuadraticRefinement B q₂)
    (hker : ∀ x ∈ _root_.LinearMap.ker B, q₁ x = q₂ x) (x : M) :
    hq₁.subQuotientKerHom hq₂ hker (Submodule.Quotient.mk x) = q₁ x - q₂ x := rfl

/-- Adding any `φ : M →+ ZMod 2` to a quadratic refinement yields another quadratic
refinement. -/
theorem add_hom (hq : IsQuadraticRefinement B q) (φ : M →+ ZMod 2) :
    IsQuadraticRefinement B (fun x ↦ q x + φ x) := fun x y ↦ by
  dsimp only; rw [hq x y, _root_.map_add]; ring

/-- Quadratic refinements of `B` form an affine torsor under `M →+ ZMod 2`. -/
theorem iff_exists_add_hom (hq : IsQuadraticRefinement B q) (q' : M → ZMod 2) :
    IsQuadraticRefinement B q' ↔ ∃ φ : M →+ ZMod 2, q' = fun x ↦ q x + φ x :=
  ⟨fun hq' ↦ ⟨hq'.subHom hq, funext fun x ↦ by simp⟩,
   fun ⟨φ, h⟩ ↦ h ▸ hq.add_hom φ⟩

/-- Descent of a quadratic refinement vanishing on `LinearMap.ker B` to `M ⧸ LinearMap.ker B`. -/
@[expose] def descendQuotientKer (hB : B.IsRefl) (hq : IsQuadraticRefinement B q)
    (hker : ∀ x ∈ _root_.LinearMap.ker B, q x = 0) (u : M ⧸ _root_.LinearMap.ker B) : ZMod 2 :=
  Quotient.liftOn' u q fun x y hxy ↦ by
    have hd : -x + y ∈ _root_.LinearMap.ker B := QuotientAddGroup.leftRel_apply.mp hxy
    have hBx : B x (-x + y) = 0 := hB (-x + y) x (by rw [_root_.LinearMap.mem_ker.mp hd]; rfl)
    have h := hq x (-x + y)
    rw [add_neg_cancel_left, hker _ hd, hBx, Int.cast_zero, add_zero, add_zero] at h; exact h.symm

@[simp, grind =] theorem descendQuotientKer_mk (hB : B.IsRefl) (hq : IsQuadraticRefinement B q)
    (hker : ∀ x ∈ _root_.LinearMap.ker B, q x = 0) (x : M) :
    hq.descendQuotientKer hB hker (Submodule.Quotient.mk x) = q x := rfl

/-- The descended map `hq.descendQuotientKer hB hker` refines `hB.quotientKer`. -/
theorem isQuadraticRefinement_descendQuotientKer (hB : B.IsRefl) (hq : IsQuadraticRefinement B q)
    (hker : ∀ x ∈ _root_.LinearMap.ker B, q x = 0) :
    IsQuadraticRefinement hB.quotientKer (hq.descendQuotientKer hB hker) := fun u v ↦ by
  induction u using Submodule.Quotient.induction_on with | H x =>
  induction v using Submodule.Quotient.induction_on with | H y =>
  rw [← Submodule.Quotient.mk_add, descendQuotientKer_mk, descendQuotientKer_mk,
    descendQuotientKer_mk, hB.quotientKer_mk_mk, hq x y]

/-- `q` descends to a quadratic refinement of `hB.quotientKer` iff `q` vanishes on
`LinearMap.ker B`. -/
theorem descends_quotientKer_iff (hB : B.IsRefl) (hq : IsQuadraticRefinement B q) :
    (∃ q' : (M ⧸ _root_.LinearMap.ker B) → ZMod 2,
      IsQuadraticRefinement hB.quotientKer q' ∧ ∀ x : M, q' (Submodule.Quotient.mk x) = q x) ↔
      ∀ x ∈ _root_.LinearMap.ker B, q x = 0 :=
  ⟨fun ⟨q', hq', hmk⟩ x hx ↦ by
      rw [← hmk x, (Submodule.Quotient.mk_eq_zero _).mpr hx, hq'.map_zero],
    fun hker ↦ ⟨hq.descendQuotientKer hB hker,
      hq.isQuadraticRefinement_descendQuotientKer hB hker, fun _ ↦ rfl⟩⟩

end IsQuadraticRefinement
end Basic

/-! ### Part 2: Symplectic Transvections and Quadratic Stabilizers -/

section Transvections
variable {M : Type*} [AddCommGroup M]

/-- The stabilizer subgroup inside `B.isometryGroup` of `q : M → ZMod 2`. -/
@[expose] def symplecticQuadStabilizer (B : BilinForm ℤ M) (q : M → ZMod 2) :
    Subgroup B.isometryGroup where
  carrier := {g : B.isometryGroup | ∀ x : M, q ((g : M ≃ₗ[ℤ] M) x) = q x}
  one_mem' _ := rfl
  mul_mem' {g h} hg hh x := by
    change q ((g.1 * h.1) x) = q x; rw [mul_apply_eq_comp, hg, hh]
  inv_mem' {g} hg x := by
    have h := hg (g.1.symm x); change q (g.1.symm x) = q x; simpa using h.symm

theorem symplecticQuadStabilizer_def (B : BilinForm ℤ M) (q : M → ZMod 2) :
    (symplecticQuadStabilizer B q : Set B.isometryGroup) =
      {g : B.isometryGroup | ∀ x : M, q ((g : M ≃ₗ[ℤ] M) x) = q x} := rfl
@[grind =] theorem mem_symplecticQuadStabilizer_iff {B : BilinForm ℤ M}
    {q : M → ZMod 2} {g : B.isometryGroup} :
    g ∈ symplecticQuadStabilizer B q ↔ ∀ x : M, q ((g : M ≃ₗ[ℤ] M) x) = q x := Iff.rfl

/-- The symplectic transvection `τ_{v, c}` viewed as an element of `B.isometryGroup`. -/
@[expose] def IsAlt.symplecticTransvectionElem {B : BilinForm ℤ M} (hB : B.IsAlt)
    (v : M) (c : ℤ) : B.isometryGroup :=
  ⟨hB.symplecticTransvection v c, symplecticTransvection_mem_isometryGroup hB v c⟩

theorem symplecticTransvectionElem_def {B : BilinForm ℤ M} (hB : B.IsAlt)
    (v : M) (c : ℤ) : IsAlt.symplecticTransvectionElem hB v c =
      ⟨hB.symplecticTransvection v c, symplecticTransvection_mem_isometryGroup hB v c⟩ := rfl
@[simp, grind =] theorem coe_symplecticTransvectionElem {B : BilinForm ℤ M}
    (hB : B.IsAlt) (v : M) (c : ℤ) :
    ((IsAlt.symplecticTransvectionElem hB v c : B.isometryGroup) : M ≃ₗ[ℤ] M) =
      hB.symplecticTransvection v c := rfl

/-- Exact transvection transformation law: `q (τ_{v, c} x) = q x + c * B v x * (q v + 1)`. -/
theorem IsQuadraticRefinement.map_symplecticTransvection {B : BilinForm ℤ M}
    (hB : B.IsAlt) {q : M → ZMod 2} (hq : IsQuadraticRefinement B q) (v : M) (c : ℤ) (x : M) :
    q (hB.symplecticTransvection v c x) = q x + (c : ZMod 2) * (B v x : ZMod 2) * (q v + 1) := by
  rw [symplecticTransvection_apply, hq x ((c * B v x) • v), hq.map_zsmul hB, map_smul,
    smul_eq_mul, ← hB.neg_eq v x, Int.cast_mul, Int.cast_mul, Int.cast_mul, Int.cast_neg,
    zmod2_neg_eq_self]
  have hsq : (B v x : ZMod 2) * (B v x : ZMod 2) = (B v x : ZMod 2) := zmod2_mul_self _
  linear_combination (c : ZMod 2) * hsq

/-- Membership criterion for `τ_{v, c}` in `symplecticQuadStabilizer B q`. -/
theorem IsQuadraticRefinement.symplecticTransvectionElem_mem_quadStabilizer_iff
    {B : BilinForm ℤ M} (hB : B.IsAlt) {q : M → ZMod 2}
    (hq : IsQuadraticRefinement B q) (v : M) (c : ℤ) :
    IsAlt.symplecticTransvectionElem hB v c ∈ symplecticQuadStabilizer B q ↔
      ∀ x : M, (c : ZMod 2) * (B v x : ZMod 2) * (q v + 1) = 0 := by
  simp only [mem_symplecticQuadStabilizer_iff, coe_symplecticTransvectionElem,
    hq.map_symplecticTransvection hB, add_eq_left]

/-- `τ_{v, 1}` preserves `q` iff `(B v x : ZMod 2) * (q v + 1) = 0` for all `x`. -/
theorem IsQuadraticRefinement.symplecticTransvection_one_preserves_iff
    {B : BilinForm ℤ M} (hB : B.IsAlt) {q : M → ZMod 2}
    (hq : IsQuadraticRefinement B q) (v : M) :
    (∀ x : M, q (hB.symplecticTransvection v 1 x) = q x) ↔
      ∀ x : M, (B v x : ZMod 2) * (q v + 1) = 0 := by
  simpa only [mem_symplecticQuadStabilizer_iff, coe_symplecticTransvectionElem, Int.cast_one,
    one_mul] using hq.symplecticTransvectionElem_mem_quadStabilizer_iff hB v 1

/-- Whenever `q v = 1`, every transvection `τ_{v, c}` stabilizes `q`. -/
theorem IsQuadraticRefinement.symplecticTransvectionElem_mem_quadStabilizer_of_eq_one
    {B : BilinForm ℤ M} (hB : B.IsAlt) {q : M → ZMod 2}
    (hq : IsQuadraticRefinement B q) {v : M} (hv : q v = 1) (c : ℤ) :
    IsAlt.symplecticTransvectionElem hB v c ∈ symplecticQuadStabilizer B q :=
  (hq.symplecticTransvectionElem_mem_quadStabilizer_iff hB v c).mpr fun _ ↦ by
    rw [hv, zmod2_add_self, mul_zero]

/-- For every vector `v` and every `k : ℤ`, `τ_{v, 2 * k}` stabilizes `q`. -/
theorem IsQuadraticRefinement.symplecticTransvectionElem_two_mul_mem_quadStabilizer
    {B : BilinForm ℤ M} (hB : B.IsAlt) {q : M → ZMod 2}
    (hq : IsQuadraticRefinement B q) (v : M) (k : ℤ) :
    IsAlt.symplecticTransvectionElem hB v (2 * k) ∈ symplecticQuadStabilizer B q :=
  (hq.symplecticTransvectionElem_mem_quadStabilizer_iff hB v (2 * k)).mpr fun _ ↦ by
    have h2 : (2 : ZMod 2) = 0 := rfl; simp [h2]

/-- If `(B v x : ZMod 2) = 1` for some `x`, then `τ_{v, 1}` stabilizes `q` iff `q v = 1`. -/
theorem IsQuadraticRefinement.transvection_one_mem_quadStabilizer_iff_of_odd
    {B : BilinForm ℤ M} (hB : B.IsAlt) {q : M → ZMod 2}
    (hq : IsQuadraticRefinement B q) {v : M} (hodd : ∃ x : M, (B v x : ZMod 2) = 1) :
    IsAlt.symplecticTransvectionElem hB v 1 ∈ symplecticQuadStabilizer B q ↔ q v = 1 :=
  ⟨fun hmem ↦ by
    obtain ⟨x, hx⟩ := hodd
    have h0 := (hq.symplecticTransvectionElem_mem_quadStabilizer_iff hB v 1).mp hmem x
    rw [Int.cast_one, one_mul, hx, one_mul] at h0
    exact (zmod2_eq_zero_or_one _).resolve_left fun h ↦ one_ne_zero (by rwa [h, zero_add] at h0),
   fun hv ↦ hq.symplecticTransvectionElem_mem_quadStabilizer_of_eq_one hB hv 1⟩

end Transvections

/-! ### Part 3: Standard Symplectic Lattice, Mod-`2` Bridge, and Arf Normal Forms -/

section StdLattice

/-- Standard alternating bilinear form `∑ i, (u.1 i * v.2 i - u.2 i * v.1 i)` on
`(Fin g → ℤ) × (Fin g → ℤ)`. -/
@[expose] def stdSymplecticBilin (g : ℕ) : BilinForm ℤ ((Fin g → ℤ) × (Fin g → ℤ)) :=
  _root_.LinearMap.mk₂ ℤ (fun u v ↦ ∑ i : Fin g, (u.1 i * v.2 i - u.2 i * v.1 i))
    (fun _ _ _ ↦ by
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring)
    (fun _ _ _ ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring)
    (fun _ _ _ ↦ by
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring)
    (fun _ _ _ ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring)

theorem stdSymplecticBilin_def (g : ℕ) (u v : (Fin g → ℤ) × (Fin g → ℤ)) :
    stdSymplecticBilin g u v = ∑ i : Fin g, (u.1 i * v.2 i - u.2 i * v.1 i) :=
  _root_.LinearMap.mk₂_apply _ _ u v
@[simp, grind =] theorem stdSymplecticBilin_apply
    (g : ℕ) (u v : (Fin g → ℤ) × (Fin g → ℤ)) :
    stdSymplecticBilin g u v = ∑ i : Fin g, (u.1 i * v.2 i - u.2 i * v.1 i) :=
  _root_.LinearMap.mk₂_apply _ _ u v

/-- `stdSymplecticBilin g` is alternating. -/
theorem isAlt_stdSymplecticBilin (g : ℕ) : (stdSymplecticBilin g).IsAlt := fun u ↦ by
  rw [stdSymplecticBilin_apply]; exact Finset.sum_eq_zero fun _ _ ↦ by ring

/-- First-block basis vector `(Pi.single i 1, 0)` of `(Fin g → ℤ) × (Fin g → ℤ)`. -/
@[expose] def stdSymplecticE (g : ℕ) (i : Fin g) : (Fin g → ℤ) × (Fin g → ℤ) := (Pi.single i 1, 0)
theorem stdSymplecticE_def (g : ℕ) (i : Fin g) : stdSymplecticE g i = (Pi.single i 1, 0) := rfl
@[simp, grind =] theorem stdSymplecticE_fst (g : ℕ) (i : Fin g) :
    (stdSymplecticE g i).1 = Pi.single i 1 := rfl
@[simp, grind =] theorem stdSymplecticE_snd (g : ℕ) (i : Fin g) :
    (stdSymplecticE g i).2 = 0 := rfl

/-- Second-block basis vector `(0, Pi.single i 1)` of `(Fin g → ℤ) × (Fin g → ℤ)`. -/
@[expose] def stdSymplecticF (g : ℕ) (i : Fin g) : (Fin g → ℤ) × (Fin g → ℤ) := (0, Pi.single i 1)
theorem stdSymplecticF_def (g : ℕ) (i : Fin g) : stdSymplecticF g i = (0, Pi.single i 1) := rfl
@[simp, grind =] theorem stdSymplecticF_fst (g : ℕ) (i : Fin g) :
    (stdSymplecticF g i).1 = 0 := rfl
@[simp, grind =] theorem stdSymplecticF_snd (g : ℕ) (i : Fin g) :
    (stdSymplecticF g i).2 = Pi.single i 1 := rfl

/-- Pairing of `u` on the right with `stdSymplecticF g i` extracts `u.1 i`. -/
theorem stdSymplecticBilin_apply_stdSymplecticF (g : ℕ) (u : (Fin g → ℤ) × (Fin g → ℤ))
    (i : Fin g) : stdSymplecticBilin g u (stdSymplecticF g i) = u.1 i := by simp [Pi.single_apply]
/-- Pairing of `u` on the right with `stdSymplecticE g i` extracts `-u.2 i`. -/
theorem stdSymplecticBilin_apply_stdSymplecticE (g : ℕ) (u : (Fin g → ℤ) × (Fin g → ℤ))
    (i : Fin g) : stdSymplecticBilin g u (stdSymplecticE g i) = -u.2 i := by simp [Pi.single_apply]
/-- Pairing of `stdSymplecticE g i` on the left with `u` extracts `u.2 i`. -/
theorem stdSymplecticBilin_stdSymplecticE_apply (g : ℕ) (i : Fin g)
    (u : (Fin g → ℤ) × (Fin g → ℤ)) :
    stdSymplecticBilin g (stdSymplecticE g i) u = u.2 i := by
  simp [Pi.single_apply]
/-- Pairing of `stdSymplecticF g i` on the left with `u` extracts `-u.1 i`. -/
theorem stdSymplecticBilin_stdSymplecticF_apply (g : ℕ) (i : Fin g)
    (u : (Fin g → ℤ) × (Fin g → ℤ)) :
    stdSymplecticBilin g (stdSymplecticF g i) u = -u.1 i := by
  simp [Pi.single_apply]

/-- Standard symplectic basis expansion of `u : (Fin g → ℤ) × (Fin g → ℤ)`. -/
theorem eq_sum_stdSymplecticE_add_stdSymplecticF
    (g : ℕ) (u : (Fin g → ℤ) × (Fin g → ℤ)) :
    u = ∑ i : Fin g, (u.1 i • stdSymplecticE g i + u.2 i • stdSymplecticF g i) := by
  ext i <;> simp [Prod.fst_sum, Prod.snd_sum, Pi.single_apply]

/-- `stdSymplecticBilin g` is a perfect pairing over `ℤ`. -/
theorem isPerfPair_stdSymplecticBilin (g : ℕ) : (stdSymplecticBilin g).IsPerfPair := by
  refine IsAlt.isPerfPair_of_bijective (isAlt_stdSymplecticBilin g)
    (Function.bijective_iff_has_inverse.mpr
      ⟨fun φ ↦ (fun i ↦ φ (stdSymplecticF g i), fun i ↦ -φ (stdSymplecticE g i)),
        fun u ↦ by
          ext i
          · exact stdSymplecticBilin_apply_stdSymplecticF g u i
          · change -stdSymplecticBilin g u (stdSymplecticE g i) = u.2 i
            rw [stdSymplecticBilin_apply_stdSymplecticE, neg_neg],
        fun φ ↦ _root_.LinearMap.ext fun v ↦ by
          conv_rhs => rw [eq_sum_stdSymplecticE_add_stdSymplecticF g v]
          simp only [map_sum, map_add, map_smul, smul_eq_mul, stdSymplecticBilin_apply]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring⟩)

/-- Componentwise mod-`2` reduction on `(Fin g → ℤ) × (Fin g → ℤ)`. -/
@[expose] def stdSymplecticMod2 (g : ℕ) :
    ((Fin g → ℤ) × (Fin g → ℤ)) →+ (Fin g → ZMod 2) × (Fin g → ZMod 2) where
  toFun u := (fun i ↦ (u.1 i : ZMod 2), fun i ↦ (u.2 i : ZMod 2))
  map_zero' := by ext i <;> simp
  map_add' u v := by ext i <;> simp

theorem stdSymplecticMod2_def (g : ℕ) (u : (Fin g → ℤ) × (Fin g → ℤ)) :
    stdSymplecticMod2 g u = (fun i ↦ (u.1 i : ZMod 2), fun i ↦ (u.2 i : ZMod 2)) := rfl
@[simp, grind =] theorem stdSymplecticMod2_fst
    (g : ℕ) (u : (Fin g → ℤ) × (Fin g → ℤ)) (i : Fin g) :
    (stdSymplecticMod2 g u).1 i = (u.1 i : ZMod 2) := rfl
@[simp, grind =] theorem stdSymplecticMod2_snd
    (g : ℕ) (u : (Fin g → ℤ) × (Fin g → ℤ)) (i : Fin g) :
    (stdSymplecticMod2 g u).2 i = (u.2 i : ZMod 2) := rfl

/-- Reduction of `stdSymplecticBilin g` mod `2` recovers
`AlgebraicGeometry.symplecticPairing2 g`. -/
theorem stdSymplecticBilin_cast_zmod2 (g : ℕ) (u v : (Fin g → ℤ) × (Fin g → ℤ)) :
    (stdSymplecticBilin g u v : ZMod 2) =
      AlgebraicGeometry.symplecticPairing2 g (stdSymplecticMod2 g u) (stdSymplecticMod2 g v) := by
  simp only [stdSymplecticBilin_apply, AlgebraicGeometry.symplecticPairing2_apply, Int.cast_sum,
    Int.cast_sub, Int.cast_mul, stdSymplecticMod2_fst, stdSymplecticMod2_snd]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [sub_eq_add_neg, zmod2_neg_eq_self]

/-- The integral quadratic refinement attached to a mod-`2` characteristic `c`. -/
@[expose] def stdQuadraticRefinement (g : ℕ) (c : (Fin g → ZMod 2) × (Fin g → ZMod 2))
    (u : (Fin g → ℤ) × (Fin g → ℤ)) : ZMod 2 :=
  AlgebraicGeometry.mumfordQuadForm g c (stdSymplecticMod2 g u)

theorem stdQuadraticRefinement_def (g : ℕ) (c : (Fin g → ZMod 2) × (Fin g → ZMod 2))
    (u : (Fin g → ℤ) × (Fin g → ℤ)) :
    stdQuadraticRefinement g c u =
      AlgebraicGeometry.mumfordQuadForm g c (stdSymplecticMod2 g u) := rfl
@[simp, grind =] theorem stdQuadraticRefinement_apply (g : ℕ)
    (c : (Fin g → ZMod 2) × (Fin g → ZMod 2)) (u : (Fin g → ℤ) × (Fin g → ℤ)) :
    stdQuadraticRefinement g c u =
      AlgebraicGeometry.mumfordQuadForm g c (stdSymplecticMod2 g u) := rfl

/-- Pulling back any mod-`2` quadratic refinement yields an integral quadratic refinement. -/
theorem isQuadraticRefinement_comp_stdSymplecticMod2 (g : ℕ)
    {q₂ : (Fin g → ZMod 2) × (Fin g → ZMod 2) → ZMod 2}
    (hq₂ : AlgebraicGeometry.IsQuadraticRefinement2 g q₂) :
    IsQuadraticRefinement (stdSymplecticBilin g) (fun u ↦ q₂ (stdSymplecticMod2 g u)) :=
  fun u v ↦ by
    dsimp only; rw [map_add, (AlgebraicGeometry.isQuadraticRefinement2_iff g q₂).mp hq₂,
      stdSymplecticBilin_cast_zmod2]

/-- Every `stdQuadraticRefinement g c` is a quadratic refinement of `stdSymplecticBilin g`. -/
theorem isQuadraticRefinement_stdQuadraticRefinement (g : ℕ)
    (c : (Fin g → ZMod 2) × (Fin g → ZMod 2)) :
    IsQuadraticRefinement (stdSymplecticBilin g) (stdQuadraticRefinement g c) :=
  isQuadraticRefinement_comp_stdSymplecticMod2 g
    (AlgebraicGeometry.isQuadraticRefinement2_mumfordQuadForm g c)

private lemma cast_single_zmod2 {g : ℕ} (i j : Fin g) :
    (((Pi.single i (1 : ℤ) : Fin g → ℤ) j : ℤ) : ZMod 2) = if j = i then 1 else 0 := by
  by_cases h : j = i <;> simp [h]

/-- Evaluation of `stdQuadraticRefinement g c` on `stdSymplecticE g i` equals `c.2 i`. -/
theorem stdQuadraticRefinement_e
    (g : ℕ) (c : (Fin g → ZMod 2) × (Fin g → ZMod 2)) (i : Fin g) :
    stdQuadraticRefinement g c (stdSymplecticE g i) = c.2 i := by
  simp [stdQuadraticRefinement_apply, AlgebraicGeometry.mumfordQuadForm_apply,
    AlgebraicGeometry.arfInvariant_apply, AlgebraicGeometry.symplecticPairing2_apply,
    cast_single_zmod2]

/-- Evaluation of `stdQuadraticRefinement g c` on `stdSymplecticF g i` equals `c.1 i`. -/
theorem stdQuadraticRefinement_f
    (g : ℕ) (c : (Fin g → ZMod 2) × (Fin g → ZMod 2)) (i : Fin g) :
    stdQuadraticRefinement g c (stdSymplecticF g i) = c.1 i := by
  simp [stdQuadraticRefinement_apply, AlgebraicGeometry.mumfordQuadForm_apply,
    AlgebraicGeometry.arfInvariant_apply, AlgebraicGeometry.symplecticPairing2_apply,
    cast_single_zmod2]

/-- `c ↦ stdQuadraticRefinement g c` is injective. -/
theorem stdQuadraticRefinement_injective (g : ℕ) :
    Function.Injective (stdQuadraticRefinement g) := fun c₁ c₂ h ↦ by
  ext i
  · simpa only [stdQuadraticRefinement_f] using congrFun h (stdSymplecticF g i)
  · simpa only [stdQuadraticRefinement_e] using congrFun h (stdSymplecticE g i)

/-- The mod-`2` characteristic `(fun i ↦ q (f_i), fun i ↦ q (e_i))` of `q`. -/
@[expose] def stdSymplecticChar (g : ℕ) (q : (Fin g → ℤ) × (Fin g → ℤ) → ZMod 2) :
    (Fin g → ZMod 2) × (Fin g → ZMod 2) :=
  (fun i ↦ q (stdSymplecticF g i), fun i ↦ q (stdSymplecticE g i))

theorem stdSymplecticChar_def (g : ℕ) (q : (Fin g → ℤ) × (Fin g → ℤ) → ZMod 2) :
    stdSymplecticChar g q =
      (fun i ↦ q (stdSymplecticF g i), fun i ↦ q (stdSymplecticE g i)) := rfl
@[simp, grind =] theorem stdSymplecticChar_fst (g : ℕ)
    (q : (Fin g → ℤ) × (Fin g → ℤ) → ZMod 2)
    (i : Fin g) : (stdSymplecticChar g q).1 i = q (stdSymplecticF g i) := rfl
@[simp, grind =] theorem stdSymplecticChar_snd (g : ℕ)
    (q : (Fin g → ℤ) × (Fin g → ℤ) → ZMod 2)
    (i : Fin g) : (stdSymplecticChar g q).2 i = q (stdSymplecticE g i) := rfl

/-- Characteristic of `stdQuadraticRefinement g c` recovers `c`. -/
theorem stdSymplecticChar_stdQuadraticRefinement (g : ℕ)
    (c : (Fin g → ZMod 2) × (Fin g → ZMod 2)) :
    stdSymplecticChar g (stdQuadraticRefinement g c) = c :=
  Prod.ext (funext fun i ↦ stdQuadraticRefinement_f g c i)
    (funext fun i ↦ stdQuadraticRefinement_e g c i)

/-- Every integral quadratic refinement of `stdSymplecticBilin g` equals
`stdQuadraticRefinement g (stdSymplecticChar g q)`. -/
theorem IsQuadraticRefinement.eq_stdQuadraticRefinement_char {g : ℕ}
    {q : (Fin g → ℤ) × (Fin g → ℤ) → ZMod 2}
    (hq : IsQuadraticRefinement (stdSymplecticBilin g) q) :
    q = stdQuadraticRefinement g (stdSymplecticChar g q) := by
  let φ := hq.subHom (isQuadraticRefinement_stdQuadraticRefinement g (stdSymplecticChar g q))
  ext u; refine sub_eq_zero.mp ?_
  change φ u = 0; rw [eq_sum_stdSymplecticE_add_stdSymplecticF g u, map_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [AddMonoidHom.map_add, _root_.map_zsmul, _root_.map_zsmul]
  have he : φ (stdSymplecticE g i) = 0 := by
    change q _ - stdQuadraticRefinement g _ _ = 0; rw [stdQuadraticRefinement_e]; simp
  have hf : φ (stdSymplecticF g i) = 0 := by
    change q _ - stdQuadraticRefinement g _ _ = 0; rw [stdQuadraticRefinement_f]; simp
  rw [he, hf, smul_zero, smul_zero, add_zero]

/-- The Arf invariant of a quadratic refinement `q` on `stdSymplecticBilin g`. -/
@[expose] def stdSymplecticArf (g : ℕ) (q : (Fin g → ℤ) × (Fin g → ℤ) → ZMod 2) : ZMod 2 :=
  AlgebraicGeometry.arfInvariant g (stdSymplecticChar g q)

theorem stdSymplecticArf_def (g : ℕ) (q : (Fin g → ℤ) × (Fin g → ℤ) → ZMod 2) :
    stdSymplecticArf g q = AlgebraicGeometry.arfInvariant g (stdSymplecticChar g q) := rfl
@[simp, grind =] theorem stdSymplecticArf_apply
    (g : ℕ) (q : (Fin g → ℤ) × (Fin g → ℤ) → ZMod 2) :
    stdSymplecticArf g q = ∑ i : Fin g, q (stdSymplecticF g i) * q (stdSymplecticE g i) := by
  rw [stdSymplecticArf_def, AlgebraicGeometry.arfInvariant_apply]; rfl
/-- Arf invariant of `stdQuadraticRefinement g c` equals `AlgebraicGeometry.arfInvariant g c`. -/
theorem stdSymplecticArf_stdQuadraticRefinement (g : ℕ)
    (c : (Fin g → ZMod 2) × (Fin g → ZMod 2)) :
    stdSymplecticArf g (stdQuadraticRefinement g c) = AlgebraicGeometry.arfInvariant g c := by
  rw [stdSymplecticArf_def, stdSymplecticChar_stdQuadraticRefinement]

/-- Coordinate permutation of hyperbolic planes `u ↦ (u.1 ∘ σ.symm, u.2 ∘ σ.symm)`. -/
@[expose] def stdSymplecticPerm (g : ℕ) (σ : Equiv.Perm (Fin g)) :
    (stdSymplecticBilin g).isometryGroup :=
  ⟨{ toFun := fun u ↦ (u.1 ∘ σ.symm, u.2 ∘ σ.symm),
     invFun := fun u ↦ (u.1 ∘ σ, u.2 ∘ σ),
     map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
     left_inv := fun u ↦ by ext k <;> simp, right_inv := fun u ↦ by ext k <;> simp },
    mem_isometryGroup_iff.mpr fun u v ↦ by
      simp only [LinearEquiv.coe_mk, _root_.LinearMap.coe_mk, AddHom.coe_mk,
        stdSymplecticBilin_apply, Function.comp_apply]
      exact Equiv.sum_comp σ.symm (fun k ↦ u.1 k * v.2 k - u.2 k * v.1 k)⟩

@[simp, grind =] theorem coe_stdSymplecticPerm_apply (g : ℕ) (σ : Equiv.Perm (Fin g))
    (u : (Fin g → ℤ) × (Fin g → ℤ)) :
    ((stdSymplecticPerm g σ : (stdSymplecticBilin g).isometryGroup) :
        ((Fin g → ℤ) × (Fin g → ℤ)) ≃ₗ[ℤ] _) u =
      (u.1 ∘ σ.symm, u.2 ∘ σ.symm) := rfl

/-- Canonical Arf-`0` hyperbolic normal form on `(Fin g → ℤ) × (Fin g → ℤ)`. -/
@[expose] def stdSymplecticNormalFormZero (g : ℕ) : (Fin g → ℤ) × (Fin g → ℤ) → ZMod 2 :=
  stdQuadraticRefinement g (0, 0)

/-- Definitional unfolding of `stdSymplecticNormalFormZero`. -/
lemma stdSymplecticNormalFormZero_def (g : ℕ) :
    stdSymplecticNormalFormZero g = stdQuadraticRefinement g (0, 0) := rfl

/-- Evaluation of `stdSymplecticNormalFormZero`. -/
@[simp, grind =] theorem stdSymplecticNormalFormZero_apply (g : ℕ)
    (u : (Fin g → ℤ) × (Fin g → ℤ)) :
    stdSymplecticNormalFormZero g u = stdQuadraticRefinement g (0, 0) u := rfl

/-- Canonical Arf-`1` hyperbolic normal form on `(Fin g → ℤ) × (Fin g → ℤ)` for `0 < g`. -/
@[expose] def stdSymplecticNormalFormOne (g : ℕ) (hg : 0 < g) :
    (Fin g → ℤ) × (Fin g → ℤ) → ZMod 2 :=
  stdQuadraticRefinement g (Pi.single ⟨0, hg⟩ 1, Pi.single ⟨0, hg⟩ 1)

/-- Definitional unfolding of `stdSymplecticNormalFormOne`. -/
lemma stdSymplecticNormalFormOne_def (g : ℕ) (hg : 0 < g) :
    stdSymplecticNormalFormOne g hg =
      stdQuadraticRefinement g (Pi.single ⟨0, hg⟩ 1, Pi.single ⟨0, hg⟩ 1) := rfl

/-- Evaluation of `stdSymplecticNormalFormOne`. -/
@[simp, grind =] theorem stdSymplecticNormalFormOne_apply (g : ℕ) (hg : 0 < g)
    (u : (Fin g → ℤ) × (Fin g → ℤ)) :
    stdSymplecticNormalFormOne g hg u =
      stdQuadraticRefinement g (Pi.single ⟨0, hg⟩ 1, Pi.single ⟨0, hg⟩ 1) u := rfl

private lemma clear_unbalanced_plane (g : ℕ) {q : (Fin g → ℤ) × (Fin g → ℤ) → ZMod 2}
    (hq : IsQuadraticRefinement (stdSymplecticBilin g) q) (i₀ : Fin g)
    (hi₀ : q (stdSymplecticE g i₀) ≠ q (stdSymplecticF g i₀)) :
    ∃ γ : (stdSymplecticBilin g).isometryGroup,
      q (γ.1 (stdSymplecticE g i₀)) = 0 ∧ q (γ.1 (stdSymplecticF g i₀)) = 0 ∧
      (∀ k ≠ i₀, q (γ.1 (stdSymplecticE g k)) = q (stdSymplecticE g k) ∧
        q (γ.1 (stdSymplecticF g k)) = q (stdSymplecticF g k)) := by
  rcases zmod2_eq_zero_or_one (q (stdSymplecticE g i₀)) with he | he <;>
    rcases zmod2_eq_zero_or_one (q (stdSymplecticF g i₀)) with hf | hf
  · exact (hi₀ (he.trans hf.symm)).elim
  · refine ⟨IsAlt.symplecticTransvectionElem (isAlt_stdSymplecticBilin g) (stdSymplecticE g i₀) 1,
      ?_, ?_, fun k hk ↦ ⟨?_, ?_⟩⟩ <;>
      rw [coe_symplecticTransvectionElem,
        hq.map_symplecticTransvection (isAlt_stdSymplecticBilin g),
        stdSymplecticBilin_stdSymplecticE_apply]
    · simp [he]
    · simp [he, hf, zmod2_add_self]
    · simp
    · simp [Pi.single_eq_of_ne hk.symm]
  · refine ⟨IsAlt.symplecticTransvectionElem (isAlt_stdSymplecticBilin g) (stdSymplecticF g i₀) 1,
      ?_, ?_, fun k hk ↦ ⟨?_, ?_⟩⟩ <;>
      rw [coe_symplecticTransvectionElem,
        hq.map_symplecticTransvection (isAlt_stdSymplecticBilin g),
        stdSymplecticBilin_stdSymplecticF_apply]
    · simp [he, hf, zmod2_add_self]
    · simp [hf]
    · simp [Pi.single_eq_of_ne hk.symm]
    · simp
  · exact (hi₀ (he.trans hf.symm)).elim

private lemma clear_two_one_planes (g : ℕ) {q : (Fin g → ℤ) × (Fin g → ℤ) → ZMod 2}
    (hq : IsQuadraticRefinement (stdSymplecticBilin g) q) {i j : Fin g} (hij : i ≠ j)
    (hi : q (stdSymplecticE g i) = 1) (hfi : q (stdSymplecticF g i) = 1)
    (hj : q (stdSymplecticE g j) = 1) (hfj : q (stdSymplecticF g j) = 1) :
    ∃ γ : (stdSymplecticBilin g).isometryGroup,
      ∀ k, q (γ.1 (stdSymplecticE g k)) =
            (if k = i ∨ k = j then 0 else q (stdSymplecticE g k)) ∧
           q (γ.1 (stdSymplecticF g k)) =
            (if k = i ∨ k = j then 0 else q (stdSymplecticF g k)) := by
  let τ := IsAlt.symplecticTransvectionElem (isAlt_stdSymplecticBilin g)
    (stdSymplecticE g i + stdSymplecticE g j) 1
  have hqee : q (stdSymplecticE g i + stdSymplecticE g j) = 0 := by
    rw [hq, stdSymplecticBilin_stdSymplecticE_apply, hi, hj]; simp [zmod2_add_self]
  have hqτe : ∀ k, q (τ.1 (stdSymplecticE g k)) = q (stdSymplecticE g k) := fun k ↦ by
    simp only [τ, coe_symplecticTransvectionElem, map_add, _root_.LinearMap.add_apply,
      hq.map_symplecticTransvection (isAlt_stdSymplecticBilin g),
      stdSymplecticBilin_stdSymplecticE_apply]; simp
  have hqτf : ∀ k, q (τ.1 (stdSymplecticF g k)) =
      if k = i ∨ k = j then 0 else q (stdSymplecticF g k) := fun k ↦ by
    simp only [τ, coe_symplecticTransvectionElem, map_add, _root_.LinearMap.add_apply,
      hq.map_symplecticTransvection (isAlt_stdSymplecticBilin g),
      stdSymplecticBilin_stdSymplecticE_apply, hqee, zero_add, mul_one, Int.cast_one, one_mul]
    by_cases hki : k = i
    · subst k; simp [hfi, hij, zmod2_add_self]
    · by_cases hkj : k = j
      · subst k; simp [hfj, hki, zmod2_add_self]
      · simp [hki, hkj, Ne.symm hki, Ne.symm hkj]
  have hqτ := hq.comp_isometry τ.2
  obtain ⟨ti, htie, htif, htio⟩ := clear_unbalanced_plane g hqτ i (by simp [hqτe, hqτf, hi])
  obtain ⟨tj, htje, htjf, htjo⟩ := clear_unbalanced_plane g (hqτ.comp_isometry ti.2) j (by
    simp [(htio j hij.symm).1, (htio j hij.symm).2, hqτe, hqτf, hj])
  refine ⟨τ * (ti * tj), fun k ↦ ?_⟩
  have hm : ∀ x, q ((τ * (ti * tj)).1 x) = q (τ.1 (ti.1 (tj.1 x))) := fun x ↦ by
    simp [Subgroup.coe_mul, mul_apply_eq_comp]
  by_cases hki : k = i
  · subst k; rw [hm, hm, (htjo i hij).1, (htjo i hij).2]; simp [htie, htif]
  · by_cases hkj : k = j
    · subst k; rw [hm, hm]; simp [htje, htjf]
    · rw [hm, hm, (htjo k hkj).1, (htjo k hkj).2, (htio k hki).1, (htio k hki).2, hqτe, hqτf]
      simp [hki, hkj]

/-- Every quadratic refinement of `stdSymplecticBilin g` is `isometryGroup`-conjugate to the
Arf-`0` or Arf-`1` hyperbolic normal form according to `stdSymplecticArf g q`. -/
theorem exists_isometryGroup_comp_normalForm (g : ℕ)
    {q : (Fin g → ℤ) × (Fin g → ℤ) → ZMod 2}
    (hq : IsQuadraticRefinement (stdSymplecticBilin g) q) :
    (stdSymplecticArf g q = 0 ∧ ∃ γ : (stdSymplecticBilin g).isometryGroup,
        ∀ x, q ((γ : ((Fin g → ℤ) × (Fin g → ℤ)) ≃ₗ[ℤ] _) x) =
          stdSymplecticNormalFormZero g x) ∨
    (stdSymplecticArf g q = 1 ∧ ∃ (hg : 0 < g) (γ : (stdSymplecticBilin g).isometryGroup),
        ∀ x, q ((γ : ((Fin g → ℤ) × (Fin g → ℤ)) ≃ₗ[ℤ] _) x) =
          stdSymplecticNormalFormOne g hg x) := by
  let S (r : (Fin g → ℤ) × (Fin g → ℤ) → ZMod 2) : Finset (Fin g) :=
    Finset.univ.filter fun i ↦ r (stdSymplecticE g i) = 1 ∨ r (stdSymplecticF g i) = 1
  have hRed : ∀ n : ℕ, ∀ r : (Fin g → ℤ) × (Fin g → ℤ) → ZMod 2,
      IsQuadraticRefinement (stdSymplecticBilin g) r → (S r).card = n →
      ∃ γ : (stdSymplecticBilin g).isometryGroup,
        stdSymplecticArf g (fun x ↦ r (γ.1 x)) = stdSymplecticArf g r ∧
        (∀ i, r (γ.1 (stdSymplecticE g i)) = r (γ.1 (stdSymplecticF g i))) ∧
        (Finset.univ.filter fun i : Fin g ↦ r (γ.1 (stdSymplecticE g i)) = 1).card ≤ 1 := by
    intro n; induction n using Nat.strong_induction_on with | _ n ih =>
    intro r hr hc
    by_cases hunb : ∃ i₀ : Fin g, r (stdSymplecticE g i₀) ≠ r (stdSymplecticF g i₀)
    · obtain ⟨i₀, hi₀⟩ := hunb
      obtain ⟨γ₁, h1e, h1f, h1o⟩ := clear_unbalanced_plane g hr i₀ hi₀
      have harf₁ : stdSymplecticArf g (fun x ↦ r (γ₁.1 x)) = stdSymplecticArf g r := by
        rw [stdSymplecticArf_apply, stdSymplecticArf_apply]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hk : k = i₀
        · subst hk; rw [h1e, h1f, zero_mul]
          rcases zmod2_eq_zero_or_one (r (stdSymplecticE g k)) with a | a <;>
            rcases zmod2_eq_zero_or_one (r (stdSymplecticF g k)) with b | b <;>
            simp [a, b] at hi₀ ⊢
        · rw [(h1o k hk).1, (h1o k hk).2]
      have hmem : i₀ ∈ S r := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases zmod2_eq_zero_or_one (r (stdSymplecticE g i₀)) with a | a <;>
          rcases zmod2_eq_zero_or_one (r (stdSymplecticF g i₀)) with b | b <;>
          simp [a, b] at hi₀ ⊢
      have hf : S (fun x ↦ r (γ₁.1 x)) = (S r).erase i₀ := by
        ext k; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
        by_cases hk : k = i₀
        · subst k; simp [h1e, h1f]
        · simp [(h1o k hk).1, (h1o k hk).2, hk]
      have hlt : (S (fun x ↦ r (γ₁.1 x))).card < n := by
        rw [hf, Finset.card_erase_of_mem hmem, hc]
        exact Nat.sub_lt (hc ▸ Finset.card_pos.mpr ⟨i₀, hmem⟩) Nat.one_pos
      obtain ⟨γ₂, harf₂, hbal₂, hc₂⟩ := ih _ hlt _ (hr.comp_isometry γ₁.2) rfl
      exact ⟨γ₁ * γ₂,
        by simpa [Subgroup.coe_mul, mul_apply_eq_comp] using harf₂.trans harf₁,
        fun i ↦ by simpa [Subgroup.coe_mul, mul_apply_eq_comp] using hbal₂ i,
        by simpa [Subgroup.coe_mul, mul_apply_eq_comp] using hc₂⟩
    · push Not at hunb
      by_cases hle : (Finset.univ.filter fun i : Fin g ↦ r (stdSymplecticE g i) = 1).card ≤ 1
      · exact ⟨1, rfl, hunb, hle⟩
      · obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (Nat.lt_of_not_le hle)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
        obtain ⟨γ₁, hq₁⟩ :=
          clear_two_one_planes g hr hij hi (hunb i ▸ hi) hj (hunb j ▸ hj)
        have harf₁ : stdSymplecticArf g (fun x ↦ r (γ₁.1 x)) = stdSymplecticArf g r := by
          rw [stdSymplecticArf_apply, stdSymplecticArf_apply,
            ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
          conv_rhs =>
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
              ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
          have hs : ∑ k ∈ (Finset.univ.erase i).erase j,
                r (γ₁.1 (stdSymplecticF g k)) * r (γ₁.1 (stdSymplecticE g k)) =
              ∑ k ∈ (Finset.univ.erase i).erase j,
                r (stdSymplecticF g k) * r (stdSymplecticE g k) :=
            Finset.sum_congr rfl fun k hk ↦ by
              have hkj := (Finset.mem_erase.mp hk).1
              have hki := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
              rw [(hq₁ k).1, (hq₁ k).2]; simp [hki, hkj]
          rw [hs, (hq₁ i).1, (hq₁ i).2, (hq₁ j).1, (hq₁ j).2,
            ← hunb i, ← hunb j, hi, hj]
          simp [zmod2_add_self, ← add_assoc]
        have hf₁ : S (fun x ↦ r (γ₁.1 x)) = ((S r).erase i).erase j := by
          ext k; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
            (hq₁ k).1, (hq₁ k).2]
          by_cases hki : k = i <;> by_cases hkj : k = j <;> simp [hki, hkj]
        have hlt : (S (fun x ↦ r (γ₁.1 x))).card < n := by
          rw [hf₁,
            Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, by simp [S, hj]⟩),
            Finset.card_erase_of_mem (by simp [S, hi]), hc]
          have hpos : 1 < (S r).card :=
            Finset.one_lt_card.mpr ⟨i, by simp [S, hi], j, by simp [S, hj], hij⟩
          omega
        obtain ⟨γ₂, harf₂, hbal₂, hc₂⟩ := ih _ hlt _ (hr.comp_isometry γ₁.2) rfl
        exact ⟨γ₁ * γ₂,
          by simpa [Subgroup.coe_mul, mul_apply_eq_comp] using harf₂.trans harf₁,
          fun k ↦ by simpa [Subgroup.coe_mul, mul_apply_eq_comp] using hbal₂ k,
          by simpa [Subgroup.coe_mul, mul_apply_eq_comp] using hc₂⟩
  obtain ⟨γ, harf, hbal, hcard⟩ := hRed _ q hq rfl
  by_cases hex : ∃ i₀ : Fin g, q (γ.1 (stdSymplecticE g i₀)) = 1
  · obtain ⟨i₀, hi₀⟩ := hex
    have hg : 0 < g := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact Fin.elim0 i₀
    have huniq : ∀ i : Fin g, q (γ.1 (stdSymplecticE g i)) = if i = i₀ then 1 else 0 :=
        fun i ↦ by
      by_cases h1 : q (γ.1 (stdSymplecticE g i)) = 1
      · have hf :
            (Finset.univ.filter fun k : Fin g ↦ q (γ.1 (stdSymplecticE g k)) = 1) = {i₀} :=
          (Finset.eq_of_subset_of_card_le (by intro k hk; simp [Finset.mem_singleton.mp hk, hi₀])
            (by simpa using hcard)).symm
        have him : i ∈ Finset.univ.filter (fun k : Fin g ↦ q (γ.1 (stdSymplecticE g k)) = 1) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
        rw [hf, Finset.mem_singleton] at him; simp [him, hi₀]
      · simp [(zmod2_eq_zero_or_one _).resolve_right h1,
          show i ≠ i₀ from fun h ↦ h1 (h ▸ hi₀)]
    have harf1 : stdSymplecticArf g q = 1 := by
      rw [← harf, stdSymplecticArf_apply,
        Finset.sum_eq_single i₀ (fun k _ hk ↦ by rw [huniq k]; simp [hk]) (by simp),
        ← hbal i₀, hi₀, mul_one]
    let σ := Equiv.swap i₀ ⟨0, hg⟩; let γ' := γ * stdSymplecticPerm g σ
    have hchar : stdSymplecticChar g (fun x ↦ q (γ'.1 x)) =
        (Pi.single ⟨0, hg⟩ 1, Pi.single ⟨0, hg⟩ 1) := by
      have hiff : ∀ i, σ i = i₀ ↔ i = ⟨0, hg⟩ := fun i ↦ by
        simp [σ, Equiv.swap_apply_eq_iff, Equiv.swap_apply_left]
      have hpe : ∀ i, (stdSymplecticPerm g σ).1 (stdSymplecticE g i) = stdSymplecticE g (σ i) :=
        fun i ↦ Prod.ext (funext fun k ↦ by simp [Pi.single_apply, Equiv.symm_apply_eq]) rfl
      have hpf : ∀ i, (stdSymplecticPerm g σ).1 (stdSymplecticF g i) = stdSymplecticF g (σ i) :=
        fun i ↦ Prod.ext rfl (funext fun k ↦ by simp [Pi.single_apply, Equiv.symm_apply_eq])
      ext i
      · simp only [stdSymplecticChar_fst, γ', Subgroup.coe_mul, mul_apply_eq_comp, hpf,
          Pi.single_apply]; rw [← hbal, huniq (σ i)]; simp [hiff]
      · simp only [stdSymplecticChar_snd, γ', Subgroup.coe_mul, mul_apply_eq_comp, hpe,
          Pi.single_apply]; rw [huniq (σ i)]; simp [hiff]
    exact Or.inr ⟨harf1, hg, γ', fun x ↦ congrFun
      ((hq.comp_isometry γ'.2).eq_stdQuadraticRefinement_char.trans
        (congrArg (stdQuadraticRefinement g) hchar)) x⟩
  · push Not at hex
    have hchar : stdSymplecticChar g (fun x ↦ q (γ.1 x)) = (0, 0) := by
      ext i
      · rw [stdSymplecticChar_fst, ← hbal i, (zmod2_eq_zero_or_one _).resolve_right (hex i)]; rfl
      · rw [stdSymplecticChar_snd, (zmod2_eq_zero_or_one _).resolve_right (hex i)]; rfl
    have harf0 : stdSymplecticArf g q = 0 := by
      rw [← harf, stdSymplecticArf_def, hchar, AlgebraicGeometry.arfInvariant_apply]; simp
    exact Or.inl ⟨harf0, γ, fun x ↦
      congrFun ((hq.comp_isometry γ.2).eq_stdQuadraticRefinement_char
      |>.trans (congrArg (stdQuadraticRefinement g) hchar)) x⟩

/-- Every Arf-`0` quadratic refinement is conjugate to `stdSymplecticNormalFormZero g`. -/
theorem exists_isometryGroup_comp_eq_normalFormZero (g : ℕ)
    {q : (Fin g → ℤ) × (Fin g → ℤ) → ZMod 2}
    (hq : IsQuadraticRefinement (stdSymplecticBilin g) q) (harf : stdSymplecticArf g q = 0) :
    ∃ γ : (stdSymplecticBilin g).isometryGroup,
      ∀ x, q ((γ : ((Fin g → ℤ) × (Fin g → ℤ)) ≃ₗ[ℤ] _) x) =
        stdSymplecticNormalFormZero g x := by
  rcases exists_isometryGroup_comp_normalForm g hq with ⟨_, h⟩ | ⟨h1, _⟩
  · exact h
  · exact (zero_ne_one (harf.symm.trans h1)).elim

/-- Every Arf-`1` quadratic refinement forces `0 < g` and is conjugate to
`stdSymplecticNormalFormOne g hg`. -/
theorem exists_isometryGroup_comp_eq_normalFormOne (g : ℕ)
    {q : (Fin g → ℤ) × (Fin g → ℤ) → ZMod 2}
    (hq : IsQuadraticRefinement (stdSymplecticBilin g) q) (harf : stdSymplecticArf g q = 1) :
    ∃ (hg : 0 < g) (γ : (stdSymplecticBilin g).isometryGroup),
      ∀ x, q ((γ : ((Fin g → ℤ) × (Fin g → ℤ)) ≃ₗ[ℤ] _) x) =
        stdSymplecticNormalFormOne g hg x := by
  rcases exists_isometryGroup_comp_normalForm g hq with ⟨h0, _⟩ | ⟨_, h⟩
  · exact (one_ne_zero (harf.symm.trans h0)).elim
  · exact h

end StdLattice

/-! ### Part 4: Distinct Stabilizers and Non-Invariance for `g ≥ 2` -/

section StabilizerSeparation

/-- Distinct quadratic refinements `q₁ ≠ q₂` of `stdSymplecticBilin g` have distinct
stabilizers. -/
theorem symplecticQuadStabilizer_ne_of_ne (g : ℕ)
    {q₁ q₂ : (Fin g → ℤ) × (Fin g → ℤ) → ZMod 2}
    (hq₁ : IsQuadraticRefinement (stdSymplecticBilin g) q₁)
    (hq₂ : IsQuadraticRefinement (stdSymplecticBilin g) q₂) (hne : q₁ ≠ q₂) :
    symplecticQuadStabilizer (stdSymplecticBilin g) q₁ ≠
      symplecticQuadStabilizer (stdSymplecticBilin g) q₂ := by
  intro heq
  have hsep : ∀ v, (∃ x, (stdSymplecticBilin g v x : ZMod 2) = 1) → q₁ v = q₂ v :=
      fun v hodd ↦ by
    have h1 := hq₁.transvection_one_mem_quadStabilizer_iff_of_odd
      (isAlt_stdSymplecticBilin g) hodd
    have h2 := hq₂.transvection_one_mem_quadStabilizer_iff_of_odd
      (isAlt_stdSymplecticBilin g) hodd
    rw [heq] at h1
    rcases zmod2_eq_zero_or_one (q₁ v) with a | a <;>
      rcases zmod2_eq_zero_or_one (q₂ v) with b | b
    · exact a.trans b.symm
    · exact (zero_ne_one (a.symm.trans (h1.mp (h2.mpr b)))).elim
    · exact (zero_ne_one (b.symm.trans (h2.mp (h1.mpr a)))).elim
    · exact a.trans b.symm
  have hchar : stdSymplecticChar g q₁ = stdSymplecticChar g q₂ := by
    ext i
    · exact hsep (stdSymplecticF g i) ⟨stdSymplecticE g i, by
        rw [stdSymplecticBilin_stdSymplecticF_apply, stdSymplecticE_fst, Pi.single_eq_same]; rfl⟩
    · exact hsep (stdSymplecticE g i) ⟨stdSymplecticF g i, by
        rw [stdSymplecticBilin_stdSymplecticE_apply, stdSymplecticF_snd, Pi.single_eq_same]; rfl⟩
  exact hne (hq₁.eq_stdQuadraticRefinement_char.trans
    ((congrArg (stdQuadraticRefinement g) hchar).trans hq₂.eq_stdQuadraticRefinement_char.symm))

/-- For `g ≥ 2`, one-sided inclusion of quadratic stabilizers forces equality `q₁ = q₂`. -/
theorem symplecticQuadStabilizer_eq_of_le {g : ℕ} (hg : 2 ≤ g)
    {q₁ q₂ : (Fin g → ℤ) × (Fin g → ℤ) → ZMod 2}
    (hq₁ : IsQuadraticRefinement (stdSymplecticBilin g) q₁)
    (hq₂ : IsQuadraticRefinement (stdSymplecticBilin g) q₂)
    (hle : symplecticQuadStabilizer (stdSymplecticBilin g) q₁ ≤
      symplecticQuadStabilizer (stdSymplecticBilin g) q₂) :
    q₁ = q₂ := by
  have himp : ∀ v, (∃ x, (stdSymplecticBilin g v x : ZMod 2) = 1) →
      q₁ v = 1 → q₂ v = 1 := fun v hodd hq1v ↦
    (hq₂.transvection_one_mem_quadStabilizer_iff_of_odd
      (isAlt_stdSymplecticBilin g) hodd).mp
      (hle ((hq₁.transvection_one_mem_quadStabilizer_iff_of_odd
        (isAlt_stdSymplecticBilin g) hodd).mpr hq1v))
  have hnorm : ∀ (γ : (stdSymplecticBilin g).isometryGroup),
      (∀ k, q₁ (γ.1 (stdSymplecticE g k)) =
        q₁ (γ.1 (stdSymplecticF g k))) →
      q₁ = q₂ := by
    intro γ hbal
    let r₁ : (Fin g → ℤ) × (Fin g → ℤ) → ZMod 2 := fun x ↦ q₁ (γ.1 x)
    let r₂ : (Fin g → ℤ) × (Fin g → ℤ) → ZMod 2 := fun x ↦ q₂ (γ.1 x)
    have hr₁_add : ∀ x y, r₁ (x + y) =
        r₁ x + r₁ y + (stdSymplecticBilin g x y : ZMod 2) := (hq₁.comp_isometry γ.2).map_add
    have hr₂_add : ∀ x y, r₂ (x + y) =
        r₂ x + r₂ y + (stdSymplecticBilin g x y : ZMod 2) := (hq₂.comp_isometry γ.2).map_add
    have hpush : ∀ v, (∃ x, (stdSymplecticBilin g v x : ZMod 2) = 1) →
        r₁ v = 1 → r₂ v = 1 := fun v ⟨x, hx⟩ hv ↦
      himp (γ.1 v) ⟨γ.1 x, by rw [mem_isometryGroup_iff.mp γ.2 v x]; exact hx⟩ hv
    have hr1_ef : ∀ k, r₁ (stdSymplecticE g k + stdSymplecticF g k) = 1 := fun k ↦ by
      have hkf : r₁ (stdSymplecticE g k) = r₁ (stdSymplecticF g k) := hbal k
      rw [hr₁_add, hkf, stdSymplecticBilin_stdSymplecticE_apply, stdSymplecticF_snd,
        Pi.single_eq_same, Int.cast_one]
      rcases zmod2_eq_zero_or_one (r₁ (stdSymplecticF g k)) with h | h <;> rw [h] <;> decide
    have hr₂_ef : ∀ k, r₂ (stdSymplecticE g k + stdSymplecticF g k) = 1 := fun k ↦
      hpush _ ⟨stdSymplecticF g k, by
        rw [map_add, _root_.LinearMap.add_apply, stdSymplecticBilin_stdSymplecticE_apply,
          stdSymplecticBilin_stdSymplecticF_apply]; simp⟩ (hr1_ef k)
    have hr₂_eq : ∀ k, r₂ (stdSymplecticE g k) = r₂ (stdSymplecticF g k) := fun k ↦ by
      have he := hr₂_add (stdSymplecticE g k) (stdSymplecticF g k)
      rw [hr₂_ef k, stdSymplecticBilin_stdSymplecticE_apply, stdSymplecticF_snd,
        Pi.single_eq_same, Int.cast_one] at he
      rcases zmod2_eq_zero_or_one (r₂ (stdSymplecticE g k)) with ha | ha <;>
        rcases zmod2_eq_zero_or_one (r₂ (stdSymplecticF g k)) with hb | hb <;>
        rw [ha, hb] at he ⊢ <;>
        exact absurd he (by decide)
    have hbasis : ∀ k, r₂ (stdSymplecticE g k) = r₁ (stdSymplecticE g k) ∧
        r₂ (stdSymplecticF g k) = r₁ (stdSymplecticF g k) := fun k ↦ by
      have he_eq : r₂ (stdSymplecticE g k) = r₁ (stdSymplecticE g k) := by
        rcases zmod2_eq_zero_or_one (r₁ (stdSymplecticE g k)) with hk0 | hk1
        · obtain ⟨j, hjk⟩ : ∃ j : Fin g, j ≠ k := by
            by_cases hk : k.1 = 0
            · exact ⟨⟨1, by omega⟩, fun h ↦ by simp [Fin.ext_iff, hk] at h⟩
            · exact ⟨⟨0, by omega⟩, fun h ↦ hk (congrArg Fin.val h).symm⟩
          let efj := stdSymplecticE g j + stdSymplecticF g j
          have hB : stdSymplecticBilin g (stdSymplecticE g k) efj = 0 := by
            rw [map_add, stdSymplecticBilin_stdSymplecticE_apply,
              stdSymplecticBilin_stdSymplecticE_apply]; simp [hjk.symm]
          have hr2_v : r₂ (stdSymplecticE g k + efj) = 1 := hpush _ ⟨stdSymplecticF g k, by
            rw [map_add, map_add, _root_.LinearMap.add_apply, _root_.LinearMap.add_apply,
              stdSymplecticBilin_stdSymplecticE_apply, stdSymplecticBilin_stdSymplecticE_apply,
              stdSymplecticBilin_stdSymplecticF_apply]; simp [hjk]⟩
            (by rw [hr₁_add, hk0, hr1_ef j, hB]; decide)
          have hadd := hr₂_add (stdSymplecticE g k) efj
          rw [hr2_v, hr₂_ef j, hB, Int.cast_zero, add_zero] at hadd
          rcases zmod2_eq_zero_or_one (r₂ (stdSymplecticE g k)) with ha | ha <;>
            rw [ha] at hadd ⊢
          · exact hk0.symm
          · exact absurd hadd (by decide)
        · exact (hpush _ ⟨stdSymplecticF g k, by
            rw [stdSymplecticBilin_stdSymplecticE_apply]; simp⟩ hk1).trans hk1.symm
      exact ⟨he_eq, (hr₂_eq k).symm.trans (he_eq.trans (hbal k))⟩
    ext y; obtain ⟨x, rfl⟩ := γ.1.surjective y
    exact congrFun ((hq₁.comp_isometry γ.2).eq_stdQuadraticRefinement_char.trans
      ((congrArg (stdQuadraticRefinement g) (by ext k; exacts [(hbasis k).2.symm,
        (hbasis k).1.symm])).trans
        (hq₂.comp_isometry γ.2).eq_stdQuadraticRefinement_char.symm)) x
  rcases exists_isometryGroup_comp_normalForm g hq₁ with ⟨_, γ, hγ⟩ | ⟨_, _, γ, hγ⟩
  · exact hnorm γ fun k ↦ by simp [hγ, stdSymplecticNormalFormZero_apply]
  · exact hnorm γ fun k ↦ by simp [hγ, stdSymplecticNormalFormOne_apply]

/-- For `g ≥ 2`, no quadratic refinement of `stdSymplecticBilin g` is
`isometryGroup`-invariant. -/
theorem symplecticQuadStabilizer_ne_top_of_two_le {g : ℕ} (hg : 2 ≤ g)
    {q : (Fin g → ℤ) × (Fin g → ℤ) → ZMod 2}
    (hq : IsQuadraticRefinement (stdSymplecticBilin g) q) :
    symplecticQuadStabilizer (stdSymplecticBilin g) q ≠ ⊤ := by
  intro htop
  let i₀ : Fin g := ⟨0, by omega⟩; let i₁ : Fin g := ⟨1, by omega⟩
  have hne : i₀ ≠ i₁ := by simp [i₀, i₁]
  have hmem : ∀ v, (∃ x, (stdSymplecticBilin g v x : ZMod 2) = 1) → q v = 1 := fun v hodd ↦
    (hq.transvection_one_mem_quadStabilizer_iff_of_odd
      (isAlt_stdSymplecticBilin g) hodd).mp (htop.symm ▸ Subgroup.mem_top _)
  have he₀ : q (stdSymplecticE g i₀) = 1 := hmem _ ⟨stdSymplecticF g i₀, by
    rw [stdSymplecticBilin_stdSymplecticE_apply, stdSymplecticF_snd, Pi.single_eq_same]; rfl⟩
  have hf₀ : q (stdSymplecticF g i₀) = 1 := hmem _ ⟨stdSymplecticE g i₀, by
    rw [stdSymplecticBilin_stdSymplecticF_apply, stdSymplecticE_fst, Pi.single_eq_same]; rfl⟩
  have he₁ : q (stdSymplecticE g i₁) = 1 := hmem _ ⟨stdSymplecticF g i₁, by
    rw [stdSymplecticBilin_stdSymplecticE_apply, stdSymplecticF_snd, Pi.single_eq_same]; rfl⟩
  have hsum : q (stdSymplecticE g i₀ + stdSymplecticF g i₀ + stdSymplecticE g i₁) = 1 :=
    hmem _ ⟨stdSymplecticF g i₁, by
      rw [map_add, map_add, _root_.LinearMap.add_apply, _root_.LinearMap.add_apply,
        stdSymplecticBilin_apply_stdSymplecticF, stdSymplecticBilin_apply_stdSymplecticF,
        stdSymplecticBilin_apply_stdSymplecticF, stdSymplecticE_fst, stdSymplecticF_fst,
        stdSymplecticE_fst, Pi.single_eq_of_ne hne.symm, Pi.zero_apply, Pi.single_eq_same]; rfl⟩
  have hcalc : q (stdSymplecticE g i₀ + stdSymplecticF g i₀ + stdSymplecticE g i₁) = 0 := by
    rw [hq, hq, stdSymplecticBilin_stdSymplecticE_apply, stdSymplecticF_snd, Pi.single_eq_same,
      map_add, _root_.LinearMap.add_apply, stdSymplecticBilin_apply_stdSymplecticE,
      stdSymplecticBilin_apply_stdSymplecticE, stdSymplecticE_snd, stdSymplecticF_snd,
      Pi.zero_apply, Pi.single_eq_of_ne hne.symm, neg_zero, zero_add, he₀, hf₀, he₁]; decide
  exact one_ne_zero (hsum.symm.trans hcalc)

end StabilizerSeparation

/-! ### Part 5: Primitive Orbit Transitivity (`g ≥ 3`) and Invariant Subgroup Classification -/

section OrbitAndSubgroups

private lemma stab_bridge {g : ℕ} {q : (Fin g → ℤ) × (Fin g → ℤ) → ZMod 2}
    (hq : IsQuadraticRefinement (stdSymplecticBilin g) q) {u v : (Fin g → ℤ) × (Fin g → ℤ)}
    (hquv : q u = q v) (hB : stdSymplecticBilin g u v = 1 ∨ stdSymplecticBilin g u v = -1) :
    ∃ γ ∈ symplecticQuadStabilizer (stdSymplecticBilin g) q, γ.1 u = v := by
  have hqsub : q (u - v) = 1 := by
    rw [hq.map_sub (isAlt_stdSymplecticBilin g), hquv, zmod2_add_self, zero_add]
    rcases hB with h | h <;> simp [h]
  refine ⟨IsAlt.symplecticTransvectionElem (isAlt_stdSymplecticBilin g) (u - v)
      (-stdSymplecticBilin g u v),
    hq.symplecticTransvectionElem_mem_quadStabilizer_of_eq_one (isAlt_stdSymplecticBilin g) hqsub _,
    ?_⟩
  rw [coe_symplecticTransvectionElem, symplecticTransvection_apply, map_sub,
    _root_.LinearMap.sub_apply, isAlt_stdSymplecticBilin g u, zero_sub,
    ← (isAlt_stdSymplecticBilin g).neg_eq u v, neg_neg]
  rcases hB with h | h <;> rw [h] <;> simp

private lemma int_gcd_div_gcd_eq_one {a b : ℤ} (h : a ≠ 0 ∨ b ≠ 0) :
    Int.gcd (a / (Int.gcd a b : ℤ)) (b / (Int.gcd a b : ℤ)) = 1 := by
  have h1 : ((Int.gcd a b * Int.gcd (a / Int.gcd a b) (b / Int.gcd a b) : ℕ) : ℤ) ∣ a := by
    rw [Nat.cast_mul]; simpa [Int.mul_ediv_cancel' (Int.gcd_dvd_left a b)] using
      mul_dvd_mul_left (Int.gcd a b : ℤ) (Int.gcd_dvd_left (a / Int.gcd a b) (b / Int.gcd a b))
  have h2 : ((Int.gcd a b * Int.gcd (a / Int.gcd a b) (b / Int.gcd a b) : ℕ) : ℤ) ∣ b := by
    rw [Nat.cast_mul]; simpa [Int.mul_ediv_cancel' (Int.gcd_dvd_right a b)] using
      mul_dvd_mul_left (Int.gcd a b : ℤ) (Int.gcd_dvd_right (a / Int.gcd a b) (b / Int.gcd a b))
  exact Nat.dvd_one.mp ((mul_dvd_mul_iff_left (Int.gcd_pos_iff.mpr h).ne').mp
    (by simpa [mul_one] using Int.dvd_gcd h1 h2))

private lemma exists_plane_ortho {g : ℕ} (a : (Fin g → ℤ) × (Fin g → ℤ)) (i : Fin g) :
    ∃ p r : (Fin g → ℤ) × (Fin g → ℤ),
      (∀ k ≠ i, p.1 k = 0 ∧ p.2 k = 0) ∧ (∀ k ≠ i, r.1 k = 0 ∧ r.2 k = 0) ∧
      stdSymplecticBilin g p r = 1 ∧ stdSymplecticBilin g a p = 0 := by
  by_cases h0 : a.1 i = 0 ∧ a.2 i = 0
  · exact ⟨stdSymplecticE g i, stdSymplecticF g i, fun k hk ↦ ⟨by simp [hk], rfl⟩,
      fun k hk ↦ ⟨rfl, by simp [hk]⟩, by rw [stdSymplecticBilin_stdSymplecticE_apply]; simp,
      by rw [stdSymplecticBilin_apply_stdSymplecticE, h0.2, neg_zero]⟩
  · let d : ℤ := Int.gcd (a.1 i) (a.2 i); let x := a.1 i / d; let y := a.2 i / d
    have hbez : x * Int.gcdA x y + y * Int.gcdB x y = 1 := by
      have := Int.gcd_eq_gcd_ab x y
      rw [int_gcd_div_gcd_eq_one (not_and_or.mp h0), Nat.cast_one] at this; exact this.symm
    let p := x • stdSymplecticE g i + y • stdSymplecticF g i
    let r := (-Int.gcdB x y) • stdSymplecticE g i + (Int.gcdA x y) • stdSymplecticF g i
    refine ⟨p, r, fun k hk ↦ by simp [p, hk], fun k hk ↦ by simp [r, hk], ?_, ?_⟩
    · simp only [p, r, map_add, map_smul, _root_.LinearMap.add_apply, _root_.LinearMap.smul_apply,
        stdSymplecticBilin_stdSymplecticE_apply, stdSymplecticBilin_stdSymplecticF_apply,
        stdSymplecticE_fst, stdSymplecticE_snd, stdSymplecticF_fst, stdSymplecticF_snd,
        Pi.single_eq_same, Pi.zero_apply, smul_eq_mul]; linarith
    · simp only [p, map_add, map_smul, stdSymplecticBilin_apply_stdSymplecticE,
        stdSymplecticBilin_apply_stdSymplecticF, smul_eq_mul]
      have h1 : d * x = a.1 i := Int.mul_ediv_cancel' (Int.gcd_dvd_left (a.1 i) (a.2 i))
      have h2 : d * y = a.2 i := Int.mul_ediv_cancel' (Int.gcd_dvd_right (a.1 i) (a.2 i))
      rw [← h1, ← h2]; ring

private lemma bilin_zero_of_disjoint_support {g : ℕ} {u v : (Fin g → ℤ) × (Fin g → ℤ)}
    (h : ∀ k : Fin g, (u.1 k = 0 ∧ u.2 k = 0) ∨ (v.1 k = 0 ∧ v.2 k = 0)) :
    stdSymplecticBilin g u v = 0 := by
  rw [stdSymplecticBilin_apply]
  exact Finset.sum_eq_zero fun k _ ↦ by
    rcases h k with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]

private lemma exists_ortho_flip {g : ℕ} {q : (Fin g → ℤ) × (Fin g → ℤ) → ZMod 2}
    (hq : IsQuadraticRefinement (stdSymplecticBilin g) q) {j₁ j₂ : Fin g} (hj : j₁ ≠ j₂)
    (a w : (Fin g → ℤ) × (Fin g → ℤ)) :
    ∃ z : (Fin g → ℤ) × (Fin g → ℤ),
      (∀ k, k ≠ j₁ → k ≠ j₂ → z.1 k = 0 ∧ z.2 k = 0) ∧
      stdSymplecticBilin g a z = 0 ∧ q (w + z) ≠ q w := by
  obtain ⟨p₁, r₁, hp₁, hr₁, hpr₁, hap₁⟩ := exists_plane_ortho a j₁
  obtain ⟨p₂, r₂, hp₂, hr₂, hpr₂, hap₂⟩ := exists_plane_ortho a j₂
  have hpair : ∃ x y' : (Fin g → ℤ) × (Fin g → ℤ),
      (∀ k, k ≠ j₁ → k ≠ j₂ → x.1 k = 0 ∧ x.2 k = 0) ∧
      (∀ k, k ≠ j₁ → k ≠ j₂ → y'.1 k = 0 ∧ y'.2 k = 0) ∧
      stdSymplecticBilin g a x = 0 ∧ stdSymplecticBilin g a y' = 0 ∧
      (stdSymplecticBilin g x y' : ZMod 2) = 1 := by
    let d₁ := stdSymplecticBilin g a r₁; let d₂ := stdSymplecticBilin g a r₂
    by_cases hd0 : d₁ = 0 ∧ d₂ = 0
    · exact ⟨p₁, r₁, fun k h1 _ ↦ hp₁ k h1, fun k h1 _ ↦ hr₁ k h1,
        hap₁, hd0.1, by simp [hpr₁]⟩
    · let d : ℤ := Int.gcd d₁ d₂; let c₁ := d₂ / d; let c₂ := d₁ / d
      have hg1 : Int.gcd c₁ c₂ = 1 := by
        simpa [c₁, c₂, d, Int.gcd_comm d₁ d₂] using
          int_gcd_div_gcd_eq_one (Or.symm (not_and_or.mp hd0))
      let s := c₁ • r₁ - c₂ • r₂
      have hs_supp : ∀ k, k ≠ j₁ → k ≠ j₂ → s.1 k = 0 ∧ s.2 k = 0 :=
          fun k h1 h2 ↦ by
        simp [s, (hr₁ k h1).1, (hr₁ k h1).2, (hr₂ k h2).1, (hr₂ k h2).2]
      have has : stdSymplecticBilin g a s = 0 := by
        simp only [s, map_sub, map_smul, smul_eq_mul]
        have h1 : d * c₂ = d₁ := Int.mul_ediv_cancel' (Int.gcd_dvd_left d₁ d₂)
        have h2 : d * c₁ = d₂ := Int.mul_ediv_cancel' (Int.gcd_dvd_right d₁ d₂)
        change c₁ * d₁ - c₂ * d₂ = 0; rw [← h1, ← h2]; ring
      have hodd : (c₁ : ZMod 2) = 1 ∨ (c₂ : ZMod 2) = 1 := by
        rcases zmod2_eq_zero_or_one (c₁ : ZMod 2) with h1 | h1
        · rcases zmod2_eq_zero_or_one (c₂ : ZMod 2) with h2 | h2
          · have hd12 := Int.dvd_gcd ((ZMod.intCast_zmod_eq_zero_iff_dvd c₁ 2).mp h1)
              ((ZMod.intCast_zmod_eq_zero_iff_dvd c₂ 2).mp h2)
            rw [hg1] at hd12; omega
          · exact Or.inr h2
        · exact Or.inl h1
      rcases hodd with hc1 | hc2
      · have h0 : stdSymplecticBilin g p₁ r₂ = 0 := bilin_zero_of_disjoint_support fun k ↦
          if h : k = j₁ then Or.inr (hr₂ k (h ▸ hj)) else Or.inl (hp₁ k h)
        refine ⟨p₁, s, fun k h1 _ ↦ hp₁ k h1, hs_supp, hap₁, has, ?_⟩
        rw [map_sub, map_smul, map_smul, hpr₁, h0]; simp [hc1]
      · have h0 : stdSymplecticBilin g p₂ r₁ = 0 := bilin_zero_of_disjoint_support fun k ↦
          if h : k = j₂ then Or.inr (hr₁ k (h ▸ hj.symm)) else Or.inl (hp₂ k h)
        refine ⟨p₂, s, fun k _ h2 ↦ hp₂ k h2, hs_supp, hap₂, has, ?_⟩
        rw [map_sub, map_smul, map_smul, h0, hpr₂]; simp [hc2]
  obtain ⟨x, y', hx, hy', hax, hay', hxy⟩ := hpair
  by_cases h1 : q (w + x) ≠ q w
  · exact ⟨x, hx, hax, h1⟩
  · by_cases h2 : q (w + y') ≠ q w
    · exact ⟨y', hy', hay', h2⟩
    · push Not at h1 h2
      have hx0 : q x + (stdSymplecticBilin g w x : ZMod 2) = 0 := by
        have := hq w x; rw [h1, add_assoc] at this
        exact add_left_cancel (this.symm.trans (add_zero _).symm)
      have hy0 : q y' + (stdSymplecticBilin g w y' : ZMod 2) = 0 := by
        have := hq w y'; rw [h2, add_assoc] at this
        exact add_left_cancel (this.symm.trans (add_zero _).symm)
      refine ⟨x + y', fun k h1 h2 ↦ by simp [(hx k h1 h2).1, (hx k h1 h2).2, (hy' k h1 h2).1,
          (hy' k h1 h2).2], by rw [map_add, hax, hay', add_zero], fun h3 ↦ ?_⟩
      have hcalc : q (w + (x + y')) = q w + 1 := by
        rw [hq w (x + y'), hq x y', map_add, Int.cast_add, hxy]; linear_combination hx0 + hy0
      have := h3.symm.trans hcalc; simp at this

private lemma stab_reach_plane_target {g : ℕ} (hg : 3 ≤ g)
    {q : (Fin g → ℤ) × (Fin g → ℤ) → ZMod 2}
    (hq : IsQuadraticRefinement (stdSymplecticBilin g) q)
    {u t s : (Fin g → ℤ) × (Fin g → ℤ)}
    (hu : ∃ y, stdSymplecticBilin g u y = 1) (hqt : q u = q t)
    (ht : ∀ k ≠ (⟨2, by omega⟩ : Fin g), t.1 k = 0 ∧ t.2 k = 0)
    (hs : ∀ k ≠ (⟨2, by omega⟩ : Fin g), s.1 k = 0 ∧ s.2 k = 0)
    (hts : stdSymplecticBilin g t s = 1) :
    ∃ γ ∈ symplecticQuadStabilizer (stdSymplecticBilin g) q, γ.1 u = t := by
  let i₀ : Fin g := ⟨0, by omega⟩; let i₁ : Fin g := ⟨1, by omega⟩
  let i₂ : Fin g := ⟨2, by omega⟩
  have h01 : i₀ ≠ i₁ := by simp [i₀, i₁]
  have h02 : i₀ ≠ i₂ := by simp [i₀, i₂]
  have h12 : i₁ ≠ i₂ := by simp [i₁, i₂]
  have adjust : ∀ {j₁ j₂ : Fin g} (_ : j₁ ≠ j₂)
      (a x₀ b : (Fin g → ℤ) × (Fin g → ℤ))
      (c₁ c₂ : ℤ) (val : ZMod 2),
      stdSymplecticBilin g a x₀ = c₁ → stdSymplecticBilin g x₀ b = c₂ →
      (∀ z, (∀ k, k ≠ j₁ → k ≠ j₂ → z.1 k = 0 ∧ z.2 k = 0) →
        stdSymplecticBilin g z b = 0) →
      ∃ x, stdSymplecticBilin g a x = c₁ ∧ stdSymplecticBilin g x b = c₂ ∧ q x = val := by
    intro j₁ j₂ hj a x₀ b c₁ c₂ val h1 h2 hdisj
    by_cases hq0 : q x₀ = val
    · exact ⟨x₀, h1, h2, hq0⟩
    · obtain ⟨z, hz, haz, hqz⟩ := exists_ortho_flip hq hj a x₀
      refine ⟨x₀ + z, by rw [map_add, h1, haz, add_zero],
        by rw [map_add, _root_.LinearMap.add_apply, h2, hdisj z hz, add_zero], ?_⟩
      rcases zmod2_eq_zero_or_one (q x₀) with d | d <;>
        rcases zmod2_eq_zero_or_one val with e | e <;>
        rcases zmod2_eq_zero_or_one (q (x₀ + z)) with f | f <;> simp [d, e, f] at hq0 hqz ⊢
  obtain ⟨y, hy⟩ := hu
  obtain ⟨p₀, r₀, _, hr₀, hpr₀, hup₀⟩ := exists_plane_ortho u i₀
  let w₀ := y + (1 - stdSymplecticBilin g y r₀) • p₀
  obtain ⟨w, huw, hwr, hqw⟩ := adjust h12 u w₀ r₀ 1 1 (q u)
    (by rw [map_add, map_smul, hy, hup₀, smul_zero, add_zero])
    (by rw [map_add, map_smul, _root_.LinearMap.add_apply, _root_.LinearMap.smul_apply, hpr₀,
      smul_eq_mul, mul_one, add_sub_cancel])
    (fun z hz ↦ bilin_zero_of_disjoint_support fun k ↦
      if hk : k = i₀ then Or.inl (hz k (hk ▸ h01) (hk ▸ h02)) else Or.inr (hr₀ k hk))
  obtain ⟨γ₁, hγ₁, h1⟩ := stab_bridge hq hqw.symm (Or.inl huw)
  let v₀ := s + (1 - stdSymplecticBilin g w s) • r₀
  have hr₀t : stdSymplecticBilin g r₀ t = 0 := bilin_zero_of_disjoint_support fun k ↦
    if hk : k = i₀ then Or.inr (ht k (hk ▸ h02)) else Or.inl (hr₀ k hk)
  obtain ⟨v, hwv, hvt, hqv⟩ := adjust h01 w v₀ t 1 (-1) (q u)
    (by rw [map_add, map_smul, hwr, smul_eq_mul, mul_one, add_sub_cancel])
    (by rw [map_add, map_smul, _root_.LinearMap.add_apply, _root_.LinearMap.smul_apply, hr₀t,
      smul_zero, add_zero, ← (isAlt_stdSymplecticBilin g).neg_eq t s, hts])
    (fun z hz ↦ bilin_zero_of_disjoint_support fun k ↦
      if hk : k = i₂ then Or.inl (hz k (hk ▸ h02.symm) (hk ▸ h12.symm)) else Or.inr (ht k hk))
  obtain ⟨γ₂, hγ₂, h2⟩ := stab_bridge hq (hqw.trans hqv.symm) (Or.inl hwv)
  obtain ⟨γ₃, hγ₃, h3⟩ := stab_bridge hq (hqv.trans hqt) (Or.inr hvt)
  exact ⟨γ₃ * (γ₂ * γ₁), Subgroup.mul_mem _ hγ₃ (Subgroup.mul_mem _ hγ₂ hγ₁),
    by simp [Subgroup.coe_mul, mul_apply_eq_comp, h1, h2, h3]⟩

private lemma isometry_preserves_primitive {g : ℕ} (γ : (stdSymplecticBilin g).isometryGroup)
    {u : (Fin g → ℤ) × (Fin g → ℤ)} (hu : ∃ y, stdSymplecticBilin g u y = 1) :
    ∃ y, stdSymplecticBilin g (γ.1 u) y = 1 :=
  let ⟨y, hy⟩ := hu; ⟨γ.1 y, (mem_isometryGroup_iff.mp γ.2 u y).trans hy⟩

/-- For `g ≥ 3` and any quadratic refinement `q` of `stdSymplecticBilin g`, its stabilizer acts
transitively on primitive vectors (`∃ y, stdSymplecticBilin g a y = 1`) of fixed `q`-value. -/
theorem stdSymplectic_exists_mem_quadStabilizer_apply_eq {g : ℕ} (hg : 3 ≤ g)
    {q : (Fin g → ℤ) × (Fin g → ℤ) → ZMod 2}
    (hq : IsQuadraticRefinement (stdSymplecticBilin g) q)
    {a b : (Fin g → ℤ) × (Fin g → ℤ)}
    (ha : ∃ y, stdSymplecticBilin g a y = 1) (hb : ∃ y, stdSymplecticBilin g b y = 1)
    (hqab : q a = q b) :
    ∃ γ ∈ symplecticQuadStabilizer (stdSymplecticBilin g) q,
      (γ : ((Fin g → ℤ) × (Fin g → ℤ)) ≃ₗ[ℤ] _) a = b := by
  let i₂ : Fin g := ⟨2, by omega⟩
  have hNorm : ∀ {q₀ : (Fin g → ℤ) × (Fin g → ℤ) → ZMod 2}
      (γ₀ : (stdSymplecticBilin g).isometryGroup),
      IsQuadraticRefinement (stdSymplecticBilin g) q₀ → (∀ x, q (γ₀.1 x) = q₀ x) →
      q₀ (stdSymplecticE g i₂) = 0 → q₀ (stdSymplecticF g i₂) = 0 →
      ∃ γ ∈ symplecticQuadStabilizer (stdSymplecticBilin g) q, γ.1 a = b := by
    intro q₀ γ₀ hq₀ hγ₀ he₂ hf₂
    have hqa' : q₀ (γ₀⁻¹.1 a) = q a := by
      rw [← hγ₀]; exact congrArg q (γ₀.1.apply_symm_apply a)
    have hqb' : q₀ (γ₀⁻¹.1 b) = q b := by
      rw [← hγ₀]; exact congrArg q (γ₀.1.apply_symm_apply b)
    have hts : ∃ t s, q₀ t = q a ∧ (∀ k ≠ i₂, t.1 k = 0 ∧ t.2 k = 0) ∧
        (∀ k ≠ i₂, s.1 k = 0 ∧ s.2 k = 0) ∧ stdSymplecticBilin g t s = 1 := by
      rcases zmod2_eq_zero_or_one (q a) with h | h
      · exact ⟨stdSymplecticE g i₂, stdSymplecticF g i₂, he₂.trans h.symm,
          fun k hk ↦ ⟨by simp [hk], rfl⟩, fun k hk ↦ ⟨rfl, by simp [hk]⟩,
          by rw [stdSymplecticBilin_stdSymplecticE_apply]; simp⟩
      · exact ⟨stdSymplecticE g i₂ + stdSymplecticF g i₂, stdSymplecticF g i₂,
          by rw [hq₀, he₂, hf₂, stdSymplecticBilin_stdSymplecticE_apply, h]; simp,
          fun k hk ↦ by simp [hk], fun k hk ↦ ⟨rfl, by simp [hk]⟩,
          by rw [map_add, _root_.LinearMap.add_apply, stdSymplecticBilin_apply_stdSymplecticF,
            stdSymplecticBilin_apply_stdSymplecticF]; simp⟩
    obtain ⟨t, s, hqt, ht, hs, hts'⟩ := hts
    obtain ⟨δ₁, hδ₁, h1⟩ :=
      stab_reach_plane_target hg hq₀ (isometry_preserves_primitive γ₀⁻¹ ha)
      (hqa'.trans hqt.symm) ht hs hts'
    obtain ⟨δ₂, hδ₂, h2⟩ :=
      stab_reach_plane_target hg hq₀ (isometry_preserves_primitive γ₀⁻¹ hb)
      ((hqb'.trans hqab.symm).trans hqt.symm) ht hs hts'
    let δ := δ₂⁻¹ * δ₁
    have hδ : δ ∈ symplecticQuadStabilizer (stdSymplecticBilin g) q₀ :=
      Subgroup.mul_mem _ (Subgroup.inv_mem _ hδ₂) hδ₁
    have hδab : δ.1 (γ₀⁻¹.1 a) = γ₀⁻¹.1 b := by
      change δ₂.1.symm (δ₁.1 (γ₀⁻¹.1 a)) = γ₀⁻¹.1 b
      rw [h1, ← h2]; exact δ₂.1.symm_apply_apply _
    refine ⟨γ₀ * δ * γ₀⁻¹, fun x ↦ ?_, ?_⟩
    · simp only [Subgroup.coe_mul, mul_apply_eq_comp]
      rw [hγ₀, hδ, ← hγ₀]; exact congrArg q (γ₀.1.apply_symm_apply x)
    · simp only [Subgroup.coe_mul, mul_apply_eq_comp]
      rw [hδab]; exact γ₀.1.apply_symm_apply b
  rcases exists_isometryGroup_comp_normalForm g hq with
    ⟨_, γ₀, hγ₀⟩ | ⟨_, hg0, γ₀, hγ₀⟩
  · exact hNorm γ₀ (isQuadraticRefinement_stdQuadraticRefinement g (0, 0)) hγ₀
      (by rw [stdQuadraticRefinement_e]; rfl)
      (by rw [stdQuadraticRefinement_f]; rfl)
  · have h20 : i₂ ≠ ⟨0, hg0⟩ := by simp [i₂]
    exact hNorm γ₀ (isQuadraticRefinement_stdQuadraticRefinement g _) hγ₀
      (by rw [stdQuadraticRefinement_e]; simp [h20])
      (by rw [stdQuadraticRefinement_f]; simp [h20])

private lemma exists_primitive_smul_eq (g : ℕ)
    {u : (Fin g → ℤ) × (Fin g → ℤ)} (hu : u ≠ 0) :
    ∃ (d : ℕ) (a : (Fin g → ℤ) × (Fin g → ℤ)),
      0 < d ∧ (∃ y, stdSymplecticBilin g a y = 1) ∧ (d : ℤ) • a = u := by
  let J : Ideal ℤ := _root_.LinearMap.range (stdSymplecticBilin g u)
  let d : ℕ := (Submodule.IsPrincipal.generator J).natAbs
  have hd_iff : ∀ z : ℤ, z ∈ J ↔ (d : ℤ) ∣ z := fun z ↦ by
    rw [← Submodule.IsPrincipal.span_singleton_generator J, Ideal.mem_span_singleton,
      Int.natAbs_dvd]
  have hd_pos : 0 < d := by
    by_contra h0; have hd0 : d = 0 := by omega
    apply hu; ext i
    · simpa [hd0] using
        (hd_iff _).mp ⟨stdSymplecticF g i, stdSymplecticBilin_apply_stdSymplecticF g u i⟩
    · have hdiv :=
        (hd_iff _).mp ⟨stdSymplecticE g i, stdSymplecticBilin_apply_stdSymplecticE g u i⟩
      simp only [hd0, Nat.cast_zero, zero_dvd_iff, neg_eq_zero] at hdiv; exact hdiv
  obtain ⟨y, hy⟩ := (hd_iff (d : ℤ)).mpr dvd_rfl
  have h1 : ∀ i, (d : ℤ) ∣ u.1 i := fun i ↦
    (hd_iff _).mp ⟨stdSymplecticF g i, stdSymplecticBilin_apply_stdSymplecticF g u i⟩
  have h2 : ∀ i, (d : ℤ) ∣ u.2 i := fun i ↦
    dvd_neg.mp
      ((hd_iff _).mp ⟨stdSymplecticE g i, stdSymplecticBilin_apply_stdSymplecticE g u i⟩)
  let a : (Fin g → ℤ) × (Fin g → ℤ) := (fun i ↦ u.1 i / d, fun i ↦ u.2 i / d)
  have hda : (d : ℤ) • a = u := Prod.ext (funext fun i ↦ Int.mul_ediv_cancel' (h1 i))
    (funext fun i ↦ Int.mul_ediv_cancel' (h2 i))
  have hay : stdSymplecticBilin g a y = 1 := by
    apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (by omega) : (d : ℤ) ≠ 0)
    rw [mul_one, ← smul_eq_mul, ← _root_.LinearMap.smul_apply, ← map_smul, hda]; exact hy
  exact ⟨d, a, hd_pos, ⟨y, hay⟩, hda⟩

/-- For `g ≥ 3`, every `AddSubgroup` invariant under
`symplecticQuadStabilizer (stdSymplecticBilin g) q` equals `k • ⊤` for some `k : ℕ`. -/
theorem addSubgroup_eq_zsmul_top_of_symplecticQuadStabilizer_invariant {g : ℕ} (hg : 3 ≤ g)
    {q : (Fin g → ℤ) × (Fin g → ℤ) → ZMod 2}
    (hq : IsQuadraticRefinement (stdSymplecticBilin g) q)
    (I : AddSubgroup ((Fin g → ℤ) × (Fin g → ℤ)))
    (hI : ∀ γ ∈ symplecticQuadStabilizer (stdSymplecticBilin g) q,
      ∀ x ∈ I, (γ : ((Fin g → ℤ) × (Fin g → ℤ)) ≃ₗ[ℤ] _) x ∈ I) :
    ∃ k : ℕ, I = k • (⊤ : AddSubgroup ((Fin g → ℤ) × (Fin g → ℤ))) := by
  let i₀ : Fin g := ⟨0, by omega⟩; let i₁ : Fin g := ⟨1, by omega⟩
  have h01 : i₀ ≠ i₁ := by simp [i₀, i₁]
  have hspan_all : ∀ (m : ℤ) (a : (Fin g → ℤ) × (Fin g → ℤ)),
      (∃ y, stdSymplecticBilin g a y = 1) → m • a ∈ I →
      ∀ x : (Fin g → ℤ) × (Fin g → ℤ), m • x ∈ I := fun m a ha hma ↦ by
    have hOrb : ∀ w, (∃ y, stdSymplecticBilin g w y = 1) → q w = q a → m • w ∈ I :=
      fun w hw hqw ↦ by
        obtain ⟨γ, hγ, hγa⟩ :=
          stdSymplectic_exists_mem_quadStabilizer_apply_eq hg hq ha hw hqw.symm
        have := hI γ hγ (m • a) hma; rwa [map_zsmul, hγa] at this
    have hPair : ∀ (k : Fin g) (v r : (Fin g → ℤ) × (Fin g → ℤ)),
        (∀ l ≠ k, v.1 l = 0 ∧ v.2 l = 0) → (∀ l ≠ k, r.1 l = 0 ∧ r.2 l = 0) →
        stdSymplecticBilin g v r = 1 → m • v ∈ I := fun k v r hv hr hvr ↦ by
      by_cases hqv : q v = q a
      · exact hOrb v ⟨r, hvr⟩ hqv
      · let j : Fin g := if k = i₀ then i₁ else i₀
        have hjk : j ≠ k := by by_cases h : k = i₀ <;> simp [j, h, h01.symm, Ne.symm]
        have hZ : ∃ z s, (∀ l ≠ j, z.1 l = 0 ∧ z.2 l = 0) ∧
            (∀ l ≠ j, s.1 l = 0 ∧ s.2 l = 0) ∧
            stdSymplecticBilin g z s = 1 ∧ q z = 1 := by
          by_cases he : q (stdSymplecticE g j) = 1
          · exact ⟨stdSymplecticE g j, stdSymplecticF g j, fun l hl ↦ ⟨by simp [hl], rfl⟩,
              fun l hl ↦ ⟨rfl, by simp [hl]⟩,
              by rw [stdSymplecticBilin_stdSymplecticE_apply]; simp, he⟩
          · by_cases hf : q (stdSymplecticF g j) = 1
            · exact ⟨stdSymplecticF g j, -stdSymplecticE g j,
                fun l hl ↦ ⟨rfl, by simp [hl]⟩,
                fun l hl ↦ ⟨by simp [hl], rfl⟩,
                by rw [map_neg, stdSymplecticBilin_stdSymplecticF_apply]; simp, hf⟩
            · refine ⟨stdSymplecticE g j + stdSymplecticF g j, stdSymplecticF g j,
                fun l hl ↦ by simp [hl], fun l hl ↦ ⟨rfl, by simp [hl]⟩,
                by rw [map_add, _root_.LinearMap.add_apply, stdSymplecticBilin_apply_stdSymplecticF,
                  stdSymplecticBilin_apply_stdSymplecticF]; simp, ?_⟩
              rw [hq, (zmod2_eq_zero_or_one _).resolve_right he,
                (zmod2_eq_zero_or_one _).resolve_right hf,
                stdSymplecticBilin_stdSymplecticE_apply]; simp
        obtain ⟨z, s, hz, hs, hzs, hqz⟩ := hZ
        have hB0 : ∀ u₁ u₂ : (Fin g → ℤ) × (Fin g → ℤ),
            (∀ l ≠ k, u₁.1 l = 0 ∧ u₁.2 l = 0) →
            (∀ l ≠ j, u₂.1 l = 0 ∧ u₂.2 l = 0) →
            stdSymplecticBilin g u₁ u₂ = 0 := fun u₁ u₂ h1 h2 ↦
          bilin_zero_of_disjoint_support fun l ↦
            if h : l = k then Or.inr (h2 l (h ▸ hjk.symm)) else Or.inl (h1 l h)
        have hrv : stdSymplecticBilin g r (-v) = 1 := by
          rw [map_neg, ← (isAlt_stdSymplecticBilin g).neg_eq v r, hvr, neg_neg]
        rcases zmod2_eq_zero_or_one (q v) with hv0 | hv1
        · have hqa1 : q a = 1 :=
            (zmod2_eq_zero_or_one _).resolve_left fun h ↦ hqv (hv0.trans h.symm)
          have hm1 : m • (v + z) ∈ I := hOrb _ ⟨s, by rw [map_add, _root_.LinearMap.add_apply,
            hB0 v s hv hs, hzs, zero_add]⟩ (by rw [hq, hv0, hqz, hB0 v z hv hz, hqa1]; simp)
          have hm2 : m • z ∈ I := hOrb _ ⟨s, hzs⟩ (hqz.trans hqa1.symm)
          simpa [smul_add] using I.sub_mem hm1 hm2
        · have hqa0 : q a = 0 :=
            (zmod2_eq_zero_or_one _).resolve_right fun h ↦ hqv (hv1.trans h.symm)
          rcases zmod2_eq_zero_or_one (q r) with hr0 | hr1
          · have hm1 : m • (v + r) ∈ I := hOrb _ ⟨r, by
              rw [map_add, _root_.LinearMap.add_apply, hvr, isAlt_stdSymplecticBilin g r, add_zero]⟩
              (by rw [hq, hv1, hr0, hvr, hqa0]; decide)
            have hm2 : m • r ∈ I := hOrb _ ⟨-v, hrv⟩ (hr0.trans hqa0.symm)
            simpa [smul_add] using I.sub_mem hm1 hm2
          · have hBzv : stdSymplecticBilin g z (-v) = 0 := by
              rw [map_neg, ← (isAlt_stdSymplecticBilin g).neg_eq v z, hB0 v z hv hz, neg_zero,
                neg_zero]
            have hBzr : stdSymplecticBilin g z r = 0 := by
              rw [← (isAlt_stdSymplecticBilin g).neg_eq r z, hB0 r z hr hz, neg_zero]
            have hm1 : m • (v + (r + z)) ∈ I := hOrb _
              ⟨r, by rw [map_add, map_add, _root_.LinearMap.add_apply,
                _root_.LinearMap.add_apply, hvr, isAlt_stdSymplecticBilin g r,
                hBzr, add_zero, add_zero]⟩
              (by rw [hq, hq, hv1, hr1, hqz, map_add, hvr, hB0 v z hv hz, hB0 r z hr hz, hqa0]
                  decide)
            have hm2 : m • (r + z) ∈ I := hOrb _ ⟨-v, by
              rw [map_add, _root_.LinearMap.add_apply, hrv, hBzv, add_zero]⟩
              (by rw [hq, hr1, hqz, hB0 r z hr hz, hqa0]; decide)
            simpa [smul_add] using I.sub_mem hm1 hm2
    intro x
    rw [eq_sum_stdSymplecticE_add_stdSymplecticF g x, Finset.smul_sum]
    refine AddSubgroup.sum_mem I fun k _ ↦ ?_
    rw [smul_add, smul_comm m (x.1 k), smul_comm m (x.2 k)]
    have hEk : m • stdSymplecticE g k ∈ I := hPair k (stdSymplecticE g k) (stdSymplecticF g k)
      (fun l hl ↦ ⟨by simp [hl], rfl⟩) (fun l hl ↦ ⟨rfl, by simp [hl]⟩)
      (by rw [stdSymplecticBilin_stdSymplecticE_apply]; simp)
    have hFk : m • stdSymplecticF g k ∈ I := hPair k (stdSymplecticF g k) (-stdSymplecticE g k)
      (fun l hl ↦ ⟨rfl, by simp [hl]⟩) (fun l hl ↦ ⟨by simp [hl], rfl⟩)
      (by rw [map_neg, stdSymplecticBilin_stdSymplecticF_apply]; simp)
    exact I.add_mem (I.zsmul_mem hEk _) (I.zsmul_mem hFk _)
  let S : Ideal ℤ :=
    { carrier := {m : ℤ | ∀ x : (Fin g → ℤ) × (Fin g → ℤ), m • x ∈ I}
      zero_mem' := fun _ ↦ by simp
      add_mem' := fun {m n} hm hn x ↦ by rw [add_smul]; exact I.add_mem (hm x) (hn x)
      smul_mem' := fun c {m} hm x ↦ by
        change (c * m) • x ∈ I; rw [mul_smul]; exact I.zsmul_mem (hm x) c }
  let k : ℕ := (Submodule.IsPrincipal.generator S).natAbs
  have hk_iff : ∀ m : ℤ, m ∈ S ↔ (k : ℤ) ∣ m := fun m ↦ by
    rw [← Submodule.IsPrincipal.span_singleton_generator S, Ideal.mem_span_singleton,
      Int.natAbs_dvd]
  refine ⟨k, le_antisymm ?_ ?_⟩
  · intro x hx; rw [AddSubgroup.mem_smul_pointwise_iff_exists]
    by_cases hx0 : x = 0
    · exact ⟨0, trivial, by simp [hx0]⟩
    · obtain ⟨d, a, _, ha, hda⟩ := exists_primitive_smul_eq g hx0
      obtain ⟨r, hr⟩ := (hk_iff (d : ℤ)).mp (hspan_all (d : ℤ) a ha (hda.symm ▸ hx))
      exact ⟨r • a, trivial, by rw [← natCast_zsmul, ← mul_smul, ← hr, hda]⟩
  · intro x hx
    obtain ⟨y, _, rfl⟩ := (AddSubgroup.mem_smul_pointwise_iff_exists _ _ _).mp hx
    rw [← natCast_zsmul]; exact (hk_iff (k : ℤ)).mpr dvd_rfl y

end OrbitAndSubgroups

/-! ### Part 6: Sharpness at `g = 1` and Non-Vacuity Witnesses -/

section Witnesses

private lemma stdSymplecticMod2_map_zero_iff (f : ((Fin 1 → ℤ) × (Fin 1 → ℤ)) ≃ₗ[ℤ]
    ((Fin 1 → ℤ) × (Fin 1 → ℤ))) (u : (Fin 1 → ℤ) × (Fin 1 → ℤ)) :
    stdSymplecticMod2 1 (f u) = 0 ↔ stdSymplecticMod2 1 u = 0 := by
  have fwd : ∀ (e : ((Fin 1 → ℤ) × (Fin 1 → ℤ)) ≃ₗ[ℤ]
      ((Fin 1 → ℤ) × (Fin 1 → ℤ))) (x : (Fin 1 → ℤ) × (Fin 1 → ℤ)),
      stdSymplecticMod2 1 x = 0 → stdSymplecticMod2 1 (e x) = 0 := fun e x hx ↦ by
    have h1 : (2 : ℤ) ∣ x.1 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
      (congrFun (congrArg Prod.fst hx) 0)
    have h2 : (2 : ℤ) ∣ x.2 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
      (congrFun (congrArg Prod.snd hx) 0)
    let w : (Fin 1 → ℤ) × (Fin 1 → ℤ) := (fun _ ↦ x.1 0 / 2, fun _ ↦ x.2 0 / 2)
    have hxw : x = (2 : ℤ) • w := by
      ext i <;> fin_cases i
      · exact (Int.mul_ediv_cancel' h1).symm
      · exact (Int.mul_ediv_cancel' h2).symm
    have hz2 : (2 : ZMod 2) = 0 := rfl
    rw [hxw, map_smul]; ext i <;> simp [hz2]
  exact ⟨fun h ↦ by simpa using fwd f.symm (f u) h, fwd f u⟩

/-- At `g = 1`, the odd-Arf quadratic refinement `stdQuadraticRefinement 1 (1, 1)` is invariant
under the entire symplectic isometry group, showing `2 ≤ g` is sharp in
`symplecticQuadStabilizer_ne_top_of_two_le`. -/
theorem symplecticQuadStabilizer_odd_one_eq_top :
    symplecticQuadStabilizer (stdSymplecticBilin 1) (stdQuadraticRefinement 1 (1, 1)) = ⊤ := by
  refine eq_top_iff.mpr fun γ _ u ↦ ?_
  have hzero : ∀ x : (Fin 1 → ℤ) × (Fin 1 → ℤ),
      stdQuadraticRefinement 1 (1, 1) x = 0 ↔ stdSymplecticMod2 1 x = 0 := fun x ↦ by
    simp only [stdQuadraticRefinement_apply, AlgebraicGeometry.mumfordQuadForm_apply,
      AlgebraicGeometry.arfInvariant_apply, AlgebraicGeometry.symplecticPairing2_apply,
      Fin.sum_univ_one, stdSymplecticMod2_fst, stdSymplecticMod2_snd, Pi.one_apply, one_mul,
      Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, funext_iff, Fin.forall_fin_one]
    rcases zmod2_eq_zero_or_one (x.1 0 : ZMod 2) with ha | ha <;>
      rcases zmod2_eq_zero_or_one (x.2 0 : ZMod 2) with hb | hb <;>
      simp [ha, hb, zmod2_add_self]
  have hiff := (hzero (γ.1 u)).trans ((stdSymplecticMod2_map_zero_iff γ.1 u).trans (hzero u).symm)
  rcases zmod2_eq_zero_or_one (stdQuadraticRefinement 1 (1, 1) (γ.1 u)) with ha | ha <;>
    rcases zmod2_eq_zero_or_one (stdQuadraticRefinement 1 (1, 1) u) with hb | hb
  · exact ha.trans hb.symm
  · exact (one_ne_zero (hb.symm.trans (hiff.mp ha))).elim
  · exact (one_ne_zero (ha.symm.trans (hiff.mpr hb))).elim
  · exact ha.trans hb.symm

/-- At `g = 1`, `stdSymplecticNormalFormZero 1` admits a stabilizer-invariant index-`2`
`AddSubgroup` not of the form `k • ⊤`. -/
theorem exists_invariant_addSubgroup_ne_smul_top_one :
    ∃ I : AddSubgroup ((Fin 1 → ℤ) × (Fin 1 → ℤ)),
      (∀ γ ∈ symplecticQuadStabilizer (stdSymplecticBilin 1) (stdSymplecticNormalFormZero 1),
        ∀ x ∈ I, (γ : ((Fin 1 → ℤ) × (Fin 1 → ℤ)) ≃ₗ[ℤ] _) x ∈ I) ∧
      ∀ k : ℕ, I ≠ k • (⊤ : AddSubgroup ((Fin 1 → ℤ) × (Fin 1 → ℤ))) := by
  let φ : ((Fin 1 → ℤ) × (Fin 1 → ℤ)) →+ ZMod 2 :=
    { toFun := fun u ↦ (u.1 0 : ZMod 2) - (u.2 0 : ZMod 2), map_zero' := by simp,
      map_add' := fun u v ↦ by simp; ring }
  let I : AddSubgroup ((Fin 1 → ℤ) × (Fin 1 → ℤ)) := φ.ker
  have hchar :
      ∀ u, u ∈ I ↔ stdSymplecticMod2 1 u = 0 ∨ stdSymplecticNormalFormZero 1 u = 1 :=
    fun u ↦ by
      simp only [I, AddMonoidHom.mem_ker, φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, sub_eq_zero,
        Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, funext_iff, Fin.forall_fin_one,
        stdSymplecticMod2_fst, stdSymplecticMod2_snd, stdSymplecticNormalFormZero,
        stdQuadraticRefinement_apply, AlgebraicGeometry.mumfordQuadForm_apply,
        AlgebraicGeometry.arfInvariant_apply, AlgebraicGeometry.symplecticPairing2_apply,
        Fin.sum_univ_one, Pi.zero_apply, zero_mul, add_zero]
      rcases zmod2_eq_zero_or_one (u.1 0 : ZMod 2) with ha | ha <;>
        rcases zmod2_eq_zero_or_one (u.2 0 : ZMod 2) with hb | hb <;> simp [ha, hb]
  refine ⟨I, fun γ hγ u hu ↦ (hchar _).mpr ?_, fun k hk ↦ ?_⟩
  · rcases (hchar u).mp hu with h0 | h1
    · exact Or.inl ((stdSymplecticMod2_map_zero_iff γ.1 u).mpr h0)
    · exact Or.inr ((hγ u).trans h1)
  · have hmem : stdSymplecticE 1 0 + stdSymplecticF 1 0 ∈ I := by
      change ((1 : ℤ) : ZMod 2) - ((1 : ℤ) : ZMod 2) = 0; rfl
    rw [hk, AddSubgroup.mem_smul_pointwise_iff_exists] at hmem
    obtain ⟨y, _, hy⟩ := hmem
    have h1 : (k : ℤ) * y.1 0 = 1 := by simpa using congrFun (congrArg Prod.fst hy) 0
    have hk1 : k = 1 := Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp ⟨y.1 0, h1.symm⟩)
    have he : stdSymplecticE 1 0 ∈ I := by rw [hk, hk1, one_smul]; trivial
    simp [I, φ] at he

/-- Non-vacuity positive and negative witnesses: for every `1 ≤ g`,
`(Fin g → ℤ) × (Fin g → ℤ)`
is nontrivial, there exist distinct quadratic refinements with distinct Arf invariants and
distinct stabilizers, and the constant map `1` is not a quadratic refinement. -/
private theorem exists_nontrivial_quadraticRefinement_witnesses {g : ℕ} (hg : 1 ≤ g) :
    Nontrivial ((Fin g → ℤ) × (Fin g → ℤ)) ∧
    (∃ (q₀ q₁ : (Fin g → ℤ) × (Fin g → ℤ) → ZMod 2),
      IsQuadraticRefinement (stdSymplecticBilin g) q₀ ∧
      IsQuadraticRefinement (stdSymplecticBilin g) q₁ ∧ q₀ ≠ q₁ ∧
      stdSymplecticArf g q₀ = 0 ∧ stdSymplecticArf g q₁ = 1 ∧
      symplecticQuadStabilizer (stdSymplecticBilin g) q₀ ≠
        symplecticQuadStabilizer (stdSymplecticBilin g) q₁) ∧
    ¬ IsQuadraticRefinement (stdSymplecticBilin g) (fun _ ↦ 1) := by
  have hnt : Nontrivial ((Fin g → ℤ) × (Fin g → ℤ)) :=
    ⟨⟨stdSymplecticE g ⟨0, hg⟩, 0, fun h ↦ by
      have h0 := congrFun (congrArg Prod.fst h) ⟨0, hg⟩
      simp [stdSymplecticE] at h0⟩⟩
  have hq₀ := isQuadraticRefinement_stdQuadraticRefinement g (0, 0)
  have hq₁ := isQuadraticRefinement_stdQuadraticRefinement g
    (Pi.single ⟨0, hg⟩ 1, Pi.single ⟨0, hg⟩ 1)
  have harf₀ : stdSymplecticArf g (stdSymplecticNormalFormZero g) = 0 := by
    rw [stdSymplecticNormalFormZero, stdSymplecticArf_stdQuadraticRefinement,
      AlgebraicGeometry.arfInvariant_apply]; simp
  have harf₁ : stdSymplecticArf g (stdSymplecticNormalFormOne g hg) = 1 := by
    rw [stdSymplecticNormalFormOne, stdSymplecticArf_stdQuadraticRefinement,
      AlgebraicGeometry.arfInvariant_apply]; simp [Pi.single_apply]
  have hne : stdSymplecticNormalFormZero g ≠ stdSymplecticNormalFormOne g hg := fun h ↦ by
    rw [h] at harf₀; exact zero_ne_one (harf₀.symm.trans harf₁)
  exact ⟨hnt,
    ⟨stdSymplecticNormalFormZero g, stdSymplecticNormalFormOne g hg, hq₀, hq₁, hne,
      harf₀, harf₁, symplecticQuadStabilizer_ne_of_ne g hq₀ hq₁ hne⟩,
    fun h1 ↦ one_ne_zero h1.map_zero⟩
end Witnesses
end LinearMap.BilinForm
end PaperLib
