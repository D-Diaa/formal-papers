module

public import PaperLib.RepresentationTheory.Character.KulshammerGraph.Basic

import TauCeti.RepresentationTheory.CharacterTable.VirtualCharacter
import TauCeti.RepresentationTheory.Induction.FrobeniusReciprocity

/-!
# Push--Pull Projection, Walk Propagation, and Normal-Core Connectedness

This module develops the character-power walk theory and the normal-core connectedness criterion
for the Külshammer graph `PaperLib.Subgroup.kulshammerGraph k H` of a subgroup `H ≤ G` of a
finite group `G`.

Starting from the pointwise unit and multiplication operations on `TauCeti.ClassFunction` and the
push--pull projection identity `Ind_H^G (Res_H^G f) = f * Ind_H^G 1_H`, we prove forward
character-power propagation along walks in `PaperLib.Subgroup.kulshammerGraph k H`, the converse
pairing-to-distance upper bound, the exact characterization of graph distances from the trivial
character vertex `1_H` via powers of the permutation character
`χ_H = PaperLib.Subgroup.indIrreducibleCharacter H 1_H`, and the theorem of Burciu, Kadison, and
Külshammer that `PaperLib.Subgroup.kulshammerGraph k H` is connected if and only if
`H.normalCore = ⊥`.

## Main declarations

* `PaperLib.ClassFunction.one`, `PaperLib.ClassFunction.mul`: pointwise unit and multiplication on
  `TauCeti.ClassFunction k G`, together with algebraic laws and `PaperLib.ClassFunction.pow`
  compatibility (`PaperLib.ClassFunction.pow_zero_eq_one`, `PaperLib.ClassFunction.pow_one`,
  `PaperLib.ClassFunction.pow_succ_eq_pow_mul`, `PaperLib.ClassFunction.pow_succ_eq_mul_pow`,
  `PaperLib.ClassFunction.pow_add`).
* `PaperLib.IrreducibleCharacters.characterPairing_toClassFunction_self`,
  `PaperLib.IrreducibleCharacters.characterPairing_toClassFunction_eq_zero_of_ne`,
  `PaperLib.IrreducibleCharacters.characterPairing_toClassFunction_ne_zero_iff`: row orthonormality
  on `TauCeti.irreducibleCharacters k G`.
* `PaperLib.KulshammerGraph.toClassFunction_trivialIrreducibleCharacter`,
  `PaperLib.KulshammerGraph.nonempty_irreducibleCharacters`,
  `PaperLib.KulshammerGraph.instNonemptyIrreducibleCharacters`: trivial-character class function
  identity and nonemptiness of `TauCeti.irreducibleCharacters k G`.
* `PaperLib.Subgroup.indClassFunction_comap_subtype`,
  `PaperLib.Subgroup.indClassFun_comp_subtype_character`,
  `PaperLib.Subgroup.character_indFDRep_resFDRep`,
  `PaperLib.Subgroup.indClassFunction_comap_indIrreducibleCharacter_trivial`,
  `PaperLib.Subgroup.indClassFunction_comap_mul_pow_indIrreducibleCharacter_trivial`,
  `PaperLib.Subgroup.indClassFunction_comap_pow_indIrreducibleCharacter_trivial`: push--pull
  projection identities for class functions, representation characters, and powers of `χ_H`.
* `PaperLib.Subgroup.indIrreducibleCharacter_trivial_eq_permClassFunction`,
  `PaperLib.Subgroup.character_indFDRep_trivial_eq`: identification of
  `PaperLib.Subgroup.indIrreducibleCharacter H` applied to
  `PaperLib.KulshammerGraph.trivialIrreducibleCharacter k H` with the coset permutation character
  `PaperLib.MulAction.permClassFunction k G (G ⧸ H)` and the character of
  `TauCeti.indFDRep (FDRep.of (Representation.trivial k H k))`.
* `PaperLib.Subgroup.characterPairing_indIrreducibleCharacter_mul_pow_ne_zero_of_walk`,
  `PaperLib.Subgroup.characterPairing_indIrreducibleCharacter_mul_pow_length_ne_zero_of_walk`,
  `PaperLib.Subgroup.characterPairing_pow_indIrreducibleCharacter_ne_zero_of_walk`,
  `PaperLib.Subgroup.characterPairing_pow_length_indIrreducibleCharacter_ne_zero_of_walk`: forward
  walk-power pairing propagation along walks in `PaperLib.Subgroup.kulshammerGraph k H`.
* `PaperLib.Subgroup.reachable_and_dist_le_of_characterPairing_mul_pow_ne_zero`,
  `PaperLib.Subgroup.edist_le_of_characterPairing_mul_pow_ne_zero`,
  `PaperLib.Subgroup.characterPairing_pow_indIrreducibleCharacter_ne_zero_iff_dist_le`,
  `PaperLib.Subgroup.characterPairing_pow_indIrreducibleCharacter_ne_zero_iff_edist_le`,
  `PaperLib.Subgroup.isLeast_characterPairing_pow_ne_zero_dist`,
  `PaperLib.Subgroup.dist_trivial_eq_sInf_characterPairing_pow_ne_zero`: converse
  pairing-to-distance bound and exact character-power characterization of distances from `1_H`.
* `PaperLib.Subgroup.connected_kulshammerGraph_iff_normalCore_eq_bot`: the
  Burciu--Kadison--Külshammer theorem characterizing connectedness of
  `PaperLib.Subgroup.kulshammerGraph k H` by `H.normalCore = ⊥`.
* `PaperLib.MulAction.normalCore_stabilizer_eq_bot`,
  `PaperLib.MulAction.connected_kulshammerGraph_stabilizer`,
  `PaperLib.MulAction.perm_fin_three_stabilizer_kulshammerGraph_connected`: connectedness for point
  stabilizers of faithful transitive group actions and a concrete non-abelian connected witness on
  `Equiv.Perm (Fin 3)`.
-/

public section

universe u v w

namespace PaperLib

/-! ### Section 1: Pointwise Unit, Multiplication, and Irreducible Orthonormality -/

namespace ClassFunction

section Semiring

/-- Constant class function `g ↦ 1` on a group `G` over a semiring `k`. -/
def one (k : Type u) (G : Type v) [Semiring k] [Group G] : TauCeti.ClassFunction k G where
  val := 1
  property := TauCeti.ClassFunction.mem_iff.mpr fun _ _ ↦ rfl

theorem one_def (k : Type u) (G : Type v) [Semiring k] [Group G] : (one k G).1 = 1 := (rfl)

@[simp, grind =]
theorem one_apply (k : Type u) (G : Type v) [Semiring k] [Group G] (g : G) :
    (one k G).1 g = 1 := (rfl)

variable {k : Type u} {G : Type v} [Semiring k] [Group G]

/-- Pointwise product `(f₁ · f₂)(g) = f₁(g) f₂(g)` of two class functions over a semiring `k`. -/
def mul (f₁ f₂ : TauCeti.ClassFunction k G) : TauCeti.ClassFunction k G where
  val := f₁.1 * f₂.1
  property := TauCeti.ClassFunction.mem_iff.mpr fun g h ↦ by
    rw [Pi.mul_apply, Pi.mul_apply, TauCeti.ClassFunction.mem_iff.mp f₁.2 g h,
      TauCeti.ClassFunction.mem_iff.mp f₂.2 g h]

theorem mul_def (f₁ f₂ : TauCeti.ClassFunction k G) : (mul f₁ f₂).1 = f₁.1 * f₂.1 := (rfl)

@[simp, grind =]
theorem mul_apply (f₁ f₂ : TauCeti.ClassFunction k G) (g : G) :
    (mul f₁ f₂).1 g = f₁.1 g * f₂.1 g := (rfl)

/-- Pointwise multiplication of class functions is associative. -/
theorem mul_assoc (f₁ f₂ f₃ : TauCeti.ClassFunction k G) :
    mul (mul f₁ f₂) f₃ = mul f₁ (mul f₂ f₃) :=
  Subtype.ext (funext fun g ↦ _root_.mul_assoc (f₁.1 g) (f₂.1 g) (f₃.1 g))

@[simp] theorem one_mul (f : TauCeti.ClassFunction k G) : mul (one k G) f = f :=
  Subtype.ext (funext fun g ↦ _root_.one_mul (f.1 g))

@[simp] theorem mul_one (f : TauCeti.ClassFunction k G) : mul f (one k G) = f :=
  Subtype.ext (funext fun g ↦ _root_.mul_one (f.1 g))

@[simp] theorem zero_mul (f : TauCeti.ClassFunction k G) : mul 0 f = 0 :=
  Subtype.ext (funext fun _ ↦ by simp)

@[simp] theorem mul_zero (f : TauCeti.ClassFunction k G) : mul f 0 = 0 :=
  Subtype.ext (funext fun _ ↦ by simp)

/-- Left distributivity of `PaperLib.ClassFunction.mul` over addition. -/
theorem mul_add (f g₁ g₂ : TauCeti.ClassFunction k G) : mul f (g₁ + g₂) = mul f g₁ + mul f g₂ :=
  Subtype.ext (funext fun x ↦ _root_.mul_add (f.1 x) (g₁.1 x) (g₂.1 x))

/-- Right distributivity of `PaperLib.ClassFunction.mul` over addition. -/
theorem add_mul (f₁ f₂ g : TauCeti.ClassFunction k G) : mul (f₁ + f₂) g = mul f₁ g + mul f₂ g :=
  Subtype.ext (funext fun x ↦ _root_.add_mul (f₁.1 x) (f₂.1 x) (g.1 x))

@[simp] theorem comap_one {H : Type w} [Group H] (φ : H →* G) :
    TauCeti.ClassFunction.comap φ (one k G) = one k H :=
  Subtype.ext (funext fun _ ↦ by simp)

theorem comap_mul {H : Type w} [Group H] (φ : H →* G) (f₁ f₂ : TauCeti.ClassFunction k G) :
    TauCeti.ClassFunction.comap φ (mul f₁ f₂) =
      mul (TauCeti.ClassFunction.comap φ f₁) (TauCeti.ClassFunction.comap φ f₂) :=
  Subtype.ext (funext fun _ ↦ by simp)

end Semiring

section CommSemiring

variable {k : Type u} {G : Type v} [CommSemiring k] [Group G]

/-- Over a commutative semiring, `PaperLib.ClassFunction.mul` is commutative. -/
theorem mul_comm (f₁ f₂ : TauCeti.ClassFunction k G) : mul f₁ f₂ = mul f₂ f₁ :=
  Subtype.ext (funext fun g ↦ _root_.mul_comm (f₁.1 g) (f₂.1 g))

/-- The zeroth pointwise power of a class function is `PaperLib.ClassFunction.one`. -/
@[simp] theorem pow_zero_eq_one (f : TauCeti.ClassFunction k G) :
    ClassFunction.pow f 0 = one k G :=
  Subtype.ext (funext fun g ↦ by rw [ClassFunction.pow_apply, one_apply, _root_.pow_zero])

/-- The first pointwise power of a class function is the class function itself. -/
@[simp] theorem pow_one (f : TauCeti.ClassFunction k G) : ClassFunction.pow f 1 = f :=
  Subtype.ext (funext fun g ↦ by rw [ClassFunction.pow_apply, _root_.pow_one])

/-- Right-multiplicative recursion `pow f (r + 1) = mul (pow f r) f` for class-function powers. -/
theorem pow_succ_eq_pow_mul (f : TauCeti.ClassFunction k G) (r : ℕ) :
    ClassFunction.pow f (r + 1) = mul (ClassFunction.pow f r) f :=
  Subtype.ext (funext fun g ↦ by
    rw [ClassFunction.pow_apply, mul_apply, ClassFunction.pow_apply, _root_.pow_succ])

/-- Left-multiplicative recursion `pow f (r + 1) = mul f (pow f r)` for class-function powers. -/
theorem pow_succ_eq_mul_pow (f : TauCeti.ClassFunction k G) (r : ℕ) :
    ClassFunction.pow f (r + 1) = mul f (ClassFunction.pow f r) :=
  Subtype.ext (funext fun g ↦ by
    rw [ClassFunction.pow_apply, mul_apply, ClassFunction.pow_apply, _root_.pow_succ'])

/-- Addition law `pow f (a + b) = mul (pow f a) (pow f b)` for class-function powers. -/
theorem pow_add (f : TauCeti.ClassFunction k G) (a b : ℕ) :
    ClassFunction.pow f (a + b) =
      mul (ClassFunction.pow f a) (ClassFunction.pow f b) :=
  Subtype.ext (funext fun g ↦ by
    rw [ClassFunction.pow_apply, mul_apply, ClassFunction.pow_apply, ClassFunction.pow_apply,
      _root_.pow_add])

theorem comap_pow {H : Type w} [Group H] (φ : H →* G) (f : TauCeti.ClassFunction k G) (r : ℕ) :
    TauCeti.ClassFunction.comap φ (ClassFunction.pow f r) =
      ClassFunction.pow (TauCeti.ClassFunction.comap φ f) r :=
  Subtype.ext (funext fun _ ↦ by simp)

end CommSemiring

end ClassFunction

namespace KulshammerGraph

/-- Bundling the trivial irreducible character as a class function yields
`PaperLib.ClassFunction.one`. -/
@[simp]
theorem toClassFunction_trivialIrreducibleCharacter (k : Type u) (G : Type v) [Field k] [Group G] :
    IrreducibleCharacters.toClassFunction (trivialIrreducibleCharacter k G) =
      ClassFunction.one k G :=
  Subtype.ext (funext fun _ ↦ by simp)

/-- The vertex type `TauCeti.irreducibleCharacters k G` is always nonempty, witnessed by
`PaperLib.KulshammerGraph.trivialIrreducibleCharacter k G`. -/
theorem nonempty_irreducibleCharacters (k : Type u) (G : Type v) [Field k] [Group G] :
    Nonempty (TauCeti.irreducibleCharacters k G) :=
  ⟨trivialIrreducibleCharacter k G⟩

/-- Scoped nonemptiness instance for `TauCeti.irreducibleCharacters k G`. -/
scoped instance instNonemptyIrreducibleCharacters (k : Type u) (G : Type v) [Field k] [Group G] :
    Nonempty (TauCeti.irreducibleCharacters k G) :=
  nonempty_irreducibleCharacters k G

end KulshammerGraph

namespace IrreducibleCharacters

section IrreducibleOrthonormality

/-- Over an algebraically closed field of characteristic zero, every irreducible character of a
finite group has unit self-pairing. -/
@[simp]
theorem characterPairing_toClassFunction_self {k : Type u} {G : Type v} [Field k] [IsAlgClosed k]
    [CharZero k] [Group G] [Fintype G] (α : TauCeti.irreducibleCharacters k G) :
    TauCeti.ClassFunction.characterPairing (toClassFunction α) (toClassFunction α) = 1 := by
  let _ : Invertible (Nat.card G : k) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  obtain ⟨i, hi⟩ := TauCeti.exists_irreducibleCharacter_eq k α.2
  have hcf : toClassFunction α =
      TauCeti.ClassFunction.ofCharacter (TauCeti.irreducibleRepresentation k i) :=
    Subtype.ext (funext fun g ↦ by simp [hi])
  rw [hcf, TauCeti.ClassFunction.characterPairing_ofCharacter_self]

/-- Over an algebraically closed field of characteristic zero, distinct irreducible characters of a
finite group are orthogonal under `TauCeti.ClassFunction.characterPairing`. -/
theorem characterPairing_toClassFunction_eq_zero_of_ne {k : Type u} {G : Type v} [Field k]
    [IsAlgClosed k] [CharZero k] [Group G] [Fintype G] {α β : TauCeti.irreducibleCharacters k G}
    (hne : α ≠ β) :
    TauCeti.ClassFunction.characterPairing (toClassFunction α) (toClassFunction β) = 0 := by
  let _ : Invertible (Nat.card G : k) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  obtain ⟨i, hi⟩ := TauCeti.exists_irreducibleCharacter_eq k α.2
  obtain ⟨j, hj⟩ := TauCeti.exists_irreducibleCharacter_eq k β.2
  have hij : i ≠ j := fun h ↦ hne (Subtype.ext (hi.symm.trans (h ▸ hj)))
  have hcf₁ : toClassFunction α =
      TauCeti.ClassFunction.ofCharacter (TauCeti.irreducibleRepresentation k i) :=
    Subtype.ext (funext fun g ↦ by simp [hi])
  have hcf₂ : toClassFunction β =
      TauCeti.ClassFunction.ofCharacter (TauCeti.irreducibleRepresentation k j) :=
    Subtype.ext (funext fun g ↦ by simp [hj])
  rw [hcf₁, hcf₂, TauCeti.characterPairing_ofCharacter_irreducibleRepresentation_orthonormal,
    ite_eq_right hij]

/-- Over an algebraically closed field of characteristic zero, the pairing of two irreducible
characters of a finite group is nonzero if and only if they are equal. -/
@[simp]
theorem characterPairing_toClassFunction_ne_zero_iff {k : Type u} {G : Type v} [Field k]
    [IsAlgClosed k] [CharZero k] [Group G] [Fintype G]
    (α β : TauCeti.irreducibleCharacters k G) :
    TauCeti.ClassFunction.characterPairing (toClassFunction α) (toClassFunction β) ≠ 0 ↔
      α = β := by
  by_cases h : α = β
  · subst h
    simp
  · simp [h, characterPairing_toClassFunction_eq_zero_of_ne h]

end IrreducibleOrthonormality

end IrreducibleCharacters

open scoped KulshammerGraph

/-! ### Section 2: Push--Pull Projection and Permutation Character Identifications -/

namespace Subgroup

section PushPull

/-- **Push--pull projection identity** (`Ind_H^G (Res_H^G f) = f · Ind_H^G 1_H`): for any subgroup
`H ≤ G` of finite index, any semiring `k`, and any class function `f : TauCeti.ClassFunction k G`,
inducing the restriction of `f` to `H` multiplies `f` pointwise by the induced constant-one
function `H.indClassFunction (PaperLib.ClassFunction.one k H)`. -/
theorem indClassFunction_comap_subtype {k : Type u} {G : Type v} [Semiring k] [Group G]
    (H : _root_.Subgroup G) [H.FiniteIndex] (f : TauCeti.ClassFunction k G) :
    H.indClassFunction (TauCeti.ClassFunction.comap H.subtype f) =
      ClassFunction.mul f (H.indClassFunction (ClassFunction.one k H)) := by
  refine Subtype.ext (funext fun g ↦ ?_)
  rw [_root_.Subgroup.indClassFunction_apply, ClassFunction.mul_apply,
    _root_.Subgroup.indClassFunction_apply]
  have hres : (TauCeti.ClassFunction.comap H.subtype f).1 =
      (fun s : H ↦ f.1 s) * (1 : H → k) :=
    funext fun _ ↦ by simp
  rw [hres, _root_.Subgroup.indClassFun_comp_subtype_mul H f.2 1, Pi.mul_apply,
    ClassFunction.one_def]

/-- Over a commutative semiring `k`, iterating the push--pull projection identity on
`f · (Ind_H^G 1_H)^r` produces `f · (Ind_H^G 1_H)^(r + 1)`. -/
theorem indClassFunction_comap_mul_pow_one {k : Type u} {G : Type v} [CommSemiring k] [Group G]
    (H : _root_.Subgroup G) [H.FiniteIndex] (f : TauCeti.ClassFunction k G) (r : ℕ) :
    H.indClassFunction (TauCeti.ClassFunction.comap H.subtype
        (ClassFunction.mul f
          (ClassFunction.pow (H.indClassFunction (ClassFunction.one k H)) r))) =
      ClassFunction.mul f
        (ClassFunction.pow
          (H.indClassFunction (ClassFunction.one k H)) (r + 1)) := by
  rw [indClassFunction_comap_subtype, ClassFunction.mul_assoc,
    ← ClassFunction.pow_succ_eq_pow_mul]

/-- Over a field `k`, `H.indClassFunction (PaperLib.ClassFunction.one k H)` coincides with
`PaperLib.Subgroup.indIrreducibleCharacter H (PaperLib.KulshammerGraph.trivialIrreducibleCharacter k
H)`. -/
theorem indClassFunction_one_eq_indIrreducibleCharacter_trivial {k : Type u} {G : Type v}
    [Field k] [Group G] (H : _root_.Subgroup G) [H.FiniteIndex] :
    H.indClassFunction (ClassFunction.one k H) =
      indIrreducibleCharacter H (KulshammerGraph.trivialIrreducibleCharacter k H) := by
  rw [indIrreducibleCharacter_def, KulshammerGraph.toClassFunction_trivialIrreducibleCharacter]

/-- For any finite-dimensional representation `V : FDRep k G` and finite-index subgroup `H ≤ G`,
inducing the restricted character `s ↦ V.character s` produces `g ↦ V.character g * χ_H(g)`. -/
theorem indClassFun_comp_subtype_character {k : Type u} {G : Type v} [Field k] [Group G]
    (H : _root_.Subgroup G) [H.FiniteIndex] (V : FDRep k G) :
    H.indClassFun (fun s : H ↦ V.character s) =
      fun g ↦ V.character g * H.indClassFun (fun _ : H ↦ (1 : k)) g := by
  have hcf := indClassFunction_comap_subtype H (TauCeti.ClassFunction.ofFDRep V)
  have hres : (TauCeti.ClassFunction.comap H.subtype (TauCeti.ClassFunction.ofFDRep V)).1 =
      fun s : H ↦ V.character s :=
    funext fun _ ↦ by simp
  funext g
  have hg := congrArg (fun φ : TauCeti.ClassFunction k G ↦ φ.1 g) hcf
  rw [_root_.Subgroup.indClassFunction_apply, hres, ClassFunction.mul_apply,
    TauCeti.ClassFunction.ofFDRep_apply, _root_.Subgroup.indClassFunction_apply,
    ClassFunction.one_def] at hg
  exact hg

/-- Push--pull projection identity over a field `k` phrased in terms of the induced trivial
irreducible character
`PaperLib.Subgroup.indIrreducibleCharacter H (PaperLib.KulshammerGraph.trivialIrreducibleCharacter k
H)`. -/
theorem indClassFunction_comap_indIrreducibleCharacter_trivial {k : Type u} {G : Type v}
    [Field k] [Group G] (H : _root_.Subgroup G) [H.FiniteIndex] (f : TauCeti.ClassFunction k G) :
    H.indClassFunction (TauCeti.ClassFunction.comap H.subtype f) =
      ClassFunction.mul f
        (indIrreducibleCharacter H (KulshammerGraph.trivialIrreducibleCharacter k H)) := by
  rw [indClassFunction_comap_subtype, indClassFunction_one_eq_indIrreducibleCharacter_trivial]

/-- For any `V : FDRep k G` and finite-index subgroup `H ≤ G`, the character of the induced
restricted module `TauCeti.indFDRep (H.resFDRep V)` equals `V.character` multiplied pointwise by
`PaperLib.Subgroup.indIrreducibleCharacter H (PaperLib.KulshammerGraph.trivialIrreducibleCharacter k
H)`. -/
theorem character_indFDRep_resFDRep {k : Type u} {G : Type v} [Field k] [Group G]
    (H : _root_.Subgroup G) [H.FiniteIndex] (V : FDRep k G) :
    (TauCeti.indFDRep (k := k) (G := G) (H.resFDRep V)).character =
      fun g ↦ V.character g *
        (indIrreducibleCharacter H (KulshammerGraph.trivialIrreducibleCharacter k H)).1 g := by
  have hcf : TauCeti.ClassFunction.ofFDRep (TauCeti.indFDRep (k := k) (G := G) (H.resFDRep V)) =
      ClassFunction.mul (TauCeti.ClassFunction.ofFDRep V)
        (indIrreducibleCharacter H (KulshammerGraph.trivialIrreducibleCharacter k H)) := by
    rw [← _root_.Subgroup.indClassFunction_ofFDRep, ← _root_.Subgroup.comap_subtype_ofFDRep,
      indClassFunction_comap_indIrreducibleCharacter_trivial]
  funext g
  simpa only [TauCeti.ClassFunction.ofFDRep_apply, ClassFunction.mul_apply] using
    congrArg (fun φ : TauCeti.ClassFunction k G ↦ φ.1 g) hcf

/-- Inductive push--pull step for `f · χ_H^r`, where
`χ_H = PaperLib.Subgroup.indIrreducibleCharacter H` applied to
`PaperLib.KulshammerGraph.trivialIrreducibleCharacter k H`. -/
theorem indClassFunction_comap_mul_pow_indIrreducibleCharacter_trivial {k : Type u} {G : Type v}
    [Field k] [Group G] (H : _root_.Subgroup G) [H.FiniteIndex]
    (f : TauCeti.ClassFunction k G) (r : ℕ) :
    H.indClassFunction (TauCeti.ClassFunction.comap H.subtype
        (ClassFunction.mul f
          (ClassFunction.pow
            (indIrreducibleCharacter H (KulshammerGraph.trivialIrreducibleCharacter k H)) r))) =
      ClassFunction.mul f
        (ClassFunction.pow
          (indIrreducibleCharacter H
            (KulshammerGraph.trivialIrreducibleCharacter k H)) (r + 1)) := by
  rw [← indClassFunction_one_eq_indIrreducibleCharacter_trivial]
  exact indClassFunction_comap_mul_pow_one H f r

/-- Inductive push--pull step for pure powers `χ_H^r` of the permutation character
`χ_H = PaperLib.Subgroup.indIrreducibleCharacter H` applied to
`PaperLib.KulshammerGraph.trivialIrreducibleCharacter k H`. -/
theorem indClassFunction_comap_pow_indIrreducibleCharacter_trivial {k : Type u} {G : Type v}
    [Field k] [Group G] (H : _root_.Subgroup G) [H.FiniteIndex] (r : ℕ) :
    H.indClassFunction (TauCeti.ClassFunction.comap H.subtype
        (ClassFunction.pow
          (indIrreducibleCharacter H (KulshammerGraph.trivialIrreducibleCharacter k H)) r)) =
      ClassFunction.pow
        (indIrreducibleCharacter H (KulshammerGraph.trivialIrreducibleCharacter k H)) (r + 1) := by
  have h := indClassFunction_comap_mul_pow_indIrreducibleCharacter_trivial H
    (ClassFunction.one k G) r
  simpa only [ClassFunction.one_mul] using h

/-- The class function of `TauCeti.indFDRep (FDRep.of (Representation.trivial k H k))` coincides
with `PaperLib.Subgroup.indIrreducibleCharacter H` applied to
`PaperLib.KulshammerGraph.trivialIrreducibleCharacter k H`. -/
theorem character_indFDRep_trivial_eq {k : Type u} {G : Type v} [Field k] [Group G]
    (H : _root_.Subgroup G) [H.FiniteIndex] :
    TauCeti.ClassFunction.ofFDRep
        (TauCeti.indFDRep (k := k) (G := G) (FDRep.of (Representation.trivial k H k))) =
      indIrreducibleCharacter H (KulshammerGraph.trivialIrreducibleCharacter k H) := by
  have htriv : (FDRep.of (Representation.trivial k H k)).character =
      (KulshammerGraph.trivialIrreducibleCharacter k H).1 :=
    funext fun _ ↦ by simp
  refine Subtype.ext (funext fun g ↦ ?_)
  rw [TauCeti.ClassFunction.ofFDRep_apply, indIrreducibleCharacter_apply,
    indClassFun_eq_character_indFDRep H htriv]

/-- The induced trivial irreducible character
`PaperLib.Subgroup.indIrreducibleCharacter H (PaperLib.KulshammerGraph.trivialIrreducibleCharacter k
H)` coincides with the coset permutation character
`PaperLib.MulAction.permClassFunction k G (G ⧸ H)`. -/
theorem indIrreducibleCharacter_trivial_eq_permClassFunction {k : Type u} {G : Type v}
    [Field k] [Group G] (H : _root_.Subgroup G) [H.FiniteIndex] :
    indIrreducibleCharacter H (KulshammerGraph.trivialIrreducibleCharacter k H) =
      PaperLib.MulAction.permClassFunction k G (G ⧸ H) := by
  classical
  let _ : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
  refine Subtype.ext (funext fun g ↦ ?_)
  rw [indIrreducibleCharacter_apply, PaperLib.MulAction.permClassFunction_apply,
    _root_.Subgroup.indClassFun_apply]
  have hfin : Fintype.ofFinite (G ⧸ H) = ‹Fintype (G ⧸ H)› := Subsingleton.elim _ _
  rw [hfin]
  have hiff (t : G ⧸ H) : t.out⁻¹ * g * t.out ∈ H ↔ g • t = t := by
    conv_rhs => rw [← QuotientGroup.out_eq' t]
    change _ ↔ QuotientGroup.mk (g * t.out) = QuotientGroup.mk t.out
    rw [eq_comm, QuotientGroup.eq, mul_assoc]
  have hsum : (∑ t : G ⧸ H,
      if h : t.out⁻¹ * g * t.out ∈ H then
        (KulshammerGraph.trivialIrreducibleCharacter k H).1 ⟨t.out⁻¹ * g * t.out, h⟩
      else 0) =
      ∑ t : G ⧸ H, if g • t = t then (1 : k) else 0 := by
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    by_cases hm : t.out⁻¹ * g * t.out ∈ H
    · have hfix : g • t = t := (hiff t).mp hm
      simp [hm, hfix]
    · have hfix : g • t ≠ t := mt (hiff t).mpr hm
      simp [hm, hfix]
  rw [hsum, Finset.sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Over `ℂ`, the Hermitian inner product of any class function `f` against an induced irreducible
character `PaperLib.Subgroup.indIrreducibleCharacter H β` coincides with
`TauCeti.ClassFunction.characterPairing`. -/
theorem hermitianPairing_indIrreducibleCharacter_right {G : Type v} [Group G] [Fintype G]
    (H : _root_.Subgroup G) (f : TauCeti.ClassFunction ℂ G)
    (β : TauCeti.irreducibleCharacters ℂ H) :
    ClassFunction.hermitianPairing f (indIrreducibleCharacter H β) =
      TauCeti.ClassFunction.characterPairing f (indIrreducibleCharacter H β) := by
  obtain ⟨V₂, -, hchar₂, -⟩ := exists_simple_fdRep_indIrreducibleCharacter H β
  rw [ClassFunction.hermitianPairing_apply, TauCeti.ClassFunction.characterPairing_apply]
  congr 1
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  congr 1
  rw [indIrreducibleCharacter_apply, indIrreducibleCharacter_apply,
    indClassFun_eq_character_indFDRep H hchar₂]
  exact FDRep.conj_char (TauCeti.indFDRep V₂) g

end PushPull

/-! ### Section 3: Private `FDRep` Positivity Engine and Walk Propagation -/

section WalkPropagation

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

section FDRepClosure

variable {k : Type u} {G : Type v} [Field k] [Group G]

private def IsFDRepCharacter (f : TauCeti.ClassFunction k G) : Prop :=
  ∃ V : FDRep k G, f = TauCeti.ClassFunction.ofFDRep V

private lemma isFDRepCharacter_zero : IsFDRepCharacter (0 : TauCeti.ClassFunction k G) := by
  refine ⟨FDRep.of (Representation.trivial k G PUnit.{u + 1}), Subtype.ext (funext fun g ↦ ?_)⟩
  rw [Submodule.coe_zero, Pi.zero_apply, TauCeti.ClassFunction.ofFDRep_apply, FDRep.character_of,
    Representation.char_trivial, Module.finrank_zero_of_subsingleton, Nat.cast_zero]

private lemma isFDRepCharacter_one : IsFDRepCharacter (ClassFunction.one k G) :=
  ⟨FDRep.of (Representation.trivial k G k), Subtype.ext (funext fun _ ↦ by simp)⟩

private lemma IsFDRepCharacter.add {f₁ f₂ : TauCeti.ClassFunction k G}
    (h₁ : IsFDRepCharacter f₁) (h₂ : IsFDRepCharacter f₂) : IsFDRepCharacter (f₁ + f₂) := by
  obtain ⟨V₁, rfl⟩ := h₁; obtain ⟨V₂, rfl⟩ := h₂
  exact ⟨V₁ ⊞ V₂, Subtype.ext (funext fun _ ↦ by simp [FDRep.char_biprod])⟩

private lemma IsFDRepCharacter.nsmul {f : TauCeti.ClassFunction k G}
    (hf : IsFDRepCharacter f) (n : ℕ) : IsFDRepCharacter (n • f) := by
  induction n with
  | zero => rw [zero_smul]; exact isFDRepCharacter_zero
  | succ m ih => rw [succ_nsmul]; exact ih.add hf

private lemma isFDRepCharacter_sum {ι : Type*} (s : Finset ι)
    {f : ι → TauCeti.ClassFunction k G} (hf : ∀ i ∈ s, IsFDRepCharacter (f i)) :
    IsFDRepCharacter (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact isFDRepCharacter_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma IsFDRepCharacter.mul {f₁ f₂ : TauCeti.ClassFunction k G}
    (h₁ : IsFDRepCharacter f₁) (h₂ : IsFDRepCharacter f₂) :
    IsFDRepCharacter (ClassFunction.mul f₁ f₂) := by
  obtain ⟨V₁, rfl⟩ := h₁; obtain ⟨V₂, rfl⟩ := h₂
  exact ⟨V₁ ⊗ V₂, Subtype.ext (funext fun _ ↦ by simp [FDRep.char_tensor])⟩

private lemma IsFDRepCharacter.pow {f : TauCeti.ClassFunction k G}
    (hf : IsFDRepCharacter f) (m : ℕ) : IsFDRepCharacter (ClassFunction.pow f m) := by
  induction m with
  | zero => rw [ClassFunction.pow_zero_eq_one]; exact isFDRepCharacter_one
  | succ r ih => rw [ClassFunction.pow_succ_eq_pow_mul]; exact ih.mul hf

private lemma IsFDRepCharacter.comap (H : _root_.Subgroup G) {f : TauCeti.ClassFunction k G}
    (hf : IsFDRepCharacter f) : IsFDRepCharacter (TauCeti.ClassFunction.comap H.subtype f) := by
  obtain ⟨V, rfl⟩ := hf
  exact ⟨H.resFDRep V, _root_.Subgroup.comap_subtype_ofFDRep H V⟩

private lemma IsFDRepCharacter.ind (H : _root_.Subgroup G) [H.FiniteIndex]
    {f : TauCeti.ClassFunction k H} (hf : IsFDRepCharacter f) :
    IsFDRepCharacter (H.indClassFunction f) := by
  obtain ⟨V, rfl⟩ := hf
  exact ⟨TauCeti.indFDRep (k := k) (G := G) V, _root_.Subgroup.indClassFunction_ofFDRep H V⟩

private lemma isFDRepCharacter_toClassFunction (α : TauCeti.irreducibleCharacters k G) :
    IsFDRepCharacter (IrreducibleCharacters.toClassFunction α) := by
  obtain ⟨V, -, hchar⟩ := IrreducibleCharacters.exists_simple_fdRep α
  exact ⟨V, Subtype.ext (funext fun _ ↦ by simp [hchar])⟩

private lemma isFDRepCharacter_indIrreducibleCharacter (H : _root_.Subgroup G) [H.FiniteIndex]
    (α : TauCeti.irreducibleCharacters k H) :
    IsFDRepCharacter (indIrreducibleCharacter H α) := by
  rw [indIrreducibleCharacter_def]
  exact (isFDRepCharacter_toClassFunction α).ind H

end FDRepClosure

private lemma IsFDRepCharacter.exists_nat_characterPairing {k : Type u} {G : Type v}
    [Field k] [CharZero k] [Group G] [Fintype G]
    {f₁ f₂ : TauCeti.ClassFunction k G} (h₁ : IsFDRepCharacter f₁) (h₂ : IsFDRepCharacter f₂) :
    ∃ n : ℕ, TauCeti.ClassFunction.characterPairing f₁ f₂ = (n : k) := by
  let _ : Invertible (Nat.card G : k) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  obtain ⟨V₁, rfl⟩ := h₁
  obtain ⟨V₂, rfl⟩ := h₂
  exact ⟨Module.finrank k (V₂ ⟶ V₁),
    TauCeti.ClassFunction.characterPairing_ofFDRep_eq_finrank V₁ V₂⟩

private lemma IsFDRepCharacter.characterPairing_add_ne_zero_left {k : Type u} {G : Type v}
    [Field k] [CharZero k] [Group G] [Fintype G]
    {f₁ f₂ g : TauCeti.ClassFunction k G} (h₁ : IsFDRepCharacter f₁) (h₂ : IsFDRepCharacter f₂)
    (hg : IsFDRepCharacter g) (hne : TauCeti.ClassFunction.characterPairing f₁ g ≠ 0) :
    TauCeti.ClassFunction.characterPairing (f₁ + f₂) g ≠ 0 := by
  obtain ⟨a, ha⟩ := h₁.exists_nat_characterPairing hg
  obtain ⟨b, hb⟩ := h₂.exists_nat_characterPairing hg
  have ha_ne : a ≠ 0 := fun h0 ↦ hne (by rw [ha, h0, Nat.cast_zero])
  rw [map_add, LinearMap.add_apply, ha, hb, ← Nat.cast_add, ne_eq, Nat.cast_eq_zero]
  omega

private lemma ofFDRep_eq_sum_finrank_smul_toClassFunction {k : Type u} {G : Type v}
    [Field k] [IsAlgClosed k] [Group G] [Invertible (Nat.card G : k)]
    (V : FDRep k G) :
    TauCeti.ClassFunction.ofFDRep V =
      ∑ i : Fin (Nat.card (ConjClasses G)),
        Module.finrank k
          (Representation.IntertwiningMap V.ρ (TauCeti.irreducibleRepresentation k i)) •
          IrreducibleCharacters.toClassFunction
            (TauCeti.finEquivIrreducibleCharacters k G i) := by
  refine Subtype.ext (funext fun g ↦ ?_)
  have h := congrFun (TauCeti.character_eq_sum_nsmul_irreducibleCharacter V) g
  rw [TauCeti.ClassFunction.ofFDRep_apply, h, Submodule.coe_sum, Finset.sum_apply,
    Finset.sum_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp

private lemma characterPairing_toClassFunction_ofFDRep {k : Type u} {G : Type v}
    [Field k] [IsAlgClosed k] [Group G] [Fintype G] [Invertible (Nat.card G : k)]
    (V : FDRep k G) (i : Fin (Nat.card (ConjClasses G))) :
    TauCeti.ClassFunction.characterPairing
        (IrreducibleCharacters.toClassFunction
          (TauCeti.finEquivIrreducibleCharacters k G i))
        (TauCeti.ClassFunction.ofFDRep V) =
      (Module.finrank k
        (Representation.IntertwiningMap V.ρ (TauCeti.irreducibleRepresentation k i)) : k) := by
  have hcf : IrreducibleCharacters.toClassFunction
      (TauCeti.finEquivIrreducibleCharacters k G i) =
      TauCeti.ClassFunction.ofCharacter (TauCeti.irreducibleRepresentation k i) :=
    Subtype.ext (funext fun _ ↦ by simp)
  rw [hcf, TauCeti.ClassFunction.ofFDRep_eq_ofCharacter,
    TauCeti.ClassFunction.characterPairing_ofCharacter_eq_finrank]

/-- Single-step push--pull and Frobenius reciprocity equivalence: for any genuine representation
character `f` on `G` and `β ∈ Irr_k(H)`, `⟨f · χ_H, Ind_H^G β⟩_G ≠ 0` holds if and only if there
exists `γ ∈ Irr_k(H)` with both `⟨f, Ind_H^G γ⟩_G ≠ 0` and `⟨Ind_H^G γ, Ind_H^G β⟩_G ≠ 0`. -/
private lemma characterPairing_mul_indTrivial_ne_zero_iff {k : Type u} {G : Type v}
    [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Fintype G] (H : _root_.Subgroup G)
    {f : TauCeti.ClassFunction k G} (hf : IsFDRepCharacter f)
    (β : TauCeti.irreducibleCharacters k H) :
    TauCeti.ClassFunction.characterPairing
        (ClassFunction.mul f
          (indIrreducibleCharacter H (KulshammerGraph.trivialIrreducibleCharacter k H)))
        (indIrreducibleCharacter H β) ≠ 0 ↔
      ∃ γ : TauCeti.irreducibleCharacters k H,
        TauCeti.ClassFunction.characterPairing f (indIrreducibleCharacter H γ) ≠ 0 ∧
          TauCeti.ClassFunction.characterPairing
            (indIrreducibleCharacter H γ) (indIrreducibleCharacter H β) ≠ 0 := by
  classical
  have hG : IsUnit (Nat.card G : k) :=
    isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  let _ : Invertible (Nat.card H : k) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  obtain ⟨W, hW⟩ := hf.comap H
  have hexp : TauCeti.ClassFunction.comap H.subtype f =
      ∑ i : Fin (Nat.card (ConjClasses H)),
        Module.finrank k
          (Representation.IntertwiningMap W.ρ (TauCeti.irreducibleRepresentation k i)) •
          IrreducibleCharacters.toClassFunction
            (TauCeti.finEquivIrreducibleCharacters k H i) := by
    rw [hW, ofFDRep_eq_sum_finrank_smul_toClassFunction W]
  have hcoeff (i : Fin (Nat.card (ConjClasses H))) :
      (Module.finrank k
        (Representation.IntertwiningMap W.ρ (TauCeti.irreducibleRepresentation k i)) : k) =
        TauCeti.ClassFunction.characterPairing f
          (indIrreducibleCharacter H (TauCeti.finEquivIrreducibleCharacters k H i)) := by
    calc (Module.finrank k
          (Representation.IntertwiningMap W.ρ (TauCeti.irreducibleRepresentation k i)) : k)
        = TauCeti.ClassFunction.characterPairing
            (IrreducibleCharacters.toClassFunction
              (TauCeti.finEquivIrreducibleCharacters k H i))
            (TauCeti.ClassFunction.comap H.subtype f) := by
          rw [hW, characterPairing_toClassFunction_ofFDRep W i]
      _ = TauCeti.ClassFunction.characterPairing
            (indIrreducibleCharacter H (TauCeti.finEquivIrreducibleCharacters k H i)) f := by
          rw [indIrreducibleCharacter_def, TauCeti.characterPairing_ind hG]
      _ = TauCeti.ClassFunction.characterPairing f
            (indIrreducibleCharacter H (TauCeti.finEquivIrreducibleCharacters k H i)) :=
          TauCeti.ClassFunction.characterPairing_symm _ _
  let c : Fin (Nat.card (ConjClasses H)) → ℕ := fun i ↦
    Module.finrank k (Representation.IntertwiningMap W.ρ (TauCeti.irreducibleRepresentation k i))
  have hn_exists (i : Fin (Nat.card (ConjClasses H))) :
      ∃ n : ℕ, TauCeti.ClassFunction.characterPairing
        (indIrreducibleCharacter H (TauCeti.finEquivIrreducibleCharacters k H i))
        (indIrreducibleCharacter H β) = (n : k) :=
    (isFDRepCharacter_indIrreducibleCharacter H _).exists_nat_characterPairing
      (isFDRepCharacter_indIrreducibleCharacter H β)
  let n : Fin (Nat.card (ConjClasses H)) → ℕ := fun i ↦ (hn_exists i).choose
  have hn_spec (i : Fin (Nat.card (ConjClasses H))) :
      TauCeti.ClassFunction.characterPairing
        (indIrreducibleCharacter H (TauCeti.finEquivIrreducibleCharacters k H i))
        (indIrreducibleCharacter H β) = (n i : k) :=
    (hn_exists i).choose_spec
  have hsum : TauCeti.ClassFunction.characterPairing
      (ClassFunction.mul f
        (indIrreducibleCharacter H (KulshammerGraph.trivialIrreducibleCharacter k H)))
      (indIrreducibleCharacter H β) = ((∑ i, c i * n i : ℕ) : k) := by
    rw [← indClassFunction_comap_indIrreducibleCharacter_trivial, hexp, map_sum, map_sum,
      LinearMap.sum_apply, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_nsmul, map_nsmul, LinearMap.smul_apply, ← indIrreducibleCharacter_def, hn_spec,
      nsmul_eq_mul, Nat.cast_mul]
  rw [hsum, ne_eq, Nat.cast_eq_zero, Finset.sum_eq_zero_iff]
  push Not
  constructor
  · rintro ⟨i, _, hi⟩
    rw [mul_ne_zero_iff] at hi
    refine ⟨TauCeti.finEquivIrreducibleCharacters k H i, ?_, ?_⟩
    · rw [← hcoeff i, ne_eq, Nat.cast_eq_zero]
      exact hi.1
    · rw [hn_spec i, ne_eq, Nat.cast_eq_zero]
      exact hi.2
  · rintro ⟨γ, hγ₁, hγ₂⟩
    let i := (TauCeti.finEquivIrreducibleCharacters k H).symm γ
    have hγi : TauCeti.finEquivIrreducibleCharacters k H i = γ :=
      (TauCeti.finEquivIrreducibleCharacters k H).apply_symm_apply γ
    refine ⟨i, Finset.mem_univ i, mul_ne_zero ?_ ?_⟩
    · intro hc0
      apply hγ₁
      rw [← hγi, ← hcoeff i]
      exact Nat.cast_eq_zero.mpr hc0
    · intro hn0
      apply hγ₂
      rw [← hγi, hn_spec i, hn0, Nat.cast_zero]

/-- **Walk-power pairing propagation** (`1 ≤ r ≤ w.length`): along any walk `w` of length at least
`1` from `α₀` to `β` in `PaperLib.Subgroup.kulshammerGraph k H` over an algebraically closed field
`k` of characteristic zero, the character pairing of `(Ind_H^G α₀) · χ_H^(r - 1)` with
`Ind_H^G (w.getVert r)` is nonzero for every `1 ≤ r ≤ w.length`. -/
theorem characterPairing_indIrreducibleCharacter_mul_pow_ne_zero_of_walk {k : Type u} {G : Type v}
    [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Fintype G] (H : _root_.Subgroup G)
    {α₀ β : TauCeti.irreducibleCharacters k H} (w : (kulshammerGraph k H).Walk α₀ β)
    {r : ℕ} (hr₁ : 1 ≤ r) (hr₂ : r ≤ w.length) :
    TauCeti.ClassFunction.characterPairing
      (ClassFunction.mul (indIrreducibleCharacter H α₀)
        (ClassFunction.pow
          (indIrreducibleCharacter H (KulshammerGraph.trivialIrreducibleCharacter k H)) (r - 1)))
      (indIrreducibleCharacter H (w.getVert r)) ≠ 0 := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : r ≠ 0)
  rw [Nat.add_sub_cancel]
  induction s with
  | zero =>
    rw [ClassFunction.pow_zero_eq_one, ClassFunction.mul_one]
    have hadj : (kulshammerGraph k H).Adj (w.getVert 0) (w.getVert 1) :=
      w.adj_getVert_succ (by omega)
    rw [SimpleGraph.Walk.getVert_zero] at hadj
    exact ((kulshammerGraph_adj_iff_characterPairing H α₀ (w.getVert 1)).mp hadj).2
  | succ s ih =>
    have hs_lt : s + 1 < w.length := by omega
    have hadj : (kulshammerGraph k H).Adj (w.getVert (s + 1)) (w.getVert (s + 2)) :=
      w.adj_getVert_succ hs_lt
    have hpair_step :=
      ((kulshammerGraph_adj_iff_characterPairing H _ _).mp hadj).2
    have hprev := ih (by omega) (by omega)
    rw [ClassFunction.pow_succ_eq_pow_mul, ← ClassFunction.mul_assoc]
    exact (characterPairing_mul_indTrivial_ne_zero_iff H
      ((isFDRepCharacter_indIrreducibleCharacter H α₀).mul
        ((isFDRepCharacter_indIrreducibleCharacter H _).pow s))
      (w.getVert (s + 2))).mpr ⟨w.getVert (s + 1), hprev, hpair_step⟩

/-- Endpoint specialization of walk-power pairing propagation: for any walk `w` of positive length
from `α₀` to `β` in `PaperLib.Subgroup.kulshammerGraph k H`, the pairing of
`(Ind_H^G α₀) · χ_H^(w.length - 1)` with `Ind_H^G β` is nonzero. -/
theorem characterPairing_indIrreducibleCharacter_mul_pow_length_ne_zero_of_walk {k : Type u}
    {G : Type v} [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Fintype G]
    (H : _root_.Subgroup G) {α₀ β : TauCeti.irreducibleCharacters k H}
    (w : (kulshammerGraph k H).Walk α₀ β) (hw : 1 ≤ w.length) :
    TauCeti.ClassFunction.characterPairing
      (ClassFunction.mul (indIrreducibleCharacter H α₀)
        (ClassFunction.pow
          (indIrreducibleCharacter H
            (KulshammerGraph.trivialIrreducibleCharacter k H)) (w.length - 1)))
      (indIrreducibleCharacter H β) ≠ 0 := by
  have h := characterPairing_indIrreducibleCharacter_mul_pow_ne_zero_of_walk H w hw le_rfl
  rwa [SimpleGraph.Walk.getVert_length] at h

/-- **Walk-power pairing propagation from `1_H`** (`0 ≤ r ≤ w.length`): for any walk `w` in
`PaperLib.Subgroup.kulshammerGraph k H` starting at
`PaperLib.KulshammerGraph.trivialIrreducibleCharacter k H` and any `r ≤ w.length`,
the pairing of `χ_H^r` with `Ind_H^G (w.getVert r)` is nonzero. -/
theorem characterPairing_pow_indIrreducibleCharacter_ne_zero_of_walk {k : Type u} {G : Type v}
    [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Fintype G] (H : _root_.Subgroup G)
    {β : TauCeti.irreducibleCharacters k H}
    (w : (kulshammerGraph k H).Walk (KulshammerGraph.trivialIrreducibleCharacter k H) β)
    {r : ℕ} (hr : r ≤ w.length) :
    TauCeti.ClassFunction.characterPairing
      (ClassFunction.pow
        (indIrreducibleCharacter H (KulshammerGraph.trivialIrreducibleCharacter k H)) r)
      (indIrreducibleCharacter H (w.getVert r)) ≠ 0 := by
  rcases r.eq_zero_or_pos with rfl | hr_pos
  · classical
    have hG : IsUnit (Nat.card G : k) :=
      isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
    rw [SimpleGraph.Walk.getVert_zero, ClassFunction.pow_zero_eq_one,
      TauCeti.ClassFunction.characterPairing_symm, indIrreducibleCharacter_def,
      TauCeti.characterPairing_ind hG, ClassFunction.comap_one,
      ← KulshammerGraph.toClassFunction_trivialIrreducibleCharacter,
      IrreducibleCharacters.characterPairing_toClassFunction_self]
    exact one_ne_zero
  · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hr_pos.ne'
    have h := characterPairing_indIrreducibleCharacter_mul_pow_ne_zero_of_walk H w
      (by omega : 1 ≤ s + 1) hr
    simpa only [Nat.add_sub_cancel, ← ClassFunction.pow_succ_eq_mul_pow] using h

/-- Endpoint walk-power pairing propagation from `1_H`: for every walk `w` from
`PaperLib.KulshammerGraph.trivialIrreducibleCharacter k H` to `β` in
`PaperLib.Subgroup.kulshammerGraph k H` (including length `0`),
the pairing of `χ_H^w.length` with `Ind_H^G β` is nonzero. -/
theorem characterPairing_pow_length_indIrreducibleCharacter_ne_zero_of_walk {k : Type u}
    {G : Type v} [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Fintype G]
    (H : _root_.Subgroup G) {β : TauCeti.irreducibleCharacters k H}
    (w : (kulshammerGraph k H).Walk (KulshammerGraph.trivialIrreducibleCharacter k H) β) :
    TauCeti.ClassFunction.characterPairing
      (ClassFunction.pow
        (indIrreducibleCharacter H (KulshammerGraph.trivialIrreducibleCharacter k H)) w.length)
      (indIrreducibleCharacter H β) ≠ 0 := by
  have h := characterPairing_pow_indIrreducibleCharacter_ne_zero_of_walk H w le_rfl
  rwa [SimpleGraph.Walk.getVert_length] at h

end WalkPropagation

/-! ### Section 4: Converse Pairing-to-Distance Bound and Exact Distance Formula -/

section DistanceCharacterization

/-- **General converse pairing-to-distance bound**: over an algebraically closed field `k` of
characteristic zero, if `⟨(Ind_H^G α) · χ_H^m, Ind_H^G β⟩_G ≠ 0`, then `β` is reachable from `α`
in `PaperLib.Subgroup.kulshammerGraph k H` and `(kulshammerGraph k H).dist α β ≤ m + 1`. -/
theorem reachable_and_dist_le_of_characterPairing_mul_pow_ne_zero {k : Type u} {G : Type v}
    [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Fintype G] (H : _root_.Subgroup G)
    {α β : TauCeti.irreducibleCharacters k H} {m : ℕ}
    (hpair : TauCeti.ClassFunction.characterPairing
      (ClassFunction.mul (indIrreducibleCharacter H α)
        (ClassFunction.pow
          (indIrreducibleCharacter H (KulshammerGraph.trivialIrreducibleCharacter k H)) m))
      (indIrreducibleCharacter H β) ≠ 0) :
    (kulshammerGraph k H).Reachable α β ∧ (kulshammerGraph k H).dist α β ≤ m + 1 := by
  induction m generalizing β with
  | zero =>
    rw [ClassFunction.pow_zero_eq_one, ClassFunction.mul_one] at hpair
    by_cases hαβ : α = β
    · subst hαβ
      exact ⟨SimpleGraph.Reachable.refl α, by simp⟩
    · have hadj : (kulshammerGraph k H).Adj α β :=
        (kulshammerGraph_adj_iff_characterPairing H α β).mpr ⟨hαβ, hpair⟩
      exact ⟨hadj.reachable, (SimpleGraph.dist_eq_one_iff_adj.mpr hadj).le⟩
  | succ m ih =>
    rw [ClassFunction.pow_succ_eq_pow_mul, ← ClassFunction.mul_assoc] at hpair
    obtain ⟨γ, hγ₁, hγ₂⟩ := (characterPairing_mul_indTrivial_ne_zero_iff H
      ((isFDRepCharacter_indIrreducibleCharacter H α).mul
        ((isFDRepCharacter_indIrreducibleCharacter H _).pow m)) β).mp hpair
    obtain ⟨hreach_αγ, hdist_αγ⟩ := ih hγ₁
    by_cases hγβ : γ = β
    · subst hγβ
      exact ⟨hreach_αγ, by omega⟩
    · have hadj : (kulshammerGraph k H).Adj γ β :=
        (kulshammerGraph_adj_iff_characterPairing H γ β).mpr ⟨hγβ, hγ₂⟩
      refine ⟨hreach_αγ.trans hadj.reachable, ?_⟩
      have htri := hreach_αγ.dist_triangle_left β
      have hd₁ : (kulshammerGraph k H).dist γ β = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj
      omega

/-- Extended-distance formulation of the converse pairing-to-distance bound: if
`⟨(Ind_H^G α) · χ_H^m, Ind_H^G β⟩_G ≠ 0`, then `(kulshammerGraph k H).edist α β ≤ m + 1`. -/
theorem edist_le_of_characterPairing_mul_pow_ne_zero {k : Type u} {G : Type v}
    [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Fintype G] (H : _root_.Subgroup G)
    {α β : TauCeti.irreducibleCharacters k H} {m : ℕ}
    (hpair : TauCeti.ClassFunction.characterPairing
      (ClassFunction.mul (indIrreducibleCharacter H α)
        (ClassFunction.pow
          (indIrreducibleCharacter H (KulshammerGraph.trivialIrreducibleCharacter k H)) m))
      (indIrreducibleCharacter H β) ≠ 0) :
    (kulshammerGraph k H).edist α β ≤ (m + 1 : ℕ∞) := by
  obtain ⟨hreach, hdist⟩ := reachable_and_dist_le_of_characterPairing_mul_pow_ne_zero H hpair
  rw [← hreach.coe_dist_eq_edist]
  exact_mod_cast hdist

/-- Splitting of the permutation character `χ_H = 1_G + ψ_Q` for a genuine representation character
`ψ_Q` over an algebraically closed field of characteristic zero. -/
private lemma exists_isFDRepCharacter_indTrivial_eq_one_add {k : Type u} {G : Type v}
    [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Finite G] (H : _root_.Subgroup G) :
    ∃ ψ : TauCeti.ClassFunction k G,
      IsFDRepCharacter ψ ∧
        indIrreducibleCharacter H (KulshammerGraph.trivialIrreducibleCharacter k H) =
          ClassFunction.one k G + ψ := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  have hG : IsUnit (Nat.card G : k) :=
    isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  let _ : Invertible (Nat.card G : k) := hG.invertible
  let P : FDRep k G := TauCeti.indFDRep (k := k) (G := G) (FDRep.of (Representation.trivial k H k))
  have hP_cf : TauCeti.ClassFunction.ofFDRep P =
      indIrreducibleCharacter H (KulshammerGraph.trivialIrreducibleCharacter k H) :=
    character_indFDRep_trivial_eq H
  obtain ⟨i₀, hi₀⟩ := TauCeti.exists_irreducibleCharacter_eq_one k G
  let m : Fin (Nat.card (ConjClasses G)) → ℕ := fun i ↦
    Module.finrank k (Representation.IntertwiningMap P.ρ (TauCeti.irreducibleRepresentation k i))
  have hm₀ : m i₀ = 1 := by
    have hcast : (m i₀ : k) = 1 := by
      have hcf_i₀ : TauCeti.ClassFunction.ofCharacter (TauCeti.irreducibleRepresentation k i₀) =
          ClassFunction.one k G :=
        Subtype.ext (funext fun g ↦ by
          rw [TauCeti.ClassFunction.ofCharacter_apply, TauCeti.character_irreducibleRepresentation,
            hi₀, ClassFunction.one_apply])
      calc (m i₀ : k)
          = TauCeti.ClassFunction.characterPairing
              (TauCeti.ClassFunction.ofCharacter (TauCeti.irreducibleRepresentation k i₀))
              (TauCeti.ClassFunction.ofFDRep P) := by
            rw [TauCeti.ClassFunction.ofFDRep_eq_ofCharacter,
              TauCeti.ClassFunction.characterPairing_ofCharacter_eq_finrank]
        _ = TauCeti.ClassFunction.characterPairing
              (indIrreducibleCharacter H (KulshammerGraph.trivialIrreducibleCharacter k H))
              (ClassFunction.one k G) := by
            rw [hcf_i₀, hP_cf, TauCeti.ClassFunction.characterPairing_symm]
        _ = TauCeti.ClassFunction.characterPairing
              (IrreducibleCharacters.toClassFunction
                (KulshammerGraph.trivialIrreducibleCharacter k H))
              (IrreducibleCharacters.toClassFunction
                (KulshammerGraph.trivialIrreducibleCharacter k H)) := by
            rw [indIrreducibleCharacter_def, TauCeti.characterPairing_ind hG,
              ClassFunction.comap_one,
              ← KulshammerGraph.toClassFunction_trivialIrreducibleCharacter]
        _ = 1 := IrreducibleCharacters.characterPairing_toClassFunction_self _
    exact Nat.cast_eq_one.mp hcast
  let ψ_term : Fin (Nat.card (ConjClasses G)) → TauCeti.ClassFunction k G := fun i ↦
    m i • IrreducibleCharacters.toClassFunction
      (TauCeti.finEquivIrreducibleCharacters k G i)
  refine ⟨∑ i ∈ Finset.univ.erase i₀, ψ_term i,
    isFDRepCharacter_sum _ fun i _ ↦ (isFDRepCharacter_toClassFunction _).nsmul (m i), ?_⟩
  have hexp : indIrreducibleCharacter H (KulshammerGraph.trivialIrreducibleCharacter k H) =
      ∑ i : Fin (Nat.card (ConjClasses G)), ψ_term i := by
    dsimp only [ψ_term, m]
    rw [← hP_cf, ofFDRep_eq_sum_finrank_smul_toClassFunction P]
  have hterm₀ : ψ_term i₀ = ClassFunction.one k G := by
    dsimp only [ψ_term]
    rw [hm₀, one_smul]
    exact Subtype.ext (funext fun g ↦ by simp [hi₀])
  rw [hexp, ← Finset.add_sum_erase Finset.univ ψ_term (Finset.mem_univ i₀), hterm₀]

private lemma characterPairing_pow_indTrivial_mono {k : Type u} {G : Type v}
    [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Fintype G] (H : _root_.Subgroup G)
    {β : TauCeti.irreducibleCharacters k H} {r m : ℕ} (hrm : r ≤ m)
    (hr : TauCeti.ClassFunction.characterPairing
      (ClassFunction.pow
        (indIrreducibleCharacter H (KulshammerGraph.trivialIrreducibleCharacter k H)) r)
      (indIrreducibleCharacter H β) ≠ 0) :
    TauCeti.ClassFunction.characterPairing
      (ClassFunction.pow
        (indIrreducibleCharacter H (KulshammerGraph.trivialIrreducibleCharacter k H)) m)
      (indIrreducibleCharacter H β) ≠ 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hrm
  obtain ⟨ψ, hψ, hsplit⟩ := exists_isFDRepCharacter_indTrivial_eq_one_add (k := k) H
  let χ_H := indIrreducibleCharacter H (KulshammerGraph.trivialIrreducibleCharacter k H)
  induction d with
  | zero => simpa using hr
  | succ d ih =>
    have hd := ih (Nat.le_add_right r d)
    have hstep : ClassFunction.pow χ_H (r + d + 1) =
        ClassFunction.pow χ_H (r + d) +
          ClassFunction.mul (ClassFunction.pow χ_H (r + d)) ψ := by
      calc ClassFunction.pow χ_H (r + d + 1)
          = ClassFunction.mul (ClassFunction.pow χ_H (r + d)) χ_H :=
            ClassFunction.pow_succ_eq_pow_mul _ _
        _ = ClassFunction.mul (ClassFunction.pow χ_H (r + d))
              (ClassFunction.one k G + ψ) := by rw [← hsplit]
        _ = ClassFunction.pow χ_H (r + d) +
              ClassFunction.mul (ClassFunction.pow χ_H (r + d)) ψ := by
            rw [ClassFunction.mul_add, ClassFunction.mul_one]
    change TauCeti.ClassFunction.characterPairing
      (ClassFunction.pow χ_H (r + (d + 1))) (indIrreducibleCharacter H β) ≠ 0
    rw [← add_assoc, hstep]
    exact ((isFDRepCharacter_indIrreducibleCharacter H _).pow
        (r + d)).characterPairing_add_ne_zero_left
      (((isFDRepCharacter_indIrreducibleCharacter H _).pow (r + d)).mul hψ)
      (isFDRepCharacter_indIrreducibleCharacter H β) hd

/-- **Exact character-power characterization of distance from `1_H`**: over an algebraically closed
field `k` of characteristic zero, `⟨χ_H^m, Ind_H^G β⟩_G ≠ 0` holds if and only if `β` is reachable
from `1_H` in `PaperLib.Subgroup.kulshammerGraph k H` and `(kulshammerGraph k H).dist 1_H β ≤ m`.
-/
theorem characterPairing_pow_indIrreducibleCharacter_ne_zero_iff_dist_le {k : Type u} {G : Type v}
    [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Fintype G] (H : _root_.Subgroup G)
    (β : TauCeti.irreducibleCharacters k H) (m : ℕ) :
    TauCeti.ClassFunction.characterPairing
        (ClassFunction.pow
          (indIrreducibleCharacter H (KulshammerGraph.trivialIrreducibleCharacter k H)) m)
        (indIrreducibleCharacter H β) ≠ 0 ↔
      (kulshammerGraph k H).Reachable (KulshammerGraph.trivialIrreducibleCharacter k H) β ∧
        (kulshammerGraph k H).dist (KulshammerGraph.trivialIrreducibleCharacter k H) β ≤ m := by
  constructor
  · intro hpair
    rcases m.eq_zero_or_pos with rfl | hm_pos
    · classical
      have hG : IsUnit (Nat.card G : k) :=
        isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
      rw [ClassFunction.pow_zero_eq_one, TauCeti.ClassFunction.characterPairing_symm,
        indIrreducibleCharacter_def, TauCeti.characterPairing_ind hG,
        ClassFunction.comap_one,
        ← KulshammerGraph.toClassFunction_trivialIrreducibleCharacter,
        IrreducibleCharacters.characterPairing_toClassFunction_ne_zero_iff] at hpair
      subst hpair
      exact ⟨SimpleGraph.Reachable.refl _, by simp⟩
    · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hm_pos.ne'
      rw [ClassFunction.pow_succ_eq_mul_pow] at hpair
      exact reachable_and_dist_le_of_characterPairing_mul_pow_ne_zero H hpair
  · rintro ⟨hreach, hdist⟩
    obtain ⟨w, hw⟩ := hreach.exists_walk_length_eq_dist
    have hw_pair := characterPairing_pow_length_indIrreducibleCharacter_ne_zero_of_walk H w
    rw [hw] at hw_pair
    exact characterPairing_pow_indTrivial_mono H hdist hw_pair

/-- Extended-distance formulation of the character-power characterization from `1_H`:
`⟨χ_H^m, Ind_H^G β⟩_G ≠ 0` holds if and only if `(kulshammerGraph k H).edist 1_H β ≤ m`. -/
theorem characterPairing_pow_indIrreducibleCharacter_ne_zero_iff_edist_le {k : Type u} {G : Type v}
    [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Fintype G] (H : _root_.Subgroup G)
    (β : TauCeti.irreducibleCharacters k H) (m : ℕ) :
    TauCeti.ClassFunction.characterPairing
        (ClassFunction.pow
          (indIrreducibleCharacter H (KulshammerGraph.trivialIrreducibleCharacter k H)) m)
        (indIrreducibleCharacter H β) ≠ 0 ↔
      (kulshammerGraph k H).edist (KulshammerGraph.trivialIrreducibleCharacter k H) β ≤ m := by
  rw [characterPairing_pow_indIrreducibleCharacter_ne_zero_iff_dist_le]
  constructor
  · rintro ⟨hreach, hdist⟩
    rw [← hreach.coe_dist_eq_edist]
    exact_mod_cast hdist
  · intro hedist
    have hne_top :
        (kulshammerGraph k H).edist (KulshammerGraph.trivialIrreducibleCharacter k H) β ≠ ⊤ :=
      ne_top_of_le_ne_top (ENat.natCast_ne_top m) hedist
    have hreach :
        (kulshammerGraph k H).Reachable (KulshammerGraph.trivialIrreducibleCharacter k H) β :=
      SimpleGraph.reachable_of_edist_ne_top hne_top
    refine ⟨hreach, ?_⟩
    rw [← hreach.coe_dist_eq_edist] at hedist
    exact_mod_cast hedist

/-- Whenever `β` is reachable from `1_H` in `PaperLib.Subgroup.kulshammerGraph k H`, the graph
distance `(kulshammerGraph k H).dist 1_H β` is the least exponent `m : ℕ` such that
`⟨χ_H^m, Ind_H^G β⟩_G ≠ 0`. -/
theorem isLeast_characterPairing_pow_ne_zero_dist {k : Type u} {G : Type v}
    [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Fintype G] (H : _root_.Subgroup G)
    {β : TauCeti.irreducibleCharacters k H}
    (hβ : (kulshammerGraph k H).Reachable (KulshammerGraph.trivialIrreducibleCharacter k H) β) :
    IsLeast {m : ℕ | TauCeti.ClassFunction.characterPairing
        (ClassFunction.pow
          (indIrreducibleCharacter H (KulshammerGraph.trivialIrreducibleCharacter k H)) m)
        (indIrreducibleCharacter H β) ≠ 0}
      ((kulshammerGraph k H).dist (KulshammerGraph.trivialIrreducibleCharacter k H) β) := by
  refine ⟨?_, fun m hm ↦ ?_⟩
  · rw [Set.mem_ofPred_eq, characterPairing_pow_indIrreducibleCharacter_ne_zero_iff_dist_le]
    exact ⟨hβ, le_rfl⟩
  · rw [Set.mem_ofPred_eq, characterPairing_pow_indIrreducibleCharacter_ne_zero_iff_dist_le] at hm
    exact hm.2

/-- Infimum distance formula from `1_H`: whenever `β` is reachable from `1_H` in
`PaperLib.Subgroup.kulshammerGraph k H`,
`(kulshammerGraph k H).dist 1_H β = sInf {m : ℕ | ⟨χ_H^m, Ind_H^G β⟩_G ≠ 0}`. -/
theorem dist_trivial_eq_sInf_characterPairing_pow_ne_zero {k : Type u} {G : Type v}
    [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Fintype G] (H : _root_.Subgroup G)
    {β : TauCeti.irreducibleCharacters k H}
    (hβ : (kulshammerGraph k H).Reachable (KulshammerGraph.trivialIrreducibleCharacter k H) β) :
    (kulshammerGraph k H).dist (KulshammerGraph.trivialIrreducibleCharacter k H) β =
      sInf {m : ℕ | TauCeti.ClassFunction.characterPairing
        (ClassFunction.pow
          (indIrreducibleCharacter H (KulshammerGraph.trivialIrreducibleCharacter k H)) m)
        (indIrreducibleCharacter H β) ≠ 0} :=
  (isLeast_characterPairing_pow_ne_zero_dist H hβ).csInf_eq.symm

end DistanceCharacterization

/-! ### Section 5: Burciu--Kadison--Külshammer Normal-Core Connectedness Theorem -/

section NormalCoreConnectedness

private lemma nontrivial_irreducibleCharacters {k : Type u} {N : Type v} [Field k] [IsAlgClosed k]
    [CharZero k] [Group N] [Finite N] (hN : Nontrivial N) :
    Nontrivial (TauCeti.irreducibleCharacters k N) := by
  let _ : Invertible (Nat.card N : k) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  obtain ⟨x, hx⟩ := @exists_ne N hN 1
  have hconj : ConjClasses.mk x ≠ ConjClasses.mk (1 : N) := by
    intro heq
    obtain ⟨c, hc⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp heq)
    have hx1 : x = 1 := by
      calc x = c⁻¹ * (c * x * c⁻¹) * c := by group
        _ = 1 := by rw [hc]; group
    exact hx hx1
  have _ : Nontrivial (ConjClasses N) := ⟨⟨ConjClasses.mk x, ConjClasses.mk 1, hconj⟩⟩
  exact Finite.one_lt_card_iff_nontrivial.mp
    (by rw [TauCeti.card_irreducibleCharacters k N]; exact Finite.one_lt_card)

private lemma indIrreducibleCharacter_apply_one_ne_zero {k : Type u} {G : Type v}
    [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Finite G] (H : _root_.Subgroup G)
    (α : TauCeti.irreducibleCharacters k H) :
    (indIrreducibleCharacter H α).1 1 ≠ 0 := by
  classical
  let _ : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
  let _ : Invertible (Nat.card H : k) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  obtain ⟨i, hi⟩ := TauCeti.exists_irreducibleCharacter_eq k α.2
  have hα1 : α.1 1 = (TauCeti.characterDegree k i : k) := by
    rw [← hi, TauCeti.irreducibleCharacter_one]
  rw [indIrreducibleCharacter_apply, _root_.Subgroup.indClassFun_apply]
  have hfin : Fintype.ofFinite (G ⧸ H) = ‹Fintype (G ⧸ H)› := Subsingleton.elim _ _
  rw [hfin]
  have hsum : (∑ t : G ⧸ H,
      if h : t.out⁻¹ * (1 : G) * t.out ∈ H then α.1 ⟨t.out⁻¹ * 1 * t.out, h⟩ else 0) =
      ∑ _ : G ⧸ H, (TauCeti.characterDegree k i : k) := by
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hm : t.out⁻¹ * (1 : G) * t.out ∈ H := by simp [H.one_mem]
    rw [dite_eq_left hm]
    have h1 : (⟨t.out⁻¹ * (1 : G) * t.out, hm⟩ : H) = 1 := Subtype.ext (by simp)
    rw [h1, hα1]
  rw [hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.cast_mul, ne_eq,
    Nat.cast_eq_zero]
  exact mul_ne_zero Fintype.card_ne_zero (TauCeti.characterDegree_pos k i).ne'

private lemma comap_normalCore_pow_indTrivial {k : Type u} {G : Type v}
    [Field k] [Group G] [Finite G] (H : _root_.Subgroup G) (m : ℕ) :
    TauCeti.ClassFunction.comap (H.normalCore.subgroupOf H).subtype
        (TauCeti.ClassFunction.comap H.subtype
          (ClassFunction.pow
            (indIrreducibleCharacter H (KulshammerGraph.trivialIrreducibleCharacter k H)) m)) =
      ((H.index ^ m : ℕ) : k) •
        IrreducibleCharacters.toClassFunction
          (KulshammerGraph.trivialIrreducibleCharacter k (H.normalCore.subgroupOf H)) := by
  refine Subtype.ext (funext fun s ↦ ?_)
  let g : G := ((s : H) : G)
  have hs_core : g ∈ H.normalCore := _root_.Subgroup.mem_subgroupOf.mp s.2
  have hfix_all : ∀ q : G ⧸ H, g • q = q := fun q ↦ by
    rw [_root_.Subgroup.normalCore_eq_ker, MonoidHom.mem_ker] at hs_core
    exact Equiv.Perm.ext_iff.mp hs_core q
  have hχs : (indIrreducibleCharacter H (KulshammerGraph.trivialIrreducibleCharacter k H)).1 g =
      (H.index : k) := by
    rw [indIrreducibleCharacter_trivial_eq_permClassFunction,
      PaperLib.MulAction.permClassFunction_apply]
    have heq : Nat.card {q : G ⧸ H // g • q = q} = H.index := by
      rw [_root_.Subgroup.index_eq_card]
      exact Nat.card_congr (Equiv.subtypeUnivEquiv hfix_all)
    rw [heq]
  rw [TauCeti.ClassFunction.comap_apply, TauCeti.ClassFunction.comap_apply,
    _root_.Subgroup.coe_subtype, _root_.Subgroup.coe_subtype, ClassFunction.pow_apply]
  change (indIrreducibleCharacter H (KulshammerGraph.trivialIrreducibleCharacter k H)).1 g ^ m = _
  rw [hχs]
  simp

private lemma normalCore_eq_bot_of_connected_kulshammerGraph {k : Type u} {G : Type v}
    [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Finite G] {H : _root_.Subgroup G}
    (hconn : (kulshammerGraph k H).Connected) :
    H.normalCore = ⊥ := by
  classical
  by_contra hcore
  let _ : Fintype G := Fintype.ofFinite G
  have hG : IsUnit (Nat.card G : k) :=
    isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have hH : IsUnit (Nat.card H : k) :=
    isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  let _ : Invertible (Nat.card H : k) := hH.invertible
  let N_H : _root_.Subgroup H := H.normalCore.subgroupOf H
  have _ : Nontrivial H.normalCore := by
    rcases H.normalCore.bot_or_exists_ne_one with hbot | ⟨x, hxN, hx1⟩
    · exact absurd hbot hcore
    · exact ⟨⟨⟨x, hxN⟩, 1, Subtype.coe_ne_coe.mp hx1⟩⟩
  have hN_nontriv : Nontrivial N_H :=
    (_root_.Subgroup.subgroupOfEquivOfLe H.normalCore_le).toEquiv.nontrivial
  have _ : Nontrivial (TauCeti.irreducibleCharacters k N_H) :=
    nontrivial_irreducibleCharacters hN_nontriv
  obtain ⟨ν, hν⟩ := exists_ne (KulshammerGraph.trivialIrreducibleCharacter k N_H)
  obtain ⟨U, hU⟩ := isFDRepCharacter_indIrreducibleCharacter N_H ν
  have hU_ne : U.character ≠ 0 := fun h0 ↦
    indIrreducibleCharacter_apply_one_ne_zero N_H ν
      (by rw [hU, TauCeti.ClassFunction.ofFDRep_apply, h0, Pi.zero_apply])
  have hexpU := TauCeti.character_eq_sum_nsmul_irreducibleCharacter U
  obtain ⟨j, hj⟩ : ∃ j : Fin (Nat.card (ConjClasses H)),
      Module.finrank k
        (Representation.IntertwiningMap U.ρ (TauCeti.irreducibleRepresentation k j)) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hU_ne (hexpU.trans (Finset.sum_eq_zero fun j _ ↦ by rw [hall j, zero_smul]))
  let β : TauCeti.irreducibleCharacters k H := TauCeti.finEquivIrreducibleCharacters k H j
  have hβ_pair : TauCeti.ClassFunction.characterPairing
      (TauCeti.ClassFunction.comap N_H.subtype (IrreducibleCharacters.toClassFunction β))
      (IrreducibleCharacters.toClassFunction ν) ≠ 0 := by
    rw [TauCeti.ClassFunction.characterPairing_symm, ← TauCeti.characterPairing_ind hH,
      ← indIrreducibleCharacter_def, hU, TauCeti.ClassFunction.characterPairing_symm]
    dsimp only [β]
    rw [characterPairing_toClassFunction_ofFDRep U j]
    exact Nat.cast_ne_zero.mpr hj
  let m : ℕ := (kulshammerGraph k H).dist (KulshammerGraph.trivialIrreducibleCharacter k H) β
  have hm_pair : TauCeti.ClassFunction.characterPairing
      (ClassFunction.pow
        (indIrreducibleCharacter H (KulshammerGraph.trivialIrreducibleCharacter k H)) m)
      (indIrreducibleCharacter H β) ≠ 0 :=
    (characterPairing_pow_indIrreducibleCharacter_ne_zero_iff_dist_le H β m).mpr
      ⟨hconn _ β, le_rfl⟩
  let φ_H : TauCeti.ClassFunction k H :=
    TauCeti.ClassFunction.comap H.subtype
      (ClassFunction.pow
        (indIrreducibleCharacter H (KulshammerGraph.trivialIrreducibleCharacter k H)) m)
  obtain ⟨W, hW⟩ :=
    ((isFDRepCharacter_indIrreducibleCharacter H
      (KulshammerGraph.trivialIrreducibleCharacter k H)).pow m).comap H
  let c : Fin (Nat.card (ConjClasses H)) → ℕ := fun i ↦
    Module.finrank k (Representation.IntertwiningMap W.ρ (TauCeti.irreducibleRepresentation k i))
  have hcj_ne : c j ≠ 0 := fun h0 ↦ hm_pair <| by
    rw [TauCeti.ClassFunction.characterPairing_symm, indIrreducibleCharacter_def H β,
      TauCeti.characterPairing_ind hG]
    change TauCeti.ClassFunction.characterPairing
      (IrreducibleCharacters.toClassFunction β) φ_H = 0
    rw [show φ_H = TauCeti.ClassFunction.ofFDRep W from hW]
    dsimp only [β]
    rw [characterPairing_toClassFunction_ofFDRep W j]
    exact Nat.cast_eq_zero.mpr h0
  let term_N : Fin (Nat.card (ConjClasses H)) → TauCeti.ClassFunction k N_H := fun i ↦
    c i • TauCeti.ClassFunction.comap N_H.subtype
      (IrreducibleCharacters.toClassFunction (TauCeti.finEquivIrreducibleCharacters k H i))
  have hexp_N : TauCeti.ClassFunction.comap N_H.subtype φ_H =
      term_N j + ∑ i ∈ Finset.univ.erase j, term_N i := by
    have hexp_H : φ_H = ∑ i : Fin (Nat.card (ConjClasses H)),
        c i • IrreducibleCharacters.toClassFunction
          (TauCeti.finEquivIrreducibleCharacters k H i) := by
      dsimp only [c]
      rw [show φ_H = TauCeti.ClassFunction.ofFDRep W from hW,
        ofFDRep_eq_sum_finrank_smul_toClassFunction W]
    rw [hexp_H, map_sum]
    simp only [map_nsmul]
    exact (Finset.add_sum_erase Finset.univ term_N (Finset.mem_univ j)).symm
  have hlhs_zero : TauCeti.ClassFunction.characterPairing
      (TauCeti.ClassFunction.comap N_H.subtype φ_H)
      (IrreducibleCharacters.toClassFunction ν) = 0 := by
    rw [show TauCeti.ClassFunction.comap N_H.subtype φ_H = _ from
        comap_normalCore_pow_indTrivial H m,
      map_smul, LinearMap.smul_apply, smul_eq_mul,
      IrreducibleCharacters.characterPairing_toClassFunction_eq_zero_of_ne hν.symm,
      mul_zero]
  have hterm_j_ne : TauCeti.ClassFunction.characterPairing (term_N j)
      (IrreducibleCharacters.toClassFunction ν) ≠ 0 := by
    dsimp only [term_N]
    rw [map_nsmul, LinearMap.smul_apply, nsmul_eq_mul]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hcj_ne) hβ_pair
  have hrhs_ne : TauCeti.ClassFunction.characterPairing
      (term_N j + ∑ i ∈ Finset.univ.erase j, term_N i)
      (IrreducibleCharacters.toClassFunction ν) ≠ 0 :=
    (((isFDRepCharacter_toClassFunction β).comap N_H).nsmul (c j)).characterPairing_add_ne_zero_left
      (isFDRepCharacter_sum _ fun i _ ↦
        ((isFDRepCharacter_toClassFunction _).comap N_H).nsmul (c i))
      (isFDRepCharacter_toClassFunction ν) hterm_j_ne
  rw [hexp_N] at hlhs_zero
  exact hrhs_ne hlhs_zero

private lemma connected_kulshammerGraph_of_normalCore_eq_bot {k : Type u} {G : Type v}
    [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Finite G] {H : _root_.Subgroup G}
    (hcore : H.normalCore = ⊥) :
    (kulshammerGraph k H).Connected := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨KulshammerGraph.trivialIrreducibleCharacter k H, fun β ↦ ?_⟩
  let m : ℕ := H.index
  have hm_eq : Nat.card (G ⧸ H) = m := _root_.Subgroup.index_eq_card H
  let e : Fin m ≃ G ⧸ H := (finCongr hm_eq.symm).trans (Finite.equivFin (G ⧸ H)).symm
  let p : Fin m → G ⧸ H := e
  have hp_reg : ∀ g : G, g • p = p → g = 1 := by
    intro g hgp
    have hg_ker : g ∈ H.normalCore := by
      rw [_root_.Subgroup.normalCore_eq_ker, MonoidHom.mem_ker]
      ext q
      have hq : g • p (e.symm q) = p (e.symm q) := congrFun hgp (e.symm q)
      simpa only [_root_.MulAction.toPermHom_apply, _root_.MulAction.toPerm_apply,
        Equiv.Perm.one_apply, p, Equiv.apply_symm_apply] using hq
    rwa [hcore, _root_.Subgroup.mem_bot] at hg_ker
  let Orb : Type v := {x : Fin m → G ⧸ H // x ∈ _root_.MulAction.orbit G p}
  let Comp : Type v := {x : Fin m → G ⧸ H // x ∉ _root_.MulAction.orbit G p}
  let instOrb : _root_.MulAction G Orb :=
    { smul := fun g x ↦ ⟨g • x.1, by
        obtain ⟨a, ha⟩ := _root_.MulAction.mem_orbit_iff.mp x.2
        exact _root_.MulAction.mem_orbit_iff.mpr ⟨g * a, by rw [mul_smul, ha]⟩⟩
      one_smul := fun x ↦ Subtype.ext (one_smul G x.1)
      mul_smul := fun g₁ g₂ x ↦ Subtype.ext (mul_smul g₁ g₂ x.1) }
  let instComp : _root_.MulAction G Comp :=
    { smul := fun g x ↦ ⟨g • x.1, fun hmem ↦ x.2 <| by
        obtain ⟨a, ha⟩ := _root_.MulAction.mem_orbit_iff.mp hmem
        exact _root_.MulAction.mem_orbit_iff.mpr ⟨g⁻¹ * a, by rw [mul_smul, ha, inv_smul_smul]⟩⟩
      one_smul := fun x ↦ Subtype.ext (one_smul G x.1)
      mul_smul := fun g₁ g₂ x ↦ Subtype.ext (mul_smul g₁ g₂ x.1) }
  have hpow_split : ClassFunction.pow
      (indIrreducibleCharacter H (KulshammerGraph.trivialIrreducibleCharacter k H)) m =
      PaperLib.MulAction.permClassFunction k G Orb +
        PaperLib.MulAction.permClassFunction k G Comp := by
    refine Subtype.ext (funext fun g ↦ ?_)
    rw [ClassFunction.pow_apply, indIrreducibleCharacter_trivial_eq_permClassFunction,
      Submodule.coe_add, Pi.add_apply, PaperLib.MulAction.permClassFunction_apply,
      PaperLib.MulAction.permClassFunction_apply, PaperLib.MulAction.permClassFunction_apply,
      ← Nat.cast_pow, ← Nat.cast_add]
    congr 1
    let eTuple : (Fin m → {q : G ⧸ H // g • q = q}) ≃ {x : Fin m → G ⧸ H // g • x = x} :=
      { toFun := fun f ↦ ⟨fun i ↦ (f i).1, funext fun i ↦ (f i).2⟩
        invFun := fun f i ↦ ⟨f.1 i, congrFun f.2 i⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    let eSplit : {x : Fin m → G ⧸ H // g • x = x} ≃
        {x : Orb // g • x = x} ⊕ {x : Comp // g • x = x} :=
      { toFun := fun x ↦
          if hx : x.1 ∈ _root_.MulAction.orbit G p then
            Sum.inl ⟨⟨x.1, hx⟩, Subtype.ext x.2⟩
          else
            Sum.inr ⟨⟨x.1, hx⟩, Subtype.ext x.2⟩
        invFun := Sum.elim (fun y ↦ ⟨y.1.1, congrArg Subtype.val y.2⟩)
          (fun y ↦ ⟨y.1.1, congrArg Subtype.val y.2⟩)
        left_inv := fun x ↦ by
          by_cases hx : x.1 ∈ _root_.MulAction.orbit G p <;> simp [hx]
        right_inv := fun s ↦ by
          rcases s with ⟨⟨x, hx⟩, hfix⟩ | ⟨⟨x, hx⟩, hfix⟩ <;> simp [hx] }
    calc Nat.card {q : G ⧸ H // g • q = q} ^ m
        = Nat.card (Fin m → {q : G ⧸ H // g • q = q}) := by rw [Nat.card_fun, Nat.card_fin]
      _ = Nat.card {x : Fin m → G ⧸ H // g • x = x} := Nat.card_congr eTuple
      _ = Nat.card ({x : Orb // g • x = x} ⊕ {x : Comp // g • x = x}) := Nat.card_congr eSplit
      _ = Nat.card {x : Orb // g • x = x} + Nat.card {x : Comp // g • x = x} := Nat.card_sum
  have hOrb_apply (g : G) :
      (PaperLib.MulAction.permClassFunction k G Orb).1 g =
        if g = 1 then (Nat.card G : k) else 0 := by
    rw [PaperLib.MulAction.permClassFunction_apply]
    by_cases hg : g = 1
    · subst hg
      rw [ite_eq_left rfl]
      congr 1
      let eG : G ≃ {x : Orb // (1 : G) • x = x} :=
        { toFun := fun a ↦ ⟨⟨a • p, ⟨a, rfl⟩⟩, one_smul G _⟩
          invFun := fun x ↦ x.1.2.choose
          left_inv := fun a ↦ by
            have hspec : (⟨a, rfl⟩ : a • p ∈ _root_.MulAction.orbit G p).choose • p = a • p :=
              (⟨a, rfl⟩ : a • p ∈ _root_.MulAction.orbit G p).choose_spec
            have ha : a⁻¹ * (⟨a, rfl⟩ : a • p ∈ _root_.MulAction.orbit G p).choose = 1 :=
              hp_reg _ (by rw [mul_smul, hspec, inv_smul_smul])
            exact (inv_mul_eq_one.mp ha).symm
          right_inv := fun ⟨⟨x, hx⟩, _⟩ ↦ Subtype.ext (Subtype.ext hx.choose_spec) }
      exact (Nat.card_congr eG).symm
    · rw [ite_eq_right hg]
      have hempty : IsEmpty {x : Orb // g • x = x} := ⟨fun y ↦ hg <| by
        obtain ⟨⟨x, hx⟩, hfix⟩ := y
        obtain ⟨a, ha⟩ := _root_.MulAction.mem_orbit_iff.mp hx
        have hgx : g • x = x := congrArg Subtype.val hfix
        have hconj : (a⁻¹ * g * a) • p = p := by
          rw [mul_smul, mul_smul, ha, hgx, ← ha, inv_smul_smul]
        have ha1 := hp_reg _ hconj
        calc g = a * (a⁻¹ * g * a) * a⁻¹ := by group
          _ = 1 := by rw [ha1]; group⟩
      simp
  have hOrb_char : IsFDRepCharacter (PaperLib.MulAction.permClassFunction k G Orb) :=
    ⟨FDRep.ofShrink (Representation.ofMulAction k G Orb),
      Subtype.ext (funext fun g ↦ by
        rw [PaperLib.MulAction.permClassFunction_def, TauCeti.ClassFunction.ofCharacter_apply,
          TauCeti.ClassFunction.ofFDRep_apply, FDRep.character_ofShrink])⟩
  have hComp_char : IsFDRepCharacter (PaperLib.MulAction.permClassFunction k G Comp) :=
    ⟨FDRep.ofShrink (Representation.ofMulAction k G Comp),
      Subtype.ext (funext fun g ↦ by
        rw [PaperLib.MulAction.permClassFunction_def, TauCeti.ClassFunction.ofCharacter_apply,
          TauCeti.ClassFunction.ofFDRep_apply, FDRep.character_ofShrink])⟩
  have hOrb_pair : TauCeti.ClassFunction.characterPairing
      (PaperLib.MulAction.permClassFunction k G Orb) (indIrreducibleCharacter H β) ≠ 0 := by
    have hcard_ne : (Nat.card G : k) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    rw [TauCeti.ClassFunction.characterPairing_apply]
    simp only [hOrb_apply, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      inv_one, inv_mul_cancel_left₀ hcard_ne]
    exact indIrreducibleCharacter_apply_one_ne_zero H β
  have hpow_pair : TauCeti.ClassFunction.characterPairing
      (ClassFunction.pow
        (indIrreducibleCharacter H (KulshammerGraph.trivialIrreducibleCharacter k H)) m)
      (indIrreducibleCharacter H β) ≠ 0 := by
    rw [hpow_split]
    exact hOrb_char.characterPairing_add_ne_zero_left hComp_char
      (isFDRepCharacter_indIrreducibleCharacter H β) hOrb_pair
  exact ((characterPairing_pow_indIrreducibleCharacter_ne_zero_iff_dist_le H β m).mp hpow_pair).1

/-- **Burciu--Kadison--Külshammer normal-core connectedness theorem**: over an algebraically closed
field `k` of characteristic zero, the Külshammer graph `PaperLib.Subgroup.kulshammerGraph k H` of a
subgroup `H` of a finite group `G` is connected if and only if `H.normalCore = ⊥`. -/
theorem connected_kulshammerGraph_iff_normalCore_eq_bot {k : Type u} {G : Type v}
    [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Finite G] (H : _root_.Subgroup G) :
    (kulshammerGraph k H).Connected ↔ H.normalCore = ⊥ :=
  ⟨normalCore_eq_bot_of_connected_kulshammerGraph,
    connected_kulshammerGraph_of_normalCore_eq_bot⟩

end NormalCoreConnectedness

end Subgroup

namespace MulAction

open _root_.MulAction

section StabilizerConnectedness

/-- For any faithful and transitive action of a group `G` on `Ω` and any point `ω : Ω`, the point
stabilizer `stabilizer G ω` has trivial normal core (`(stabilizer G ω).normalCore = ⊥`). -/
theorem normalCore_stabilizer_eq_bot {G : Type v} {Ω : Type w} [Group G] [_root_.MulAction G Ω]
    [FaithfulSMul G Ω] [_root_.MulAction.IsPretransitive G Ω] (ω : Ω) :
    (stabilizer G ω).normalCore = ⊥ := by
  rw [_root_.Subgroup.eq_bot_iff_forall]
  intro x hx
  refine eq_of_smul_eq_smul (α := Ω) fun ω' ↦ ?_
  obtain ⟨g, rfl⟩ := exists_smul_eq G ω ω'
  have hxg : g⁻¹ * x * g ∈ stabilizer G ω := by
    have hconj := (stabilizer G ω).normalCore_normal.conj_mem x hx g⁻¹
    rw [inv_inv] at hconj
    exact (stabilizer G ω).normalCore_le hconj
  rw [mem_stabilizer_iff] at hxg
  have hgrp : g * (g⁻¹ * x * g) = x * g := by group
  calc x • (g • ω) = (x * g) • ω := (mul_smul x g ω).symm
    _ = (g * (g⁻¹ * x * g)) • ω := by rw [hgrp]
    _ = g • ((g⁻¹ * x * g) • ω) := mul_smul g _ ω
    _ = g • ω := by rw [hxg]
    _ = (1 : G) • (g • ω) := (one_smul G _).symm

/-- For any faithful and transitive action of a finite group `G` on `Ω` and any point `ω : Ω`, the
Külshammer graph `PaperLib.Subgroup.kulshammerGraph k (stabilizer G ω)` over an algebraically closed
field `k` of characteristic zero is connected. -/
theorem connected_kulshammerGraph_stabilizer {k : Type u} {G : Type v} {Ω : Type w}
    [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Finite G]
    [_root_.MulAction G Ω] [FaithfulSMul G Ω] [_root_.MulAction.IsPretransitive G Ω] (ω : Ω) :
    (Subgroup.kulshammerGraph k (stabilizer G ω)).Connected :=
  (Subgroup.connected_kulshammerGraph_iff_normalCore_eq_bot (stabilizer G ω)).mpr
    (normalCore_stabilizer_eq_bot ω)

/-- Concrete non-abelian connected benchmark on `Equiv.Perm (Fin 3)` (order `6`): for the point
stabilizer `H = stabilizer (Equiv.Perm (Fin 3)) 0`, `G` is non-commutative of order `6`, `H` has
order `2` and trivial normal core, and `PaperLib.Subgroup.kulshammerGraph ℂ H` is connected of
diameter `1`. -/
theorem perm_fin_three_stabilizer_kulshammerGraph_connected :
    let G := Equiv.Perm (Fin 3)
    let H : _root_.Subgroup G := stabilizer G (0 : Fin 3)
    Nat.card G = 6 ∧
      (∃ σ τ : G, σ * τ ≠ τ * σ) ∧
      Nat.card H = 2 ∧
      H.normalCore = ⊥ ∧
      (Subgroup.kulshammerGraph ℂ H).Connected ∧
      (Subgroup.kulshammerGraph ℂ H).diam = 1 := by
  dsimp only
  let G := Equiv.Perm (Fin 3)
  let H : _root_.Subgroup G := stabilizer G (0 : Fin 3)
  have _ : _root_.MulAction.IsPretransitive G (Fin 3) := by
    refine ⟨fun x y ↦ ⟨Equiv.swap x y, Equiv.swap_apply_left x y⟩⟩
  have hcardG : Nat.card G = 6 := by
    rw [Nat.card_perm, Nat.card_fin]
    decide
  have hnoncomm : ∃ σ τ : G, σ * τ ≠ τ * σ := by
    refine ⟨Equiv.swap 0 1, Equiv.swap 1 2, ?_⟩
    decide
  have hidx : H.index = 3 := by
    rw [_root_.Subgroup.index_eq_card,
      ← Nat.card_congr (_root_.MulAction.orbitEquivQuotientStabilizer G (0 : Fin 3))]
    have horb : _root_.MulAction.orbit G (0 : Fin 3) = Set.univ :=
      _root_.MulAction.orbit_eq_univ G (0 : Fin 3)
    rw [horb, Nat.card_coe_set_eq, Set.ncard_univ, Nat.card_fin]
  have hcardH : Nat.card H = 2 := by
    have hmul := _root_.Subgroup.card_mul_index H
    rw [hcardG, hidx] at hmul
    omega
  have hcore : H.normalCore = ⊥ := normalCore_stabilizer_eq_bot (0 : Fin 3)
  have hconn : (Subgroup.kulshammerGraph ℂ H).Connected :=
    connected_kulshammerGraph_stabilizer (0 : Fin 3)
  have hdiam : (Subgroup.kulshammerGraph ℂ H).diam = 1 := by
    classical
    let _ : Invertible (Nat.card H : ℂ) :=
      invertibleOfNonzero (Nat.cast_ne_zero.mpr (by omega))
    have hcommH : IsMulCommutative H := ⟨⟨fun a b ↦ by
      revert a b
      decide⟩⟩
    have hcard_irr : Nat.card (TauCeti.irreducibleCharacters ℂ H) = 2 := by
      rw [TauCeti.card_irreducibleCharacters ℂ H]
      let eConj : H ≃ ConjClasses H :=
        { toFun := ConjClasses.mk
          invFun := fun C ↦ Classical.choose (ConjClasses.exists_rep C)
          left_inv := fun a ↦ by
            have h := Classical.choose_spec (ConjClasses.exists_rep (ConjClasses.mk a))
            obtain ⟨c, hc⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp h)
            rwa [IsMulCommutative.is_comm.comm c _, mul_inv_cancel_right] at hc
          right_inv := fun C ↦ Classical.choose_spec (ConjClasses.exists_rep C) }
      rw [← Nat.card_congr eConj, hcardH]
    have _ : Nontrivial (TauCeti.irreducibleCharacters ℂ H) :=
      Finite.one_lt_card_iff_nontrivial.mp (by omega)
    let _ : Fintype (TauCeti.irreducibleCharacters ℂ H) := Fintype.ofFinite _
    have hfcard : Fintype.card (TauCeti.irreducibleCharacters ℂ H) = 2 := by
      rwa [← Nat.card_eq_fintype_card]
    obtain ⟨u, v, huv⟩ := exists_pair_ne (TauCeti.irreducibleCharacters ℂ H)
    have huniv : ∀ x : TauCeti.irreducibleCharacters ℂ H, x = u ∨ x = v := fun x ↦ by
      by_contra hx
      push Not at hx
      have hcard3 : ({x, u, v} : Finset (TauCeti.irreducibleCharacters ℂ H)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [huv]
        · simp [hx.1, hx.2]
      have hle2 : ({x, u, v} : Finset (TauCeti.irreducibleCharacters ℂ H)).card ≤
          Fintype.card (TauCeti.irreducibleCharacters ℂ H) :=
        Finset.card_le_univ _
      omega
    rw [SimpleGraph.diam_eq_one]
    by_contra hne_top
    have hbot : Subgroup.kulshammerGraph ℂ H = ⊥ := by
      have hnadj : ¬ (Subgroup.kulshammerGraph ℂ H).Adj u v := by
        intro hadj
        apply hne_top
        ext x y
        simp only [SimpleGraph.top_adj]
        rcases huniv x with rfl | rfl <;> rcases huniv y with rfl | rfl
        · simp
        · exact ⟨fun _ ↦ huv, fun _ ↦ hadj⟩
        · exact ⟨fun _ ↦ huv.symm, fun _ ↦ hadj.symm⟩
        · simp
      ext x y
      simp only [SimpleGraph.bot_adj, iff_false]
      rcases huniv x with rfl | rfl <;> rcases huniv y with rfl | rfl
      · exact (Subgroup.kulshammerGraph ℂ H).loopless.irrefl _
      · exact hnadj
      · exact fun h ↦ hnadj h.symm
      · exact (Subgroup.kulshammerGraph ℂ H).loopless.irrefl _
    rw [hbot] at hconn
    exact SimpleGraph.not_connected_bot hconn
  exact ⟨hcardG, hnoncomm, hcardH, hcore, hconn, hdiam⟩

end StabilizerConnectedness

end MulAction

end PaperLib
