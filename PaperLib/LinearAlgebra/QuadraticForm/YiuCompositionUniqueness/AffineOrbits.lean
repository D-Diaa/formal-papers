module

public import Mathlib.Data.Fin.Basic
public import Mathlib.Logic.Equiv.Defs

import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card

/-!
# Affine Orbit Classification of `10`-Element Subsets of `𝔽₂⁴`

Every `10`-element subset of `𝔽₂⁴` (identified with `Fin 16` under bitwise exclusive-or) is
equivalent under the affine general linear group `AGL(4, 𝔽₂)` to one of three canonical
`10`-element subsets: `{0,1,2,3,4,5,6,8,9,10}`, `Fin 16 \ {0,1,2,4,8,15}`, or
`{0,1,2,3,4,5,6,7,8,9}`.

## Main declarations

* `Matrix.exists_canonical_ten_orbit_fin16`: every injective map `u : Fin 10 → Fin 16` is carried
  by an `𝔽₂`-linear permutation `L : Equiv.Perm (Fin 16)`, a translation `t : Fin 16`, and a
  reindexing `p : Equiv.Perm (Fin 10)` onto one of the three canonical `10`-element subsets.

## Source notes

None.
-/

public section

namespace Matrix

section AffineOrbits

private inductive F16 where
  | v0 | v1 | v2 | v3 | v4 | v5 | v6 | v7 | v8 | v9 | v10 | v11 | v12 | v13 | v14 | v15

private def F16.toFin : F16 → Fin 16
  | .v0 => 0 | .v1 => 1 | .v2 => 2 | .v3 => 3 | .v4 => 4 | .v5 => 5 | .v6 => 6 | .v7 => 7
  | .v8 => 8 | .v9 => 9 | .v10 => 10 | .v11 => 11 | .v12 => 12 | .v13 => 13 | .v14 => 14
  | .v15 => 15

private def F16.ofFin (x : Fin 16) : F16 :=
  match x.val with
  | 0 => .v0 | 1 => .v1 | 2 => .v2 | 3 => .v3 | 4 => .v4 | 5 => .v5 | 6 => .v6 | 7 => .v7
  | 8 => .v8 | 9 => .v9 | 10 => .v10 | 11 => .v11 | 12 => .v12 | 13 => .v13 | 14 => .v14
  | _ => .v15

private theorem F16.ofFin_toFin : ∀ x : F16, F16.ofFin x.toFin = x
  | .v0 => rfl | .v1 => rfl | .v2 => rfl | .v3 => rfl
  | .v4 => rfl | .v5 => rfl | .v6 => rfl | .v7 => rfl
  | .v8 => rfl | .v9 => rfl | .v10 => rfl | .v11 => rfl
  | .v12 => rfl | .v13 => rfl | .v14 => rfl | .v15 => rfl

private theorem F16.toFin_ofFin (x : Fin 16) : (F16.ofFin x).toFin = x := by
  match x with
  | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl
  | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl | ⟨6, _⟩ => rfl | ⟨7, _⟩ => rfl
  | ⟨8, _⟩ => rfl | ⟨9, _⟩ => rfl | ⟨10, _⟩ => rfl | ⟨11, _⟩ => rfl
  | ⟨12, _⟩ => rfl | ⟨13, _⟩ => rfl | ⟨14, _⟩ => rfl | ⟨15, _⟩ => rfl
  | ⟨_ + 16, hx⟩ => omega

private def f16Equiv : F16 ≃ Fin 16 := ⟨F16.toFin, F16.ofFin, F16.ofFin_toFin, F16.toFin_ofFin⟩

private def allF16 : List F16 :=
  [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15]

private theorem mem_allF16 : ∀ x : F16, x ∈ allF16
  | .v0 => by simp [allF16] | .v1 => by simp [allF16] | .v2 => by simp [allF16]
  | .v3 => by simp [allF16] | .v4 => by simp [allF16] | .v5 => by simp [allF16]
  | .v6 => by simp [allF16] | .v7 => by simp [allF16] | .v8 => by simp [allF16]
  | .v9 => by simp [allF16] | .v10 => by simp [allF16] | .v11 => by simp [allF16]
  | .v12 => by simp [allF16] | .v13 => by simp [allF16] | .v14 => by simp [allF16]
  | .v15 => by simp [allF16]

private def F16.beq : F16 → F16 → Bool
  | .v0, .v0 | .v1, .v1 | .v2, .v2 | .v3, .v3 | .v4, .v4 | .v5, .v5 | .v6, .v6 | .v7, .v7
  | .v8, .v8 | .v9, .v9 | .v10, .v10 | .v11, .v11 | .v12, .v12 | .v13, .v13 | .v14, .v14
  | .v15, .v15 => true
  | _, _ => false

private def checkBeqF16 : Bool :=
  allF16.all fun a ↦ allF16.all fun b ↦ a.beq b == Nat.beq a.toFin.val b.toFin.val

private theorem checkBeqF16_true : checkBeqF16 = true := rfl

private theorem F16.beq_iff {a b : F16} : a.beq b = true ↔ a = b := by
  have hc := checkBeqF16_true
  simp only [checkBeqF16, List.all_eq_true, beq_iff_eq] at hc
  rw [hc a (mem_allF16 a) b (mem_allF16 b), Nat.beq_eq]
  exact ⟨fun h ↦ f16Equiv.injective (Fin.ext h), fun h ↦ congrArg (fun z : F16 ↦ z.toFin.val) h⟩

private theorem F16.beq_eq_false_iff {a b : F16} : a.beq b = false ↔ a ≠ b := by
  rw [Bool.eq_false_iff, ne_eq, F16.beq_iff]

private local instance instDecidableEqF16 : DecidableEq F16 := fun a b ↦
  match decEq a.toFin b.toFin with
  | isTrue h => isTrue (f16Equiv.injective h)
  | isFalse h => isFalse (fun hab ↦ h (congrArg F16.toFin hab))

private local instance instFintypeF16 : Fintype F16 := Fintype.ofEquiv (Fin 16) f16Equiv.symm

private local instance instFiniteF16 : Finite F16 := Finite.intro f16Equiv

private def natMod16 (n : Nat) : F16 :=
  let r := n % 16
  if r == 0 then .v0 else if r == 1 then .v1 else if r == 2 then .v2 else if r == 3 then .v3
  else if r == 4 then .v4 else if r == 5 then .v5 else if r == 6 then .v6 else if r == 7 then .v7
  else if r == 8 then .v8 else if r == 9 then .v9 else if r == 10 then .v10
  else if r == 11 then .v11 else if r == 12 then .v12 else if r == 13 then .v13
  else if r == 14 then .v14 else .v15

private inductive UFuel | z | s (k : UFuel)

private def uAdd : UFuel → UFuel → UFuel | .z, b => b | .s a, b => .s (uAdd a b)

private def uf1 : UFuel := .s .z

private def uf2 : UFuel := uAdd uf1 uf1

private def uf4 : UFuel := uAdd uf2 uf2

private def uf8 : UFuel := uAdd uf4 uf4

private def uf12 : UFuel := uAdd uf8 uf4

private def unpackF16 : UFuel → Nat → List F16
  | .z, _ => [] | .s k, n => natMod16 n :: unpackF16 k (n / 16)

private def F16.toBits : F16 → Bool × Bool × Bool × Bool
  | .v0 => (false, false, false, false) | .v1 => (true, false, false, false)
  | .v2 => (false, true, false, false)  | .v3 => (true, true, false, false)
  | .v4 => (false, false, true, false)  | .v5 => (true, false, true, false)
  | .v6 => (false, true, true, false)   | .v7 => (true, true, true, false)
  | .v8 => (false, false, false, true)  | .v9 => (true, false, false, true)
  | .v10 => (false, true, false, true)  | .v11 => (true, true, false, true)
  | .v12 => (false, false, true, true)  | .v13 => (true, false, true, true)
  | .v14 => (false, true, true, true)   | .v15 => (true, true, true, true)

private def F16.ofBits : Bool × Bool × Bool × Bool → F16
  | (false, false, false, false) => .v0 | (true, false, false, false) => .v1
  | (false, true, false, false) => .v2  | (true, true, false, false) => .v3
  | (false, false, true, false) => .v4  | (true, false, true, false) => .v5
  | (false, true, true, false) => .v6   | (true, true, true, false) => .v7
  | (false, false, false, true) => .v8  | (true, false, false, true) => .v9
  | (false, true, false, true) => .v10  | (true, true, false, true) => .v11
  | (false, false, true, true) => .v12  | (true, false, true, true) => .v13
  | (false, true, true, true) => .v14   | (true, true, true, true) => .v15

private theorem F16.ofBits_toBits : ∀ x : F16, F16.ofBits x.toBits = x
  | .v0 => rfl | .v1 => rfl | .v2 => rfl | .v3 => rfl
  | .v4 => rfl | .v5 => rfl | .v6 => rfl | .v7 => rfl
  | .v8 => rfl | .v9 => rfl | .v10 => rfl | .v11 => rfl
  | .v12 => rfl | .v13 => rfl | .v14 => rfl | .v15 => rfl

private theorem bool_mem_two : ∀ b : Bool, b ∈ ([false, true] : List Bool)
  | false => List.Mem.head _
  | true => List.Mem.tail _ (List.Mem.head _)

private def checkToBitsOfBits : Bool :=
  ([false, true] : List Bool).all fun b0 ↦
    ([false, true] : List Bool).all fun b1 ↦
      ([false, true] : List Bool).all fun b2 ↦
        ([false, true] : List Bool).all fun b3 ↦
          (F16.ofBits (b0, b1, b2, b3)).toBits == (b0, b1, b2, b3)

private theorem checkToBitsOfBits_true : checkToBitsOfBits = true := rfl

private theorem F16.toBits_ofBits (b : Bool × Bool × Bool × Bool) :
    (F16.ofBits b).toBits = b := by
  rcases b with ⟨b0, b1, b2, b3⟩
  have hc := checkToBitsOfBits_true
  simp only [checkToBitsOfBits, List.all_eq_true, beq_iff_eq] at hc
  exact hc b0 (bool_mem_two b0) b1 (bool_mem_two b1) b2 (bool_mem_two b2) b3 (bool_mem_two b3)

private def F16.xor (x y : F16) : F16 :=
  let (a0, a1, a2, a3) := x.toBits
  let (b0, b1, b2, b3) := y.toBits
  F16.ofBits (bne a0 b0, bne a1 b1, bne a2 b2, bne a3 b3)

private theorem F16.toBits_xor (x y : F16) :
    (x.xor y).toBits = (bne x.toBits.1 y.toBits.1, bne x.toBits.2.1 y.toBits.2.1,
      bne x.toBits.2.2.1 y.toBits.2.2.1, bne x.toBits.2.2.2 y.toBits.2.2.2) := by
  dsimp [F16.xor]
  rw [F16.toBits_ofBits]

private theorem bne_comm_bool : ∀ a b : Bool, bne a b = bne b a
  | false, false => rfl | false, true => rfl | true, false => rfl | true, true => rfl

private theorem F16.xor_comm (x y : F16) : x.xor y = y.xor x := by
  rw [← F16.ofBits_toBits (x.xor y), ← F16.ofBits_toBits (y.xor x), F16.toBits_xor,
    F16.toBits_xor, bne_comm_bool x.toBits.1, bne_comm_bool x.toBits.2.1,
    bne_comm_bool x.toBits.2.2.1, bne_comm_bool x.toBits.2.2.2]

private theorem F16.xor_assoc (x y z : F16) : (x.xor y).xor z = x.xor (y.xor z) := by
  rw [← F16.ofBits_toBits ((x.xor y).xor z), ← F16.ofBits_toBits (x.xor (y.xor z)),
    F16.toBits_xor, F16.toBits_xor, F16.toBits_xor, F16.toBits_xor]
  simp [Bool.bne_assoc]

private theorem F16.xor_self (x : F16) : x.xor x = .v0 := by
  rw [← F16.ofBits_toBits (x.xor x), F16.toBits_xor]
  simp [F16.ofBits]

private theorem F16.zero_xor : ∀ x : F16, F16.xor .v0 x = x
  | .v0 => rfl | .v1 => rfl | .v2 => rfl | .v3 => rfl
  | .v4 => rfl | .v5 => rfl | .v6 => rfl | .v7 => rfl
  | .v8 => rfl | .v9 => rfl | .v10 => rfl | .v11 => rfl
  | .v12 => rfl | .v13 => rfl | .v14 => rfl | .v15 => rfl

private theorem F16.xor_zero : ∀ x : F16, x.xor .v0 = x
  | .v0 => rfl | .v1 => rfl | .v2 => rfl | .v3 => rfl
  | .v4 => rfl | .v5 => rfl | .v6 => rfl | .v7 => rfl
  | .v8 => rfl | .v9 => rfl | .v10 => rfl | .v11 => rfl
  | .v12 => rfl | .v13 => rfl | .v14 => rfl | .v15 => rfl

private theorem F16.xor_cancel_left (x y : F16) : x.xor (x.xor y) = y := by
  rw [← F16.xor_assoc, F16.xor_self, F16.zero_xor]

private theorem F16.xor_cancel_right (x y : F16) : (x.xor y).xor y = x := by
  rw [F16.xor_assoc, F16.xor_self, F16.xor_zero]

private theorem F16.xor_inj_left (x : F16) : Function.Injective (F16.xor x) := fun _ _ h ↦ by
  have h' := congrArg (F16.xor x) h
  rwa [F16.xor_cancel_left, F16.xor_cancel_left] at h'

private theorem F16.xor_inj_right (y : F16) : Function.Injective (fun x : F16 ↦ x.xor y) :=
  fun _ _ h ↦ by
    have h' := congrArg (fun z : F16 ↦ z.xor y) h
    rwa [F16.xor_cancel_right, F16.xor_cancel_right] at h'

private def nonzeroF16 : List F16 :=
  [.v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15]

private theorem mem_nonzeroF16_iff {x : F16} : x ∈ nonzeroF16 ↔ x ≠ .v0 := by
  have hcons : allF16 = .v0 :: nonzeroF16 := rfl
  have hm := mem_allF16 x
  rw [hcons, List.mem_cons] at hm
  refine ⟨fun hx h0 ↦ ?_, fun hne ↦ hm.resolve_left hne⟩
  rw [h0] at hx
  simp [nonzeroF16] at hx

private def checkToFinXor : Bool :=
  allF16.all fun x ↦ allF16.all fun y ↦
    Nat.beq (x.xor y).toFin.val (x.toFin.val ^^^ y.toFin.val)

private theorem checkToFinXor_true : checkToFinXor = true := rfl

private theorem F16.toFin_xor (x y : F16) :
    (x.xor y).toFin.val = x.toFin.val ^^^ y.toFin.val := by
  have hc := checkToFinXor_true
  simp only [checkToFinXor, List.all_eq_true, Nat.beq_eq] at hc
  exact hc x (mem_allF16 x) y (mem_allF16 y)

private def F16.lin4 (c₀ c₁ c₂ c₃ x : F16) : F16 :=
  let (b0, b1, b2, b3) := x.toBits
  ((if b0 then c₀ else .v0).xor (if b1 then c₁ else .v0)).xor
    ((if b2 then c₂ else .v0).xor (if b3 then c₃ else .v0))

private theorem F16.lin4_v0 (a b c d : F16) : F16.lin4 a b c d .v0 = .v0 := rfl

private theorem F16.lin4_v1 (a b c d : F16) : F16.lin4 a b c d .v1 = a := by
  change (a.xor .v0).xor (F16.xor .v0 .v0) = a
  rw [F16.xor_zero, F16.xor_zero, F16.xor_zero]

private theorem F16.lin4_v2 (a b c d : F16) : F16.lin4 a b c d .v2 = b := by
  change (F16.xor .v0 b).xor (F16.xor .v0 .v0) = b
  rw [F16.zero_xor, F16.xor_zero, F16.xor_zero]

private theorem F16.lin4_v3 (a b c d : F16) : F16.lin4 a b c d .v3 = a.xor b := by
  change (a.xor b).xor (F16.xor .v0 .v0) = a.xor b
  rw [F16.xor_zero, F16.xor_zero]

private theorem F16.lin4_v4 (a b c d : F16) : F16.lin4 a b c d .v4 = c := by
  change (F16.xor .v0 .v0).xor (c.xor .v0) = c
  rw [F16.xor_zero, F16.xor_zero, F16.zero_xor]

private theorem F16.lin4_v8 (a b c d : F16) : F16.lin4 a b c d .v8 = d := by
  change (F16.xor .v0 .v0).xor (F16.xor .v0 d) = d
  rw [F16.xor_zero, F16.zero_xor, F16.zero_xor]

private theorem F16.cond_xor : ∀ (a b : Bool) (c : F16),
    (if bne a b then c else .v0) = (if a then c else .v0).xor (if b then c else .v0)
  | false, false, _ => (F16.xor_self .v0).symm
  | false, true, c => (F16.zero_xor c).symm
  | true, false, c => (F16.xor_zero c).symm
  | true, true, c => (F16.xor_self c).symm

private theorem F16.xor_four_swap (p q r s : F16) :
    (p.xor q).xor (r.xor s) = (p.xor r).xor (q.xor s) := by
  rw [F16.xor_assoc, ← F16.xor_assoc q, F16.xor_comm q r, F16.xor_assoc, ← F16.xor_assoc]

private theorem F16.lin4_xor (c₀ c₁ c₂ c₃ x y : F16) :
    F16.lin4 c₀ c₁ c₂ c₃ (x.xor y) =
      (F16.lin4 c₀ c₁ c₂ c₃ x).xor (F16.lin4 c₀ c₁ c₂ c₃ y) := by
  have hx : F16.lin4 c₀ c₁ c₂ c₃ (x.xor y) =
      ((if (x.xor y).toBits.1 then c₀ else .v0).xor
       (if (x.xor y).toBits.2.1 then c₁ else .v0)).xor
      ((if (x.xor y).toBits.2.2.1 then c₂ else .v0).xor
       (if (x.xor y).toBits.2.2.2 then c₃ else .v0)) := rfl
  rw [hx, F16.toBits_xor, F16.cond_xor, F16.cond_xor, F16.cond_xor, F16.cond_xor,
    F16.xor_four_swap (if x.toBits.1 then c₀ else .v0),
    F16.xor_four_swap (if x.toBits.2.2.1 then c₂ else .v0), F16.xor_four_swap]
  rfl

private theorem F16.lin4_comp (d₀ d₁ d₂ d₃ c₀ c₁ c₂ c₃ x : F16) :
    F16.lin4 d₀ d₁ d₂ d₃ (F16.lin4 c₀ c₁ c₂ c₃ x) =
      F16.lin4 (F16.lin4 d₀ d₁ d₂ d₃ c₀) (F16.lin4 d₀ d₁ d₂ d₃ c₁)
        (F16.lin4 d₀ d₁ d₂ d₃ c₂) (F16.lin4 d₀ d₁ d₂ d₃ c₃) x := by
  have hcond : ∀ (b : Bool) (c : F16),
      F16.lin4 d₀ d₁ d₂ d₃ (if b then c else .v0) =
        if b then F16.lin4 d₀ d₁ d₂ d₃ c else .v0
    | false, _ => rfl
    | true, _ => rfl
  have hexp : F16.lin4 c₀ c₁ c₂ c₃ x =
      ((if x.toBits.1 then c₀ else .v0).xor (if x.toBits.2.1 then c₁ else .v0)).xor
        ((if x.toBits.2.2.1 then c₂ else .v0).xor (if x.toBits.2.2.2 then c₃ else .v0)) := rfl
  rw [hexp, F16.lin4_xor, F16.lin4_xor, F16.lin4_xor, hcond, hcond, hcond, hcond]
  rfl

private theorem F16.decomp_bits : ∀ x : F16,
    x = ((if x.toBits.1 then F16.v1 else F16.v0).xor
      (if x.toBits.2.1 then F16.v2 else F16.v0)).xor
      ((if x.toBits.2.2.1 then F16.v4 else F16.v0).xor
       (if x.toBits.2.2.2 then F16.v8 else F16.v0))
  | .v0 => rfl | .v1 => rfl | .v2 => rfl | .v3 => rfl
  | .v4 => rfl | .v5 => rfl | .v6 => rfl | .v7 => rfl
  | .v8 => rfl | .v9 => rfl | .v10 => rfl | .v11 => rfl
  | .v12 => rfl | .v13 => rfl | .v14 => rfl | .v15 => rfl

private theorem F16.eq_lin4_of_map_xor (f : F16 → F16)
    (hf : ∀ x y : F16, f (x.xor y) = (f x).xor (f y)) (x : F16) :
    f x = F16.lin4 (f .v1) (f .v2) (f .v4) (f .v8) x := by
  have h0 : f .v0 = .v0 := by
    have h1 := hf .v0 .v0
    rw [F16.xor_self] at h1
    have h2 := congrArg (F16.xor (f .v0)) h1
    simpa [F16.xor_self, F16.xor_cancel_left, F16.xor_zero] using h2.symm
  have hc : ∀ (b : Bool) (y : F16), f (if b then y else .v0) = if b then f y else .v0
    | false, _ => h0
    | true, _ => rfl
  conv_lhs => rw [F16.decomp_bits x]
  rw [hf, hf, hf, hc, hc, hc, hc]
  rfl

private def F16.aff4 (c₀ c₁ c₂ c₃ t x : F16) : F16 := (F16.lin4 c₀ c₁ c₂ c₃ x).xor t

private def isGL4 (c₀ c₁ c₂ c₃ : F16) : Bool :=
  nonzeroF16.all fun x ↦ !(F16.lin4 c₀ c₁ c₂ c₃ x).beq .v0

private theorem isGL4_iff_injective {c₀ c₁ c₂ c₃ : F16} :
    isGL4 c₀ c₁ c₂ c₃ = true ↔ Function.Injective (F16.lin4 c₀ c₁ c₂ c₃) := by
  simp only [isGL4, List.all_eq_true, Bool.not_eq_true', F16.beq_eq_false_iff]
  refine ⟨fun h a b hab ↦ ?_, fun hinj x hx hzero ↦ ?_⟩
  · by_contra hne
    have hnz : a.xor b ≠ .v0 := fun hz ↦ hne (F16.xor_inj_left a (by rw [hz, F16.xor_self]))
    exact h _ (mem_nonzeroF16_iff.mpr hnz) (by rw [F16.lin4_xor, hab, F16.xor_self])
  · exact mem_nonzeroF16_iff.mp hx (hinj (hzero : F16.lin4 c₀ c₁ c₂ c₃ x = F16.lin4 _ _ _ _ .v0))

private theorem aff4_injective {c₀ c₁ c₂ c₃ : F16} (h : isGL4 c₀ c₁ c₂ c₃ = true) (t : F16) :
    Function.Injective (F16.aff4 c₀ c₁ c₂ c₃ t) :=
  fun _ _ hab ↦ isGL4_iff_injective.mp h (F16.xor_inj_right t hab)

private def memF16 (x : F16) (xs : List F16) : Bool := xs.any fun y ↦ x.beq y

private theorem memF16_iff {x : F16} {xs : List F16} : memF16 x xs = true ↔ x ∈ xs := by
  simp [memF16, F16.beq_iff]

private def subsetF16 (xs ys : List F16) : Bool := xs.all fun x ↦ memF16 x ys

private theorem subsetF16_iff {xs ys : List F16} : subsetF16 xs ys = true ↔ ∀ z ∈ xs, z ∈ ys := by
  simp [subsetF16, memF16_iff]

private inductive Orb3 | o0 | o1 | o2

private def orbToFin : Orb3 → Fin 3
  | .o0 => 0 | .o1 => 1 | .o2 => 2

private theorem orbToFin_inj : ∀ {a b : Orb3}, orbToFin a = orbToFin b → a = b
  | .o0, .o0, _ => rfl | .o1, .o1, _ => rfl | .o2, .o2, _ => rfl
  | .o0, .o1, h => nomatch h | .o0, .o2, h => nomatch h
  | .o1, .o0, h => nomatch h | .o1, .o2, h => nomatch h
  | .o2, .o0, h => nomatch h | .o2, .o1, h => nomatch h

private def Orb3.beq (a b : Orb3) : Bool := orbToFin a == orbToFin b

private theorem Orb3.beq_iff {a b : Orb3} : a.beq b = true ↔ a = b := by
  simp only [Orb3.beq, beq_iff_eq]
  exact ⟨orbToFin_inj, congrArg orbToFin⟩

private def f16Orb3 : F16 → Orb3 | .v0 => .o0 | .v1 => .o1 | _ => .o2

private def wList : Orb3 → List F16
  | .o0 => [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v8, .v9, .v10]
  | .o1 => [.v3, .v5, .v6, .v7, .v9, .v10, .v11, .v12, .v13, .v14]
  | .o2 => [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9]

private inductive I10 | i0 | i1 | i2 | i3 | i4 | i5 | i6 | i7 | i8 | i9

private def I10.toFin : I10 → Fin 10
  | .i0 => 0 | .i1 => 1 | .i2 => 2 | .i3 => 3 | .i4 => 4
  | .i5 => 5 | .i6 => 6 | .i7 => 7 | .i8 => 8 | .i9 => 9

private def I10.ofFin (i : Fin 10) : I10 :=
  match i.val with
  | 0 => .i0 | 1 => .i1 | 2 => .i2 | 3 => .i3 | 4 => .i4
  | 5 => .i5 | 6 => .i6 | 7 => .i7 | 8 => .i8 | _ => .i9

private theorem I10.ofFin_toFin : ∀ i : I10, I10.ofFin i.toFin = i
  | .i0 => rfl | .i1 => rfl | .i2 => rfl | .i3 => rfl | .i4 => rfl
  | .i5 => rfl | .i6 => rfl | .i7 => rfl | .i8 => rfl | .i9 => rfl

private theorem I10.toFin_ofFin (i : Fin 10) : (I10.ofFin i).toFin = i := by
  match i with
  | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl
  | ⟨5, _⟩ => rfl | ⟨6, _⟩ => rfl | ⟨7, _⟩ => rfl | ⟨8, _⟩ => rfl | ⟨9, _⟩ => rfl
  | ⟨_ + 10, hi⟩ => omega

private def i10Equiv : I10 ≃ Fin 10 := ⟨I10.toFin, I10.ofFin, I10.ofFin_toFin, I10.toFin_ofFin⟩

private local instance instDecidableEqI10 : DecidableEq I10 := fun a b ↦
  if h : a.toFin = b.toFin then isTrue (i10Equiv.injective h)
  else isFalse (fun hab ↦ h (congrArg I10.toFin hab))

private local instance instFintypeI10 : Fintype I10 := Fintype.ofEquiv (Fin 10) i10Equiv.symm

private local instance instFiniteI10 : Finite I10 := Finite.intro i10Equiv

private structure Vec10 where (e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 : F16)

private def Vec10.get (v : Vec10) : I10 → F16
  | .i0 => v.e0 | .i1 => v.e1 | .i2 => v.e2 | .i3 => v.e3 | .i4 => v.e4
  | .i5 => v.e5 | .i6 => v.e6 | .i7 => v.e7 | .i8 => v.e8 | .i9 => v.e9

private def Vec10.toList (v : Vec10) : List F16 :=
  [v.e0, v.e1, v.e2, v.e3, v.e4, v.e5, v.e6, v.e7, v.e8, v.e9]

private theorem mem_vec10_toList_get (v : Vec10) : ∀ i : I10, v.get i ∈ v.toList
  | .i0 => by simp [Vec10.toList, Vec10.get] | .i1 => by simp [Vec10.toList, Vec10.get]
  | .i2 => by simp [Vec10.toList, Vec10.get] | .i3 => by simp [Vec10.toList, Vec10.get]
  | .i4 => by simp [Vec10.toList, Vec10.get] | .i5 => by simp [Vec10.toList, Vec10.get]
  | .i6 => by simp [Vec10.toList, Vec10.get] | .i7 => by simp [Vec10.toList, Vec10.get]
  | .i8 => by simp [Vec10.toList, Vec10.get] | .i9 => by simp [Vec10.toList, Vec10.get]

private theorem mem_vec10_toList_iff {v : Vec10} {x : F16} :
    x ∈ v.toList ↔ ∃ i : I10, v.get i = x := by
  constructor
  · intro hx
    simp only [Vec10.toList, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [⟨.i0, rfl⟩, ⟨.i1, rfl⟩, ⟨.i2, rfl⟩, ⟨.i3, rfl⟩, ⟨.i4, rfl⟩,
            ⟨.i5, rfl⟩, ⟨.i6, rfl⟩, ⟨.i7, rfl⟩, ⟨.i8, rfl⟩, ⟨.i9, rfl⟩]
  · rintro ⟨i, rfl⟩
    exact mem_vec10_toList_get v i

private def wVec : Orb3 → Vec10
  | .o0 => ⟨.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v8, .v9, .v10⟩
  | .o1 => ⟨.v3, .v5, .v6, .v7, .v9, .v10, .v11, .v12, .v13, .v14⟩
  | .o2 => ⟨.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9⟩

private theorem wVec_toList : ∀ o : Orb3, (wVec o).toList = wList o
  | .o0 => rfl | .o1 => rfl | .o2 => rfl

private theorem perm_of_subset_range {u₁ u₂ : I10 → F16} (hu₁ : Function.Injective u₁)
    (hsub : ∀ i : I10, ∃ j : I10, u₁ i = u₂ j) :
    ∃ p : Equiv.Perm I10, ∀ i : I10, u₁ i = u₂ (p i) := by
  let pFun : I10 → I10 := fun i ↦ (hsub i).choose
  have hp_eq : ∀ i : I10, u₁ i = u₂ (pFun i) := fun i ↦ (hsub i).choose_spec
  have hp_inj : Function.Injective pFun := fun i₁ i₂ h ↦
    hu₁ ((hp_eq i₁).trans ((congrArg u₂ h).trans (hp_eq i₂).symm))
  exact ⟨Equiv.ofBijective pFun (Finite.injective_iff_bijective.mp hp_inj), hp_eq⟩

private theorem perm_of_setEq_wList {f : I10 → F16} (hf : Function.Injective f)
    {orb : Orb3} (hmem : ∀ i : I10, f i ∈ wList orb) :
    ∃ p : Equiv.Perm I10, ∀ i : I10, f i = (wVec orb).get (p i) := by
  refine perm_of_subset_range hf fun i ↦ ?_
  have hm : f i ∈ (wVec orb).toList := by
    rw [wVec_toList]
    exact hmem i
  rcases mem_vec10_toList_iff.mp hm with ⟨j, hj⟩
  exact ⟨j, hj.symm⟩

private def k17Nats : List Nat :=
  [0xf84210843210, 0xf82410854210, 0xf82140864210, 0xbc6540874210, 0xf28410984210,
   0xf28140a84210, 0xb6c540b84210, 0xf21840c84210, 0xb65c40d84210, 0xb654c0e84210,
   0x084211f84210, 0xe84212543210, 0xe84122643210, 0xe84322743210, 0xe81422654210,
   0xe83422754210, 0xe85422764210]

private theorem card_f16 : Fintype.card F16 = 16 := by
  rw [Fintype.card_congr f16Equiv, Fintype.card_fin]

private def setEqF16 (xs ys : List F16) : Bool := subsetF16 xs ys && subsetF16 ys xs

private def decodeK17Nat (n : Nat) : List F16 × Orb3 × (F16 × F16 × F16 × F16) × F16 :=
  match unpackF16 uf12 n with
  | [k0, k1, k2, k3, k4, k5, co, x0, x1, x2, x3, sh] =>
    ([k0, k1, k2, k3, k4, k5], f16Orb3 co, (x0, x1, x2, x3), sh)
  | _ => ([], .o0, (.v1, .v2, .v4, .v8), .v0)

private def std17KSets : List (List F16) :=
  (allF16.filter fun z ↦ !memF16 z [.v0, .v1, .v2, .v4, .v8]).map
    (fun z ↦ [.v0, .v1, .v2, .v4, .v8, z]) ++
  [[.v0, .v1, .v2, .v4, .v3, .v5], [.v0, .v1, .v2, .v4, .v3, .v6],
   [.v0, .v1, .v2, .v4, .v3, .v7], [.v0, .v1, .v2, .v4, .v5, .v6],
   [.v0, .v1, .v2, .v4, .v5, .v7], [.v0, .v1, .v2, .v4, .v6, .v7]]

private def checkK17Table : Bool :=
  std17KSets.all fun kSet ↦
    k17Nats.any fun n ↦
      let (kRef, orb, (x0, x1, x2, x3), shift) := decodeK17Nat n
      setEqF16 kSet kRef && isGL4 x0 x1 x2 x3 &&
      subsetF16 ((allF16.filter fun x ↦ !memF16 x kSet).map (F16.aff4 x0 x1 x2 x3 shift))
        (wList orb)

private theorem checkK17Table_true : checkK17Table = true := rfl

private theorem lin4_low8_eq (b₀ b₁ b₂ b₃ y : F16) (hy : y.toBits.2.2.2 = false) :
    F16.lin4 b₀ b₁ b₂ b₃ y = F16.lin4 b₀ b₁ b₂ .v0 y := by
  change ((if y.toBits.1 then b₀ else .v0).xor (if y.toBits.2.1 then b₁ else .v0)).xor
      ((if y.toBits.2.2.1 then b₂ else .v0).xor (if y.toBits.2.2.2 then b₃ else .v0)) =
    ((if y.toBits.1 then b₀ else .v0).xor (if y.toBits.2.1 then b₁ else .v0)).xor
      ((if y.toBits.2.2.1 then b₂ else .v0).xor (if y.toBits.2.2.2 then .v0 else .v0))
  rw [hy]
  simp

private theorem lin4_xor_v8 (b₀ b₁ b₂ b₃ y : F16) (hy : y.toBits.2.2.2 = false) :
    F16.lin4 b₀ b₁ b₂ b₃ (y.xor .v8) = (F16.lin4 b₀ b₁ b₂ .v0 y).xor b₃ := by
  rw [F16.lin4_xor, F16.lin4_v8, lin4_low8_eq b₀ b₁ b₂ b₃ y hy]

private theorem isGL4_of_basis {b₀ b₁ b₂ b₃ : F16}
    (hb₀ : b₀ ≠ .v0) (hb₁0 : b₁ ≠ .v0) (hb₁ : b₁ ≠ b₀)
    (hb₂ : b₂ ∉ ({.v0, b₀, b₁, b₀.xor b₁} : Finset F16))
    (hb₃ : ∀ x : F16, x.toBits.2.2.2 = false → b₃ ≠ F16.lin4 b₀ b₁ b₂ .v0 x) :
    isGL4 b₀ b₁ b₂ b₃ = true := by
  simp only [isGL4, List.all_eq_true, Bool.not_eq_true', F16.beq_eq_false_iff]
  intro x hx hzero
  have hne0 : x ≠ .v0 := mem_nonzeroF16_iff.mp hx
  cases hx8 : x.toBits.2.2.2
  · cases x
    · exact hne0 rfl
    · rw [F16.lin4_v1] at hzero
      exact hb₀ hzero
    · rw [F16.lin4_v2] at hzero
      exact hb₁0 hzero
    · rw [F16.lin4_v3] at hzero
      exact hb₁ (F16.xor_inj_left b₀ (by rw [hzero, F16.xor_self])).symm
    · rw [F16.lin4_v4] at hzero
      exact hb₂ (by simp [hzero])
    · have hexp : F16.lin4 b₀ b₁ b₂ b₃ .v5 = b₀.xor b₂ := by
        change F16.lin4 b₀ b₁ b₂ b₃ (F16.v1.xor .v4) = _
        rw [F16.lin4_xor, F16.lin4_v1, F16.lin4_v4]
      rw [hexp] at hzero
      have hb2_eq : b₂ = b₀ := F16.xor_inj_left b₀ (by rw [hzero, F16.xor_self])
      exact hb₂ (by simp [hb2_eq])
    · have hexp : F16.lin4 b₀ b₁ b₂ b₃ .v6 = b₁.xor b₂ := by
        change F16.lin4 b₀ b₁ b₂ b₃ (F16.v2.xor .v4) = _
        rw [F16.lin4_xor, F16.lin4_v2, F16.lin4_v4]
      rw [hexp] at hzero
      have hb2_eq : b₂ = b₁ := F16.xor_inj_left b₁ (by rw [hzero, F16.xor_self])
      exact hb₂ (by simp [hb2_eq])
    · have hexp : F16.lin4 b₀ b₁ b₂ b₃ .v7 = (b₀.xor b₁).xor b₂ := by
        change F16.lin4 b₀ b₁ b₂ b₃ (F16.v3.xor .v4) = _
        rw [F16.lin4_xor, F16.lin4_v3, F16.lin4_v4]
      rw [hexp] at hzero
      have hb2_eq : b₂ = b₀.xor b₁ :=
        F16.xor_inj_left (b₀.xor b₁) (by rw [hzero, F16.xor_self])
      exact hb₂ (by simp [hb2_eq])
    · cases hx8
    · cases hx8
    · cases hx8
    · cases hx8
    · cases hx8
    · cases hx8
    · cases hx8
    · cases hx8
  · let y := x.xor .v8
    have hy8 : y.toBits.2.2.2 = false := by
      dsimp [y]
      rw [F16.toBits_xor, hx8]
      rfl
    have hx_eq : x = y.xor .v8 := (F16.xor_cancel_right x .v8).symm
    rw [hx_eq, lin4_xor_v8 b₀ b₁ b₂ b₃ y hy8] at hzero
    have hb3_eq : b₃ = F16.lin4 b₀ b₁ b₂ .v0 y :=
      F16.xor_inj_left (F16.lin4 b₀ b₁ b₂ .v0 y) (by rw [hzero, F16.xor_self])
    exact hb₃ y hy8 hb3_eq

private def eqListF16 : List F16 → List F16 → Bool
  | [], [] => true
  | x :: xs, y :: ys => x.beq y && eqListF16 xs ys
  | _, _ => false

private def memListListF16 (xs : List F16) (xss : List (List F16)) : Bool :=
  xss.any fun ys ↦ eqListF16 xs ys

private theorem memListListF16_true {xs : List F16} {xss : List (List F16)}
    (h : memListListF16 xs xss = true) : xs ∈ xss := by
  have hbeq : ∀ a b : List F16, eqListF16 a b = true → a = b := by
    intro a
    induction a with
    | nil =>
      intro b hb
      cases b with
      | nil => rfl
      | cons _ _ => nomatch hb
    | cons x tl ih =>
      intro b hb
      cases b with
      | nil => nomatch hb
      | cons y tl' =>
        simp only [eqListF16, Bool.and_eq_true, F16.beq_iff] at hb
        rw [hb.1, ih tl' hb.2]
  rcases List.any_eq_true.mp h with ⟨ys, hys, heq⟩
  rwa [hbeq xs ys heq]

private theorem k0_in_std17 {K₀ : Finset F16} (hcard : K₀.card = 6)
    (h0 : .v0 ∈ K₀) (h1 : .v1 ∈ K₀) (h2 : .v2 ∈ K₀) (h4 : .v4 ∈ K₀)
    (hcase : .v8 ∈ K₀ ∨ ∀ w ∈ K₀, w.toBits.2.2.2 = false) :
    ∃ kSet ∈ std17KSets, ∀ x : F16, x ∈ kSet ↔ x ∈ K₀ := by
  rcases hcase with h8 | hlow
  · let base : Finset F16 := {.v0, .v1, .v2, .v4, .v8}
    have hsub : base ⊆ K₀ := fun x hx ↦ by
      simp only [base, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact h0
      · exact h1
      · exact h2
      · exact h4
      · exact h8
    have hbase_card : base.card = 5 := by simp [base]
    have hdcard : (K₀ \ base).card = 1 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hcard, hbase_card]
    obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hdcard
    have hz_mem : z ∈ K₀ \ base := hz ▸ Finset.mem_singleton_self z
    rcases Finset.mem_sdiff.mp hz_mem with ⟨hzK, hznb⟩
    refine ⟨[.v0, .v1, .v2, .v4, .v8, z], ?_, fun x ↦ ?_⟩
    · have hzn : memF16 z [.v0, .v1, .v2, .v4, .v8] = false := by
        rw [Bool.eq_false_iff, ne_eq, memF16_iff]
        exact fun hm ↦ hznb (by simpa [base] using hm)
      refine List.mem_append_left _ (List.mem_map.mpr ⟨z, ?_, rfl⟩)
      rw [List.mem_filter, hzn]
      exact ⟨mem_allF16 z, rfl⟩
    · constructor
      · simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro (rfl | rfl | rfl | rfl | rfl | rfl)
        · exact h0
        · exact h1
        · exact h2
        · exact h4
        · exact h8
        · exact hzK
      · intro hx
        by_cases hxb : x ∈ base
        · simp only [base, Finset.mem_insert, Finset.mem_singleton] at hxb
          rcases hxb with rfl | rfl | rfl | rfl | rfl
          · simp
          · simp
          · simp
          · simp
          · simp
        · have hxs : x ∈ K₀ \ base := Finset.mem_sdiff.mpr ⟨hx, hxb⟩
          rw [hz, Finset.mem_singleton] at hxs
          subst hxs
          simp
  · let base4 : Finset F16 := {.v0, .v1, .v2, .v4}
    have hsub4 : base4 ⊆ K₀ := fun x hx ↦ by
      simp only [base4, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact h0
      · exact h1
      · exact h2
      · exact h4
    have hbase4_card : base4.card = 4 := by simp [base4]
    have hd2 : (K₀ \ base4).card = 2 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub4, hcard, hbase4_card]
    obtain ⟨a, b, hab, hpair⟩ := Finset.card_eq_two.mp hd2
    have ha_mem : a ∈ K₀ \ base4 := hpair ▸ Finset.mem_insert_self a {b}
    have hb_mem : b ∈ K₀ \ base4 := hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
    rcases Finset.mem_sdiff.mp ha_mem with ⟨haK, hanb⟩
    rcases Finset.mem_sdiff.mp hb_mem with ⟨hbK, hbnb⟩
    have h3567 : ∀ w : F16, w.toBits.2.2.2 = false → w ∉ base4 →
        w = .v3 ∨ w = .v5 ∨ w = .v6 ∨ w = .v7 := by
      intro w hw hwn
      cases w with
      | v0 => exact absurd (by simp [base4]) hwn
      | v1 => exact absurd (by simp [base4]) hwn
      | v2 => exact absurd (by simp [base4]) hwn
      | v3 => exact Or.inl rfl
      | v4 => exact absurd (by simp [base4]) hwn
      | v5 => exact Or.inr (Or.inl rfl)
      | v6 => exact Or.inr (Or.inr (Or.inl rfl))
      | v7 => exact Or.inr (Or.inr (Or.inr rfl))
      | v8 => nomatch hw
      | v9 => nomatch hw
      | v10 => nomatch hw
      | v11 => nomatch hw
      | v12 => nomatch hw
      | v13 => nomatch hw
      | v14 => nomatch hw
      | v15 => nomatch hw
    have ha_3567 := h3567 a (hlow a haK) hanb
    have hb_3567 := h3567 b (hlow b hbK) hbnb
    have hK_eq : ∀ x : F16, x ∈ K₀ ↔ x = .v0 ∨ x = .v1 ∨ x = .v2 ∨ x = .v4 ∨ x = a ∨ x = b := by
      intro x
      constructor
      · intro hx
        by_cases hxb : x ∈ base4
        · simp only [base4, Finset.mem_insert, Finset.mem_singleton] at hxb
          rcases hxb with rfl | rfl | rfl | rfl
          · simp
          · simp
          · simp
          · simp
        · have hxs : x ∈ K₀ \ base4 := Finset.mem_sdiff.mpr ⟨hx, hxb⟩
          rw [hpair, Finset.mem_insert, Finset.mem_singleton] at hxs
          rcases hxs with rfl | rfl
          · simp
          · simp
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
        · exact h0
        · exact h1
        · exact h2
        · exact h4
        · exact haK
        · exact hbK
    have hpair_std : ∀ (u v : F16),
        [.v0, .v1, .v2, .v4, u, v] ∈ std17KSets → (a = u ∧ b = v ∨ a = v ∧ b = u) →
        ∃ kSet ∈ std17KSets, ∀ x : F16, x ∈ kSet ↔ x ∈ K₀ := by
      rintro u v hmem (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · refine ⟨[.v0, .v1, .v2, .v4, a, b], hmem, fun x ↦ ?_⟩
        rw [hK_eq]
        simp only [List.mem_cons, List.not_mem_nil, or_false]
      · refine ⟨[.v0, .v1, .v2, .v4, b, a], hmem, fun x ↦ ?_⟩
        rw [hK_eq, or_comm (a := x = a) (b := x = b)]
        simp only [List.mem_cons, List.not_mem_nil, or_false]
    have hm35 : [.v0, .v1, .v2, .v4, .v3, .v5] ∈ std17KSets := memListListF16_true rfl
    have hm36 : [.v0, .v1, .v2, .v4, .v3, .v6] ∈ std17KSets := memListListF16_true rfl
    have hm37 : [.v0, .v1, .v2, .v4, .v3, .v7] ∈ std17KSets := memListListF16_true rfl
    have hm56 : [.v0, .v1, .v2, .v4, .v5, .v6] ∈ std17KSets := memListListF16_true rfl
    have hm57 : [.v0, .v1, .v2, .v4, .v5, .v7] ∈ std17KSets := memListListF16_true rfl
    have hm67 : [.v0, .v1, .v2, .v4, .v6, .v7] ∈ std17KSets := memListListF16_true rfl
    rcases ha_3567 with rfl | rfl | rfl | rfl
    · rcases hb_3567 with rfl | rfl | rfl | rfl
      · exact absurd rfl hab
      · exact hpair_std .v3 .v5 hm35 (Or.inl ⟨rfl, rfl⟩)
      · exact hpair_std .v3 .v6 hm36 (Or.inl ⟨rfl, rfl⟩)
      · exact hpair_std .v3 .v7 hm37 (Or.inl ⟨rfl, rfl⟩)
    · rcases hb_3567 with rfl | rfl | rfl | rfl
      · exact hpair_std .v3 .v5 hm35 (Or.inr ⟨rfl, rfl⟩)
      · exact absurd rfl hab
      · exact hpair_std .v5 .v6 hm56 (Or.inl ⟨rfl, rfl⟩)
      · exact hpair_std .v5 .v7 hm57 (Or.inl ⟨rfl, rfl⟩)
    · rcases hb_3567 with rfl | rfl | rfl | rfl
      · exact hpair_std .v3 .v6 hm36 (Or.inr ⟨rfl, rfl⟩)
      · exact hpair_std .v5 .v6 hm56 (Or.inr ⟨rfl, rfl⟩)
      · exact absurd rfl hab
      · exact hpair_std .v6 .v7 hm67 (Or.inl ⟨rfl, rfl⟩)
    · rcases hb_3567 with rfl | rfl | rfl | rfl
      · exact hpair_std .v3 .v7 hm37 (Or.inr ⟨rfl, rfl⟩)
      · exact hpair_std .v5 .v7 hm57 (Or.inr ⟨rfl, rfl⟩)
      · exact hpair_std .v6 .v7 hm67 (Or.inr ⟨rfl, rfl⟩)
      · exact absurd rfl hab

private theorem canonicalize_ten_embedding (u : I10 → F16) (hu : Function.Injective u) :
    ∃ (orb : Orb3) (c₀ c₁ c₂ c₃ t : F16) (p : Equiv.Perm I10),
      isGL4 c₀ c₁ c₂ c₃ = true ∧
        ∀ i : I10, F16.aff4 c₀ c₁ c₂ c₃ t (u i) = (wVec orb).get (p i) := by
  let S : Finset F16 := Finset.univ.image u
  have hScard : S.card = 10 := by
    rw [Finset.card_image_of_injective _ hu, Finset.card_univ, Fintype.card_congr i10Equiv,
      Fintype.card_fin]
  let K : Finset F16 := Sᶜ
  have hKcard : K.card = 6 := by rw [Finset.card_compl, card_f16, hScard]
  obtain ⟨k₀, hk₀⟩ := Finset.card_pos.mp (by omega : 0 < K.card)
  let K₁ : Finset F16 := K.image (F16.xor k₀)
  have hK₁card : K₁.card = 6 := by
    rw [Finset.card_image_of_injective _ (F16.xor_inj_left k₀), hKcard]
  have h0_K₁ : .v0 ∈ K₁ := Finset.mem_image.mpr ⟨k₀, hk₀, F16.xor_self k₀⟩
  have he0_card : (K₁.erase .v0).card = 5 := by
    have := Finset.card_erase_add_one h0_K₁
    omega
  obtain ⟨b₀, hb₀_mem⟩ := Finset.card_pos.mp (by omega : 0 < (K₁.erase .v0).card)
  rcases Finset.mem_erase.mp hb₀_mem with ⟨hb₀_ne0, hb₀_K₁⟩
  have he1_card : ((K₁.erase .v0).erase b₀).card = 4 := by
    have := Finset.card_erase_add_one hb₀_mem
    omega
  obtain ⟨b₁, hb₁_mem⟩ := Finset.card_pos.mp (by omega : 0 < ((K₁.erase .v0).erase b₀).card)
  rcases Finset.mem_erase.mp hb₁_mem with ⟨hb₁_neb₀, hb₁_er0⟩
  rcases Finset.mem_erase.mp hb₁_er0 with ⟨hb₁_ne0, hb₁_K₁⟩
  let span₂ : Finset F16 := {.v0, b₀, b₁, b₀.xor b₁}
  have hspan₂_le : span₂.card ≤ 4 :=
    le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ
      (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (Finset.card_insert_le _ _))))
  have hsdiff₂_pos : 0 < (K₁ \ span₂).card := by
    have := Finset.card_sdiff_add_card_inter K₁ span₂
    have : (K₁ ∩ span₂).card ≤ span₂.card := Finset.card_le_card Finset.inter_subset_right
    omega
  obtain ⟨b₂, hb₂_sdiff⟩ := Finset.card_pos.mp hsdiff₂_pos
  rcases Finset.mem_sdiff.mp hb₂_sdiff with ⟨hb₂_K₁, hb₂_nspan⟩
  let low8 : Finset F16 := {.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7}
  let span₃ : Finset F16 := low8.image (F16.lin4 b₀ b₁ b₂ .v0)
  have hlow8_card : low8.card ≤ 8 := by
    dsimp [low8]
    exact le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ
      (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ
      (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ
      (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ
      (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ
      (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ
      (Finset.card_insert_le _ _))))))))))))
  have hspan₃_le : span₃.card ≤ 8 := le_trans Finset.card_image_le hlow8_card
  have hmem_low8 : ∀ x : F16, x.toBits.2.2.2 = false ↔ x ∈ low8
    | .v0 => by simp [low8, F16.toBits] | .v1 => by simp [low8, F16.toBits]
    | .v2 => by simp [low8, F16.toBits] | .v3 => by simp [low8, F16.toBits]
    | .v4 => by simp [low8, F16.toBits] | .v5 => by simp [low8, F16.toBits]
    | .v6 => by simp [low8, F16.toBits] | .v7 => by simp [low8, F16.toBits]
    | .v8 => by simp [low8, F16.toBits] | .v9 => by simp [low8, F16.toBits]
    | .v10 => by simp [low8, F16.toBits] | .v11 => by simp [low8, F16.toBits]
    | .v12 => by simp [low8, F16.toBits] | .v13 => by simp [low8, F16.toBits]
    | .v14 => by simp [low8, F16.toBits] | .v15 => by simp [low8, F16.toBits]
  have hb₃_exists : ∃ b₃ : F16, (b₃ ∉ span₃) ∧ (b₃ ∈ K₁ ∨ K₁ ⊆ span₃) := by
    by_cases hsub3 : K₁ ⊆ span₃
    · have huniv_pos : 0 < (Finset.univ \ span₃).card := by
        have := Finset.card_sdiff_add_card_inter (Finset.univ : Finset F16) span₃
        have hle : (Finset.univ ∩ span₃).card ≤ span₃.card :=
          Finset.card_le_card Finset.inter_subset_right
        have huc : (Finset.univ : Finset F16).card = 16 := card_f16
        omega
      obtain ⟨b₃, hb₃⟩ := Finset.card_pos.mp huniv_pos
      exact ⟨b₃, (Finset.mem_sdiff.mp hb₃).2, Or.inr hsub3⟩
    · obtain ⟨b₃, hb₃K, hb₃n⟩ := Finset.not_subset.mp hsub3
      exact ⟨b₃, hb₃n, Or.inl hb₃K⟩
  obtain ⟨b₃, hb₃_nspan, hb₃_case⟩ := hb₃_exists
  have hGL_b : isGL4 b₀ b₁ b₂ b₃ = true :=
    isGL4_of_basis hb₀_ne0 hb₁_ne0 hb₁_neb₀ hb₂_nspan fun x hx heq ↦
      hb₃_nspan (Finset.mem_image.mpr ⟨x, (hmem_low8 x).mp hx, heq.symm⟩)
  let L_eq : F16 ≃ F16 :=
    Equiv.ofBijective (F16.lin4 b₀ b₁ b₂ b₃)
      (Finite.injective_iff_bijective.mp (isGL4_iff_injective.mp hGL_b))
  have hL_symm_xor : ∀ x y : F16, L_eq.symm (x.xor y) = (L_eq.symm x).xor (L_eq.symm y) := by
    intro x y
    apply L_eq.injective
    change F16.lin4 b₀ b₁ b₂ b₃ (L_eq.symm (x.xor y)) =
      F16.lin4 b₀ b₁ b₂ b₃ ((L_eq.symm x).xor (L_eq.symm y))
    rw [F16.lin4_xor]
    exact (L_eq.apply_symm_apply (x.xor y)).trans
      (congrArg₂ F16.xor (L_eq.apply_symm_apply x).symm (L_eq.apply_symm_apply y).symm)
  let inv0 := L_eq.symm .v1
  let inv1 := L_eq.symm .v2
  let inv2 := L_eq.symm .v4
  let inv3 := L_eq.symm .v8
  have hL_symm_eq : ∀ x : F16, L_eq.symm x = F16.lin4 inv0 inv1 inv2 inv3 x :=
    F16.eq_lin4_of_map_xor L_eq.symm hL_symm_xor
  let K₀ : Finset F16 := K₁.image L_eq.symm
  have hK₀_card : K₀.card = 6 := by
    rw [Finset.card_image_of_injective _ L_eq.symm.injective, hK₁card]
  have hL_0 : L_eq .v0 = .v0 := rfl
  have hL_1 : L_eq .v1 = b₀ := F16.lin4_v1 b₀ b₁ b₂ b₃
  have hL_2 : L_eq .v2 = b₁ := F16.lin4_v2 b₀ b₁ b₂ b₃
  have hL_4 : L_eq .v4 = b₂ := F16.lin4_v4 b₀ b₁ b₂ b₃
  have hL_8 : L_eq .v8 = b₃ := F16.lin4_v8 b₀ b₁ b₂ b₃
  have h0_K₀ : .v0 ∈ K₀ :=
    Finset.mem_image.mpr ⟨.v0, h0_K₁, L_eq.injective (by rw [L_eq.apply_symm_apply, hL_0])⟩
  have h1_K₀ : .v1 ∈ K₀ := Finset.mem_image.mpr ⟨b₀, hb₀_K₁, by rw [← hL_1, L_eq.symm_apply_apply]⟩
  have h2_K₀ : .v2 ∈ K₀ := Finset.mem_image.mpr ⟨b₁, hb₁_K₁, by rw [← hL_2, L_eq.symm_apply_apply]⟩
  have h4_K₀ : .v4 ∈ K₀ := Finset.mem_image.mpr ⟨b₂, hb₂_K₁, by rw [← hL_4, L_eq.symm_apply_apply]⟩
  have hcase_K₀ : .v8 ∈ K₀ ∨ ∀ w ∈ K₀, w.toBits.2.2.2 = false := by
    rcases hb₃_case with hb₃K | hsub3
    · exact Or.inl (Finset.mem_image.mpr ⟨b₃, hb₃K, by rw [← hL_8, L_eq.symm_apply_apply]⟩)
    · refine Or.inr fun w hw ↦ ?_
      rcases Finset.mem_image.mp hw with ⟨y, hyK, rfl⟩
      rcases Finset.mem_image.mp (hsub3 hyK) with ⟨x, hxlow, rfl⟩
      have hx8 : x.toBits.2.2.2 = false := (hmem_low8 x).mpr hxlow
      have hLw : L_eq x = F16.lin4 b₀ b₁ b₂ .v0 x := lin4_low8_eq b₀ b₁ b₂ b₃ x hx8
      rw [← hLw, L_eq.symm_apply_apply]
      exact hx8
  obtain ⟨kSet, hkSet_mem, hkSet_iff⟩ := k0_in_std17 hK₀_card h0_K₀ h1_K₀ h2_K₀ h4_K₀ hcase_K₀
  have hk17 := checkK17Table_true
  simp only [checkK17Table, List.all_eq_true, List.any_eq_true] at hk17
  obtain ⟨n, _, hn_ok⟩ := hk17 kSet hkSet_mem
  rcases hd : decodeK17Nat n with ⟨_, orb, ⟨g₀, g₁, g₂, g₃⟩, shift⟩
  rw [hd] at hn_ok
  simp only [Bool.and_eq_true, subsetF16_iff] at hn_ok
  rcases hn_ok with ⟨⟨_, hGL_g⟩, hsub_g⟩
  let m₀ := F16.lin4 g₀ g₁ g₂ g₃ inv0
  let m₁ := F16.lin4 g₀ g₁ g₂ g₃ inv1
  let m₂ := F16.lin4 g₀ g₁ g₂ g₃ inv2
  let m₃ := F16.lin4 g₀ g₁ g₂ g₃ inv3
  let totShift := (F16.lin4 m₀ m₁ m₂ m₃ k₀).xor shift
  have hGL_comp : ∀ z : F16, F16.lin4 m₀ m₁ m₂ m₃ z = F16.lin4 g₀ g₁ g₂ g₃ (L_eq.symm z) := by
    intro z
    rw [hL_symm_eq z, F16.lin4_comp]
  have hcomp : ∀ x : F16,
      F16.aff4 m₀ m₁ m₂ m₃ totShift x = F16.aff4 g₀ g₁ g₂ g₃ shift (L_eq.symm (k₀.xor x)) := by
    intro x
    dsimp only [F16.aff4, totShift]
    rw [hL_symm_xor k₀ x, F16.lin4_xor, ← hGL_comp k₀, ← hGL_comp x,
      ← F16.xor_assoc, F16.xor_comm (F16.lin4 m₀ m₁ m₂ m₃ x)]
  have hm_inj : Function.Injective (F16.lin4 m₀ m₁ m₂ m₃) := fun x y hxy ↦ by
    rw [hGL_comp x, hGL_comp y] at hxy
    exact L_eq.symm.injective (isGL4_iff_injective.mp hGL_g hxy)
  have hGL_m : isGL4 m₀ m₁ m₂ m₃ = true := isGL4_iff_injective.mpr hm_inj
  have himg_mem : ∀ i : I10, F16.aff4 m₀ m₁ m₂ m₃ totShift (u i) ∈ wList orb := by
    intro i
    rw [hcomp (u i)]
    refine hsub_g _ (List.mem_map.mpr ⟨L_eq.symm (k₀.xor (u i)), ?_, rfl⟩)
    rw [List.mem_filter, Bool.not_eq_true', ← Bool.not_eq_true, memF16_iff, hkSet_iff]
    refine ⟨mem_allF16 _, fun hmemK₀ ↦ ?_⟩
    rcases Finset.mem_image.mp hmemK₀ with ⟨y, hyK₁, hy_eq⟩
    rcases Finset.mem_image.mp hyK₁ with ⟨z, hzK, hz_eq⟩
    have hzu : z = u i := F16.xor_inj_left k₀ (hz_eq.trans (L_eq.symm.injective hy_eq))
    exact (Finset.mem_compl.mp hzK) (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hzu.symm⟩)
  obtain ⟨p, hp⟩ := perm_of_setEq_wList ((aff4_injective hGL_m totShift).comp hu) himg_mem
  exact ⟨orb, m₀, m₁, m₂, m₃, totShift, p, hGL_m, hp⟩

private def allOrb3 : List Orb3 := [.o0, .o1, .o2]

private theorem mem_allOrb3 : ∀ o : Orb3, o ∈ allOrb3
  | .o0 => by simp [allOrb3] | .o1 => by simp [allOrb3] | .o2 => by simp [allOrb3]

private def allI10 : List I10 := [.i0, .i1, .i2, .i3, .i4, .i5, .i6, .i7, .i8, .i9]

private theorem mem_allI10 : ∀ i : I10, i ∈ allI10
  | .i0 => by simp [allI10] | .i1 => by simp [allI10] | .i2 => by simp [allI10]
  | .i3 => by simp [allI10] | .i4 => by simp [allI10] | .i5 => by simp [allI10]
  | .i6 => by simp [allI10] | .i7 => by simp [allI10] | .i8 => by simp [allI10]
  | .i9 => by simp [allI10]

private def checkWVecFormula : Bool :=
  allOrb3.all fun orb ↦ allI10.all fun j ↦
    Nat.beq ((wVec orb).get j).toFin.val
      (match (orbToFin orb).val, j.toFin.val with
       | 0, k => if k < 7 then k else k + 1
       | 1, k => if k = 0 then 3 else if k < 4 then k + 4 else k + 5
       | _, k => k)

private theorem checkWVecFormula_true : checkWVecFormula = true := rfl

private theorem wVec_val_formula (orb : Orb3) (j : I10) :
    ((wVec orb).get j).toFin.val =
      match (orbToFin orb).val, j.toFin.val with
      | 0, k => if k < 7 then k else k + 1
      | 1, k => if k = 0 then 3 else if k < 4 then k + 4 else k + 5
      | _, k => k := by
  have hc := checkWVecFormula_true
  simp only [checkWVecFormula, List.all_eq_true, Nat.beq_eq] at hc
  exact hc orb (mem_allOrb3 orb) j (mem_allI10 j)

/-- Every injective `10`-element family `u : Fin 10 → Fin 16` is equivalent under `AGL(4, 𝔽₂)` and
reindexing to one of three canonical `10`-element subsets of `Fin 16`. -/
theorem exists_canonical_ten_orbit_fin16 {u : Fin 10 → Fin 16} (hu : Function.Injective u) :
    ∃ (orb : Fin 3) (L : Equiv.Perm (Fin 16)) (t : Fin 16) (p : Equiv.Perm (Fin 10)),
      (∀ x y : Fin 16,
        (L ⟨x.val ^^^ y.val, Nat.xor_lt_two_pow (n := 4) x.isLt y.isLt⟩).val =
          (L x).val ^^^ (L y).val) ∧
      ∀ i : Fin 10,
        (L (u i)).val ^^^ t.val =
          match orb.val, (p i).val with
          | 0, k => if k < 7 then k else k + 1
          | 1, k => if k = 0 then 3 else if k < 4 then k + 4 else k + 5
          | _, k => k := by
  let u₀ : I10 → F16 := fun i ↦ F16.ofFin (u i.toFin)
  have hu₀ : Function.Injective u₀ :=
    f16Equiv.symm.injective.comp (hu.comp i10Equiv.injective)
  obtain ⟨orb, c₀, c₁, c₂, c₃, sh, p₀, hGL, hp₀⟩ := canonicalize_ten_embedding u₀ hu₀
  let L_f16 : Equiv.Perm F16 :=
    Equiv.ofBijective (F16.lin4 c₀ c₁ c₂ c₃)
      (Finite.injective_iff_bijective.mp (isGL4_iff_injective.mp hGL))
  let L : Equiv.Perm (Fin 16) := f16Equiv.symm.trans (L_f16.trans f16Equiv)
  let p : Equiv.Perm (Fin 10) := i10Equiv.symm.trans (p₀.trans i10Equiv)
  refine ⟨orbToFin orb, L, sh.toFin, p, fun x y ↦ ?_, fun i ↦ ?_⟩
  · simp only [L, Equiv.trans_apply]
    change (L_f16 (F16.ofFin ⟨x.val ^^^ y.val, _⟩)).toFin.val =
      (L_f16 (F16.ofFin x)).toFin.val ^^^ (L_f16 (F16.ofFin y)).toFin.val
    have hxy : F16.ofFin ⟨x.val ^^^ y.val, Nat.xor_lt_two_pow (n := 4) x.isLt y.isLt⟩ =
        (F16.ofFin x).xor (F16.ofFin y) := by
      apply f16Equiv.injective
      change (F16.ofFin _).toFin = ((F16.ofFin x).xor (F16.ofFin y)).toFin
      rw [F16.toFin_ofFin]
      ext
      rw [F16.toFin_xor, F16.toFin_ofFin, F16.toFin_ofFin]
    rw [hxy]
    change (F16.lin4 c₀ c₁ c₂ c₃ ((F16.ofFin x).xor (F16.ofFin y))).toFin.val = _
    rw [F16.lin4_xor, F16.toFin_xor]
    rfl
  · have hi := hp₀ (I10.ofFin i)
    have hu_i : u₀ (I10.ofFin i) = F16.ofFin (u i) := by
      dsimp [u₀]
      rw [I10.toFin_ofFin]
    rw [hu_i] at hi
    have hval := congrArg (fun z : F16 ↦ z.toFin.val) hi
    dsimp only [F16.aff4] at hval
    rw [F16.toFin_xor] at hval
    have hL_ui : (F16.lin4 c₀ c₁ c₂ c₃ (F16.ofFin (u i))).toFin = L (u i) := rfl
    have hp_i : (p₀ (I10.ofFin i)).toFin = p i := rfl
    rw [hL_ui, wVec_val_formula, hp_i] at hval
    exact hval

end AffineOrbits

end Matrix

end
