module

public import PaperLib.LinearAlgebra.QuadraticForm.IntercalateMatrix

import PaperLib.LinearAlgebra.QuadraticForm.YiuCompositionUniqueness.AffineOrbits
import PaperLib.LinearAlgebra.QuadraticForm.YiuCompositionUniqueness.ParityObstruction
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card

/-!
# Consistent Signability Classification of `10 × 10` Dyadic Matrices over `𝔽₂⁴`

Every consistently signed `10 × 10` dyadic exclusive-or matrix over `Fin 16` is isotopic to
`Matrix.yiuIntercalateMatrix`. Combining the `AGL(4, 𝔽₂)` orbit reduction from `AffineOrbits` with
stabilizer coset reduction and `52` odd-length monochromatic `2 × 2` rectangle parity cycles
eliminates all non-Yiu pairs via `ParityObstruction`.

## Main declarations

* `Matrix.isotopic_yiu_of_dyadic_isConsistentlySigned`: every consistently signed `10 × 10` dyadic
  exclusive-or matrix over `Fin 16` is isotopic to `Matrix.yiuIntercalateMatrix`.

## Source notes

None.
-/

public section
namespace Matrix
section DyadicSignability
private inductive F16 where
  | v0 | v1 | v2 | v3 | v4 | v5 | v6 | v7 | v8 | v9 | v10 | v11 | v12 | v13 | v14 | v15
private def F16.toFin : F16 → Fin 16
  | .v0 => 0 | .v1 => 1 | .v2 => 2 | .v3 => 3 | .v4 => 4 | .v5 => 5 | .v6 => 6 | .v7 => 7 | .v8 => 8
  | .v9 => 9 | .v10 => 10 | .v11 => 11 | .v12 => 12 | .v13 => 13 | .v14 => 14 | .v15 => 15
private def F16.ofFin (x : Fin 16) : F16 := match x.val with
  | 0 => .v0 | 1 => .v1 | 2 => .v2 | 3 => .v3 | 4 => .v4 | 5 => .v5 | 6 => .v6 | 7 => .v7 | 8 => .v8
  | 9 => .v9 | 10 => .v10 | 11 => .v11 | 12 => .v12 | 13 => .v13 | 14 => .v14 | _ => .v15
private theorem F16.ofFin_toFin : ∀ x : F16, F16.ofFin x.toFin = x
  | .v0 | .v1 | .v2 | .v3 | .v4 | .v5 | .v6 | .v7 | .v8 | .v9 | .v10 | .v11 => rfl
  | .v12 | .v13 | .v14 | .v15 => rfl
private theorem F16.toFin_ofFin : ∀ x : Fin 16, (F16.ofFin x).toFin = x
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ => rfl
  | ⟨9, _⟩ | ⟨10, _⟩ | ⟨11, _⟩ | ⟨12, _⟩ | ⟨13, _⟩ | ⟨14, _⟩ | ⟨15, _⟩ => rfl
  | ⟨_ + 16, hx⟩ => absurd hx (by omega)
private def f16Equiv : F16 ≃ Fin 16 := ⟨F16.toFin, F16.ofFin, F16.ofFin_toFin, F16.toFin_ofFin⟩
private local instance instDecidableEqF16 : DecidableEq F16 := fun a b ↦
  match decEq a.toFin b.toFin with
  | isTrue h => isTrue (f16Equiv.injective h)
  | isFalse h => isFalse (fun hab ↦ h (congrArg F16.toFin hab))
private local instance instFintypeF16 : Fintype F16 := Fintype.ofEquiv (Fin 16) f16Equiv.symm
private local instance instFiniteF16 : Finite F16 := Finite.intro f16Equiv
private def allF16 : List F16 :=
  [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15]
private def nonzeroF16 : List F16 :=
  [.v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15]
private theorem mem_allF16 (x : F16) : x ∈ allF16 := by
  have heq : allF16 = (List.finRange 16).map F16.ofFin := rfl
  rw [heq, ← F16.ofFin_toFin x]
  exact List.mem_map_of_mem (List.mem_finRange x.toFin)
private theorem mem_nonzeroF16_iff {x : F16} : x ∈ nonzeroF16 ↔ x ≠ .v0 := by
  have hm := mem_allF16 x
  change x ∈ .v0 :: nonzeroF16 at hm
  rw [List.mem_cons] at hm
  exact ⟨fun hx h0 ↦ (nomatch (h0 ▸ hx : F16.v0 ∈ nonzeroF16)), fun hne ↦ hm.resolve_left hne⟩
private def F16.beq : F16 → F16 → Bool
  | .v0, .v0 | .v1, .v1 | .v2, .v2 | .v3, .v3 | .v4, .v4 | .v5, .v5 | .v6, .v6 | .v7, .v7
  | .v8, .v8 | .v9, .v9 | .v10, .v10 | .v11, .v11 | .v12, .v12 | .v13, .v13 | .v14, .v14
  | .v15, .v15 => true | _, _ => false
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
private def F16.mk4 : Bool → Bool → Bool → Bool → F16
  | false, false, false, false => .v0 | true, false, false, false => .v1
  | false, true, false, false => .v2  | true, true, false, false => .v3
  | false, false, true, false => .v4  | true, false, true, false => .v5
  | false, true, true, false => .v6   | true, true, true, false => .v7
  | false, false, false, true => .v8  | true, false, false, true => .v9
  | false, true, false, true => .v10  | true, true, false, true => .v11
  | false, false, true, true => .v12  | true, false, true, true => .v13
  | false, true, true, true => .v14   | true, true, true, true => .v15
private def F16.b0 : F16 → Bool
  | .v1 | .v3 | .v5 | .v7 | .v9 | .v11 | .v13 | .v15 => true | _ => false
private def F16.b1 : F16 → Bool
  | .v2 | .v3 | .v6 | .v7 | .v10 | .v11 | .v14 | .v15 => true | _ => false
private def F16.b2 : F16 → Bool
  | .v4 | .v5 | .v6 | .v7 | .v12 | .v13 | .v14 | .v15 => true | _ => false
private def F16.b3 : F16 → Bool
  | .v8 | .v9 | .v10 | .v11 | .v12 | .v13 | .v14 | .v15 => true | _ => false
private def natMod16 (n : Nat) : F16 :=
  F16.mk4 (n.testBit 0) (n.testBit 1) (n.testBit 2) (n.testBit 3)
private inductive UFuel | z | s (k : UFuel)
private def uAdd : UFuel → UFuel → UFuel | .z, b => b | .s a, b => .s (uAdd a b)
private def uf1 : UFuel := .s .z
private def uf2 : UFuel := uAdd uf1 uf1
private def uf4 : UFuel := uAdd uf2 uf2
private def uf8 : UFuel := uAdd uf4 uf4
private def unpackF16 : UFuel → Nat → List F16
  | .z, _ => [] | .s k, n => natMod16 n :: unpackF16 k (n / 16)
private def F16.toBits (x : F16) : Bool × Bool × Bool × Bool := (x.b0, x.b1, x.b2, x.b3)
private def F16.ofBits (b : Bool × Bool × Bool × Bool) : F16 := F16.mk4 b.1 b.2.1 b.2.2.1 b.2.2.2
private theorem bool_mem_two : ∀ b : Bool, b ∈ ([false, true] : List Bool)
  | false => List.Mem.head _ | true => List.Mem.tail _ (List.Mem.head _)
private def checkToBitsOfBits : Bool :=
  ([false, true] : List Bool).all fun b0 ↦ ([false, true] : List Bool).all fun b1 ↦
    ([false, true] : List Bool).all fun b2 ↦ ([false, true] : List Bool).all fun b3 ↦
      (F16.ofBits (b0, b1, b2, b3)).toBits == (b0, b1, b2, b3)
private theorem checkToBitsOfBits_true : checkToBitsOfBits = true := rfl
private theorem F16.toBits_ofBits (b : Bool × Bool × Bool × Bool) : (F16.ofBits b).toBits = b := by
  rcases b with ⟨b0, b1, b2, b3⟩
  have hc := checkToBitsOfBits_true
  simp only [checkToBitsOfBits, List.all_eq_true, beq_iff_eq] at hc
  exact hc b0 (bool_mem_two b0) b1 (bool_mem_two b1) b2 (bool_mem_two b2) b3 (bool_mem_two b3)
private def F16.xor (x y : F16) : F16 :=
  F16.mk4 (bne x.b0 y.b0) (bne x.b1 y.b1) (bne x.b2 y.b2) (bne x.b3 y.b3)
private theorem F16.toBits_xor (x y : F16) :
    (x.xor y).toBits = (bne x.toBits.1 y.toBits.1, bne x.toBits.2.1 y.toBits.2.1,
      bne x.toBits.2.2.1 y.toBits.2.2.1, bne x.toBits.2.2.2 y.toBits.2.2.2) := by
  change (F16.ofBits (bne x.toBits.1 y.toBits.1, bne x.toBits.2.1 y.toBits.2.1,
    bne x.toBits.2.2.1 y.toBits.2.2.1, bne x.toBits.2.2.2 y.toBits.2.2.2)).toBits = _
  rw [F16.toBits_ofBits]
private def checkF16Unary : Bool :=
  allF16.all fun x ↦
    (F16.ofBits x.toBits).beq x && (F16.xor .v0 x).beq x && (x.xor .v0).beq x &&
    x.beq (((if x.toBits.1 then F16.v1 else F16.v0).xor
      (if x.toBits.2.1 then F16.v2 else F16.v0)).xor
      ((if x.toBits.2.2.1 then F16.v4 else F16.v0).xor (if x.toBits.2.2.2 then F16.v8 else F16.v0)))
private theorem checkF16Unary_true : checkF16Unary = true := rfl
private theorem f16_unary (x : F16) :
    ((F16.ofBits x.toBits = x ∧ F16.xor .v0 x = x) ∧ x.xor .v0 = x) ∧
      x = ((if x.toBits.1 then F16.v1 else .v0).xor (if x.toBits.2.1 then .v2 else .v0)).xor
        ((if x.toBits.2.2.1 then F16.v4 else F16.v0).xor
         (if x.toBits.2.2.2 then F16.v8 else F16.v0)) := by
  have hc := checkF16Unary_true
  simp only [checkF16Unary, List.all_eq_true, Bool.and_eq_true, F16.beq_iff] at hc
  exact hc x (mem_allF16 x)
private theorem F16.ofBits_toBits (x : F16) : F16.ofBits x.toBits = x := (f16_unary x).1.1.1
private theorem F16.zero_xor (x : F16) : F16.xor .v0 x = x := (f16_unary x).1.1.2
private theorem F16.xor_zero (x : F16) : x.xor .v0 = x := (f16_unary x).1.2
private theorem F16.decomp_bits (x : F16) :
    x = ((if x.toBits.1 then F16.v1 else .v0).xor (if x.toBits.2.1 then .v2 else .v0)).xor
      ((if x.toBits.2.2.1 then F16.v4 else F16.v0).xor
       (if x.toBits.2.2.2 then F16.v8 else F16.v0)) := (f16_unary x).2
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
  simp [F16.ofBits, F16.mk4]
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
private def checkToFinXor : Bool :=
  allF16.all fun x ↦ allF16.all fun y ↦ Nat.beq (x.xor y).toFin.val (x.toFin.val ^^^ y.toFin.val)
private theorem checkToFinXor_true : checkToFinXor = true := rfl
private theorem F16.toFin_xor (x y : F16) : (x.xor y).toFin.val = x.toFin.val ^^^ y.toFin.val := by
  have hc := checkToFinXor_true
  simp only [checkToFinXor, List.all_eq_true, Nat.beq_eq] at hc
  exact hc x (mem_allF16 x) y (mem_allF16 y)
private def F16.lin4 (c₀ c₁ c₂ c₃ x : F16) : F16 :=
  ((cond x.b0 c₀ .v0).xor (cond x.b1 c₁ .v0)).xor ((cond x.b2 c₂ .v0).xor (cond x.b3 c₃ .v0))
private theorem cond_eq_ite : ∀ (b : Bool) (c : F16), cond b c .v0 = if b then c else .v0
  | false, _ => rfl | true, _ => rfl
private theorem F16.lin4_eq_ite (c₀ c₁ c₂ c₃ x : F16) : F16.lin4 c₀ c₁ c₂ c₃ x =
    ((if x.toBits.1 then c₀ else .v0).xor (if x.toBits.2.1 then c₁ else .v0)).xor
      ((if x.toBits.2.2.1 then c₂ else .v0).xor (if x.toBits.2.2.2 then c₃ else .v0)) := by
  dsimp only [F16.lin4, F16.toBits]
  rw [cond_eq_ite, cond_eq_ite, cond_eq_ite, cond_eq_ite]
  rfl
private theorem F16.lin4_v0 (a b c d : F16) : F16.lin4 a b c d .v0 = .v0 := rfl
private theorem F16.lin4_v1 (a b c d : F16) : F16.lin4 a b c d .v1 = a := by
  simp only [F16.lin4, F16.b0, F16.b1, F16.b2, F16.b3, Bool.cond_true, Bool.cond_false,
    F16.xor_zero]
private theorem F16.lin4_v2 (a b c d : F16) : F16.lin4 a b c d .v2 = b := by
  simp only [F16.lin4, F16.b0, F16.b1, F16.b2, F16.b3, Bool.cond_true, Bool.cond_false,
    F16.zero_xor, F16.xor_zero]
private theorem F16.lin4_v3 (a b c d : F16) : F16.lin4 a b c d .v3 = a.xor b := by
  simp only [F16.lin4, F16.b0, F16.b1, F16.b2, F16.b3, Bool.cond_true, Bool.cond_false,
    F16.xor_zero]
private theorem F16.lin4_v4 (a b c d : F16) : F16.lin4 a b c d .v4 = c := by
  simp only [F16.lin4, F16.b0, F16.b1, F16.b2, F16.b3, Bool.cond_true, Bool.cond_false,
    F16.zero_xor, F16.xor_zero]
private theorem F16.lin4_v8 (a b c d : F16) : F16.lin4 a b c d .v8 = d := by
  simp only [F16.lin4, F16.b0, F16.b1, F16.b2, F16.b3, Bool.cond_true, Bool.cond_false,
    F16.zero_xor, F16.xor_zero]
private theorem F16.cond_xor : ∀ (a b : Bool) (c : F16),
    (if bne a b then c else .v0) = (if a then c else .v0).xor (if b then c else .v0)
  | false, false, _ => (F16.xor_self .v0).symm | false, true, c => (F16.zero_xor c).symm
  | true, false, c => (F16.xor_zero c).symm | true, true, c => (F16.xor_self c).symm
private theorem F16.xor_four_swap (p q r s : F16) : (p.xor q).xor (r.xor s) = (p.xor r).xor
    (q.xor s) := by
  rw [F16.xor_assoc, ← F16.xor_assoc q, F16.xor_comm q r, F16.xor_assoc, ← F16.xor_assoc]
private theorem F16.lin4_xor (c₀ c₁ c₂ c₃ x y : F16) :
    F16.lin4 c₀ c₁ c₂ c₃ (x.xor y) = (F16.lin4 c₀ c₁ c₂ c₃ x).xor (F16.lin4 c₀ c₁ c₂ c₃ y) := by
  rw [F16.lin4_eq_ite, F16.lin4_eq_ite c₀ c₁ c₂ c₃ x, F16.lin4_eq_ite c₀ c₁ c₂ c₃ y,
    F16.toBits_xor, F16.cond_xor, F16.cond_xor, F16.cond_xor, F16.cond_xor,
    F16.xor_four_swap (if x.toBits.1 then c₀ else .v0),
    F16.xor_four_swap (if x.toBits.2.2.1 then c₂ else .v0), F16.xor_four_swap]
private theorem F16.lin4_comp (d₀ d₁ d₂ d₃ c₀ c₁ c₂ c₃ x : F16) :
    F16.lin4 d₀ d₁ d₂ d₃ (F16.lin4 c₀ c₁ c₂ c₃ x) =
      F16.lin4 (F16.lin4 d₀ d₁ d₂ d₃ c₀) (F16.lin4 d₀ d₁ d₂ d₃ c₁)
        (F16.lin4 d₀ d₁ d₂ d₃ c₂) (F16.lin4 d₀ d₁ d₂ d₃ c₃) x := by
  have hcond : ∀ (b : Bool) (c : F16),
      F16.lin4 d₀ d₁ d₂ d₃ (if b then c else .v0) = if b then F16.lin4 d₀ d₁ d₂ d₃ c else .v0
    | false, _ => rfl | true, _ => rfl
  rw [F16.lin4_eq_ite c₀ c₁ c₂ c₃ x, F16.lin4_xor, F16.lin4_xor, F16.lin4_xor,
    hcond, hcond, hcond, hcond, ← F16.lin4_eq_ite]
private theorem F16.eq_lin4_of_map_xor (f : F16 → F16)
    (hf : ∀ x y : F16, f (x.xor y) = (f x).xor (f y)) (x : F16) :
    f x = F16.lin4 (f .v1) (f .v2) (f .v4) (f .v8) x := by
  have h0 : f .v0 = .v0 := by
    have h1 := hf .v0 .v0
    rw [F16.xor_self] at h1
    simpa [F16.xor_self, F16.xor_cancel_left, F16.xor_zero] using (congrArg (F16.xor (f .v0))
        h1).symm
  have hc : ∀ (b : Bool) (y : F16), f (if b then y else .v0) = if b then f y else .v0
    | false, _ => h0 | true, _ => rfl
  conv_lhs => rw [F16.decomp_bits x]
  rw [hf, hf, hf, hc, hc, hc, hc, ← F16.lin4_eq_ite]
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
private def orbToFin : Orb3 → Fin 3 | .o0 => 0 | .o1 => 1 | .o2 => 2
private theorem orbToFin_inj : ∀ {a b : Orb3}, orbToFin a = orbToFin b → a = b
  | .o0, .o0, _ => rfl | .o1, .o1, _ => rfl | .o2, .o2, _ => rfl
  | .o0, .o1, h => nomatch h | .o0, .o2, h => nomatch h | .o1, .o0, h => nomatch h
  | .o1, .o2, h => nomatch h | .o2, .o0, h => nomatch h | .o2, .o1, h => nomatch h
private def Orb3.beq : Orb3 → Orb3 → Bool | .o0, .o0 | .o1, .o1 | .o2, .o2 => true | _, _ => false
private def allOrb3 : List Orb3 := [.o0, .o1, .o2]
private theorem mem_allOrb3 : ∀ o : Orb3, o ∈ allOrb3
  | .o0 => by simp [allOrb3] | .o1 => by simp [allOrb3] | .o2 => by simp [allOrb3]
private theorem Orb3.beq_iff {a b : Orb3} : a.beq b = true ↔ a = b := by
  have hc : (allOrb3.all fun x ↦ allOrb3.all fun y ↦ x.beq y == (orbToFin x == orbToFin y)) =
      true := rfl
  simp only [List.all_eq_true, beq_iff_eq] at hc
  rw [hc a (mem_allOrb3 a) b (mem_allOrb3 b), beq_iff_eq]
  exact ⟨orbToFin_inj, congrArg orbToFin⟩
private def f16Orb3 : F16 → Orb3 | .v0 => .o0 | .v1 => .o1 | _ => .o2
private def wList : Orb3 → List F16
  | .o0 => [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v8, .v9, .v10]
  | .o1 => [.v3, .v5, .v6, .v7, .v9, .v10, .v11, .v12, .v13, .v14]
  | .o2 => [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9]
private inductive I10 | i0 | i1 | i2 | i3 | i4 | i5 | i6 | i7 | i8 | i9
private def I10.toFin : I10 → Fin 10
  | .i0 => 0 | .i1 => 1 | .i2 => 2 | .i3 => 3 | .i4 => 4 | .i5 => 5 | .i6 => 6 | .i7 => 7
  | .i8 => 8 | .i9 => 9
private def I10.ofFin (i : Fin 10) : I10 := match i.val with
  | 0 => .i0 | 1 => .i1 | 2 => .i2 | 3 => .i3 | 4 => .i4 | 5 => .i5 | 6 => .i6 | 7 => .i7
  | 8 => .i8 | _ => .i9
private theorem I10.ofFin_toFin : ∀ i : I10, I10.ofFin i.toFin = i
  | .i0 | .i1 | .i2 | .i3 | .i4 | .i5 | .i6 | .i7 | .i8 | .i9 => rfl
private theorem I10.toFin_ofFin : ∀ i : Fin 10, (I10.ofFin i).toFin = i
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ | ⟨9, _⟩ => rfl
  | ⟨_ + 10, hi⟩ => absurd hi (by omega)
private def i10Equiv : I10 ≃ Fin 10 := ⟨I10.toFin, I10.ofFin, I10.ofFin_toFin, I10.toFin_ofFin⟩
private local instance instDecidableEqI10 : DecidableEq I10 := fun a b ↦
  match decEq a.toFin b.toFin with
  | isTrue h => isTrue (i10Equiv.injective h)
  | isFalse h => isFalse (fun hab ↦ h (congrArg I10.toFin hab))
private local instance instFintypeI10 : Fintype I10 := Fintype.ofEquiv (Fin 10) i10Equiv.symm
private local instance instFiniteI10 : Finite I10 := Finite.intro i10Equiv
private def allI10 : List I10 := [.i0, .i1, .i2, .i3, .i4, .i5, .i6, .i7, .i8, .i9]
private theorem mem_allI10 (i : I10) : i ∈ allI10 := by
  have heq : allI10 = (List.finRange 10).map I10.ofFin := rfl
  rw [heq, ← I10.ofFin_toFin i]
  exact List.mem_map_of_mem (List.mem_finRange i.toFin)
private def I10.beq : I10 → I10 → Bool
  | .i0, .i0 | .i1, .i1 | .i2, .i2 | .i3, .i3 | .i4, .i4
  | .i5, .i5 | .i6, .i6 | .i7, .i7 | .i8, .i8 | .i9, .i9 => true | _, _ => false
private def checkBeqI10 : Bool :=
  allI10.all fun a ↦ allI10.all fun b ↦ a.beq b == (a.toFin == b.toFin)
private theorem checkBeqI10_true : checkBeqI10 = true := rfl
private theorem I10.beq_iff {a b : I10} : a.beq b = true ↔ a = b := by
  have hc := checkBeqI10_true
  simp only [checkBeqI10, List.all_eq_true, beq_iff_eq] at hc
  rw [hc a (mem_allI10 a) b (mem_allI10 b), beq_iff_eq]
  exact ⟨fun h ↦ i10Equiv.injective h, congrArg I10.toFin⟩
private theorem I10.beq_eq_false_iff {a b : I10} : a.beq b = false ↔ a ≠ b := by
  rw [Bool.eq_false_iff, ne_eq, I10.beq_iff]
private structure Vec10 where (e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 : F16)
private def Vec10.get (v : Vec10) : I10 → F16
  | .i0 => v.e0 | .i1 => v.e1 | .i2 => v.e2 | .i3 => v.e3 | .i4 => v.e4
  | .i5 => v.e5 | .i6 => v.e6 | .i7 => v.e7 | .i8 => v.e8 | .i9 => v.e9
private def Vec10.toList (v : Vec10) : List F16 :=
  [v.e0, v.e1, v.e2, v.e3, v.e4, v.e5, v.e6, v.e7, v.e8, v.e9]
private theorem mem_vec10_toList_iff {v : Vec10} {x : F16} :
    x ∈ v.toList ↔ ∃ i : I10, v.get i = x := by
  have hl : v.toList = allI10.map v.get := rfl
  rw [hl, List.mem_map]
  exact ⟨fun ⟨i, _, hi⟩ ↦ ⟨i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨i, mem_allI10 i, hi⟩⟩
private def wVec : Orb3 → Vec10
  | .o0 => ⟨.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v8, .v9, .v10⟩
  | .o1 => ⟨.v3, .v5, .v6, .v7, .v9, .v10, .v11, .v12, .v13, .v14⟩
  | .o2 => ⟨.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9⟩
private theorem wVec_toList : ∀ o : Orb3, (wVec o).toList = wList o
  | .o0 => rfl | .o1 => rfl | .o2 => rfl
private def checkWVecInj : Bool :=
  allOrb3.all fun o ↦ allI10.all fun i ↦ allI10.all fun j ↦
    !((wVec o).get i).beq ((wVec o).get j) || i.beq j
private theorem checkWVecInj_true : checkWVecInj = true := rfl
private theorem wVec_injective (o : Orb3) : Function.Injective (wVec o).get := fun i j h ↦ by
  have hc := checkWVecInj_true
  simp only [checkWVecInj, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    F16.beq_eq_false_iff, I10.beq_iff] at hc
  exact (hc o (mem_allOrb3 o) i (mem_allI10 i) j (mem_allI10 j)).resolve_left (not_not.mpr h)
private theorem perm_of_subset_range {u₁ u₂ : I10 → F16} (hu₁ : Function.Injective u₁)
    (hsub : ∀ i : I10, ∃ j : I10, u₁ i = u₂ j) : ∃ p : Equiv.Perm I10, ∀ i : I10, u₁ i = u₂ (p i)
        := by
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
private def uf16 : UFuel := uAdd uf8 uf8
private def uf24 : UFuel := uAdd uf16 uf8
private def uf28 : UFuel := uAdd uf24 uf4
private def uf40 : UFuel := uAdd uf24 uf16
private def f16I10 : F16 → I10
  | .v0 => .i0 | .v1 => .i1 | .v2 => .i2 | .v3 => .i3 | .v4 => .i4
  | .v5 => .i5 | .v6 => .i6 | .v7 => .i7 | .v8 => .i8 | _ => .i9
private theorem wVec_o2_val : ∀ i : I10, ((wVec .o2).get i).toFin.val = i.toFin.val
  | .i0 | .i1 | .i2 | .i3 | .i4 | .i5 | .i6 | .i7 | .i8 | .i9 => rfl
private theorem yiu_eq_wVec_o2 (i j : I10) :
    F16.ofFin (yiuIntercalateMatrix i.toFin j.toFin) = ((wVec .o2).get i).xor ((wVec .o2).get j)
        := by
  apply f16Equiv.injective
  change (F16.ofFin _).toFin = (((wVec .o2).get i).xor ((wVec .o2).get j)).toFin
  rw [F16.toFin_ofFin]
  ext
  rw [F16.toFin_xor, wVec_o2_val i, wVec_o2_val j, yiuIntercalateMatrix_val]
private def oddList {α : Type} : List α → Bool
  | [] => false | [_] => true | _ :: _ :: xs => oddList xs
private theorem odd_length_of_oddList {α : Type} :
    ∀ {xs : List α}, oddList xs = true → Odd xs.length
  | [], h => by cases h
  | [_], _ => ⟨0, rfl⟩
  | _ :: _ :: xs, h => by
    dsimp [oddList] at h
    obtain ⟨k, hk⟩ := odd_length_of_oddList h
    exact ⟨k + 1, congrArg (· + 2) hk⟩
private def cornerHit (r : I10 × I10 × I10 × I10) (i j : I10) : Bool :=
  let (rA, rB, cA, cB) := r
  bne (bne (rA.beq i && cA.beq j) (rA.beq i && cB.beq j))
      (bne (rB.beq i && cA.beq j) (rB.beq i && cB.beq j))
private def checkRectCycle (uVec vVec : Vec10) (cyc : List (I10 × I10 × I10 × I10)) : Bool :=
  oddList cyc &&
  (cyc.all fun (rA, rB, cA, cB) ↦
    !rA.beq rB && !cA.beq cB &&
    ((uVec.get rA).xor (vVec.get cA)).beq ((uVec.get rB).xor (vVec.get cB))) &&
  (allI10.all fun i ↦ allI10.all fun j ↦ !(cyc.foldl (fun acc r ↦ bne acc (cornerHit r i j)) false))
private def toRect (r : I10 × I10 × I10 × I10) : PaperLib.Matrix.Subrectangle I10 I10 :=
  { row₀ := r.1, row₁ := r.2.1, col₀ := r.2.2.1, col₁ := r.2.2.2 }
private theorem bool_toNat_bne (a b : Bool) : (bne a b).toNat = (a.toNat + b.toNat) % 2 := by
  cases a <;> cases b <;> rfl
private theorem corner_ite_eq_beq (a i b j : I10) :
    (if a = i ∧ b = j then (1 : ℕ) else 0) = (a.beq i && b.beq j).toNat := by
  cases ha : a.beq i <;> cases hb : b.beq j <;>
    simp only [Bool.false_and, Bool.true_and, Bool.and_false,
      Bool.toNat_false, Bool.toNat_true] <;>
    split_ifs with h
  · exact absurd h.1 (I10.beq_eq_false_iff.mp ha)
  · rfl
  · exact absurd h.1 (I10.beq_eq_false_iff.mp ha)
  · rfl
  · exact absurd h.2 (I10.beq_eq_false_iff.mp hb)
  · rfl
  · rfl
  · exact absurd ⟨I10.beq_iff.mp ha, I10.beq_iff.mp hb⟩ h
private theorem cornerHit_toNat (r : I10 × I10 × I10 × I10) (i j : I10) :
    (cornerHit r i j).toNat = (toRect r).corners.count (i, j) % 2 := by
  rw [PaperLib.Matrix.Subrectangle.corners_count_eq,
    corner_ite_eq_beq (toRect r).row₀ i (toRect r).col₀ j,
    corner_ite_eq_beq (toRect r).row₀ i (toRect r).col₁ j,
    corner_ite_eq_beq (toRect r).row₁ i (toRect r).col₀ j,
    corner_ite_eq_beq (toRect r).row₁ i (toRect r).col₁ j]
  rcases r with ⟨rA, rB, cA, cB⟩
  change (bne (bne (rA.beq i && cA.beq j) (rA.beq i && cB.beq j))
      (bne (rB.beq i && cA.beq j) (rB.beq i && cB.beq j))).toNat =
    ((rA.beq i && cA.beq j).toNat + (rA.beq i && cB.beq j).toNat +
      (rB.beq i && cA.beq j).toNat + (rB.beq i && cB.beq j).toNat) % 2
  rw [bool_toNat_bne, bool_toNat_bne, bool_toNat_bne]
  omega
private theorem foldl_cornerHit_toNat (L : List (I10 × I10 × I10 × I10)) (i j : I10)
    (init : Bool) :
    (L.foldl (fun acc r ↦ bne acc (cornerHit r i j)) init).toNat =
      (init.toNat + PaperLib.Matrix.cornerCount (L.map toRect) i j) % 2 := by
  induction L generalizing init with
  | nil =>
    change init.toNat = (init.toNat + PaperLib.Matrix.cornerCount [] i j) % 2
    rw [PaperLib.Matrix.cornerCount_nil]
    cases init <;> rfl
  | cons r L ih =>
    simp only [List.foldl_cons, List.map_cons, PaperLib.Matrix.cornerCount_cons]
    rw [ih (bne init (cornerHit r i j)), bool_toNat_bne, cornerHit_toNat]
    omega
private theorem not_isConsistentlySigned_of_checkRectCycle
    {uVec vVec : Vec10} {cyc : List (I10 × I10 × I10 × I10)}
    (hcyc : checkRectCycle uVec vVec cyc = true) (ε : I10 → I10 → ℤ) :
    ¬ (Matrix.of fun i j ↦ (uVec.get i).xor (vVec.get j)).IsConsistentlySigned ε := by
  simp only [checkRectCycle, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hcyc
  rcases hcyc with ⟨⟨hodd, hrects⟩, heven⟩
  refine PaperLib.Matrix.not_isConsistentlySigned_of_odd_rect_cycle
    (Matrix.of fun i j ↦ (uVec.get i).xor (vVec.get j)) (cyc.map toRect) ?_ ?_ ?_ ε
  · rw [List.length_map]
    exact odd_length_of_oddList hodd
  · intro r' hr'
    rcases List.mem_map.mp hr' with ⟨⟨rA, rB, cA, cB⟩, hr, rfl⟩
    have hv := hrects (rA, rB, cA, cB) hr
    rw [I10.beq_eq_false_iff, I10.beq_eq_false_iff, F16.beq_iff] at hv
    exact ⟨hv.1.1, hv.1.2, hv.2⟩
  · intro i j
    have hf : cyc.foldl (fun acc r ↦ bne acc (cornerHit r i j)) false = false :=
      heven i (mem_allI10 i) j (mem_allI10 j)
    have hbridge := foldl_cornerHit_toNat cyc i j false
    rw [hf] at hbridge
    exact Nat.even_iff.mpr (by
      rw [← Nat.zero_add (PaperLib.Matrix.cornerCount (cyc.map toRect) i j)]
      exact hbridge.symm)
private def unpackVec10 (n : Nat) : Vec10 :=
  match unpackF16 (uAdd uf8 uf2) n with
  | [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9] => ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9⟩
  | _ => wVec .o0
private def unpackRects : UFuel → Nat → List (I10 × I10 × I10 × I10)
  | .z, _ => []
  | .s k, n => cond (Nat.beq n 0) []
    ((f16I10 (natMod16 n), f16I10 (natMod16 (n / 16)),
      f16I10 (natMod16 (n / 256)), f16I10 (natMod16 (n / 4096))) :: unpackRects k (n / 65536))
private structure Tab16 (α : Type) where
  (e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 : α)
private def Tab16.get {α : Type} (t : Tab16 α) : F16 → α
  | .v0 => t.e0   | .v1 => t.e1   | .v2 => t.e2   | .v3 => t.e3
  | .v4 => t.e4   | .v5 => t.e5   | .v6 => t.e6   | .v7 => t.e7
  | .v8 => t.e8   | .v9 => t.e9   | .v10 => t.e10 | .v11 => t.e11
  | .v12 => t.e12 | .v13 => t.e13 | .v14 => t.e14 | .v15 => t.e15
private def stabDef : Tab16 Nat :=
  ⟨0x8421, 0x8421, 0x8421, 0x8421, 0x8421, 0x8421, 0x8421, 0x8421, 0x8421, 0x8421, 0x8421, 0x8421,
   0x8421, 0x8421, 0x8421, 0x8421⟩
private def stabTab_o0 : Tab16 (Tab16 Nat) := ⟨
  ⟨0x8421, 0x18431, 0x19521, 0x2a621, 0x3b721, 0x4821, 0x15921, 0x26a21, 0x37b21, 0x8412, 0x18413,
   0x2a612, 0x19512, 0x3b712, 0x4812, 0x26a12⟩,
  ⟨0x15912, 0x37b12, 0x28432, 0x28423, 0xa632, 0x1b732, 0x39532, 0x24832, 0x6a32, 0x17b32,
   0x35932, 0x2b713, 0x14831, 0x5931, 0x9513, 0x8421⟩,
  stabDef, stabDef, stabDef, stabDef, stabDef, stabDef,
  stabDef, stabDef, stabDef, stabDef, stabDef, stabDef, stabDef, stabDef⟩
private def stabTab_o1 : Tab16 (Tab16 Nat) := ⟨
  ⟨0x8421, 0x19531, 0x8241, 0x19351, 0x2f81, 0x13951, 0xf281, 0x4281, 0xf821, 0x1e951, 0xf841,
   0x8412, 0x19513, 0x8214, 0x19315, 0x2f18⟩,
  ⟨0x4812, 0x13915, 0xf218, 0x4218, 0x1e915, 0xf814, 0x2a632, 0x2a623, 0x4b654, 0x4b645, 0x8a798,
   0x26a32, 0x46b45, 0x87a98, 0x8ca98, 0x4cb45⟩,
  ⟨0x4cb54, 0x8142, 0x8124, 0x19153, 0x19135, 0x21f8, 0x4182, 0x4128, 0x1e195, 0x13195, 0xf128,
   0xf184, 0x2a362, 0x4b564, 0x2a263, 0x4b465⟩,
  ⟨0x8a978, 0x263a2, 0x8c9a8, 0x4c4b5, 0x464b5, 0x879a8, 0x4c5b4, 0x2a326, 0x4b546, 0x2a236,
   0x4b456, 0x8a987, 0x2632a, 0x8c98a, 0x8c897, 0x8a897⟩,
  ⟨0x8c987, 0x8798a, 0x2d32a, 0x22da6, 0x22d6a, 0x887ca, 0x226da, 0x88c7a, 0x88ca7, 0xfedb7,
   0xffdb7, 0x89ca7, 0x45cb6, 0x23da6, 0x1842, 0x1824⟩,
  ⟨0x1284, 0x1428, 0x11e95, 0x11953, 0x11935, 0x12f8, 0x11395, 0x1f28, 0x1f84, 0x23a62, 0x45b64,
   0x236a2, 0x456b4, 0x89ca8, 0x44cb5, 0x22a63⟩,
  ⟨0x44b65, 0x89a78, 0x446b5, 0x897a8, 0x45cb4, 0x23a26, 0x45b46, 0x2362a, 0x89c8a, 0x89a87,
   0x88c97, 0x22a36, 0x44b56, 0x88a97, 0x89c87, 0x8978a⟩,
  ⟨0x23d2a, 0x2d2a6, 0x2d26a, 0x878ca, 0x8c8a7, 0xfdeb7, 0x262da, 0x8c87a, 0xfdfb7, 0x8c9a7,
   0x4c5b6, 0x2d3a6, 0x232a6, 0x2326a, 0x898ca, 0x898a7⟩,
  ⟨0xffeb7, 0x223a6, 0x445b6, 0x889a7, 0xfefb7, 0x8987a, 0x232da, 0x2da26, 0x4cb46, 0x2d62a,
   0x87c8a, 0x8ca87, 0x8ac97, 0x26d2a, 0x8c78a, 0x8ac87⟩,
  ⟨0x8ca97, 0x4cb56, 0x2da36, 0x2da62, 0x4cb64, 0x2d6a2, 0x4c6b4, 0x87ca8, 0x46cb5, 0x46cb4,
   0x8c7a8, 0x4c6b5, 0x8ca78, 0x4cb65, 0x2da63, 0xf842⟩,
  ⟨0xf824, 0xf284, 0xf428, 0x13e95, 0x2f84, 0x4f28, 0x1e395, 0x42f8, 0x1e935, 0x1e953, 0x4821,
   0xf241, 0xf421, 0x1e531, 0x2d632, 0xf412⟩,
  ⟨0x13e91, 0x139e1, 0x8421, 0x8421, 0x8421, 0x8421, 0x8421, 0x8421, 0x8421, 0x8421, 0x8421,
   0x8421, 0x8421, 0x8421, 0x8421, 0x8421⟩,
  stabDef, stabDef, stabDef, stabDef⟩
private def stabTab_o2 : Tab16 (Tab16 Nat) := ⟨
  ⟨0x8421, 0x8431, 0x8241, 0x8341, 0x8641, 0x8741, 0x9421, 0x2a421, 0x2b421, 0x4c421, 0x4d421,
   0x6e421, 0x6f421, 0x8521, 0x8621, 0x8721⟩,
  ⟨0x8531, 0x8731, 0x8631, 0x9431, 0x2b431, 0x2a431, 0x4c431, 0x4d431, 0x6f431, 0x6e431, 0x8251,
   0x8261, 0x8271, 0x9241, 0x4c241, 0x4d241⟩,
  ⟨0x2a241, 0x2b241, 0x6e241, 0x6f241, 0x8351, 0x8371, 0x8361, 0x9341, 0x4c341, 0x4d341, 0x2b341,
   0x2a341, 0x6f341, 0x6e341, 0x8751, 0x8461⟩,
  ⟨0x8571, 0x9641, 0x4c641, 0x4d641, 0x6e641, 0x6f641, 0x2a641, 0x2b641, 0x8651, 0x8471, 0x8561,
   0x9741, 0x4c741, 0x4d741, 0x6f741, 0x6e741⟩,
  ⟨0x2b741, 0x2a741, 0x6e261, 0x8421, 0x8421, 0x8421, 0x8421, 0x8421, 0x8421, 0x8421, 0x8421,
   0x8421, 0x8421, 0x8421, 0x8421, 0x8421⟩,
  stabDef, stabDef, stabDef, stabDef, stabDef, stabDef,
  stabDef, stabDef, stabDef, stabDef, stabDef⟩
private def stabTabOf : Orb3 → Tab16 (Tab16 Nat)
  | .o0 => stabTab_o0 | .o1 => stabTab_o1 | .o2 => stabTab_o2
private def lookupStab (orb : Orb3) (lo hi : F16) : F16 × F16 × F16 × F16 × F16 :=
  match unpackF16 (uAdd uf4 uf1) (((stabTabOf orb).get hi).get lo) with
  | [g0, g1, g2, g3, sa] => (g0, g1, g2, g3, sa)
  | _ => (.v1, .v2, .v4, .v8, .v0)
private def checkAllStabsOrb (orb : Orb3) : Bool :=
  allF16.all fun hi ↦ allF16.all fun lo ↦
    let (g0, g1, g2, g3, sa) := lookupStab orb lo hi
    isGL4 g0 g1 g2 g3 && subsetF16 ((wList orb).map (F16.aff4 g0 g1 g2 g3 sa)) (wList orb)
private theorem checkAllStabs_o0 : checkAllStabsOrb .o0 = true := rfl
private theorem checkAllStabs_o1 : checkAllStabsOrb .o1 = true := rfl
private theorem checkAllStabs_o2 : checkAllStabsOrb .o2 = true := rfl
private theorem lookupStab_valid (orb : Orb3) (lo hi : F16) :
    let (g0, g1, g2, g3, sa) := lookupStab orb lo hi
    isGL4 g0 g1 g2 g3 = true ∧ ∀ x ∈ wList orb, F16.aff4 g0 g1 g2 g3 sa x ∈ wList orb := by
  have hall : checkAllStabsOrb orb = true := by
    cases orb
    exacts [checkAllStabs_o0, checkAllStabs_o1, checkAllStabs_o2]
  simp only [checkAllStabsOrb, List.all_eq_true] at hall
  have h := hall hi (mem_allF16 hi) lo (mem_allF16 lo)
  rcases hd : lookupStab orb lo hi with ⟨g0, g1, g2, g3, sa⟩
  rw [hd] at h
  simp only [Bool.and_eq_true, subsetF16_iff, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂] at h
  exact h
private def uRow0 : Tab16 (Nat × Nat) := ⟨
  (0x80713021729070704150404031203210a9865432100, 0x8695847576947474615260428291),
  (0x80713021729070704150404031203210b9865432100, 0x8695847576947474615260428291),
  (0x40513021769074704150624031203210edc65432100, 0x829580757294707461526042869184716251),
  (0x80713021839081706350624031203210c9865432100, 0x9395917592949074615260428291),
  (0x71713021729070706350624031201010cb865432100, 0x9395917592949074615260427391),
  (0x40513021869084704150624031203210dc865432100, 0x929590758294807461526042969194716251),
  (0x40516431652184707070415087401010fc865432100,
   0x909581759194807471939473974361437092957297526042857171718751),
  (0x40513021869084704150624031203210dcb65432100, 0x929590758294807461526042969194716251),
  (0x84706070505086402130202054101010dca85432100,
   0x92959075829480749493717397435243849270725252874254329471617196415041),
  (0x30512121839085703150524020201010fe986542100, 0x909592758094827451525042939195715251),
  (0x74708650415076404040213020205410edc85432100,
   0x919580759094707461939573965352436092947296424242405150418570),
  (0x70713021629071708750864031203210ec985432100, 0x919581759094807471926092975296427291),
  (0x30519721839061703150754087206510fec98542100, 0x909571758094707495528542939160717551),
  (0x40519821609074704150964097201010edca5432100, 0x919580759094707486527642619184719651),
  (0x72713021719062709750964031203210ecba5432100, 0x919581759094807471726072875286427091),
  (0x30519821619073703150954097206510edcba542100, 0x919580759094707485527542609183719551)⟩
private def uRow1 : Tab16 (Nat × Nat) := ⟨ (0x61907370955041409820871065104310fdcba542100,
   0x90958075919470748552754260918371954140419721), (0x80903150405052404140543086204310ca986542100,
   0x8495917592949074949381739853514360928072305140416290),
  (0x70712121629071708750864020201010ec986542100, 0x919581759094807471926092975296427291),
  (0x30519821609073703150754065201010edca8542100, 0x919580759094707486529542619183719651),
  (0x70718621629071703150524053207610cb986542100, 0x839591759294907493926092985250428091),
  (0x62907170315041402020761043101010fc986542100,
   0x909581759194807471926092965297427291707186513051874140412121),
  (0x60907370855041406520871043101010fdca8542100, 0x90958075919470749552764261918371964140419721),
  (0x81906070315030408630213020201010fb986542100,
   0x90959275919463749373807396435143515250428091827152513051533120312121),
  (0x61717621719060708650974098201010fdb86542100, 0x9095807591948174965287427091),
  (0x83905070755041409720981043101010feda8542100, 0x90957075809471749552854293915171754140418721),
  (0x74419731982175907240403050204210a9865432101, 0x5294809394437092954287328291),
  (0x85419831302196909140513063205310b9865432101, 0x6194809395438192864210329091),
  (0x92412031302193907240623063209710e9865432101, 0x619480937643969281927092914287327391),
  (0x81416431542180905040953096208610edcba942101, 0x8594409390434192914265325191),
  (0x80412031212165909540863097208710fca85432101, 0x5294619382437292904210327191),
  (0x92417631212165907040973050209610eda85432101, 0x5294619390437292754210327191)⟩
private def uRow2 : Tab16 (Nat × Nat) := ⟨
  (0x50413021719070804260404031203210a9865432102, 0x9596948675947484919290825261),
  (0x70908480864040402130202076101010dc986432102,
   0x92968286909480849583728396635143729285828662504276329481708196414141),
  (0x50413021839082805360514031203210ca985432102, 0x9396928691949084819280825261),
  (0x95413021519072808760854031203210dca98432102, 0x929682869094808471927082729150919761),
  (0x50413021839082805360514031203210ca865432102, 0x9396928691949084819280825261),
  (0x50413021859084804260514031203210eca85432102, 0x919690868194808495929482516240625261),
  (0x41419821619060805060404054201010fcb86432102, 0x90969186819480849492858284916091958161815161),
  (0x41413021839082804260404031201010ca986432102, 0x9396928691949084819280824361),
  (0x41418480618085404040763075201010eca98432102,
   0x919690868194808494937183416396439482708240629542849160818641),
  (0x84806080506086402130542020201010ec986432102,
   0x91969086819480849493728397435143948262829642504284917081516187415431),
  (0x41419821619060805060404054201010fca86432102, 0x90969186819480849492858284916091958161815161),
  (0x31419821519061804060304043206510fca98642102, 0x90969186819480849392848283915091948160814161),
  (0x41419821619071805060404054207610fc986432102, 0x90969186819480849492858284916091958170815161),
  (0x61906080426051403120541032101010fca85432102,
   0x909691868194808494929582516240628491609185816181526150413021),
  (0x50419621709082804260404086207610ba985432102, 0x949695867494758490928082928170815261),
  (0x50413021819080804260404031203210a8765432102, 0x9596948685948484919290825261)⟩
private def uDef3 : Nat × Nat := (0x80713021729070704150404031203210a9865432100,
    0x8695847576947474615260428291)
private def uRow3 : Tab16 (Nat × Nat) := ⟨ (0x70908280415040408620312076103210ba986432102,
   0x94968486958574859665749485848664765490928082515250429281708196213021),
  (0x73908480506086407620542031201010eca86432102, 0x91969086939480847192948296425042516153413021),
  (0x51907280426040407520871032101010cba98432102,
   0x9396928691949084809270827291509143614141852173908290),
  (0x83806180406085407630752043201010eca98642102,
   0x91969086819480849393718396434143938270829542404283916081416186414331), uDef3, uDef3, uDef3,
  uDef3, uDef3, uDef3, uDef3, uDef3, uDef3, uDef3, uDef3, uDef3⟩
private def unsigRowOf : F16 → Tab16 (Nat × Nat)
  | .v0 => uRow0 | .v1 => uRow1 | .v2 => uRow2 | _ => uRow3
private def lookupUnsig (lo hi : F16) : Orb3 × Vec10 × List (I10 × I10 × I10 × I10) :=
  let (p1, p2) := (unsigRowOf hi).get lo
  (f16Orb3 (natMod16 p1), unpackVec10 (p1 / 16),
   unpackRects uf8 (p1 / 0x100000000000) ++ unpackRects (uAdd uf16 uf2) p2)
private def checkUnsigRow (hi : F16) : Bool :=
  allF16.all fun lo ↦
    let (orb, vVec, cyc) := lookupUnsig lo hi
    checkRectCycle (wVec orb) vVec cyc
private theorem checkUnsigRow_0 : checkUnsigRow .v0 = true := rfl
private theorem checkUnsigRow_1 : checkUnsigRow .v1 = true := rfl
private theorem checkUnsigRow_2 : checkUnsigRow .v2 = true := rfl
private theorem checkUnsigRow_3 : checkUnsigRow .v3 = true := rfl
private theorem lookupUnsig_valid (lo hi : F16) :
    let (orb, vVec, cyc) := lookupUnsig lo hi
    checkRectCycle (wVec orb) vVec cyc = true := by
  have hred : ∃ hi' : F16, lookupUnsig lo hi = lookupUnsig lo hi' ∧ checkUnsigRow hi' = true :=
    match hi with
    | .v0 => ⟨.v0, rfl, checkUnsigRow_0⟩ | .v1 => ⟨.v1, rfl, checkUnsigRow_1⟩
    | .v2 => ⟨.v2, rfl, checkUnsigRow_2⟩ | .v3 | .v4 | .v5 | .v6 | .v7 | .v8
    | .v9 | .v10 | .v11 | .v12 | .v13 | .v14 | .v15 => ⟨.v3, rfl, checkUnsigRow_3⟩
  obtain ⟨hi', heq, hrow⟩ := hred
  rw [heq]
  simp only [checkUnsigRow, List.all_eq_true] at hrow
  exact hrow lo (mem_allF16 lo)
private def reps2_o0 : List (F16 × F16) :=
  [(.v1, .v2), (.v1, .v4), (.v1, .v12), (.v1, .v13), (.v1, .v14), (.v4, .v1), (.v4, .v5),
   (.v4, .v8), (.v4, .v9), (.v4, .v12), (.v4, .v13), (.v12, .v1), (.v12, .v4), (.v12, .v13),
   (.v13, .v1), (.v13, .v2), (.v13, .v4), (.v13, .v12), (.v13, .v14)]
private def step1Nats_o0 : List Nat :=
  [0x100000008070605040302000100, 0xa09090911100f0e0d0c0b090a09, 0x121312121a191817161514121312,
   0x1209000012090000120900120900, 0x140b02020b1402020b1402140b02, 0x150c03030303150c03150c150c03,
   0x160d040404040d16040d16160d04, 0x170e0505170e05170e0505170e05, 0x180f06060f18060f180606180f06,
   0x1910070707191007071910191007, 0x1a11080808111a0808111a1a1108, 0x1209000807060504030200120900,
   0x100000807060504030200010000, 0xa090911100f0e0d0c0b090a0909, 0x1312121a19181716151412121312]
private def reps3_o0 : List (F16 × F16 × F16) :=
  [(.v1, .v2, .v4), (.v1, .v2, .v12), (.v1, .v2, .v13), (.v1, .v2, .v14), (.v1, .v2, .v15),
   (.v1, .v4, .v2), (.v1, .v4, .v6), (.v1, .v4, .v8), (.v1, .v4, .v9), (.v1, .v4, .v10),
   (.v1, .v4, .v12), (.v1, .v4, .v13), (.v1, .v4, .v14), (.v1, .v12, .v2), (.v1, .v12, .v4),
   (.v1, .v12, .v14), (.v1, .v13, .v2), (.v1, .v13, .v4), (.v1, .v13, .v14), (.v1, .v14, .v2),
   (.v1, .v14, .v3), (.v1, .v14, .v4), (.v1, .v14, .v12), (.v1, .v14, .v13), (.v4, .v1, .v2),
   (.v4, .v1, .v6), (.v4, .v1, .v8), (.v4, .v1, .v9), (.v4, .v1, .v10), (.v4, .v1, .v12),
   (.v4, .v1, .v13), (.v4, .v1, .v14), (.v4, .v5, .v2), (.v4, .v5, .v6), (.v4, .v5, .v8),
   (.v4, .v5, .v9), (.v4, .v5, .v10), (.v4, .v5, .v12), (.v4, .v5, .v13), (.v4, .v5, .v14),
   (.v4, .v8, .v1), (.v4, .v8, .v5), (.v4, .v8, .v9), (.v4, .v8, .v13), (.v4, .v9, .v1),
   (.v4, .v9, .v2), (.v4, .v9, .v5), (.v4, .v9, .v6), (.v4, .v9, .v8), (.v4, .v9, .v10),
   (.v4, .v9, .v12), (.v4, .v9, .v14), (.v4, .v12, .v1), (.v4, .v12, .v5), (.v4, .v12, .v9),
   (.v4, .v12, .v13), (.v4, .v13, .v1), (.v4, .v13, .v2), (.v4, .v13, .v5), (.v4, .v13, .v6),
   (.v4, .v13, .v8), (.v4, .v13, .v10), (.v4, .v13, .v12), (.v4, .v13, .v14), (.v12, .v1, .v2),
   (.v12, .v1, .v4), (.v12, .v1, .v14), (.v12, .v4, .v1), (.v12, .v4, .v5), (.v12, .v4, .v9),
   (.v12, .v4, .v13), (.v12, .v13, .v2), (.v12, .v13, .v4), (.v12, .v13, .v14), (.v13, .v1, .v2),
   (.v13, .v1, .v4), (.v13, .v1, .v14), (.v13, .v2, .v1), (.v13, .v2, .v3), (.v13, .v2, .v4),
   (.v13, .v2, .v12), (.v13, .v2, .v14), (.v13, .v4, .v1), (.v13, .v4, .v2), (.v13, .v4, .v5),
   (.v13, .v4, .v6), (.v13, .v4, .v8), (.v13, .v4, .v10), (.v13, .v4, .v12), (.v13, .v4, .v14),
   (.v13, .v12, .v2), (.v13, .v12, .v4), (.v13, .v12, .v14), (.v13, .v14, .v1), (.v13, .v14, .v2),
   (.v13, .v14, .v4), (.v13, .v14, .v12), (.v13, .v14, .v15)]
private def step2Nats_o0 : List Nat :=
  [0x807060504030200, 0x10000000100000001000100, 0x10008070605040302000100,
   0x10008070605040302000100, 0x8070605040302000000, 0x10000000100000001000100,
   0x10000000100000001000100, 0x120900120900120900120900, 0x10000010000010000010000,
   0x120900120900120900120900, 0x10000010000010000010000, 0x10008070605040302000100,
   0x120900120900120900120900, 0x10008070605040302000100, 0x10008070605040302000100,
   0x8070605040302000000, 0x10000010000010000010000, 0x10008070605040302000100,
   0x8070605040302000000]
private def reps2_o1 : List (F16 × F16) := [(.v1, .v2), (.v1, .v6)]
private def step1Nats_o1 : List Nat :=
  [0xa09080706050504040003020100, 0x151414131211100f0f0e0b0d0c0b, 0x1f201f1e1d1c1a1b1a1918161716,
   0x2b282a2928272625252423212221, 0x3336353433323031302f2e2d2c2c, 0x4241403f3e3b3d3c3b3a39383737,
   0x4d4c4b4a49484543484746454443, 0x58525756555453525150504e4f4e, 0x5e64636261605f5e5d5c5b5a5959,
   0x706f6e6d696c6b6a696867666565, 0x7b7a797874777675747371737271, 0x86857f84838281807f7e7c7e7d7c,
   0x92918b908f8e8d8c8b8a89888787, 0x9e9d9c9b9a999898979695949393, 0xa9a8a7a6a5a3a4a3a2a1a19fa09f]
private def reps3_o1 : List (F16 × F16 × F16) :=
  [(.v1, .v2, .v4), (.v1, .v2, .v5), (.v1, .v2, .v6), (.v1, .v2, .v7), (.v1, .v6, .v2),
   (.v1, .v6, .v8), (.v1, .v6, .v10)]
private def step2Nats_o1 : List Nat := [0x8080808aaaaaaaa00000000, 0xabadac02ab00010003020100]
private def reps2_o2 : List (F16 × F16) :=
  [(.v1, .v2), (.v1, .v8), (.v2, .v1), (.v2, .v3), (.v2, .v4), (.v2, .v8), (.v8, .v1), (.v8, .v2),
   (.v8, .v9), (.v8, .v10)]
private def step1Nats_o2 : List Nat :=
  [0xc0b0a0908070600050403020100, 0xc0b0a09080706000f0e0d000000, 0x1918171615141301121110010101,
   0x232221201f1e1d021c1b021a0202, 0x2d2c2b2a29282703262503240303, 0x373635343332310404302f2e0404,
   0x41403f3e3d3c3b05053a39380505, 0x504030201000005040302010000, 0x313b1d270613063b31271d130606,
   0x281e3c320714073c32281e140707, 0x1f29333d0808153d33291f150808, 0x1609093e342a203e342a20160909,
   0xa170a353f212b3f352b21170a0a, 0xb180b2c22403640362c22180b0b, 0xc0c19232d374141372d23190c0c]
private def reps3_o2 : List (F16 × F16 × F16) :=
  [(.v1, .v2, .v4), (.v1, .v2, .v8), (.v1, .v8, .v2), (.v1, .v8, .v10), (.v2, .v1, .v4),
   (.v2, .v1, .v8), (.v2, .v3, .v4), (.v2, .v3, .v8), (.v2, .v4, .v1), (.v2, .v4, .v3),
   (.v2, .v4, .v5), (.v2, .v4, .v7), (.v2, .v4, .v8), (.v2, .v8, .v1), (.v2, .v8, .v3),
   (.v2, .v8, .v4), (.v2, .v8, .v9), (.v2, .v8, .v11), (.v2, .v8, .v12), (.v8, .v1, .v2),
   (.v8, .v1, .v10), (.v8, .v2, .v1), (.v8, .v2, .v3), (.v8, .v2, .v4), (.v8, .v2, .v9),
   (.v8, .v2, .v11), (.v8, .v2, .v12), (.v8, .v9, .v2), (.v8, .v9, .v10), (.v8, .v10, .v1),
   (.v8, .v10, .v3), (.v8, .v10, .v4), (.v8, .v10, .v9), (.v8, .v10, .v11), (.v8, .v10, .v12)]
private def step2Nats_o2 : List Nat :=
  [0xc0b0a09080706000f0e0d00, 0x50403020100050403020100, 0xc0b0a09080706000f0e0d00,
   0xc0b0a09080706000f0e0d00, 0xc0b0a090807060000000000, 0xf0e0d0000000f0e0d000000,
   0x50403020100050403020100, 0xf0e0d0000000f0e0d000000, 0x50403020100050403020100,
   0xf0e0d0000000f0e0d000000]
private def pairsF16 : List F16 → List (F16 × F16)
  | a :: b :: rest => (a, b) :: pairsF16 rest | _ => []
private def fivesF16 : List F16 → List (F16 × F16 × F16 × F16 × F16)
  | a :: b :: c :: d :: e :: rest => (a, b, c, d, e) :: fivesF16 rest | _ => []
private def checkZip {α β : Type} (f : α → β → Bool) : List α → List β → Bool
  | [], _ => true | _, [] => false | x :: xs, y :: ys => f x y && checkZip f xs ys
private theorem checkZip_mem {α β : Type} {f : α → β → Bool} {xs : List α} {ys : List β}
    (h : checkZip f xs ys = true) {x : α} (hx : x ∈ xs) :
    ∃ y ∈ ys, f x y = true := by
  match xs, ys with
  | [], _ => cases hx
  | _ :: _, [] => cases h
  | _ :: xs0, y0 :: ys0 =>
    simp only [checkZip, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hx with rfl | hx0
    · exact ⟨y0, List.mem_cons_self .., h.1⟩
    · obtain ⟨y, hy, hfy⟩ := checkZip_mem h.2 hx0
      exact ⟨y, List.mem_cons_of_mem _ hy, hfy⟩
private def checkStep1 (orb : Orb3) (reps2 : List (F16 × F16)) (rowNats : List Nat) : Bool :=
  checkZip (fun x0 rNat ↦
    checkZip (fun x1 (slo, shi) ↦
      let (g0, g1, g2, g3, _) := lookupStab orb slo shi
      let p0 := F16.lin4 g0 g1 g2 g3 x0
      let p1 := F16.lin4 g0 g1 g2 g3 x1
      reps2.any fun (t0, t1) ↦ p0.beq t0 && p1.beq t1)
    (nonzeroF16.filter fun x1 ↦ !x1.beq x0)
    (pairsF16 (unpackF16 uf28 rNat)))
  nonzeroF16 rowNats
private theorem checkStep1_o0 : checkStep1 .o0 reps2_o0 step1Nats_o0 = true := rfl
private theorem checkStep1_o1 : checkStep1 .o1 reps2_o1 step1Nats_o1 = true := rfl
private theorem checkStep1_o2 : checkStep1 .o2 reps2_o2 step1Nats_o2 = true := rfl
private def inSpan2 (r0 r1 x : F16) : Bool := x.beq .v0 || x.beq r0 || x.beq r1 || x.beq (r0.xor r1)
private def checkStep2 (orb : Orb3) (reps2 : List (F16 × F16))
    (reps3 : List (F16 × F16 × F16)) (rowNats : List Nat) : Bool := checkZip (fun (r0, r1) rNat ↦
    checkZip (fun x2 (slo, shi) ↦
      let (g0, g1, g2, g3, _) := lookupStab orb slo shi
      let q0 := F16.lin4 g0 g1 g2 g3 r0
      let q1 := F16.lin4 g0 g1 g2 g3 r1
      let q2 := F16.lin4 g0 g1 g2 g3 x2
      reps3.any fun (t0, t1, t2) ↦ q0.beq t0 && q1.beq t1 && q2.beq t2)
    (nonzeroF16.filter fun x2 ↦ !inSpan2 r0 r1 x2)
    (pairsF16 (unpackF16 uf24 rNat)))
  reps2 rowNats
private theorem checkStep2_o0 : checkStep2 .o0 reps2_o0 reps3_o0 step2Nats_o0 = true := rfl
private theorem checkStep2_o1 : checkStep2 .o1 reps2_o1 reps3_o1 step2Nats_o1 = true := rfl
private theorem checkStep2_o2 : checkStep2 .o2 reps2_o2 reps3_o2 step2Nats_o2 = true := rfl
private def inSpan3 (q0 q1 q2 x : F16) : Bool := inSpan2 q0 q1 x || inSpan2 q0 q1 (x.xor q2)
private def checkStep3Chunk (orbA orbB : Orb3) (r3Chunk : List (F16 × F16 × F16))
    (blkNats : List Nat) : Bool := checkZip (fun (q0, q1, q2) bNat ↦
    checkZip (fun x3 (slo, shi, tv, clo, chi) ↦
      if clo.beq .v15 && chi.beq .v15 then
        orbA.beq .o2 && orbB.beq .o2 &&
        subsetF16 ((wList .o2).map fun x ↦ (F16.lin4 q0 q1 q2 x3 x).xor tv) (wList .o2)
      else
        let (g0, g1, g2, g3, _) := lookupStab orbA slo shi
        let (cOrb, vTarget, _) := lookupUnsig clo chi
        orbA.beq cOrb &&
        subsetF16 ((wList orbB).map fun x ↦ F16.aff4 g0 g1 g2 g3 tv (F16.lin4 q0 q1 q2 x3 x))
          vTarget.toList)
    (nonzeroF16.filter fun x3 ↦ !inSpan3 q0 q1 q2 x3)
    (fivesF16 (unpackF16 uf40 bNat)))
  r3Chunk blkNats
private def ln_0_0_a : List Nat := [0x230402203021020200001212010090100000000,
  0x200802007020060200502004020030200202000, 0x210702108021050210602103021040210002102,
  0x220602205022080220702202022000220402203, 0x230502306023070230802300023020230302304,
  0x72030610a05101050000421b0410a0310203000, 0x451b0450a0340203400074030650a0550105400,
  0x9e0409e030841c0840505401054000300203000, 0x9f0309f04085050851c05500055010310003102,
  0x9804098030851c08405075030650a0411b0410a, 0x8c1c08c05099040980303502034000500105000,
  0x8d0508d1c099030980403500034020510005101, 0x8d1c08c0509f0409e030461b0450a073030610a,
  0xa0080a0070a0060a0050a0040a0030a0020a000, 0xad060ac050c4010c4000b4010b4000a1020a000,
  0xac040ac030ac020ac000ac080ac070ac060ac05, 0xa1080a1070a1060a1050a1040a1030a1020a100,
  0xac060ad050c5010c5000b5010b5000a0020a100, 0xad040ad030ad020ad000ad080ad070ad060ad05,
  0xd2060d2050d2080d2070d2020d2000d2040d203, 0xd3050d3060d3070d3080d3000d3020d3030d304,
  0xdd060dc05105000f4000e5010e4000d3040d203, 0xdc040dc030dc020dc000dc080dc070dc060dc05,
  0xdd030dd040dd000dd020dd070dd080dd050dd06, 0x72030610a05101050000421b0410a0310203000]
private def ln_0_0_b : List Nat := [0x451b0450a0340203400074030650a0550105400,
  0x9e0409e030841c0840505401054000300203000, 0x9f0309f04085050851c05500055010310003102,
  0x9804098030851c08405075030650a0411b0410a, 0x8c1c08c05099040980303502034000500105000,
  0x8d0508d1c099030980403500034020510005101, 0x8d1c08c0509f0409e030461b0450a073030610a,
  0x74030650a05501054000451b0450a0340203400, 0x421b0410a0310203000072030610a0510105000,
  0x99040980308c1c08c0505001050000350203400, 0x99030980408d0508d1c05100051010350003402,
  0x9f0409e0308d1c08c05073030610a0461b0450a, 0x841c0840509e0409e0303002030000540105400,
  0x85050851c09f0309f0403100031020550005501, 0x851c0840509804098030411b0410a075030650a,
  0x13401134001201c1200512001120001100111000, 0x1281c12805130011300011401114001240112400,
  0x1280112800118011180013c0113c001241c12405, 0x11c0111c0012c0112c0012c1c12c051380113800,
  0x165021651c1511d1510615100151011410014101, 0x1951e16802186061551d18600155011720014101,
  0x1581d158061600216d1c14500145011550015501, 0x18f0615c1d1901e16d0217600145011820015101,
  0x158011580014801148001601c16d02155061551d, 0x18b0015c0017b00148001901e16d1c1860615106]
private def ln_0_0_c : List Nat := [0x14c0114c0015c0115c0015c0615c1d1681c16802,
  0x17f0014c0018f001580018f06158061951e1651c, 0x13001130001281c1280512401124001140111400,
  0x1201c12005134011340011001110001200112000, 0x12c0112c0011c0111c00138011380012c1c12c05,
  0x118011180012801128001241c1240513c0113c00, 0x1600216d1c1581d1580615500155011450014501,
  0x1901e16d0218f0615c1d18200151011760014501, 0x1511d15106165021651c14100141011510015101,
  0x186061551d1951e1680217200141011860015501, 0x15c0115c0014c0114c001681c1680215c0615c1d,
  0x18f001580017f0014c001951e1651c18f0615806, 0x14801148001580115800155061551d1601c16d02,
  0x17b001480018b0015c0018606151061901e16d1c, 0xa0080a0070a0060a0050a0040a0030a0020a000,
  0xad060ac050c4010c4000b4010b4000a1020a000, 0xac040ac030ac020ac000ac080ac070ac060ac05,
  0x13001130001281c1280512401124001140111400, 0x1201c12005134011340011001110001200112000,
  0x12c0112c0011c0111c00138011380012c1c12c05, 0x118011180012801128001241c1240513c0113c00,
  0xac080ac070ac060ac050ac040ac030ac020ac00, 0xa1060a0050c8010c8000b8010b8000ad020ac00,
  0xa0040a0030a0020a0000a0080a0070a0060a005]
private def ln_0_0_d : List Nat := [0xa1080a1070a1060a1050a1040a1030a1020a100,
  0xac060ad050c5010c5000b5010b5000a0020a100, 0xad040ad030ad020ad000ad080ad070ad060ad05,
  0xd2100d2110d20e0d20f0d20c0d20d0d2090d20b, 0xd30e0d30f0d3100d3110d3090d30b0d30c0d30d,
  0xdd100dc0e105090f4090e50a0e4090d30d0d20b, 0xdc0d0dc0c0dc0b0dc090dc110dc100dc0f0dc0e,
  0xdd0b0dd090dd0d0dd0c0dd0f0dd0e0dd110dd10, 0x1600216d1c1581d1580615500155011450014501,
  0x1901e16d0218f0615c1d18200151011760014501, 0x1511d15106165021651c14100141011510015101,
  0x186061551d1951e1680217200141011860015501, 0x15c0115c0014c0114c001681c1680215c0615c1d,
  0x18f001580017f0014c001951e1651c18f0615806, 0x14801148001580115800155061551d1601c16d02,
  0x17b001480018b0015c0018606151061901e16d1c, 0xac080ac070ac060ac050ac040ac030ac020ac00,
  0xa1060a0050c8010c8000b8010b8000ad020ac00, 0xa0040a0030a0020a0000a0080a0070a0060a005,
  0xdc190dc1a0dc170dc180dc150dc160dc120dc14, 0xdd180dd170dd1a0dd190dd140dd120dd160dd15,
  0xd31a0d21710b120fa120ea130ea120dd150dc14, 0xd2160d2150d2140d2120d21a0d2190d2180d217,
  0xd3120d3140d3150d3160d3170d3180d3190d31a]
private theorem s3_0_0_a : checkStep3Chunk .o0 .o0 (reps3_o0.take 25) ln_0_0_a = true := rfl
private theorem s3_0_0_b : checkStep3Chunk .o0 .o0 ((reps3_o0.drop 25).take 25) ln_0_0_b = true :=
  rfl
private theorem s3_0_0_c :
    checkStep3Chunk .o0 .o0 (((reps3_o0.drop 25).drop 25).take 24) ln_0_0_c = true := rfl
private theorem s3_0_0_d :
    checkStep3Chunk .o0 .o0 (((reps3_o0.drop 25).drop 25).drop 24) ln_0_0_d = true := rfl
private def leafNats_1_0 : List Nat :=
  [0x1a0ac1b0ac1b0af1b0ae1b0161b00b1b0001a000, 0x1b1ac1a1ac1b2ae1b2af1b20b1b2161a1001b100,
   0x1b1af1b3ae1a2ac1b2ac1b2001a2001b3161b10b, 0x1b1ae1b3af1b3ac1a3ac1a3001b3001b30b1b116,
   0x1c4381c3391c2ac1c3ad1c3011c2001c53a1c237, 0x1c2b11c33f1c2b01c3041c3381c2391c33a1c237,
   0x1c4b11c23f1c3b01c3041c5ac1c5ad1c2011c200]
private theorem checkStep3_1_0 : checkStep3Chunk .o1 .o0 reps3_o1 leafNats_1_0 = true := rfl
private def leafNats_1_1 : List Nat :=
  [0x1d7001ed6b1e7b01e6041e6041e7b01ed6b1d700, 0x1eb371eb871f7041f6b01f7041f6b01eb371eb87,
   0x1eb2c1fb4e1eb931fb9f1fb4e1eb2c1fb9f1eb93, 0x1e6071f7071f7061e6061e6071f7071f7061e606,
   0x1eb2c1fb4e1eb931fb9f1fb4e1eb2c1fb9f1eb93, 0x1eb931f6061e7091f6081f6081e7091f6061eb93,
   0x1eb2c1e7071f70a1f6081f6081f70a1e7071eb2c]
private theorem checkStep3_1_1 : checkStep3Chunk .o1 .o1 reps3_o1 leafNats_1_1 = true := rfl
private def leafNats_2_0 : List Nat :=
  [0x2000c2000b2000a2000920008200072000620000, 0x2180521804218032180220308202072010620000,
   0x2300f2300e23106230002200f2200e2200d22000, 0x2280f2280e2280d228002380f2380e2380623800,
   0x2000c2000b2000a2000920008200072000620000, 0x2180521804218032180220308202072010620000,
   0x2020c2020b2020a2020920208202072020620200, 0x21c0521c0421c0321c0220108200072030620200,
   0x2400c2400b2400a2400924008240072400624000, 0x2420a242092420c2420b24206242002420824207,
   0x244082440724406244002440c2440b2440a24409, 0x246062460024608246072460a246092460c2460b,
   0x26c052680326801258002460b244092420724000, 0x2800f282072800d280002700f2700e2700d27000,
   0x2820d282002820f280072720d272002720f2720e, 0x2b4422b21b28a07288002a409294002720e27000,
   0x2780f2780e2780d278002880f288072880d28800, 0x27a0d27a0027a0f27a0e28a0d28a0028a0f28a07,
   0x2a80929c0027a0e278002ba422ba1b2800728000, 0x2300f2300e23106230002200f2200e2200d22000,
   0x2280f2280e2280d228002380f2380e2380623800, 0x2800f282072800d280002700f2700e2700d27000,
   0x2820d282002820f280072720d272002720f2720e, 0x2b4422b21b28a07288002a409294002720e27000,
   0x2780f2780e2780d278002880f288072880d28800, 0x27a0d27a0027a0f27a0e28a0d28a0028a0f28a07,
   0x2a80929c0027a0e278002ba422ba1b2800728000, 0x2380f2380e23806238002280f2280e2280d22800,
   0x2200f2200e2200d220002300f2300e2310623000, 0x2880f288072880d288002780f2780e2780d27800,
   0x28a0d28a0028a0f28a0727a0d27a0027a0f27a0e, 0x2ba422ba1b28007280002a80929c0027a0e27800,
   0x2700f2700e2700d270002800f282072800d28000, 0x2720d272002720f2720e2820d282002820f28007,
   0x2a409294002720e270002b4422b21b28a0728800]
private theorem checkStep3_2_0 : checkStep3Chunk .o2 .o0 reps3_o2 leafNats_2_0 = true := rfl
private def leafNats_2_1 : List Nat :=
  [0x2ca3d2ca3c2ca3b2ca052ca052ca3b2ca3c2ca3d, 0x2ca3d2ca332ca292ca1f2ca1f2ca292ca332ca3d,
   0x2ca3d2ca332ca292ca1f2ca1f2ca292ca332ca3d, 0x2d70b2d7092d7092d70b2ca0a2cb092cb092ca0a,
   0x2ca3d2ca3c2ca3b2ca052ca052ca3b2ca3c2ca3d, 0x2ca3d2ca332ca292ca1f2ca1f2ca292ca332ca3d,
   0x2ce292ce282ce272ce032ce282ce292ce032ce27, 0x2ce3b2ce312ce272ce1d2ce312ce3b2ce1d2ce27,
   0x2ca3d2ca3c2ca3b2ca052ca052ca3b2ca3c2ca3d, 0x2ce292ce282ce272ce032ce282ce292ce032ce27,
   0x2ce172ce162ce162ce172ce132ce012ce012ce13, 0x2d9002d9002d9072d9072d9092d9092d90b2d90b,
   0x2ca3d2ce272ce132d90b2d90b2ce132ce272ca3d, 0x2ca3d2ca332ca292ca1f2ca1f2ca292ca332ca3d,
   0x2ce3b2ce312ce272ce1d2ce312ce3b2ce1d2ce27, 0x2ca3d2ce272ce132d90b2d90b2ce132ce272ca3d,
   0x2c70a2c7092c7092c70a2d90b2db092db092d90b, 0x2c5002c5002c7062c7062cd012cd012ce132ce13,
   0x2c70a2c7062c7062c70a2ca1f2ce1d2ce1d2ca1f, 0x2ca3d2ca332ca292ca1f2ca1f2ca292ca332ca3d,
   0x2d70b2d7092d7092d70b2ca0a2cb092cb092ca0a, 0x2ca3d2ca332ca292ca1f2ca1f2ca292ca332ca3d,
   0x2ce3b2ce312ce272ce1d2ce312ce3b2ce1d2ce27, 0x2ca3d2ce272ce132d90b2d90b2ce132ce272ca3d,
   0x2c70a2c7092c7092c70a2d90b2db092db092d90b, 0x2c5002c5002c7062c7062cd012cd012ce132ce13,
   0x2c70a2c7062c7062c70a2ca1f2ce1d2ce1d2ca1f, 0x2c70a2c7092c7092c70a2d90b2db092db092d90b,
   0x2c71f2c7292c7332c73d2c73d2c7332c7292c71f, 0x2d70b2d7092d7092d70b2ca0a2cb092cb092ca0a,
   0x2c5012c5012c7132c7132cd002cd002ce062ce06, 0x2c71f2c71d2c71d2c71f2ca0a2ce062ce062ca0a,
   0x2c71f2c7292c7332c73d2c73d2c7332c7292c71f, 0x2c7312c73b2c71d2c7272c73b2c7312c7272c71d,
   0x2d70b2c7132c7272c73d2c73d2c7272c7132d70b]
private theorem checkStep3_2_1 : checkStep3Chunk .o2 .o1 reps3_o2 leafNats_2_1 = true := rfl
private def leafNats_2_2 : List Nat :=
  [0xff600ff600ff400ff400ff200ff200ff000ff000, 0x2ea002ea002e8002e8002e2002e2002e0002e000,
   0x2ea002ea002e8002e8002e2002e2002e0002e000, 0x2ea002ea002e8002e8002e2002e2002e0002e000,
   0x2f5002f4002f5002f4002f1002f0002f1002f000, 0x3090030800309003080030100300003010030000,
   0x2f5002f4002f5002f4002f1002f0002f1002f000, 0x3090030800309003080030100300003010030000,
   0x2f5002f4002f5002f4002f1002f0002f1002f000, 0x2f5002f4002f5002f4002f1002f0002f1002f000,
   0x2f5002f4002f5002f4002f1002f0002f1002f000, 0x2f5002f4002f5002f4002f1002f0002f1002f000,
   0x31c0031c00318003180031400314003100031000, 0x3090030800309003080030100300003010030000,
   0x3090030800309003080030100300003010030000, 0x31c0031c00318003180031400314003100031000,
   0x3090030800309003080030100300003010030000, 0x3090030800309003080030100300003010030000,
   0x31c0031c00318003180031400314003100031000, 0x3230032200321003200032300322003210032000,
   0x3230032200321003200032300322003210032000, 0x3230032200321003200032300322003210032000,
   0x3230032200321003200032300322003210032000, 0x3360033400332003300033600334003320033000,
   0x3230032200321003200032300322003210032000, 0x3230032200321003200032300322003210032000,
   0x3360033400332003300033600334003320033000, 0x3230032200321003200032300322003210032000,
   0x3230032200321003200032300322003210032000, 0x3230032200321003200032300322003210032000,
   0x3230032200321003200032300322003210032000, 0x3360033400332003300033600334003320033000,
   0x3230032200321003200032300322003210032000, 0x3230032200321003200032300322003210032000,
   0x3360033400332003300033600334003320033000]
private theorem checkStep3_2_2 : checkStep3Chunk .o2 .o2 reps3_o2 leafNats_2_2 = true := rfl
private theorem checkZip_append {α β : Type} {f : α → β → Bool}
    {xs₁ xs₂ : List α} {ys₁ ys₂ : List β} (hlen : xs₁.length = ys₁.length)
    (h₁ : checkZip f xs₁ ys₁ = true) (h₂ : checkZip f xs₂ ys₂ = true) :
    checkZip f (xs₁ ++ xs₂) (ys₁ ++ ys₂) = true := by
  match xs₁, ys₁ with
  | [], [] => exact h₂
  | [], _ :: _ => cases hlen
  | _ :: _, [] => cases hlen
  | _ :: xs, _ :: ys =>
    simp only [List.cons_append, checkZip, Bool.and_eq_true] at h₁ ⊢
    exact ⟨h₁.1, checkZip_append (Nat.succ.inj hlen) h₁.2 h₂⟩
private def leafNats_0_0 : List Nat := ln_0_0_a ++ (ln_0_0_b ++ (ln_0_0_c ++ ln_0_0_d))
private theorem checkStep3_0_0 : checkStep3Chunk .o0 .o0 reps3_o0 leafNats_0_0 = true := by
  rw [← List.take_append_drop 25 reps3_o0]
  refine checkZip_append rfl s3_0_0_a ?_
  rw [← List.take_append_drop 25 (reps3_o0.drop 25)]
  refine checkZip_append rfl s3_0_0_b ?_
  rw [← List.take_append_drop 24 ((reps3_o0.drop 25).drop 25)]
  exact checkZip_append rfl s3_0_0_c s3_0_0_d
private def SignableI10 (M : I10 → I10 → F16) : Prop :=
  ∃ ε : I10 → I10 → ℤ, (Matrix.of M).IsConsistentlySigned ε
private def IsotopicW2 (M : I10 → I10 → F16) : Prop :=
  ∃ (p q : Equiv.Perm I10) (τ : Equiv.Perm F16),
    ∀ i j : I10, M i j = τ (((wVec .o2).get (p i)).xor ((wVec .o2).get (q j)))
private theorem transport_pair {M M' : I10 → I10 → F16}
    (p₀ q₀ : Equiv.Perm I10) (σ : Equiv.Perm F16)
    (hrel : ∀ i j : I10, σ (M i j) = M' (p₀ i) (q₀ j)) :
    (SignableI10 M → SignableI10 M') ∧ (IsotopicW2 M' → IsotopicW2 M) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨ε, hε⟩
    have hsub := (hε.submatrix p₀.symm.injective q₀.symm.injective).map σ.injective
    refine ⟨fun i j ↦ ε (p₀.symm i) (q₀.symm j), ?_⟩
    convert hsub using 1
    ext i j
    simp only [Matrix.of_apply, Matrix.map_apply, Matrix.submatrix_apply]
    rw [hrel (p₀.symm i) (q₀.symm j), p₀.apply_symm_apply, q₀.apply_symm_apply]
  · rintro ⟨p, q, τ, hM'⟩
    refine ⟨p₀.trans p, q₀.trans q, τ.trans σ.symm, fun i j ↦ ?_⟩
    apply σ.injective
    rw [hrel i j, hM' (p₀ i) (q₀ j)]
    exact (σ.apply_symm_apply _).symm
private theorem transpose_pair {M : I10 → I10 → F16} :
    (SignableI10 M → SignableI10 (fun j i ↦ M i j)) ∧
      (IsotopicW2 (fun j i ↦ M i j) → IsotopicW2 M) := by
  refine ⟨fun ⟨ε, hε⟩ ↦ ⟨fun j i ↦ ε i j, hε.transpose⟩, ?_⟩
  rintro ⟨p, q, τ, hM⟩
  exact ⟨q, p, τ, fun i j ↦ (hM j i).trans (congrArg τ (F16.xor_comm _ _))⟩
private theorem aff4_perm {g₀ g₁ g₂ g₃ : F16} (hGL : isGL4 g₀ g₁ g₂ g₃ = true) (t : F16) :
    ∃ σ : Equiv.Perm F16, ∀ x : F16, σ x = F16.aff4 g₀ g₁ g₂ g₃ t x :=
  ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (aff4_injective hGL t)), fun _ ↦ rfl⟩
private theorem stab_transport {orbA : Orb3} {g₀ g₁ g₂ g₃ sa : F16} (hGL : isGL4 g₀ g₁ g₂ g₃ = true)
    (hsub : ∀ x ∈ wList orbA, F16.aff4 g₀ g₁ g₂ g₃ sa x ∈ wList orbA)
    (vFun : I10 → F16) :
    let M := fun i j ↦ ((wVec orbA).get i).xor (vFun j)
    let M' := fun i j ↦ ((wVec orbA).get i).xor (F16.lin4 g₀ g₁ g₂ g₃ (vFun j))
    (SignableI10 M → SignableI10 M') ∧ (IsotopicW2 M' → IsotopicW2 M) := by
  have hmem : ∀ i : I10, F16.aff4 g₀ g₁ g₂ g₃ sa ((wVec orbA).get i) ∈ wList orbA := fun i ↦
    hsub _ (by
      rw [← wVec_toList]
      exact mem_vec10_toList_iff.mpr ⟨i, rfl⟩)
  obtain ⟨p, hp⟩ := perm_of_setEq_wList ((aff4_injective hGL sa).comp (wVec_injective orbA)) hmem
  obtain ⟨σ, hσ⟩ := aff4_perm hGL sa
  refine transport_pair p (Equiv.refl I10) σ fun i j ↦ ?_
  rw [hσ]
  dsimp only [F16.aff4]
  rw [F16.lin4_xor, F16.xor_assoc, F16.xor_comm (F16.lin4 _ _ _ _ (vFun j)) sa, ← F16.xor_assoc]
  exact congrArg (fun z ↦ z.xor (F16.lin4 g₀ g₁ g₂ g₃ (vFun j))) (hp i)
private theorem lin4_comp_isGL4 {g₀ g₁ g₂ g₃ c₀ c₁ c₂ c₃ : F16}
    (hG : isGL4 g₀ g₁ g₂ g₃ = true) (hC : isGL4 c₀ c₁ c₂ c₃ = true) :
    isGL4 (F16.lin4 g₀ g₁ g₂ g₃ c₀) (F16.lin4 g₀ g₁ g₂ g₃ c₁)
      (F16.lin4 g₀ g₁ g₂ g₃ c₂) (F16.lin4 g₀ g₁ g₂ g₃ c₃) = true :=
  isGL4_iff_injective.mpr fun x y hxy ↦ isGL4_iff_injective.mp hC (isGL4_iff_injective.mp hG
    ((F16.lin4_comp g₀ g₁ g₂ g₃ c₀ c₁ c₂ c₃ x).trans
      (hxy.trans (F16.lin4_comp g₀ g₁ g₂ g₃ c₀ c₁ c₂ c₃ y).symm)))
private theorem step3_isotopic_of_signable {orbA orbB : Orb3}
    {r3Chunk : List (F16 × F16 × F16)} {blkNats : List Nat}
    (hstep3 : checkStep3Chunk orbA orbB r3Chunk blkNats = true)
    {q₀ q₁ q₂ x₃ : F16} (hq : (q₀, q₁, q₂) ∈ r3Chunk)
    (hGL : isGL4 q₀ q₁ q₂ x₃ = true)
    (hsig : SignableI10 fun i j ↦
      ((wVec orbA).get i).xor (F16.lin4 q₀ q₁ q₂ x₃ ((wVec orbB).get j))) :
    IsotopicW2 fun i j ↦
      ((wVec orbA).get i).xor (F16.lin4 q₀ q₁ q₂ x₃ ((wVec orbB).get j)) := by
  obtain ⟨bNat, _, hb_ok⟩ := checkZip_mem hstep3 hq
  dsimp only at hb_ok
  have hx3_filt : x₃ ∈ nonzeroF16.filter (fun z ↦ !inSpan3 q₀ q₁ q₂ z) := by
    rw [List.mem_filter, mem_nonzeroF16_iff, Bool.not_eq_true', ← Bool.not_eq_true]
    have hinj := isGL4_iff_injective.mp hGL
    have hv8 := F16.lin4_v8 q₀ q₁ q₂ x₃
    refine ⟨fun hz ↦ (nomatch hinj (hv8.trans (hz.trans (F16.lin4_v0 q₀ q₁ q₂ x₃).symm))),
      fun hsp ↦ ?_⟩
    simp only [inSpan3, inSpan2, Bool.or_eq_true, F16.beq_iff] at hsp
    have hcontra : ∀ (w : F16), w.toBits.2.2.2 = false → F16.lin4 q₀ q₁ q₂ x₃ w ≠ x₃ :=
      fun w hw heq ↦ by
        have hwe := hinj (heq.trans hv8.symm)
        subst hwe
        cases hw
    rcases hsp with (((h | h) | h) | h) | (((h | h) | h) | h)
    · exact hcontra .v0 rfl h.symm
    · exact hcontra .v1 rfl ((F16.lin4_v1 q₀ q₁ q₂ x₃).trans h.symm)
    · exact hcontra .v2 rfl ((F16.lin4_v2 q₀ q₁ q₂ x₃).trans h.symm)
    · exact hcontra .v3 rfl ((F16.lin4_v3 q₀ q₁ q₂ x₃).trans h.symm)
    · have hx3 : x₃ = q₂ := by
        simpa only [F16.xor_cancel_right, F16.zero_xor] using congrArg (·.xor q₂) h
      exact hcontra .v4 rfl ((F16.lin4_v4 q₀ q₁ q₂ x₃).trans hx3.symm)
    · have hx3 : x₃ = q₀.xor q₂ := by
        simpa only [F16.xor_cancel_right] using congrArg (·.xor q₂) h
      have hv5 : F16.lin4 q₀ q₁ q₂ x₃ (F16.v1.xor .v4) = q₀.xor q₂ := by
        rw [F16.lin4_xor, F16.lin4_v1, F16.lin4_v4]
      exact hcontra .v5 rfl (hv5.trans hx3.symm)
    · have hx3 : x₃ = q₁.xor q₂ := by
        simpa only [F16.xor_cancel_right] using congrArg (·.xor q₂) h
      have hv6 : F16.lin4 q₀ q₁ q₂ x₃ (F16.v2.xor .v4) = q₁.xor q₂ := by
        rw [F16.lin4_xor, F16.lin4_v2, F16.lin4_v4]
      exact hcontra .v6 rfl (hv6.trans hx3.symm)
    · have hx3 : x₃ = (q₀.xor q₁).xor q₂ := by
        simpa only [F16.xor_cancel_right] using congrArg (·.xor q₂) h
      have hv7 : F16.lin4 q₀ q₁ q₂ x₃ (F16.v3.xor .v4) = (q₀.xor q₁).xor q₂ := by
        rw [F16.lin4_xor, F16.lin4_v3, F16.lin4_v4]
      exact hcontra .v7 rfl (hv7.trans hx3.symm)
  obtain ⟨⟨slo, shi, tv, clo, chi⟩, _, hw_ok⟩ := checkZip_mem hb_ok hx3_filt
  dsimp only at hw_ok
  cases hY : clo.beq .v15 && chi.beq .v15
  · rw [hY] at hw_ok
    simp only [Bool.false_eq_true, ↓reduceIte] at hw_ok
    have hst_v := lookupStab_valid orbA slo shi
    rcases hst_d : lookupStab orbA slo shi with ⟨g₀, g₁, g₂, g₃, sa⟩
    rw [hst_d] at hw_ok hst_v
    have hcyc_v := lookupUnsig_valid clo chi
    rcases hu_d : lookupUnsig clo chi with ⟨cOrb, vTarget, cyc⟩
    rw [hu_d] at hw_ok hcyc_v
    simp only [Bool.and_eq_true, Orb3.beq_iff, subsetF16_iff] at hw_ok
    rcases hw_ok with ⟨hcOrb, hsubB⟩
    subst hcOrb
    have hmemA : ∀ i : I10, F16.aff4 g₀ g₁ g₂ g₃ sa ((wVec orbA).get i) ∈ wList orbA := fun i ↦
      hst_v.2 _ (by
        rw [← wVec_toList]
        exact mem_vec10_toList_iff.mpr ⟨i, rfl⟩)
    obtain ⟨pA, hpA⟩ :=
      perm_of_setEq_wList ((aff4_injective hst_v.1 sa).comp (wVec_injective orbA)) hmemA
    have hmemB : ∀ j : I10, ∃ j' : I10,
        F16.aff4 g₀ g₁ g₂ g₃ tv (F16.lin4 q₀ q₁ q₂ x₃ ((wVec orbB).get j)) =
          vTarget.get j' := fun j ↦ by
      have hm := hsubB _ (List.mem_map.mpr ⟨(wVec orbB).get j, by
          rw [← wVec_toList]
          exact mem_vec10_toList_iff.mpr ⟨j, rfl⟩, rfl⟩)
      rcases mem_vec10_toList_iff.mp hm with ⟨j', hj'⟩
      exact ⟨j', hj'.symm⟩
    have hB_inj : Function.Injective
        (fun j : I10 ↦ F16.aff4 g₀ g₁ g₂ g₃ tv (F16.lin4 q₀ q₁ q₂ x₃ ((wVec orbB).get j))) :=
      (aff4_injective hst_v.1 tv).comp ((isGL4_iff_injective.mp hGL).comp (wVec_injective orbB))
    obtain ⟨qB, hqB⟩ := perm_of_subset_range hB_inj hmemB
    obtain ⟨σ, hσ⟩ := aff4_perm hst_v.1 (sa.xor tv)
    have htr := (transport_pair pA qB σ
      (M := fun i j ↦ ((wVec orbA).get i).xor (F16.lin4 q₀ q₁ q₂ x₃ ((wVec orbB).get j)))
      (M' := fun i j ↦ ((wVec orbA).get i).xor (vTarget.get j))
      fun i j ↦ by
        rw [hσ]
        dsimp only [F16.aff4]
        rw [F16.lin4_xor, F16.xor_four_swap, ← hpA i, ← hqB j]
        rfl).1 hsig
    rcases htr with ⟨ε', hε'⟩
    exact absurd hε' (not_isConsistentlySigned_of_checkRectCycle hcyc_v ε')
  · rw [hY] at hw_ok
    simp only [↓reduceIte, Bool.and_eq_true, Orb3.beq_iff, subsetF16_iff] at hw_ok
    rcases hw_ok with ⟨⟨rfl, rfl⟩, hsubY⟩
    have hmemY : ∀ j : I10, (F16.lin4 q₀ q₁ q₂ x₃ ((wVec .o2).get j)).xor tv ∈ wList .o2 :=
      fun j ↦ hsubY _ (List.mem_map.mpr
        ⟨(wVec .o2).get j, by
          rw [← wVec_toList]
          exact mem_vec10_toList_iff.mpr ⟨j, rfl⟩, rfl⟩)
    have hY_inj : Function.Injective
        (fun j : I10 ↦ (F16.lin4 q₀ q₁ q₂ x₃ ((wVec .o2).get j)).xor tv) :=
      (F16.xor_inj_right tv).comp ((isGL4_iff_injective.mp hGL).comp (wVec_injective .o2))
    obtain ⟨qY, hqY⟩ := perm_of_setEq_wList hY_inj hmemY
    let τ : Equiv.Perm F16 := ⟨fun z ↦ z.xor tv, fun z ↦ z.xor tv,
       fun z ↦ F16.xor_cancel_right z tv, fun z ↦ F16.xor_cancel_right z tv⟩
    refine ⟨Equiv.refl I10, qY, τ, fun i j ↦ ?_⟩
    change _ = (((wVec .o2).get i).xor ((wVec .o2).get (qY j))).xor tv
    rw [← hqY j, F16.xor_assoc, F16.xor_cancel_right]
private theorem ordered_orbit_isotopic {orbA orbB : Orb3}
    {reps2 : List (F16 × F16)} {s1Nats : List Nat}
    {reps3 : List (F16 × F16 × F16)} {s2Nats blkNats : List Nat}
    (hs1 : checkStep1 orbA reps2 s1Nats = true)
    (hs2 : checkStep2 orbA reps2 reps3 s2Nats = true)
    (hs3 : checkStep3Chunk orbA orbB reps3 blkNats = true)
    {c₀ c₁ c₂ c₃ : F16} (hGL : isGL4 c₀ c₁ c₂ c₃ = true)
    (hsig : SignableI10 fun i j ↦
      ((wVec orbA).get i).xor (F16.lin4 c₀ c₁ c₂ c₃ ((wVec orbB).get j))) :
    IsotopicW2 fun i j ↦
      ((wVec orbA).get i).xor (F16.lin4 c₀ c₁ c₂ c₃ ((wVec orbB).get j)) := by
  have hinj := isGL4_iff_injective.mp hGL
  have hc0 : c₀ ∈ nonzeroF16 := mem_nonzeroF16_iff.mpr fun hz ↦
    nomatch hinj ((F16.lin4_v1 c₀ c₁ c₂ c₃).trans (hz.trans (F16.lin4_v0 c₀ c₁ c₂ c₃).symm))
  have hc1 : c₁ ∈ nonzeroF16.filter (fun z ↦ !z.beq c₀) := by
    rw [List.mem_filter, mem_nonzeroF16_iff, Bool.not_eq_true', F16.beq_eq_false_iff]
    exact ⟨fun hz ↦
        (nomatch hinj ((F16.lin4_v2 c₀ c₁ c₂ c₃).trans (hz.trans (F16.lin4_v0 c₀ c₁ c₂ c₃).symm))),
      fun heq ↦
        nomatch hinj ((F16.lin4_v2 c₀ c₁ c₂ c₃).trans (heq.trans (F16.lin4_v1 c₀ c₁ c₂ c₃).symm))⟩
  obtain ⟨rNat1, _, hr1_ok⟩ := checkZip_mem hs1 hc0
  obtain ⟨⟨slo1, shi1⟩, _, hw1_ok⟩ := checkZip_mem hr1_ok hc1
  dsimp only at hw1_ok
  have hst1 := lookupStab_valid orbA slo1 shi1
  rcases hd1 : lookupStab orbA slo1 shi1 with ⟨g0, g1, g2, g3, _⟩
  rw [hd1] at hw1_ok hst1
  rw [List.any_eq_true] at hw1_ok
  rcases hw1_ok with ⟨⟨r₀, r₁⟩, hr2_mem, hr_eq⟩
  dsimp only at hr_eq
  rw [Bool.and_eq_true, F16.beq_iff, F16.beq_iff] at hr_eq
  rcases hr_eq with ⟨hr0_eq, hr1_eq⟩
  let d₂ := F16.lin4 g0 g1 g2 g3 c₂
  let d₃ := F16.lin4 g0 g1 g2 g3 c₃
  have htr1 := stab_transport hst1.1 hst1.2 (fun j ↦ F16.lin4 c₀ c₁ c₂ c₃ ((wVec orbB).get j))
  have hcomp1 : ∀ x, F16.lin4 g0 g1 g2 g3 (F16.lin4 c₀ c₁ c₂ c₃ x) = F16.lin4 r₀ r₁ d₂ d₃ x :=
    fun x ↦ by rw [F16.lin4_comp, hr0_eq, hr1_eq]
  have hGL_d : isGL4 r₀ r₁ d₂ d₃ = true :=
    hr0_eq ▸ hr1_eq ▸ lin4_comp_isGL4 hst1.1 hGL
  have hsig1 : SignableI10 fun i j ↦
      ((wVec orbA).get i).xor (F16.lin4 r₀ r₁ d₂ d₃ ((wVec orbB).get j)) := by
    simpa only [hcomp1] using htr1.1 hsig
  have hd2_filt : d₂ ∈ nonzeroF16.filter (fun z ↦ !inSpan2 r₀ r₁ z) := by
    rw [List.mem_filter, mem_nonzeroF16_iff, Bool.not_eq_true', ← Bool.not_eq_true]
    have hinj_d := isGL4_iff_injective.mp hGL_d
    have hv4 := F16.lin4_v4 r₀ r₁ d₂ d₃
    refine ⟨fun hz ↦ (nomatch hinj_d (hv4.trans (hz.trans (F16.lin4_v0 r₀ r₁ d₂ d₃).symm))),
      fun hsp ↦ ?_⟩
    simp only [inSpan2, Bool.or_eq_true, F16.beq_iff] at hsp
    rcases hsp with ((h | h) | h) | h
    · exact nomatch hinj_d (hv4.trans (h.trans (F16.lin4_v0 r₀ r₁ d₂ d₃).symm))
    · exact nomatch hinj_d (hv4.trans (h.trans (F16.lin4_v1 r₀ r₁ d₂ d₃).symm))
    · exact nomatch hinj_d (hv4.trans (h.trans (F16.lin4_v2 r₀ r₁ d₂ d₃).symm))
    · exact nomatch hinj_d (hv4.trans (h.trans (F16.lin4_v3 r₀ r₁ d₂ d₃).symm))
  obtain ⟨rNat2, _, hr2_ok⟩ := checkZip_mem hs2 hr2_mem
  dsimp only at hr2_ok
  obtain ⟨⟨slo2, shi2⟩, _, hw2_ok⟩ := checkZip_mem hr2_ok hd2_filt
  dsimp only at hw2_ok
  have hst2 := lookupStab_valid orbA slo2 shi2
  rcases hd2 : lookupStab orbA slo2 shi2 with ⟨h0, h1, h2, h3, _⟩
  rw [hd2] at hw2_ok hst2
  rw [List.any_eq_true] at hw2_ok
  rcases hw2_ok with ⟨⟨q₀, q₁, q₂⟩, hr3_mem, hq_eq⟩
  dsimp only at hq_eq
  rw [Bool.and_eq_true, Bool.and_eq_true, F16.beq_iff, F16.beq_iff, F16.beq_iff] at hq_eq
  rcases hq_eq with ⟨⟨hq0_eq, hq1_eq⟩, hq2_eq⟩
  let e₃ := F16.lin4 h0 h1 h2 h3 d₃
  have htr2 := stab_transport hst2.1 hst2.2 (fun j ↦ F16.lin4 r₀ r₁ d₂ d₃ ((wVec orbB).get j))
  have hcomp2 : ∀ x, F16.lin4 h0 h1 h2 h3 (F16.lin4 r₀ r₁ d₂ d₃ x) = F16.lin4 q₀ q₁ q₂ e₃ x :=
    fun x ↦ by rw [F16.lin4_comp, hq0_eq, hq1_eq, hq2_eq]
  have hGL_e : isGL4 q₀ q₁ q₂ e₃ = true :=
    hq0_eq ▸ hq1_eq ▸ hq2_eq ▸ lin4_comp_isGL4 hst2.1 hGL_d
  have hsig2 : SignableI10 fun i j ↦
      ((wVec orbA).get i).xor (F16.lin4 q₀ q₁ q₂ e₃ ((wVec orbB).get j)) := by
    simpa only [hcomp2] using htr2.1 hsig1
  have hiso2 := step3_isotopic_of_signable hs3 hr3_mem hGL_e hsig2
  have hiso1 := htr2.2 (by simpa only [hcomp2] using hiso2)
  exact htr1.2 (by simpa only [hcomp1] using hiso1)
private theorem all_orbits_isotopic (orbA orbB : Orb3) {c₀ c₁ c₂ c₃ : F16}
    (hGL : isGL4 c₀ c₁ c₂ c₃ = true)
    (hsig : SignableI10 fun i j ↦
      ((wVec orbA).get i).xor (F16.lin4 c₀ c₁ c₂ c₃ ((wVec orbB).get j))) :
    IsotopicW2 fun i j ↦
      ((wVec orbA).get i).xor (F16.lin4 c₀ c₁ c₂ c₃ ((wVec orbB).get j)) := by
  have hinv_exists : ∃ d₀ d₁ d₂ d₃ : F16, isGL4 d₀ d₁ d₂ d₃ = true ∧
      ∀ x : F16, F16.lin4 d₀ d₁ d₂ d₃ (F16.lin4 c₀ c₁ c₂ c₃ x) = x := by
    let eqv : F16 ≃ F16 :=
      Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (isGL4_iff_injective.mp hGL))
    have hxor : ∀ x y, eqv.symm (x.xor y) = (eqv.symm x).xor (eqv.symm y) := fun x y ↦
      eqv.injective (by
        change F16.lin4 c₀ c₁ c₂ c₃ _ = F16.lin4 c₀ c₁ c₂ c₃ _
        rw [F16.lin4_xor]
        exact (eqv.apply_symm_apply _).trans
          (congrArg₂ F16.xor (eqv.apply_symm_apply x).symm (eqv.apply_symm_apply y).symm))
    have heq := F16.eq_lin4_of_map_xor eqv.symm hxor
    exact ⟨eqv.symm .v1, eqv.symm .v2, eqv.symm .v4, eqv.symm .v8,
      isGL4_iff_injective.mpr fun a b h ↦ eqv.symm.injective ((heq a).trans (h.trans (heq b).symm)),
      fun x ↦ (heq (eqv x)).symm.trans (eqv.symm_apply_apply x)⟩
  have hswap : ∀ {oA oB : Orb3}, (∀ {d₀ d₁ d₂ d₃ : F16}, isGL4 d₀ d₁ d₂ d₃ = true →
        SignableI10 (fun j i ↦ ((wVec oB).get j).xor (F16.lin4 d₀ d₁ d₂ d₃ ((wVec oA).get i))) →
        IsotopicW2 (fun j i ↦ ((wVec oB).get j).xor (F16.lin4 d₀ d₁ d₂ d₃ ((wVec oA).get i)))) →
      SignableI10 (fun i j ↦ ((wVec oA).get i).xor (F16.lin4 c₀ c₁ c₂ c₃ ((wVec oB).get j))) →
      IsotopicW2 (fun i j ↦ ((wVec oA).get i).xor (F16.lin4 c₀ c₁ c₂ c₃ ((wVec oB).get j))) := by
    intro oA oB hrev hs
    obtain ⟨d₀, d₁, d₂, d₃, hGL_d, hd_inv⟩ := hinv_exists
    obtain ⟨σ, hσ⟩ := aff4_perm hGL_d .v0
    have htr := transport_pair (Equiv.refl I10) (Equiv.refl I10) σ
      (M := fun j i ↦ ((wVec oA).get i).xor (F16.lin4 c₀ c₁ c₂ c₃ ((wVec oB).get j)))
      (M' := fun j i ↦ ((wVec oB).get j).xor (F16.lin4 d₀ d₁ d₂ d₃ ((wVec oA).get i)))
      fun j i ↦ by
        rw [hσ]
        dsimp only [F16.aff4, Equiv.refl_apply]
        rw [F16.xor_zero, F16.lin4_xor, hd_inv, F16.xor_comm]
    exact transpose_pair.2 (htr.2 (hrev hGL_d (htr.1 (transpose_pair.1 hs))))
  match orbA, orbB with
  | .o0, .o0 => exact ordered_orbit_isotopic checkStep1_o0 checkStep2_o0 checkStep3_0_0 hGL hsig
  | .o0, .o1 => exact hswap (ordered_orbit_isotopic checkStep1_o1 checkStep2_o1 checkStep3_1_0) hsig
  | .o0, .o2 => exact hswap (ordered_orbit_isotopic checkStep1_o2 checkStep2_o2 checkStep3_2_0) hsig
  | .o1, .o0 => exact ordered_orbit_isotopic checkStep1_o1 checkStep2_o1 checkStep3_1_0 hGL hsig
  | .o1, .o1 => exact ordered_orbit_isotopic checkStep1_o1 checkStep2_o1 checkStep3_1_1 hGL hsig
  | .o1, .o2 => exact hswap (ordered_orbit_isotopic checkStep1_o2 checkStep2_o2 checkStep3_2_1) hsig
  | .o2, .o0 => exact ordered_orbit_isotopic checkStep1_o2 checkStep2_o2 checkStep3_2_0 hGL hsig
  | .o2, .o1 => exact ordered_orbit_isotopic checkStep1_o2 checkStep2_o2 checkStep3_2_1 hGL hsig
  | .o2, .o2 => exact ordered_orbit_isotopic checkStep1_o2 checkStep2_o2 checkStep3_2_2 hGL hsig
private def fin3ToOrb : Fin 3 → Orb3
  | 0 => .o0 | 1 => .o1 | _ => .o2
private def orbitValFn (r : Fin 3) (k : Fin 10) : ℕ :=
  match r.val, k.val with
  | 0, m => if m < 7 then m else m + 1
  | 1, m => if m = 0 then 3 else if m < 4 then m + 4 else m + 5 | _, m => m
private def checkOrbitValLt : Bool :=
  (List.finRange 3).all fun r ↦ (List.finRange 10).all fun k ↦ Nat.blt (orbitValFn r k) 16
private theorem checkOrbitValLt_true : checkOrbitValLt = true := rfl
private theorem orbitValFn_lt (r : Fin 3) (k : Fin 10) : orbitValFn r k < 16 := by
  have hc := checkOrbitValLt_true
  simp only [checkOrbitValLt, List.all_eq_true, List.mem_finRange, Nat.blt_eq,
    forall_true_left] at hc
  exact hc r k
private def checkWVecOfFin : Bool := (List.finRange 3).all fun r ↦ (List.finRange 10).all fun k ↦
    (F16.ofFin ⟨orbitValFn r k, orbitValFn_lt r k⟩).beq ((wVec (fin3ToOrb r)).get (I10.ofFin k))
private theorem checkWVecOfFin_true : checkWVecOfFin = true := rfl
private theorem wVec_ofFin_formula (r : Fin 3) (k : Fin 10) :
    F16.ofFin ⟨orbitValFn r k, orbitValFn_lt r k⟩ =
      (wVec (fin3ToOrb r)).get (I10.ofFin k) := by
  have hc := checkWVecOfFin_true
  simp only [checkWVecOfFin, List.all_eq_true, List.mem_finRange, F16.beq_iff,
    forall_true_left] at hc
  exact hc r k
private theorem lift_canonical_orbit {u : Fin 10 → Fin 16} (hu : Function.Injective u) :
    ∃ (orb : Orb3) (c₀ c₁ c₂ c₃ t : F16) (p : Equiv.Perm I10),
      isGL4 c₀ c₁ c₂ c₃ = true ∧
        ∀ i : I10, F16.aff4 c₀ c₁ c₂ c₃ t (F16.ofFin (u i.toFin)) = (wVec orb).get (p i) := by
  obtain ⟨r, L, tFin, pFin, hL_xor, hL_img⟩ := exists_canonical_ten_orbit_fin16 hu
  let L₀ : Equiv.Perm F16 := f16Equiv.trans (L.trans f16Equiv.symm)
  have hL₀_xor : ∀ x y : F16, L₀ (x.xor y) = (L₀ x).xor (L₀ y) := by
    intro x y
    apply f16Equiv.injective
    change (F16.ofFin (L (x.xor y).toFin)).toFin = ((L₀ x).xor (L₀ y)).toFin
    rw [F16.toFin_ofFin]
    ext
    have hxy : (x.xor y).toFin = ⟨x.toFin.val ^^^ y.toFin.val,
        Nat.xor_lt_two_pow (n := 4) x.toFin.isLt y.toFin.isLt⟩ := Fin.ext (F16.toFin_xor x y)
    rw [hxy, hL_xor, F16.toFin_xor]
    change _ = (F16.ofFin (L x.toFin)).toFin.val ^^^ (F16.ofFin (L y.toFin)).toFin.val
    rw [F16.toFin_ofFin, F16.toFin_ofFin]
  have hL₀_lin := F16.eq_lin4_of_map_xor L₀ hL₀_xor
  have hGL : isGL4 (L₀ .v1) (L₀ .v2) (L₀ .v4) (L₀ .v8) = true :=
    isGL4_iff_injective.mpr fun a b h ↦ L₀.injective ((hL₀_lin a).trans (h.trans (hL₀_lin b).symm))
  let p₀ : Equiv.Perm I10 := i10Equiv.trans (pFin.trans i10Equiv.symm)
  refine ⟨fin3ToOrb r, L₀ .v1, L₀ .v2, L₀ .v4, L₀ .v8, F16.ofFin tFin, p₀, hGL, fun i ↦ ?_⟩
  dsimp only [F16.aff4]
  rw [← hL₀_lin]
  have hL₀_ui : L₀ (F16.ofFin (u i.toFin)) = F16.ofFin (L (u i.toFin)) := by
    change F16.ofFin (L (F16.ofFin (u i.toFin)).toFin) = _
    rw [F16.toFin_ofFin]
  change _ = (wVec (fin3ToOrb r)).get (I10.ofFin (pFin i.toFin))
  rw [hL₀_ui, ← wVec_ofFin_formula r (pFin i.toFin)]
  apply f16Equiv.injective
  change ((F16.ofFin (L (u i.toFin))).xor (F16.ofFin tFin)).toFin = (F16.ofFin _).toFin
  rw [F16.toFin_ofFin]
  ext
  rw [F16.toFin_xor, F16.toFin_ofFin, F16.toFin_ofFin, hL_img i.toFin]
  rfl

/-- Every consistently signed `10 × 10` dyadic exclusive-or matrix over `Fin 16` is isotopic to
`Matrix.yiuIntercalateMatrix`. -/
theorem isotopic_yiu_of_dyadic_isConsistentlySigned
    {u v : Fin 10 → Fin 16} (hu : Function.Injective u) (hv : Function.Injective v)
    {ε : Fin 10 → Fin 10 → ℤ}
    (hε : (Matrix.of fun i j ↦ (⟨(u i).val ^^^ (v j).val,
        Nat.xor_lt_two_pow (n := 4) (u i).isLt (v j).isLt⟩ : Fin 16)).IsConsistentlySigned ε) :
    ∃ (p q : Equiv.Perm (Fin 10)) (τ : Equiv.Perm (Fin 16)),
      ∀ i j,
        (⟨(u i).val ^^^ (v j).val,
          Nat.xor_lt_two_pow (n := 4) (u i).isLt (v j).isLt⟩ : Fin 16) =
          τ (yiuIntercalateMatrix (p i) (q j)) := by
  let u₀ : I10 → F16 := fun i ↦ F16.ofFin (u i.toFin)
  let v₀ : I10 → F16 := fun j ↦ F16.ofFin (v j.toFin)
  have hM_eq : ∀ i j : I10, ((u₀ i).xor (v₀ j)).toFin = ⟨(u i.toFin).val ^^^ (v j.toFin).val,
      Nat.xor_lt_two_pow (n := 4) (u i.toFin).isLt (v j.toFin).isLt⟩ := fun i j ↦
    Fin.ext (by rw [F16.toFin_xor, F16.toFin_ofFin, F16.toFin_ofFin])
  have hsig₀ : SignableI10 (fun i j ↦ (u₀ i).xor (v₀ j)) := by
    refine ⟨fun i j ↦ ε (i10Equiv i) (i10Equiv j), ?_⟩
    have hsub := (hε.submatrix i10Equiv.injective i10Equiv.injective).map f16Equiv.symm.injective
    convert hsub using 1
    ext i j
    simp only [Matrix.of_apply, Matrix.map_apply, Matrix.submatrix_apply]
    apply f16Equiv.injective
    change ((u₀ i).xor (v₀ j)).toFin = (F16.ofFin _).toFin
    rw [F16.toFin_ofFin, hM_eq]
    rfl
  obtain ⟨orbA, a₀, a₁, a₂, a₃, tA, pA, hGL_a, hpA⟩ := lift_canonical_orbit hu
  obtain ⟨orbB, b₀, b₁, b₂, b₃, tB, pB, hGL_b, hpB⟩ := lift_canonical_orbit hv
  let eqB : F16 ≃ F16 :=
    Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (isGL4_iff_injective.mp hGL_b))
  have hB_xor : ∀ x y, eqB.symm (x.xor y) = (eqB.symm x).xor (eqB.symm y) := fun x y ↦
    eqB.injective (by
      change F16.lin4 b₀ b₁ b₂ b₃ _ = F16.lin4 b₀ b₁ b₂ b₃ _
      rw [F16.lin4_xor]
      exact (eqB.apply_symm_apply _).trans
        (congrArg₂ F16.xor (eqB.apply_symm_apply x).symm (eqB.apply_symm_apply y).symm))
  have hBi := F16.eq_lin4_of_map_xor eqB.symm hB_xor
  let c₀ := F16.lin4 a₀ a₁ a₂ a₃ (eqB.symm .v1)
  let c₁ := F16.lin4 a₀ a₁ a₂ a₃ (eqB.symm .v2)
  let c₂ := F16.lin4 a₀ a₁ a₂ a₃ (eqB.symm .v4)
  let c₃ := F16.lin4 a₀ a₁ a₂ a₃ (eqB.symm .v8)
  have hGL_b_inv : isGL4 (eqB.symm .v1) (eqB.symm .v2) (eqB.symm .v4) (eqB.symm .v8) = true :=
    isGL4_iff_injective.mpr fun x y h ↦ eqB.symm.injective ((hBi x).trans (h.trans (hBi y).symm))
  have hGL_c : isGL4 c₀ c₁ c₂ c₃ = true := lin4_comp_isGL4 hGL_a hGL_b_inv
  let sh := tA.xor (F16.lin4 c₀ c₁ c₂ c₃ tB)
  obtain ⟨σ, hσ⟩ := aff4_perm hGL_a sh
  have hrel : ∀ i j : I10, σ ((u₀ i).xor (v₀ j)) =
        ((wVec orbA).get (pA i)).xor (F16.lin4 c₀ c₁ c₂ c₃ ((wVec orbB).get (pB j))) := by
    intro i j
    rw [hσ]
    dsimp only [F16.aff4, sh]
    have hv_eq : F16.lin4 a₀ a₁ a₂ a₃ (v₀ j) =
        (F16.lin4 c₀ c₁ c₂ c₃ ((wVec orbB).get (pB j))).xor (F16.lin4 c₀ c₁ c₂ c₃ tB) := by
      have h1 : eqB (v₀ j) = ((wVec orbB).get (pB j)).xor tB := by
        have hp := hpB j
        dsimp only [F16.aff4] at hp
        have h2 := congrArg (fun z ↦ z.xor tB) hp
        rwa [F16.xor_cancel_right] at h2
      have h2 : v₀ j = eqB.symm (((wVec orbB).get (pB j)).xor tB) := by
        rw [← h1, eqB.symm_apply_apply]
      conv_lhs => rw [h2, hBi]
      rw [F16.lin4_comp, F16.lin4_xor]
    rw [F16.lin4_xor, hv_eq, F16.xor_four_swap]
    have hu_eq : (F16.lin4 a₀ a₁ a₂ a₃ (u₀ i)).xor tA = (wVec orbA).get (pA i) := hpA i
    rw [hu_eq, F16.xor_cancel_right]
  have htr := transport_pair pA pB σ (M := fun i j ↦ (u₀ i).xor (v₀ j))
    (M' := fun i j ↦ ((wVec orbA).get i).xor (F16.lin4 c₀ c₁ c₂ c₃ ((wVec orbB).get j)))
    hrel
  obtain ⟨p, q, τ, hiso⟩ := htr.2 (all_orbits_isotopic orbA orbB hGL_c (htr.1 hsig₀))
  refine ⟨i10Equiv.symm.trans (p.trans i10Equiv), i10Equiv.symm.trans (q.trans i10Equiv),
    f16Equiv.symm.trans (τ.trans f16Equiv), fun i j ↦ ?_⟩
  have hij := hM_eq (I10.ofFin i) (I10.ofFin j)
  simp only [I10.toFin_ofFin] at hij
  have hiso_ij : (u₀ (I10.ofFin i)).xor (v₀ (I10.ofFin j)) =
      τ (((wVec .o2).get (p (I10.ofFin i))).xor ((wVec .o2).get (q (I10.ofFin j)))) :=
    hiso (I10.ofFin i) (I10.ofFin j)
  rw [← hij, hiso_ij]
  simp only [Equiv.trans_apply]
  change (τ (((wVec .o2).get (p (I10.ofFin i))).xor ((wVec .o2).get (q (I10.ofFin j))))).toFin =
    (τ (F16.ofFin (yiuIntercalateMatrix (p (I10.ofFin i)).toFin (q (I10.ofFin j)).toFin))).toFin
  rw [yiu_eq_wVec_o2]

end DyadicSignability

end Matrix

end
