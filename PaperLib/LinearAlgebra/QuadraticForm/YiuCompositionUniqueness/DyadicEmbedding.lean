module
public import PaperLib.LinearAlgebra.QuadraticForm.IntercalateMatrix
import PaperLib.LinearAlgebra.QuadraticForm.YiuCompositionUniqueness.RowIntersection
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card

/-!
# Dyadic Embedding of `10 × 10` Intercalate Matrices in `Fin 16`

Every `10 × 10` intercalate matrix in `Fin 16` is isotopic via color relabeling to a dyadic XOR
table `(u i) ^^^ (v j)` in `𝔽₂⁴`, via canonical 3-row reduction and 4th/5th-row propagation.

## Main declarations
* `Matrix.exists_dyadic_of_isIntercalate_ten_sixteen`: dyadic XOR embedding up to color permutation.

## Source notes
None.
-/

public section
namespace Matrix
section DyadicEmbedding
private inductive C17 | c0|c1|c2|c3|c4|c5|c6|c7|c8|c9|c10|c11|c12|c13|c14|c15|none

private def C17.beq : C17 → C17 → Bool
  | .c0, .c0 | .c1, .c1 | .c2, .c2 | .c3, .c3 | .c4, .c4 | .c5, .c5 | .c6, .c6 | .c7, .c7
  | .c8, .c8 | .c9, .c9 | .c10, .c10 | .c11, .c11 | .c12, .c12 | .c13, .c13 | .c14, .c14
  | .c15, .c15 | .none, .none => true | _, _ => false

private inductive UFuel | z | s (k : UFuel)

private def uAdd : UFuel → UFuel → UFuel | .z, b => b | .s a, b => .s (uAdd a b)

private def uf8 : UFuel := uAdd (.s (.s (.s (.s .z)))) (.s (.s (.s (.s .z))))

private def uf32 : UFuel := uAdd (uAdd uf8 uf8) (uAdd uf8 uf8)

private def allC16 : List C17 :=
  [.c0, .c1, .c2, .c3, .c4, .c5, .c6, .c7, .c8, .c9, .c10, .c11, .c12, .c13, .c14, .c15]

private def allJ10 : List C17 := [.c0, .c1, .c2, .c3, .c4, .c5, .c6, .c7, .c8, .c9]

private def C17.lt10 : C17 → Bool
  | .c0 | .c1 | .c2 | .c3 | .c4 | .c5 | .c6 | .c7 | .c8 | .c9 => true | _ => false

private def C17.toNat : C17 → Nat
  | .c0 => 0 | .c1 => 1 | .c2 => 2 | .c3 => 3 | .c4 => 4 | .c5 => 5 | .c6 => 6 | .c7 => 7 | .c8 => 8
  | .c9 => 9 | .c10 => 10 | .c11 => 11 | .c12 => 12 | .c13 => 13 | .c14 => 14 | .c15 => 15 | _ => 16

private def C17.ofNat16 : Nat → C17
  | 0 => .c0 | 1 => .c1 | 2 => .c2 | 3 => .c3 | 4 => .c4 | 5 => .c5 | 6 => .c6 | 7 => .c7 | 8 => .c8
  | 9 => .c9 | 10 => .c10 | 11 => .c11 | 12 => .c12 | 13 => .c13 | 14 => .c14 | 15 => .c15
  | _ => .none

private def C17.xor (x y : C17) : C17 := C17.ofNat16 (x.toNat ^^^ y.toNat)

private def C17.ofFin16 (x : Fin 16) : C17 := C17.ofNat16 x.val

private def C17.toFin16 (c : C17) : Fin 16 := ⟨c.toNat % 16, Nat.mod_lt _ (by omega)⟩

private def C17.ofFin10 (j : Fin 10) : C17 := C17.ofNat16 j.val

private def C17.toFin10 (c : C17) : Fin 10 := ⟨c.toNat % 10, Nat.mod_lt _ (by omega)⟩

@[elab_as_elim] private theorem fc {P : Fin 10 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2)
    (h3 : P 3) (h4 : P 4) (h5 : P 5) (h6 : P 6) (h7 : P 7) (h8 : P 8) (h9 : P 9) :
    (j : Fin 10) → P j
  | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2 | ⟨3, _⟩ => h3 | ⟨4, _⟩ => h4
  | ⟨5, _⟩ => h5 | ⟨6, _⟩ => h6 | ⟨7, _⟩ => h7 | ⟨8, _⟩ => h8 | ⟨9, _⟩ => h9
  | ⟨_ + 10, h⟩ => absurd h (by omega)

private theorem C17.blt_17 : ∀ c : C17, Nat.blt c.toNat 17 = true
  | .c0|.c1|.c2|.c3|.c4|.c5|.c6|.c7|.c8|.c9|.c10|.c11|.c12|.c13|.c14|.c15|.none => rfl

private theorem C17.ofNat16_toNat : ∀ c : C17, C17.ofNat16 c.toNat = c
  | .c0|.c1|.c2|.c3|.c4|.c5|.c6|.c7|.c8|.c9|.c10|.c11|.c12|.c13|.c14|.c15|.none => rfl

private def checkBeq17 : Bool := (List.range 17).all fun i ↦ (List.range 17).all fun j ↦
  ((C17.ofNat16 i).beq (C17.ofNat16 j)) == (i == j)

private theorem checkBeq17_true : checkBeq17 = true := rfl

private theorem C17.beq_iff {a b : C17} : a.beq b = true ↔ a = b := by
  have h := checkBeq17_true
  simp only [checkBeq17, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  have hab := h a.toNat (Nat.blt_eq.mp a.blt_17) b.toNat (Nat.blt_eq.mp b.blt_17)
  rw [a.ofNat16_toNat, b.ofNat16_toNat] at hab
  rw [hab, beq_iff_eq]
  exact ⟨fun e ↦ a.ofNat16_toNat ▸ b.ofNat16_toNat ▸ congrArg C17.ofNat16 e, congrArg C17.toNat⟩

private theorem C17.beq_eq_false_iff {a b : C17} : a.beq b = false ↔ a ≠ b :=
  Bool.eq_false_iff.trans C17.beq_iff.not

private instance : DecidableEq C17 := fun a b ↦
  if h : a.beq b = true then isTrue (C17.beq_iff.mp h) else isFalse (C17.beq_iff.not.mp h)

private def checkF16Basic : Bool := (List.finRange 16).all fun x ↦
  !(C17.ofFin16 x).beq .none && ((C17.ofFin16 x).toFin16 == x) &&
  ((C17.ofFin16 x).toNat == x.val) &&
  (!(C17.ofFin16 x).lt10 || ((C17.ofFin16 x).toFin10.val == x.val))

private theorem checkF16Basic_true : checkF16Basic = true := rfl

private theorem c17_f16_props (x : Fin 16) :
    ((C17.ofFin16 x ≠ .none ∧ (C17.ofFin16 x).toFin16 = x) ∧ (C17.ofFin16 x).toNat = x.val) ∧
      ((C17.ofFin16 x).lt10 = false ∨ ((C17.ofFin16 x).toFin10).val = x.val) := by
  have h := checkF16Basic_true
  simp only [checkF16Basic, List.all_eq_true, List.mem_finRange, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', C17.beq_eq_false_iff, beq_iff_eq, forall_true_left] at h
  exact h x

private theorem C17.ofFin16_ne_none (x : Fin 16) : C17.ofFin16 x ≠ .none := (c17_f16_props x).1.1.1

private theorem C17.toFin16_ofFin16 (x : Fin 16) : (C17.ofFin16 x).toFin16 = x :=
  (c17_f16_props x).1.1.2

private theorem C17.toNat_ofFin16 (x : Fin 16) : (C17.ofFin16 x).toNat = x.val :=
  (c17_f16_props x).1.2

private theorem C17.toFin10_ofFin16 {x : Fin 16} (hx : (C17.ofFin16 x).lt10 = true) :
    ((C17.ofFin16 x).toFin10).val = x.val := (c17_f16_props x).2.resolve_left (by simp [hx])

private theorem C17.ofFin16_toFin16 {c : C17} (hc : c ≠ .none) : C17.ofFin16 c.toFin16 = c := by
  have := Nat.blt_eq.mp c.blt_17
  have : c.toNat ≠ 16 := fun e ↦ hc (c.ofNat16_toNat ▸ e ▸ rfl)
  simpa only [C17.ofFin16, C17.toFin16, Nat.mod_eq_of_lt (by omega : c.toNat < 16)]
    using c.ofNat16_toNat

private theorem allC16_eq_map : (List.finRange 16).map C17.ofFin16 = allC16 := rfl

private theorem allC16_nodup : allC16.Nodup :=
  allC16_eq_map ▸ (List.nodup_finRange 16).map (Function.LeftInverse.injective C17.toFin16_ofFin16)

private theorem C17.mem_allC16_iff (c : C17) : c ∈ allC16 ↔ c ≠ .none := by
  rw [← allC16_eq_map, List.mem_map]
  exact ⟨fun ⟨x, _, hx⟩ ↦ hx ▸ C17.ofFin16_ne_none x,
    fun hc ↦ ⟨c.toFin16, List.mem_finRange _, C17.ofFin16_toFin16 hc⟩⟩

private theorem C17.lt10_ofFin10 (j : Fin 10) : (C17.ofFin10 j).lt10 = true :=
  fc rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl j

private theorem C17.toFin10_ofFin10 (j : Fin 10) : (C17.ofFin10 j).toFin10 = j :=
  fc rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl j

private theorem C17.ofFin16_coe10 (j : Fin 10) : C17.ofFin16 ⟨j, by omega⟩ = C17.ofFin10 j := rfl

private theorem C17.ofFin10_toFin10 : ∀ {c : C17}, c.lt10 = true → C17.ofFin10 c.toFin10 = c
  | .c0, _ | .c1, _ | .c2, _ | .c3, _ | .c4, _ | .c5, _ | .c6, _ | .c7, _ | .c8, _ | .c9, _ => rfl
  | .c10, h | .c11, h | .c12, h | .c13, h | .c14, h | .c15, h | .none, h => nomatch h

private theorem C17.toFin16_xor (x y : Fin 16) :
    ((C17.ofFin16 x).xor (C17.ofFin16 y)).toFin16.val = x.val ^^^ y.val := by
  have h : (C17.ofFin16 x).xor (C17.ofFin16 y) =
      C17.ofFin16 ⟨x.val ^^^ y.val, Nat.xor_lt_two_pow (n := 4) x.isLt y.isLt⟩ := by
    simp only [C17.xor, C17.toNat_ofFin16]
    rfl
  rw [h, C17.toFin16_ofFin16]

private structure Row10 where (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : C17)

private def Row10.get (r : Row10) : C17 → C17
  | .c0 => r.x0 | .c1 => r.x1 | .c2 => r.x2 | .c3 => r.x3 | .c4 => r.x4
  | .c5 => r.x5 | .c6 => r.x6 | .c7 => r.x7 | .c8 => r.x8 | _ => r.x9

private def Row10.ofFn (f : Fin 10 → C17) : Row10 := ⟨f 0,f 1,f 2,f 3,f 4,f 5,f 6,f 7,f 8,f 9⟩

private def Row10.set (r : Row10) (j v : C17) : Row10 :=
  Row10.ofFn fun m ↦ cond (j.beq (C17.ofFin10 m)) v (r.get (C17.ofFin10 m))

private def Row10.toList (r : Row10) : List C17 :=
  [r.x0, r.x1, r.x2, r.x3, r.x4, r.x5, r.x6, r.x7, r.x8, r.x9]

private theorem Row10.get_ofFn (f : Fin 10 → C17) (j : Fin 10) :
    (Row10.ofFn f).get (C17.ofFin10 j) = f j := fc rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl j

private theorem Row10.ofFn_get (r : Row10) : Row10.ofFn (fun j ↦ r.get (C17.ofFin10 j)) = r := rfl

private theorem Row10.ext_get {a b : Row10}
    (h : ∀ j : Fin 10, a.get (C17.ofFin10 j) = b.get (C17.ofFin10 j)) : a = b :=
  a.ofFn_get ▸ b.ofFn_get ▸ congrArg Row10.ofFn (funext h)

private theorem Row10.get_set_eq {r : Row10} {j v : C17} (hj : j.lt10 = true) :
    (r.set j v).get j = v := by
  rw [Row10.set, ← C17.ofFin10_toFin10 hj, Row10.get_ofFn, C17.ofFin10_toFin10 hj,
    C17.beq_iff.mpr rfl, Bool.cond_true]

private theorem Row10.get_set_ne {r : Row10} {j j' v : C17} (_hj : j.lt10 = true)
    (hj' : j'.lt10 = true) (hne : j' ≠ j) : (r.set j v).get j' = r.get j' := by
  rw [Row10.set, ← C17.ofFin10_toFin10 hj', Row10.get_ofFn, C17.ofFin10_toFin10 hj',
    C17.beq_eq_false_iff.mpr hne.symm, Bool.cond_false]

private structure Tab16 (α : Type) where (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 : α)

private def Tab16.get {α : Type} (t : Tab16 α) (d : α) : C17 → α
  | .c0 => t.v0 | .c1 => t.v1 | .c2 => t.v2 | .c3 => t.v3 | .c4 => t.v4 | .c5 => t.v5
  | .c6 => t.v6 | .c7 => t.v7 | .c8 => t.v8 | .c9 => t.v9 | .c10 => t.v10 | .c11 => t.v11
  | .c12 => t.v12 | .c13 => t.v13 | .c14 => t.v14 | .c15 => t.v15 | .none => d

private def Tab16.ofFn {α : Type} (f : C17 → α) : Tab16 α :=
  ⟨f .c0, f .c1, f .c2, f .c3, f .c4, f .c5, f .c6, f .c7,
   f .c8, f .c9, f .c10, f .c11, f .c12, f .c13, f .c14, f .c15⟩

private def Tab16.set {α : Type} (t : Tab16 α) (k : C17) (v : α) : Tab16 α :=
  ⟨cond (k.beq .c0) v t.v0, cond (k.beq .c1) v t.v1, cond (k.beq .c2) v t.v2,
   cond (k.beq .c3) v t.v3, cond (k.beq .c4) v t.v4, cond (k.beq .c5) v t.v5,
   cond (k.beq .c6) v t.v6, cond (k.beq .c7) v t.v7, cond (k.beq .c8) v t.v8,
   cond (k.beq .c9) v t.v9, cond (k.beq .c10) v t.v10, cond (k.beq .c11) v t.v11,
   cond (k.beq .c12) v t.v12, cond (k.beq .c13) v t.v13, cond (k.beq .c14) v t.v14,
   cond (k.beq .c15) v t.v15⟩

private theorem Tab16.get_ofFn {α : Type} (f : C17 → α) (d : α) :
    ∀ {k : C17}, k ≠ .none → (Tab16.ofFn f).get d k = f k
  | .c0, _ | .c1, _ | .c2, _ | .c3, _ | .c4, _ | .c5, _ | .c6, _ | .c7, _ | .c8, _ | .c9, _
  | .c10, _ | .c11, _ | .c12, _ | .c13, _ | .c14, _ | .c15, _ => rfl | .none, h => absurd rfl h

private theorem Tab16.get_set_eq {α : Type} {t : Tab16 α} {d : α} {k : C17} {v : α}
    (hk : k ≠ .none) : (t.set k v).get d k = v := by
  change (Tab16.ofFn fun c ↦ cond (k.beq c) v (t.get d c)).get d k = v
  rw [Tab16.get_ofFn _ d hk, C17.beq_iff.mpr rfl, Bool.cond_true]

private theorem Tab16.get_set_ne {α : Type} {t : Tab16 α} {d : α} {k k' : C17} {v : α}
    (hne : k' ≠ k) : (t.set k v).get d k' = t.get d k' := by
  by_cases hn : k' = .none
  · exact hn ▸ rfl
  · change (Tab16.ofFn fun c ↦ cond (k.beq c) v (t.get d c)).get d k' = t.get d k'
    rw [Tab16.get_ofFn _ d hn, C17.beq_eq_false_iff.mpr hne.symm, Bool.cond_false]

private def emptyRow : Row10 := ⟨.none,.none,.none,.none,.none,.none,.none,.none,.none,.none⟩

private def noneTab : Tab16 C17 := ⟨.none,.none,.none,.none,.none,.none,.none,.none,
  .none,.none,.none,.none,.none,.none,.none,.none⟩

private def falseTab : Tab16 Bool := ⟨false,false,false,false,false,false,false,false,
  false,false,false,false,false,false,false,false⟩

private def emptyBkt : Tab16 (List Row10) := ⟨[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]⟩

private theorem emptyRow_get : ∀ j : C17, emptyRow.get j = .none
  | .c0|.c1|.c2|.c3|.c4|.c5|.c6|.c7|.c8|.c9|.c10|.c11|.c12|.c13|.c14|.c15|.none => rfl

private theorem falseTab_get : ∀ c : C17, falseTab.get false c = false
  | .c0|.c1|.c2|.c3|.c4|.c5|.c6|.c7|.c8|.c9|.c10|.c11|.c12|.c13|.c14|.c15|.none => rfl

private theorem noneTab_get : ∀ c : C17, noneTab.get .none c = .none
  | .c0|.c1|.c2|.c3|.c4|.c5|.c6|.c7|.c8|.c9|.c10|.c11|.c12|.c13|.c14|.c15|.none => rfl

private def usedOfRow (r : Row10) : Tab16 Bool :=
  (((((((((falseTab.set r.x0 true).set r.x1 true).set r.x2 true).set r.x3 true).set r.x4 true).set
    r.x5 true).set r.x6 true).set r.x7 true).set r.x8 true).set r.x9 true

private theorem used_step {t : Tab16 Bool} {k c : C17} (hk : k ≠ .none) :
    (t.set k true).get false c = true ↔ c = k ∨ t.get false c = true := by
  by_cases h : c = k
  · simp [h, Tab16.get_set_eq hk]
  · simp [Tab16.get_set_ne h, h]

private theorem usedOfRow_ofFn (f : Fin 10 → Fin 16) (c : C17) :
    (usedOfRow (Row10.ofFn fun j ↦ C17.ofFin16 (f j))).get false c = true ↔
      ∃ j : Fin 10, C17.ofFin16 (f j) = c := by
  simp only [usedOfRow, Row10.ofFn, used_step (C17.ofFin16_ne_none _), eq_comm (a := c),
    falseTab_get, Bool.false_eq_true, or_false]
  refine ⟨fun h ↦ ?_, fun ⟨j, hj⟩ ↦ hj ▸ fc (by simp) (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp) (by simp) (by simp) (by simp) j⟩
  rcases h with e | e | e | e | e | e | e | e | e | e
  exacts [⟨9, e⟩, ⟨8, e⟩, ⟨7, e⟩, ⟨6, e⟩, ⟨5, e⟩, ⟨4, e⟩, ⟨3, e⟩, ⟨2, e⟩, ⟨1, e⟩, ⟨0, e⟩]

private def invRow (r : Row10) : Tab16 C17 :=
  (((((((((noneTab.set r.x0 .c0).set r.x1 .c1).set r.x2 .c2).set r.x3 .c3).set r.x4 .c4).set
    r.x5 .c5).set r.x6 .c6).set r.x7 .c7).set r.x8 .c8).set r.x9 .c9

private theorem invRow_step {f : Fin 10 → Fin 16} {t : Tab16 C17}
    (ht : ∀ c : C17, (t.get .none c).lt10 = true → C17.ofFin16 (f (t.get .none c).toFin10) = c)
    (j₀ : Fin 10) (c : C17)
    (hc : ((t.set (C17.ofFin16 (f j₀)) (C17.ofFin10 j₀)).get .none c).lt10 = true) :
    C17.ofFin16 (f ((t.set (C17.ofFin16 (f j₀)) (C17.ofFin10 j₀)).get .none c).toFin10) = c := by
  by_cases heq : c = C17.ofFin16 (f j₀)
  · rw [heq, Tab16.get_set_eq (C17.ofFin16_ne_none _), C17.toFin10_ofFin10]
  · rw [Tab16.get_set_ne heq] at hc ⊢
    exact ht c hc

private theorem invRow_sound {f : Fin 10 → Fin 16} {c : C17}
    (hc : ((invRow (Row10.ofFn fun j ↦ C17.ofFin16 (f j))).get .none c).lt10 = true) :
    C17.ofFin16 (f ((invRow (Row10.ofFn fun j ↦ C17.ofFin16 (f j))).get .none c).toFin10) = c := by
  dsimp only [invRow, Row10.ofFn] at hc ⊢
  refine invRow_step (invRow_step (invRow_step (invRow_step (invRow_step ?_ 4) 5) 6) 7) 8 |>
    fun h ↦ invRow_step h 9 c hc
  refine invRow_step (invRow_step (invRow_step (invRow_step (fun x hx ↦ ?_) 0) 1) 2) 3
  exact absurd ((congrArg C17.lt10 (noneTab_get x)).symm.trans hx) Bool.false_ne_true

private def r0C : Row10 := ⟨.c0, .c1, .c2, .c3, .c4, .c5, .c6, .c7, .c8, .c9⟩

private def r1C6 : Row10 := ⟨.c1, .c0, .c3, .c2, .c5, .c4, .c10, .c11, .c12, .c13⟩

private def r1C8 : Row10 := ⟨.c1, .c0, .c3, .c2, .c5, .c4, .c7, .c6, .c10, .c11⟩

private def r1C10 : Row10 := ⟨.c1, .c0, .c3, .c2, .c5, .c4, .c7, .c6, .c9, .c8⟩

private def r1For : Nat → Row10 | 6 => r1C6 | 8 => r1C8 | _ => r1C10

private def orbitTwoK (o : Nat) : Nat := if o < 3 then 6 else if o < 8 then 8 else 10

private def orbitRep : Nat → Row10
  | 0 => ⟨.c2,.c3,.c0,.c1,.c14,.c15,.c7,.c6,.c13,.c12⟩
  | 1 => ⟨.c6,.c10,.c7,.c11,.c8,.c12,.c0,.c2,.c4,.c14⟩
  | 2 => ⟨.c6,.c10,.c7,.c11,.c14,.c15,.c0,.c2,.c9,.c8⟩
  | 3 => ⟨.c2,.c3,.c0,.c1,.c6,.c7,.c4,.c5,.c12,.c13⟩
  | 4 => ⟨.c2,.c3,.c0,.c1,.c8,.c10,.c9,.c11,.c4,.c6⟩
  | 5 => ⟨.c2,.c3,.c0,.c1,.c8,.c10,.c12,.c13,.c4,.c14⟩
  | 6 => ⟨.c2,.c3,.c0,.c1,.c12,.c13,.c14,.c15,.c9,.c8⟩
  | 7 => ⟨.c8,.c10,.c9,.c11,.c12,.c13,.c14,.c15,.c0,.c2⟩
  | 8 => ⟨.c2,.c3,.c0,.c1,.c6,.c7,.c4,.c5,.c10,.c11⟩
  | _ => ⟨.c2,.c3,.c0,.c1,.c10,.c11,.c12,.c13,.c14,.c15⟩

private def orbitMinU : Nat → Nat | 1 | 5 => 15 | 3 => 14 | 4 | 8 => 12 | _ => 16

private def orbitSkipC : Nat → C17 | 1 | 2 => .none | 7 => .c10 | _ => .c3

private inductive PropRes | ok (cur : Row10) (used : Tab16 Bool) | incon | outOfFuel

private def prop3C (r1 : Row10) (r1I : Tab16 C17) (r2 : Row10) (r2I : Tab16 C17) :
    UFuel → List (C17 × C17) → Row10 → Tab16 Bool → PropRes
  | .z, [], cur, used => .ok cur used
  | .z, _ :: _, _, _ => .outOfFuel
  | .s _, [], cur, used => .ok cur used
  | .s fuel, (col, val) :: rest, cur, used =>
    let ex := cur.get col
    if !ex.beq .none then
      if ex.beq val then prop3C r1 r1I r2 r2I fuel rest cur used else .incon
    else if val.beq col || val.beq (r1.get col) || val.beq (r2.get col) || used.get false val then
      .incon
    else
      let rest1 := if val.lt10 then (val, col) :: rest else rest
      let col1 := r1I.get .none val
      let rest2 := if col1.lt10 then (col1, r1.get col) :: rest1 else rest1
      let col2 := r2I.get .none val
      let rest3 := if col2.lt10 then (col2, r2.get col) :: rest2 else rest2
      prop3C r1 r1I r2 r2I fuel rest3 (cur.set col val) (used.set val true)

private def b2n (b : Bool) : Nat := if b then 1 else 0

private def rowCountBy (p : C17 → Bool) (r : Row10) : Nat :=
  b2n (p r.x0) + b2n (p r.x1) + b2n (p r.x2) + b2n (p r.x3) + b2n (p r.x4) +
  b2n (p r.x5) + b2n (p r.x6) + b2n (p r.x7) + b2n (p r.x8) + b2n (p r.x9)

private def foldOpt (f : C17 → List Row10 → Option (List Row10)) :
    List C17 → List Row10 → Option (List Row10)
  | [], acc => some acc
  | c :: cs, acc => match f c acc with | none => none | some acc' => foldOpt f cs acc'

private def dfs3Collect (twoK : Nat) (r1 : Row10) (r1I : Tab16 C17) (r2 : Row10)
    (r2I : Tab16 C17) : List C17 → Row10 → Tab16 Bool → List Row10 → Option (List Row10)
  | [], cur, used, acc =>
    if Nat.ble (rowCountBy (used.get false) r0C) twoK &&
       Nat.ble (rowCountBy (used.get false) r1) twoK &&
       Nat.ble (rowCountBy (used.get false) r2) twoK then some (cur :: acc)
    else some acc
  | j :: js, cur, used, acc =>
    if !(cur.get j).beq .none then dfs3Collect twoK r1 r1I r2 r2I js cur used acc
    else foldOpt (fun c acc1 ↦
      if c.beq j || c.beq (r1.get j) || c.beq (r2.get j) || used.get false c then some acc1
      else match prop3C r1 r1I r2 r2I uf32 [(j, c)] cur used with
        | .outOfFuel => none | .incon => some acc1
        | .ok cur' used' => dfs3Collect twoK r1 r1I r2 r2I js cur' used' acc1) allC16 acc

private def buildBktLoop (twoK : Nat) (r1 : Row10) (r1I : Tab16 C17)
    (r2 : Row10) (r2I : Tab16 C17) : List C17 → Tab16 (List Row10) → Option (Tab16 (List Row10))
  | [], bkt => some bkt
  | vc :: cs, bkt =>
    if vc.beq .c0 || vc.beq r1.x0 || vc.beq r2.x0 then buildBktLoop twoK r1 r1I r2 r2I cs bkt
    else match prop3C r1 r1I r2 r2I uf32 [(.c0, vc)] emptyRow falseTab with
      | .outOfFuel => none | .incon => buildBktLoop twoK r1 r1I r2 r2I cs bkt
      | .ok cur used => match dfs3Collect twoK r1 r1I r2 r2I allJ10.tail cur used [] with
        | none => none | some rows => buildBktLoop twoK r1 r1I r2 r2I cs (bkt.set vc rows)

private def buildCompatBuckets (twoK : Nat) (r1 r2 : Row10) : Option (Tab16 (List Row10)) :=
  buildBktLoop twoK r1 (invRow r1) r2 (invRow r2) allC16 emptyBkt

private def canonTailEnd (startU : Nat) : List C17 → Nat → Option Nat
  | [], nxt => some nxt
  | x :: xs, nxt =>
    if Nat.ble startU x.toNat then
      if x.toNat == nxt then canonTailEnd startU xs (nxt + 1) else none
    else canonTailEnd startU xs nxt

private def compatPairOne (raI : Tab16 C17) (ra rb : Row10) (j : C17) : Bool :=
  let a := ra.get j
  let b := rb.get j
  if a.beq b then false
  else if (raI.get .none b).lt10 then a.beq (rb.get (raI.get .none b)) else true

private def compatPairC (twoK : Nat) (ra : Row10) (raI : Tab16 C17)
    (raU : Tab16 Bool) (rb : Row10) : Bool :=
  let f := compatPairOne raI ra rb
  f .c0 && f .c1 && f .c2 && f .c3 && f .c4 && f .c5 && f .c6 && f .c7 && f .c8 && f .c9 &&
  Nat.ble (rowCountBy (raU.get false) rb) twoK

private def filterCompatBkt (p : Row10 → Bool) (b : Tab16 (List Row10)) : Tab16 (List Row10) :=
  ⟨b.v0.filter p, b.v1.filter p, b.v2.filter p, b.v3.filter p, b.v4.filter p, b.v5.filter p,
   b.v6.filter p, b.v7.filter p, b.v8.filter p, b.v9.filter p, b.v10.filter p, b.v11.filter p,
   b.v12.filter p, b.v13.filter p, b.v14.filter p, b.v15.filter p⟩

private theorem filterCompatBkt_get (p : Row10 → Bool) (b : Tab16 (List Row10)) :
    ∀ c : C17, (filterCompatBkt p b).get [] c = (b.get [] c).filter p
  | .c0|.c1|.c2|.c3|.c4|.c5|.c6|.c7|.c8|.c9|.c10|.c11|.c12|.c13|.c14|.c15|.none => rfl

private def isPermSig16 (sig : Tab16 C17) : Bool :=
  let sL := allC16.map (sig.get .none)
  (sL.all fun c ↦ !c.beq .none) && (allC16.all fun c ↦ sL.any (·.beq c))

private def isXorRowC (s : Tab16 C17) (r : Row10) : Bool :=
  let u := s.get .none r.x0
  let f (x c : C17) := (s.get .none x).beq (u.xor (s.get .none c))
  f r.x0 .c0 && f r.x1 .c1 && f r.x2 .c2 && f r.x3 .c3 && f r.x4 .c4 &&
  f r.x5 .c5 && f r.x6 .c6 && f r.x7 .c7 && f r.x8 .c8 && f r.x9 .c9

private def goodTargetC (twoK nuRa : Nat) (subBkt : Tab16 (List Row10))
    (ra : Row10) (validSigs : List (Tab16 C17)) (tc0 : C17) : Bool :=
  (subBkt.get [] tc0).all fun rb ↦
    match canonTailEnd nuRa rb.toList nuRa with
    | none => true
    | some _ => validSigs.any fun sig ↦ isXorRowC sig ra && isXorRowC sig rb &&
        allC16.all fun vc0 ↦ (subBkt.get [] vc0).all fun rc ↦
          if !compatPairC twoK rb (invRow rb) (usedOfRow rb) rc then true else isXorRowC sig rc

private def strictBool {α : Type} (b : Bool) (k : Bool → α) : α := if b then k true else k false

private theorem strictBool_eq {α : Type} : ∀ (b : Bool) (k : Bool → α), strictBool b k = k b
  | false, _ | true, _ => rfl

private def isBadOrigC (nuRa : Nat) (r1 r2 ra : Row10)
    (good : C17 → Bool) (gNu : Bool) (c : C17) : Bool :=
  if c.beq .c0 || c.beq r1.x0 || c.beq r2.x0 || c.beq ra.x0 then false
  else if Nat.blt c.toNat nuRa then !(good c) else !gNu

private def nibC (n k : Nat) : C17 :=
  C17.ofNat16 ((if n.testBit (4 * k) then 1 else 0) + (if n.testBit (4 * k + 1) then 2 else 0) +
    (if n.testBit (4 * k + 2) then 4 else 0) + (if n.testBit (4 * k + 3) then 8 else 0))

private def pTab (n : Nat) : Tab16 C17 :=
  ⟨nibC n 0, nibC n 1, nibC n 2, nibC n 3, nibC n 4, nibC n 5, nibC n 6, nibC n 7,
   nibC n 8, nibC n 9, nibC n 10, nibC n 11, nibC n 12, nibC n 13, nibC n 14, nibC n 15⟩

private def orbitSigs (o : Nat) : List (Tab16 C17) := (match o with
  | 0 => [0x76edb9fca8543210, 0x76fcb9eda8543210, 0x76cfb9dea8543210, 0x76deb9cfa8543210]
  | 1 => [0x67edb9fca8543210] | 2 => []
  | 3 => [0xfbead9c876543210, 0xbfead9c876543210, 0xebfac9d876543210, 0xbefac9d876543210,
    0xdbcaf9e876543210, 0xbdcaf9e876543210, 0xcbdae9f876543210, 0xbcdae9f876543210]
  | 4 => [0xfedcb7a698543210, 0xefcdb7a698543210, 0xdcfeb7a698543210, 0xcdefb7a698543210]
  | 5 => [0xfebad7c698543210, 0xefbac7d698543210, 0xdcbaf7e698543210, 0xcdbae7f698543210]
  | 6 => [0xba76fdec98543210, 0xba76ecfd98543210, 0xba76dfce98543210, 0xba76cedf98543210]
  | 7 => [0xfedcb9a876543210, 0xefdcb9a867543210, 0x76badfce98543210, 0x67abcedf98543210]
  | 8 => [0xfedcba9876543210, 0xefdcba9876543210, 0xfecdba9876543210, 0xefcdba9876543210,
    0xdcfeba9876543210, 0xcdfeba9876543210, 0xdcefba9876543210, 0xcdefba9876543210]
  | _ => [0xfeba76dc98543210, 0xefba76cd98543210, 0xdcba76fe98543210, 0xcdba76ef98543210]).map pTab

private def checkOrbitC (oid : Nat) (vas : List C17) : Bool :=
  let twoK := orbitTwoK oid
  let minU := orbitMinU oid
  let r2 := orbitRep oid
  let r1 := r1For twoK
  let validSigs := (orbitSigs oid).filter fun sig ↦
    isPermSig16 sig && isXorRowC sig r0C && isXorRowC sig r1 && isXorRowC sig r2
  match buildCompatBuckets twoK r1 r2 with
  | none => false
  | some bkt => vas.all fun va0 ↦
      if va0.beq (orbitSkipC oid) then true
      else (bkt.get [] va0).all fun ra ↦
        match canonTailEnd minU ra.toList minU with
        | none => true
        | some nuRa =>
          let subBkt := filterCompatBkt (compatPairC twoK ra (invRow ra) (usedOfRow ra)) bkt
          let good := goodTargetC twoK nuRa subBkt ra validSigs
          strictBool (good (C17.ofNat16 nuRa)) fun gNu ↦
            Nat.ble (allC16.filter (isBadOrigC nuRa r1 r2 ra good gNu)).length 4

private theorem orbit_0_ok : checkOrbitC 0 allC16 = true := rfl

private theorem orbit_1_ok : checkOrbitC 1 allC16 = true := rfl

private theorem orbit_2_ok : checkOrbitC 2 allC16 = true := rfl

private theorem orbit_3_ok : checkOrbitC 3 allC16 = true := rfl

private theorem orbit_4a_ok : checkOrbitC 4 [.c0, .c1, .c2, .c3, .c4, .c5] = true := rfl

private theorem orbit_4b_ok : checkOrbitC 4 [.c6, .c7, .c8] = true := rfl

private theorem orbit_4c_ok : checkOrbitC 4 [.c9, .c10, .c11] = true := rfl

private theorem orbit_4d_ok : checkOrbitC 4 [.c12, .c13, .c14, .c15] = true := rfl

private theorem orbit_5_ok : checkOrbitC 5 allC16 = true := rfl

private theorem orbit_6_ok : checkOrbitC 6 allC16 = true := rfl

private theorem orbit_7_ok : checkOrbitC 7 allC16 = true := rfl

private theorem orbit_8a_ok : checkOrbitC 8 [.c0, .c1, .c2, .c3, .c4, .c5] = true := rfl

private theorem orbit_8b_ok : checkOrbitC 8 [.c6, .c7, .c8] = true := rfl

private theorem orbit_8c_ok : checkOrbitC 8 [.c9, .c10, .c11] = true := rfl

private theorem orbit_8d_ok : checkOrbitC 8 [.c12, .c13, .c14, .c15] = true := rfl

private theorem orbit_9_ok : checkOrbitC 9 allC16 = true := rfl

private def rowInter (M : Matrix (Fin 10) (Fin 10) (Fin 16)) (i₁ i₂ : Fin 10) : ℕ :=
  (Finset.univ.image (M i₁) ∩ Finset.univ.image (M i₂)).card

private theorem rowInter_map (M : Matrix (Fin 10) (Fin 10) (Fin 16))
    (σ : Equiv.Perm (Fin 16)) (i₁ i₂ : Fin 10) : rowInter (M.map σ) i₁ i₂ = rowInter M i₁ i₂ := by
  simp only [rowInter]
  have himg : (Finset.univ.image ((M.map σ) i₁) ∩ Finset.univ.image ((M.map σ) i₂)) =
      (Finset.univ.image (M i₁) ∩ Finset.univ.image (M i₂)).image σ := by
    ext c
    simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and, Matrix.map_apply]
    exact ⟨fun ⟨⟨j₁, h₁⟩, ⟨j₂, h₂⟩⟩ ↦
        ⟨M i₁ j₁, ⟨⟨j₁, rfl⟩, ⟨j₂, σ.injective (h₂.trans h₁.symm)⟩⟩, h₁⟩,
      fun ⟨d, ⟨⟨j₁, hj₁⟩, ⟨j₂, hj₂⟩⟩, hd⟩ ↦
        ⟨⟨j₁, (congrArg σ hj₁).trans hd⟩, ⟨j₂, (congrArg σ hj₂).trans hd⟩⟩⟩
  rw [himg, Finset.card_image_of_injective _ σ.injective]

private theorem entry_beq_col_false {M : Matrix (Fin 10) (Fin 10) (Fin 16)} (hM : M.IsIntercalate)
    {i₀ : Fin 10} (hi0 : i₀ ≠ 0) (hr0 : ∀ j : Fin 10, (M 0 j).val = j.val) (j : Fin 10) :
    (C17.ofFin16 (M i₀ j)).beq (C17.ofFin10 j) = false :=
  C17.beq_eq_false_iff.mpr fun heq ↦ hi0 (hM.inj_col j (Fin.ext (by
    have h1 := congrArg C17.toNat heq
    rw [hr0]
    rwa [C17.toNat_ofFin16, ← C17.ofFin16_coe10, C17.toNat_ofFin16] at h1)))

private theorem entry_beq_row_false {M : Matrix (Fin 10) (Fin 10) (Fin 16)} (hM : M.IsIntercalate)
    {i₀ ir : Fin 10} (hir : i₀ ≠ ir) {r : Row10}
    (hr : ∀ j : Fin 10, C17.ofFin16 (M ir j) = r.get (C17.ofFin10 j)) (j : Fin 10) :
    (C17.ofFin16 (M i₀ j)).beq (r.get (C17.ofFin10 j)) = false :=
  C17.beq_eq_false_iff.mpr fun heq ↦ hir (hM.inj_col j (by
    simpa [C17.toFin16_ofFin16] using congrArg C17.toFin16 (heq.trans (hr j).symm)))

private theorem ofFn_row0_eq {M : Matrix (Fin 10) (Fin 10) (Fin 16)}
    (hr0 : ∀ j : Fin 10, (M 0 j).val = j.val) :
    Row10.ofFn (fun j ↦ C17.ofFin16 (M 0 j)) = r0C :=
  Row10.ext_get fun j ↦ by
    have h0j : M 0 j = ⟨j.val, by omega⟩ := Fin.ext (hr0 j)
    rw [Row10.get_ofFn, h0j, C17.ofFin16_coe10]
    exact fc rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl j

private theorem canonTailEnd_append (startU : Nat) (l₁ l₂ : List C17) (nxt mid : Nat)
    (h₁ : canonTailEnd startU l₁ nxt = some mid) :
    canonTailEnd startU (l₁ ++ l₂) nxt = canonTailEnd startU l₂ mid := by
  induction l₁ generalizing nxt with
  | nil => exact (Option.some.inj h₁) ▸ rfl
  | cons x xs ih =>
    revert h₁
    dsimp only [canonTailEnd, List.cons_append]
    cases Nat.ble startU x.toNat
    · exact ih nxt
    · cases x.toNat == nxt
      · rintro ⟨⟩
      · exact ih (nxt + 1)

private def prefixC17 (f : Fin 10 → C17) : (n : ℕ) → n ≤ 10 → List C17
  | 0, _ => [] | n + 1, hn => prefixC17 f n (by omega) ++ [f ⟨n, hn⟩]

private theorem prefixC17_ten (f : Fin 10 → C17) :
    prefixC17 f 10 le_rfl = (Row10.ofFn f).toList := rfl

private theorem prefixC17_congr {f g : Fin 10 → C17} :
    ∀ (n : ℕ) (hn : n ≤ 10), (∀ j : Fin 10, j.val < n → f j = g j) →
      prefixC17 f n hn = prefixC17 g n hn
  | 0, _, _ => rfl
  | n + 1, hn, hfg => by
    dsimp only [prefixC17]
    rw [prefixC17_congr n (by omega) (fun j hj ↦ hfg j (by omega)),
      hfg ⟨n, hn⟩ (Nat.lt_succ_self n)]

private theorem exists_canonTail_perm_end (minU : ℕ) (r : Fin 10 → Fin 16)
    (hr : Function.Injective r) :
    ∀ (n : ℕ) (hn : n ≤ 10), ∃ (σ : Equiv.Perm (Fin 16)) (nextU : ℕ),
      (∀ c : Fin 16, c.val < minU → σ c = c) ∧ minU ≤ nextU ∧
      (∀ j : Fin 10, j.val < n → (σ (r j)).val < nextU) ∧
      (∀ m : ℕ, minU ≤ m → m < nextU → ∃ j : Fin 10, j.val < n ∧ (σ (r j)).val = m) ∧
      canonTailEnd minU (prefixC17 (fun j ↦ C17.ofFin16 (σ (r j))) n hn) minU = some nextU
  | 0, _ => ⟨Equiv.refl _, minU, fun _ _ ↦ rfl, le_rfl,
      fun _ hj ↦ absurd hj (Nat.not_lt_zero _), fun _ h1 h2 ↦ absurd h1 (not_le_of_gt h2), rfl⟩
  | n + 1, hn1 => by
    obtain ⟨σ, nextU, hfix, hmin, hub, hsurj, hct⟩ :=
      exists_canonTail_perm_end minU r hr n (by omega)
    let j₀ : Fin 10 := ⟨n, hn1⟩
    let v : Fin 16 := σ (r j₀)
    by_cases hv : v.val < minU
    · refine ⟨σ, nextU, hfix, hmin, fun j hj ↦ ?_, fun m hm1 hm2 ↦ ?_, ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
        · exact hub j hlt
        · exact (Fin.ext heq : j = j₀) ▸ lt_of_lt_of_le hv hmin
      · obtain ⟨j, hj, hjeq⟩ := hsurj m hm1 hm2
        exact ⟨j, by omega, hjeq⟩
      · dsimp only [prefixC17]
        rw [canonTailEnd_append minU _ _ minU nextU hct]
        dsimp only [canonTailEnd]
        rw [C17.toNat_ofFin16, Bool.eq_false_iff.mpr fun hb ↦
          absurd (Nat.ble_eq.mp hb) (not_le_of_gt hv)]
        rfl
    · have hge_next : nextU ≤ v.val := by
        by_contra hlt_n
        obtain ⟨j', hj'n, hj'eq⟩ := hsurj v.val (by omega) (by omega)
        have hval := congrArg Fin.val (hr (σ.injective (Fin.ext hj'eq)))
        dsimp only [j₀] at hval
        omega
      let u : Fin 16 := ⟨nextU, lt_of_le_of_lt hge_next v.isLt⟩
      let sw : Equiv.Perm (Fin 16) := Equiv.swap v u
      let σ' : Equiv.Perm (Fin 16) := σ.trans sw
      have hsw_fix : ∀ x : Fin 16, x.val < nextU → sw x = x := fun x hx ↦
        Equiv.swap_apply_of_ne_of_ne (fun h ↦ absurd (congrArg Fin.val h) (by omega))
          (fun h ↦ absurd (congrArg Fin.val h) (Nat.ne_of_lt hx))
      have hσ'_prev : ∀ j : Fin 10, j.val < n → σ' (r j) = σ (r j) := fun j hj ↦
        hsw_fix (σ (r j)) (hub j hj)
      have hσ'_j₀ : σ' (r j₀) = u := Equiv.swap_apply_left v u
      refine ⟨σ', nextU + 1, fun c hc ↦ (congrArg sw (hfix c hc)).trans (hsw_fix c (by omega)),
        by omega, fun j hj ↦ ?_, fun m hm1 hm2 ↦ ?_, ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
        · exact (hσ'_prev j hlt).symm ▸ lt_trans (hub j hlt) (Nat.lt_succ_self _)
        · exact (Fin.ext heq : j = j₀) ▸ hσ'_j₀.symm ▸ Nat.lt_succ_self _
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hm2 with hlt | rfl
        · obtain ⟨j, hj, hjeq⟩ := hsurj m hm1 hlt
          exact ⟨j, by omega, (congrArg Fin.val (hσ'_prev j hj)).trans hjeq⟩
        · exact ⟨j₀, Nat.lt_succ_self _, congrArg Fin.val hσ'_j₀⟩
      · dsimp only [prefixC17]
        rw [prefixC17_congr n (by omega) (fun j hj ↦ congrArg C17.ofFin16 (hσ'_prev j hj)),
          canonTailEnd_append minU _ _ minU nextU hct, hσ'_j₀]
        dsimp only [canonTailEnd]
        rw [C17.toNat_ofFin16, Nat.ble_eq.mpr hmin, (beq_iff_eq.mpr rfl : (u.val == nextU) = true)]
        rfl

private theorem prop3C_sound {M : Matrix (Fin 10) (Fin 10) (Fin 16)} (hM : M.IsIntercalate)
    {r1 r2 : Row10} {i₀ : Fin 10} (hi0 : i₀ ≠ 0) (hi1 : i₀ ≠ 1) (hi2 : i₀ ≠ 2)
    (hr0 : ∀ j : Fin 10, (M 0 j).val = j.val)
    (hr1 : ∀ j : Fin 10, C17.ofFin16 (M 1 j) = r1.get (C17.ofFin10 j))
    (hr2 : ∀ j : Fin 10, C17.ofFin16 (M 2 j) = r2.get (C17.ofFin10 j))
    (n : ℕ) (fuel : UFuel) (q : List (C17 × C17)) (cur : Row10) (used : Tab16 Bool)
    (hcur : ∀ j : C17, j.lt10 = true → cur.get j = .none ∨ cur.get j = C17.ofFin16 (M i₀ j.toFin10))
    (hused : ∀ c : C17, c ≠ .none →
      (used.get false c = true ↔ ∃ j : C17, j.lt10 = true ∧ cur.get j = c))
    (hprev : ∀ j : Fin 10, j.val < n + 1 →
      cur.get (C17.ofFin10 j) ≠ .none ∨ (C17.ofFin10 j, C17.ofFin16 (M i₀ j)) ∈ q)
    (hq : ∀ p ∈ q, p.1.lt10 = true ∧ p.2 = C17.ofFin16 (M i₀ p.1.toFin10)) :
    prop3C r1 (invRow r1) r2 (invRow r2) fuel q cur used ≠ .incon ∧
      ∀ cur' used', prop3C r1 (invRow r1) r2 (invRow r2) fuel q cur used = .ok cur' used' →
        (∀ j : C17, j.lt10 = true →
          cur'.get j = .none ∨ cur'.get j = C17.ofFin16 (M i₀ j.toFin10)) ∧
        (∀ c : C17, c ≠ .none →
          (used'.get false c = true ↔ ∃ j : C17, j.lt10 = true ∧ cur'.get j = c)) ∧
        (∀ j : Fin 10, j.val < n + 1 → cur'.get (C17.ofFin10 j) = C17.ofFin16 (M i₀ j)) := by
  have hr_inv : ∀ (ir : Fin 10) (r : Row10),
      (∀ j : Fin 10, C17.ofFin16 (M ir j) = r.get (C17.ofFin10 j)) →
      ∀ (col val : C17), col.lt10 = true → val = C17.ofFin16 (M i₀ col.toFin10) →
      ((invRow r).get .none val).lt10 = true →
      r.get col = C17.ofFin16 (M i₀ ((invRow r).get .none val).toFin10) :=
    fun ir r hr col val hcl hve hc1 ↦ by
      have hof : Row10.ofFn (fun j ↦ C17.ofFin16 (M ir j)) = r :=
        Row10.ext_get fun j ↦ by rw [Row10.get_ofFn, hr]
      have hinv : C17.ofFin16 (M ir ((invRow r).get .none val).toFin10) = val := by
        rw [← hof] at hc1 ⊢
        exact invRow_sound hc1
      have hm : M i₀ col.toFin10 = M ir ((invRow r).get .none val).toFin10 := by
        simpa [C17.toFin16_ofFin16] using congrArg C17.toFin16 (hve.symm.trans hinv.symm)
      rw [← C17.ofFin10_toFin10 hcl, ← hr, hM.intercalate hm]
  induction fuel generalizing q cur used with
  | z =>
    cases q with
    | nil =>
      exact ⟨PropRes.noConfusion, fun _ _ h ↦ (PropRes.ok.inj h).1 ▸ (PropRes.ok.inj h).2 ▸
        ⟨hcur, hused, fun j hj ↦ ((hcur _ (C17.lt10_ofFin10 j)).resolve_left
          ((hprev j hj).resolve_right List.not_mem_nil)).trans (by rw [C17.toFin10_ofFin10])⟩⟩
    | cons _ _ => exact ⟨PropRes.noConfusion, fun _ _ h ↦ PropRes.noConfusion h⟩
  | s fuel ih =>
    cases q with
    | nil =>
      exact ⟨PropRes.noConfusion, fun _ _ h ↦ (PropRes.ok.inj h).1 ▸ (PropRes.ok.inj h).2 ▸
        ⟨hcur, hused, fun j hj ↦ ((hcur _ (C17.lt10_ofFin10 j)).resolve_left
          ((hprev j hj).resolve_right List.not_mem_nil)).trans (by rw [C17.toFin10_ofFin10])⟩⟩
    | cons hd rest =>
      rcases hd with ⟨col, val⟩
      rcases hq (col, val) List.mem_cons_self with ⟨hcol_lt, hval_eq⟩
      change col.lt10 = true at hcol_lt
      change val = C17.ofFin16 (M i₀ col.toFin10) at hval_eq
      dsimp only [prop3C]
      by_cases hex_none : (cur.get col).beq .none = true
      · rw [hex_none]
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hcur_col : cur.get col = .none := C17.beq_iff.mp hex_none
        have hne_col : val.beq col = false := by
          rw [← C17.ofFin10_toFin10 hcol_lt, hval_eq]
          exact entry_beq_col_false hM hi0 hr0 col.toFin10
        have hne_r1 : val.beq (r1.get col) = false := by
          rw [← C17.ofFin10_toFin10 hcol_lt, hval_eq]
          exact entry_beq_row_false hM hi1 hr1 col.toFin10
        have hne_r2 : val.beq (r2.get col) = false := by
          rw [← C17.ofFin10_toFin10 hcol_lt, hval_eq]
          exact entry_beq_row_false hM hi2 hr2 col.toFin10
        have hv_ne : val ≠ .none := hval_eq ▸ C17.ofFin16_ne_none _
        have hnot_used : used.get false val = false := Bool.eq_false_iff.mpr fun hu ↦ by
          obtain ⟨j', hj'_lt, hj'_eq⟩ := (hused val hv_ne).mp hu
          rcases hcur j' hj'_lt with hj'_none | hj'_tgt
          · exact hv_ne (hj'_eq ▸ hj'_none)
          · have hm_eq : M i₀ j'.toFin10 = M i₀ col.toFin10 := by
              simpa [C17.toFin16_ofFin16] using
                congrArg C17.toFin16 (hj'_tgt.symm.trans (hj'_eq.trans hval_eq))
            have hj'_col : j' = col := by
              rw [← C17.ofFin10_toFin10 hj'_lt, ← C17.ofFin10_toFin10 hcol_lt, hM.inj_row i₀ hm_eq]
            exact hv_ne ((hj'_col ▸ hj'_eq).symm.trans hcur_col)
        rw [hne_col, hne_r1, hne_r2, hnot_used]
        simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte]
        let cur' := cur.set col val
        let used' := used.set val true
        let rest1 := if val.lt10 then (val, col) :: rest else rest
        let col1 := (invRow r1).get .none val
        let rest2 := if col1.lt10 then (col1, r1.get col) :: rest1 else rest1
        let col2 := (invRow r2).get .none val
        let rest3 := if col2.lt10 then (col2, r2.get col) :: rest2 else rest2
        have hcur' : ∀ j : C17, j.lt10 = true →
            cur'.get j = .none ∨ cur'.get j = C17.ofFin16 (M i₀ j.toFin10) := fun j hj ↦
          if hjc : j = col then hjc ▸ Or.inr ((Row10.get_set_eq hcol_lt).trans hval_eq)
          else (Row10.get_set_ne hcol_lt hj hjc).symm ▸ hcur j hj
        have hused' : ∀ c : C17, c ≠ .none →
            (used'.get false c = true ↔ ∃ j : C17, j.lt10 = true ∧ cur'.get j = c) := fun c hc ↦ by
          by_cases hcv : c = val
          · rw [hcv, Tab16.get_set_eq hv_ne]
            exact ⟨fun _ ↦ ⟨col, hcol_lt, Row10.get_set_eq hcol_lt⟩, fun _ ↦ rfl⟩
          · rw [Tab16.get_set_ne hcv, hused c hc]
            exact ⟨fun ⟨j, hj, hjc⟩ ↦ ⟨j, hj, (Row10.get_set_ne hcol_lt hj
                (fun h ↦ hc (hjc.symm.trans (h ▸ hcur_col)))).trans hjc⟩,
              fun ⟨j, hj, hjc⟩ ↦ ⟨j, hj, (Row10.get_set_ne hcol_lt hj
                (fun h ↦ hcv (hjc.symm.trans (h ▸ Row10.get_set_eq hcol_lt)))) ▸ hjc⟩⟩
        have hite : ∀ {p : C17 × C17} (b : Bool) (x : C17 × C17) (l : List (C17 × C17)),
            p ∈ l → p ∈ (if b then x :: l else l)
          | _, false, _, _, h => h | _, true, _, _, h => List.mem_cons_of_mem _ h
        have hsub_rest : ∀ p ∈ rest, p ∈ rest3 := fun _ hp ↦ hite _ _ _ (hite _ _ _ (hite _ _ _ hp))
        have hprev' : ∀ j : Fin 10, j.val < n + 1 →
            cur'.get (C17.ofFin10 j) ≠ .none ∨
              (C17.ofFin10 j, C17.ofFin16 (M i₀ j)) ∈ rest3 := fun j hj ↦
          (hprev j hj).elim
            (fun hne ↦ Or.inl (if hjc : C17.ofFin10 j = col then
              fun h0 ↦ hv_ne ((Row10.get_set_eq hcol_lt).symm.trans (hjc ▸ h0))
            else fun h0 ↦ hne ((Row10.get_set_ne hcol_lt (C17.lt10_ofFin10 j) hjc).symm.trans h0)))
            (fun hmem ↦ (List.mem_cons.mp hmem).elim
              (fun heq ↦ Or.inl fun h0 ↦
                hv_ne ((Row10.get_set_eq hcol_lt).symm.trans ((Prod.mk.inj heq).1 ▸ h0)))
              (fun htl ↦ Or.inr (hsub_rest _ htl)))
        have hq' : ∀ p ∈ rest3, p.1.lt10 = true ∧ p.2 = C17.ofFin16 (M i₀ p.1.toFin10) := by
          have hq1 : ∀ p ∈ rest1, p.1.lt10 = true ∧ p.2 = C17.ofFin16 (M i₀ p.1.toFin10) := by
            intro p
            dsimp only [rest1]
            cases hv1 : val.lt10
            · exact fun hp ↦ hq p (List.mem_cons_of_mem _ hp)
            · intro hp
              rcases List.mem_cons.mp hp with rfl | htl
              · refine ⟨hv1, ?_⟩
                change col = C17.ofFin16 (M i₀ val.toFin10)
                have hm0 : M i₀ col.toFin10 = M 0 val.toFin10 := Fin.ext (by
                  rw [hr0]
                  exact (hval_eq ▸ C17.toFin10_ofFin16 (hval_eq ▸ hv1)).symm)
                rw [← C17.ofFin10_toFin10 hcol_lt, ← C17.ofFin16_coe10]
                exact congrArg C17.ofFin16 (Fin.ext (by rw [hM.intercalate hm0, hr0]))
              · exact hq p (List.mem_cons_of_mem _ htl)
          have hq2 : ∀ p ∈ rest2, p.1.lt10 = true ∧ p.2 = C17.ofFin16 (M i₀ p.1.toFin10) :=
            fun p ↦ by
              dsimp only [rest2]
              cases hc1 : col1.lt10
              · exact hq1 p
              · exact fun hp ↦ (List.mem_cons.mp hp).elim
                  (fun e ↦ e ▸ ⟨hc1, hr_inv 1 r1 hr1 col val hcol_lt hval_eq hc1⟩) (hq1 p)
          intro p
          dsimp only [rest3]
          cases hc2 : col2.lt10
          · exact hq2 p
          · exact fun hp ↦ (List.mem_cons.mp hp).elim
              (fun e ↦ e ▸ ⟨hc2, hr_inv 2 r2 hr2 col val hcol_lt hval_eq hc2⟩) (hq2 p)
        exact ih rest3 cur' used' hcur' hused' hprev' hq'
      · have hex_f : (cur.get col).beq .none = false := Bool.eq_false_iff.mpr hex_none
        have hcur_ne : cur.get col ≠ .none := C17.beq_eq_false_iff.mp hex_f
        have hcur_eq : cur.get col = val :=
          ((hcur col hcol_lt).resolve_left hcur_ne).trans hval_eq.symm
        rw [hex_f, C17.beq_iff.mpr hcur_eq]
        simp only [Bool.not_false, ↓reduceIte]
        exact ih rest cur used hcur hused (fun j hj ↦ (hprev j hj).elim Or.inl fun hmem ↦
          (List.mem_cons.mp hmem).elim (fun heq ↦ Or.inl ((Prod.mk.inj heq).1 ▸ hcur_ne)) Or.inr)
          (fun p hp ↦ hq p (List.mem_cons_of_mem _ hp))

private theorem sum_fin10 (h : Fin 10 → ℕ) :
    Finset.univ.sum h = h 0 + h 1 + h 2 + h 3 + h 4 + h 5 + h 6 + h 7 + h 8 + h 9 := by
  have hu : (Finset.univ : Finset (Fin 10)) = (List.finRange 10).toFinset :=
    Finset.ext fun _ ↦ by simp
  have hl : List.finRange 10 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] := rfl
  rw [hu, List.sum_toFinset _ (List.nodup_finRange 10), hl]
  dsimp only [List.map, List.sum_cons, List.sum_nil]
  omega

private theorem rowCountBy_eq_rowInter {M : Matrix (Fin 10) (Fin 10) (Fin 16)}
    (hM : M.IsIntercalate) {i₁ i₂ : Fin 10} {p : C17 → Bool}
    (hp : ∀ c : C17, c ≠ .none → (p c = true ↔ ∃ j : Fin 10, C17.ofFin16 (M i₁ j) = c)) :
    rowCountBy p (Row10.ofFn fun j ↦ C17.ofFin16 (M i₂ j)) = rowInter M i₁ i₂ := by
  simp only [rowInter]
  have hbij : (Finset.univ.filter fun j : Fin 10 ↦ M i₂ j ∈ Finset.univ.image (M i₁)).card =
      (Finset.univ.image (M i₁) ∩ Finset.univ.image (M i₂)).card := by
    refine Finset.card_bij (fun j _ ↦ M i₂ j)
      (fun j hj ↦ Finset.mem_inter.mpr
        ⟨(Finset.mem_filter.mp hj).2, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩)
      (fun _ _ _ _ h ↦ hM.inj_row i₂ h) fun c hc ↦ ?_
    rcases Finset.mem_inter.mp hc with ⟨hc₁, hc₂⟩
    rcases Finset.mem_image.mp hc₂ with ⟨j, _, rfl⟩
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hc₁⟩, rfl⟩
  rw [← hbij, Finset.card_eq_sum_ones, Finset.sum_filter]
  have hterm : ∀ j : Fin 10, (if M i₂ j ∈ Finset.univ.image (M i₁) then 1 else 0) =
      b2n (p (C17.ofFin16 (M i₂ j))) := fun j ↦ by
    have hu := hp (C17.ofFin16 (M i₂ j)) (C17.ofFin16_ne_none _)
    by_cases hm : M i₂ j ∈ Finset.univ.image (M i₁)
    · rcases Finset.mem_image.mp hm with ⟨j', _, hj'⟩
      simp [hm, hu.mpr ⟨j', congrArg C17.ofFin16 hj'⟩, b2n]
    · have hfalse : p (C17.ofFin16 (M i₂ j)) = false := Bool.eq_false_iff.mpr fun hb ↦
        let ⟨j', hj'⟩ := hu.mp hb
        hm (Finset.mem_image.mpr ⟨j', Finset.mem_univ _,
          by simpa [C17.toFin16_ofFin16] using congrArg C17.toFin16 hj'⟩)
      simp [hm, hfalse, b2n]
  simp only [hterm, sum_fin10, rowCountBy, Row10.ofFn]

private theorem foldOpt_sub {f : C17 → List Row10 → Option (List Row10)}
    (hf : ∀ c a a', f c a = some a' → ∀ x ∈ a, x ∈ a') :
    ∀ (cs : List C17) (acc res : List Row10),
      foldOpt f cs acc = some res → ∀ x ∈ acc, x ∈ res
  | [], _, _, h => Option.some.inj h ▸ fun _ hx ↦ hx
  | c :: cs, acc, res, h => by
    dsimp only [foldOpt] at h
    cases hfc : f c acc with
    | none => exact nomatch (hfc ▸ h)
    | some acc' =>
      rw [hfc] at h
      exact fun x hx ↦ foldOpt_sub hf cs acc' res h x (hf c acc acc' hfc x hx)

private theorem foldOpt_at_mem {f : C17 → List Row10 → Option (List Row10)}
    (hf : ∀ c a a', f c a = some a' → ∀ x ∈ a, x ∈ a') {vc : C17} {r₀ : Row10}
    (hvc : ∀ a a', f vc a = some a' → r₀ ∈ a') :
    ∀ (cs : List C17) (acc res : List Row10),
      vc ∈ cs → foldOpt f cs acc = some res → r₀ ∈ res
  | [], _, _, hmem, _ => nomatch hmem
  | c :: cs, acc, res, hmem, h => by
    dsimp only [foldOpt] at h
    cases hfc : f c acc with
    | none => exact nomatch (hfc ▸ h)
    | some acc' =>
      rw [hfc] at h
      rcases List.mem_cons.mp hmem with rfl | htl
      · exact foldOpt_sub hf cs acc' res h r₀ (hvc acc acc' hfc)
      · exact foldOpt_at_mem hf hvc cs acc' res htl h

private theorem dfs3Collect_sub (twoK : Nat) (r1 : Row10) (r1I : Tab16 C17)
    (r2 : Row10) (r2I : Tab16 C17) :
    ∀ (js : List C17) (cur : Row10) (used : Tab16 Bool) (acc res : List Row10),
      dfs3Collect twoK r1 r1I r2 r2I js cur used acc = some res → ∀ x ∈ acc, x ∈ res
  | [] => fun cur used acc res ↦ by
    dsimp only [dfs3Collect]
    cases Nat.ble (rowCountBy (used.get false) r0C) twoK &&
      Nat.ble (rowCountBy (used.get false) r1) twoK &&
      Nat.ble (rowCountBy (used.get false) r2) twoK
    · exact fun h _ hx ↦ Option.some.inj h ▸ hx
    · exact fun h _ hx ↦ Option.some.inj h ▸ List.mem_cons_of_mem _ hx
  | j :: js => fun cur used acc res ↦ by
    dsimp only [dfs3Collect]
    cases (cur.get j).beq .none
    · simp only [Bool.not_false, ↓reduceIte]
      exact dfs3Collect_sub twoK r1 r1I r2 r2I js cur used acc res
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      refine foldOpt_sub (fun c a a' ↦ ?_) allC16 acc res
      cases c.beq j || c.beq (r1.get j) || c.beq (r2.get j) || used.get false c
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases prop3C r1 r1I r2 r2I uf32 [(j, c)] cur used
        · exact dfs3Collect_sub twoK r1 r1I r2 r2I js _ _ a a'
        · exact fun h _ hx ↦ Option.some.inj h ▸ hx
        · rintro ⟨⟩
      · simp only [↓reduceIte]
        exact fun h _ hx ↦ Option.some.inj h ▸ hx

private theorem dfs3Collect_complete {twoK : ℕ} {M : Matrix (Fin 10) (Fin 10) (Fin 16)}
    (hM : M.IsIntercalate) (hmax : ∀ i i' : Fin 10, i ≠ i' → rowInter M i i' ≤ twoK)
    {r1 r2 : Row10} {i₀ : Fin 10} (hi0 : i₀ ≠ 0) (hi1 : i₀ ≠ 1) (hi2 : i₀ ≠ 2)
    (hr0 : ∀ j : Fin 10, (M 0 j).val = j.val)
    (hr1 : ∀ j : Fin 10, C17.ofFin16 (M 1 j) = r1.get (C17.ofFin10 j))
    (hr2 : ∀ j : Fin 10, C17.ofFin16 (M 2 j) = r2.get (C17.ofFin10 j)) :
    ∀ (n : ℕ) (_hn : n ≤ 10) (cur : Row10) (used : Tab16 Bool) (acc res : List Row10),
      (∀ j : C17, j.lt10 = true →
        cur.get j = .none ∨ cur.get j = C17.ofFin16 (M i₀ j.toFin10)) →
      (∀ c : C17, c ≠ .none →
        (used.get false c = true ↔ ∃ j : C17, j.lt10 = true ∧ cur.get j = c)) →
      (∀ j : Fin 10, j.val < n → cur.get (C17.ofFin10 j) = C17.ofFin16 (M i₀ j)) →
      dfs3Collect twoK r1 (invRow r1) r2 (invRow r2) (allJ10.drop n) cur used acc = some res →
      (Row10.ofFn fun j ↦ C17.ofFin16 (M i₀ j)) ∈ res := by
  intro n _hn
  induction hrem : 10 - n generalizing n with
  | zero =>
    have hn10 : n = 10 := by omega
    subst hn10
    intro cur used acc res _ hused hprev hdfs
    change dfs3Collect _ _ _ _ _ [] cur used acc = some res at hdfs
    dsimp only [dfs3Collect] at hdfs
    have hcur_eq : cur = Row10.ofFn fun j ↦ C17.ofFin16 (M i₀ j) :=
      Row10.ext_get fun j ↦ by rw [hprev j j.isLt, Row10.get_ofFn]
    have hused0 : ∀ c : C17, c ≠ .none →
        (used.get false c = true ↔ ∃ j : Fin 10, C17.ofFin16 (M i₀ j) = c) := fun c hc ↦
      (hused c hc).trans ⟨fun ⟨j, hj, hjc⟩ ↦ ⟨j.toFin10, by
          rw [← hprev j.toFin10 j.toFin10.isLt, C17.ofFin10_toFin10 hj, hjc]⟩,
        fun ⟨j, hj⟩ ↦ ⟨C17.ofFin10 j, C17.lt10_ofFin10 j, (hprev j j.isLt).trans hj⟩⟩
    have hs0 : Nat.ble (rowCountBy (used.get false) r0C) twoK = true :=
      ofFn_row0_eq hr0 ▸ rowCountBy_eq_rowInter hM hused0 ▸ Nat.ble_eq.mpr (hmax i₀ 0 hi0)
    have hr1_eq : Row10.ofFn (fun j ↦ C17.ofFin16 (M 1 j)) = r1 :=
      Row10.ext_get fun j ↦ by rw [Row10.get_ofFn, hr1]
    have hs1 : Nat.ble (rowCountBy (used.get false) r1) twoK = true :=
      hr1_eq ▸ rowCountBy_eq_rowInter hM hused0 ▸ Nat.ble_eq.mpr (hmax i₀ 1 hi1)
    have hr2_eq : Row10.ofFn (fun j ↦ C17.ofFin16 (M 2 j)) = r2 :=
      Row10.ext_get fun j ↦ by rw [Row10.get_ofFn, hr2]
    have hs2 : Nat.ble (rowCountBy (used.get false) r2) twoK = true :=
      hr2_eq ▸ rowCountBy_eq_rowInter hM hused0 ▸ Nat.ble_eq.mpr (hmax i₀ 2 hi2)
    rw [hs0, hs1, hs2] at hdfs
    exact Option.some.inj hdfs ▸ hcur_eq ▸ List.mem_cons_self
  | succ rem ih =>
    have hn_lt : n < 10 := by omega
    intro cur used acc res hcur hused hprev hdfs
    let j₀ : Fin 10 := ⟨n, hn_lt⟩
    have hdrop : allJ10.drop j₀.val = C17.ofFin10 j₀ :: allJ10.drop (j₀.val + 1) :=
      fc rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl j₀
    rw [hdrop] at hdfs
    dsimp only [dfs3Collect] at hdfs
    by_cases hex : (cur.get (C17.ofFin10 j₀)).beq .none = true
    · rw [hex] at hdfs
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hdfs
      have hcur_j₀ : cur.get (C17.ofFin10 j₀) = .none := C17.beq_iff.mp hex
      let vc := C17.ofFin16 (M i₀ j₀)
      refine foldOpt_at_mem ?_ (vc := vc) ?_ allC16 acc res
        ((C17.mem_allC16_iff vc).mpr (C17.ofFin16_ne_none _)) hdfs
      · intro c a a'
        cases c.beq (C17.ofFin10 j₀) || c.beq (r1.get (C17.ofFin10 j₀)) ||
          c.beq (r2.get (C17.ofFin10 j₀)) || used.get false c
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases prop3C r1 (invRow r1) r2 (invRow r2) uf32 [(C17.ofFin10 j₀, c)] cur used
          · exact dfs3Collect_sub twoK r1 _ r2 _ _ _ _ a a'
          · exact fun h _ hx ↦ Option.some.inj h ▸ hx
          · rintro ⟨⟩
        · simp only [↓reduceIte]
          exact fun h _ hx ↦ Option.some.inj h ▸ hx
      · intro a a' hfa
        have hnot_used : used.get false vc = false := Bool.eq_false_iff.mpr fun hu ↦ by
          obtain ⟨j', hj'_lt, hj'_eq⟩ := (hused vc (C17.ofFin16_ne_none _)).mp hu
          rcases hcur j' hj'_lt with hj'_none | hj'_tgt
          · exact C17.ofFin16_ne_none _ (hj'_eq ▸ hj'_none)
          · have hm_eq : M i₀ j'.toFin10 = M i₀ j₀ := by
              simpa [vc, C17.toFin16_ofFin16] using congrArg C17.toFin16 (hj'_tgt.symm.trans hj'_eq)
            have hj'_eq_j₀ : j' = C17.ofFin10 j₀ := by
              rw [← C17.ofFin10_toFin10 hj'_lt, hM.inj_row i₀ hm_eq]
            exact C17.ofFin16_ne_none _ ((hj'_eq_j₀ ▸ hj'_eq).symm.trans hcur_j₀)
        rw [entry_beq_col_false hM hi0 hr0 j₀, entry_beq_row_false hM hi1 hr1 j₀,
          entry_beq_row_false hM hi2 hr2 j₀, hnot_used] at hfa
        simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hfa
        have hp_snd := prop3C_sound hM hi0 hi1 hi2 hr0 hr1 hr2 n uf32
          [(C17.ofFin10 j₀, vc)] cur used hcur hused
          (fun j hj ↦ (Nat.lt_succ_iff_lt_or_eq.mp hj).elim
            (fun hlt ↦ Or.inl (hprev j hlt ▸ C17.ofFin16_ne_none _))
            (fun heq ↦ Or.inr (List.mem_singleton.mpr (Prod.ext
              (congrArg C17.ofFin10 (Fin.ext heq))
              (congrArg (fun k ↦ C17.ofFin16 (M i₀ k)) (Fin.ext heq))))))
          (fun p hp ↦ List.mem_singleton.mp hp ▸ ⟨C17.lt10_ofFin10 j₀,
            by rw [C17.toFin10_ofFin10]⟩)
        cases hp : prop3C r1 (invRow r1) r2 (invRow r2) uf32 [(C17.ofFin10 j₀, vc)] cur used with
        | outOfFuel => exact nomatch (hp ▸ hfa)
        | incon => exact absurd hp hp_snd.1
        | ok cur' used' =>
          rw [hp] at hfa
          obtain ⟨hcur', hused', hprev'⟩ := hp_snd.2 cur' used' hp
          exact ih (n + 1) (by omega) (by omega) cur' used' a a' hcur' hused' hprev' hfa
    · have hex_f : (cur.get (C17.ofFin10 j₀)).beq .none = false := Bool.eq_false_iff.mpr hex
      simp only [hex_f, Bool.not_false, ↓reduceIte] at hdfs
      have hcur_eq0 : cur.get (C17.ofFin10 j₀) = C17.ofFin16 (M i₀ j₀) := by
        simpa only [C17.toFin10_ofFin10] using
          (hcur _ (C17.lt10_ofFin10 j₀)).resolve_left (C17.beq_eq_false_iff.mp hex_f)
      exact ih (n + 1) (by omega) (by omega) cur used acc res hcur hused
        (fun j hj ↦ (Nat.lt_succ_iff_lt_or_eq.mp hj).elim (hprev j) fun heq ↦
          (Fin.ext heq : j = j₀) ▸ hcur_eq0) hdfs

private theorem buildBktLoop_preserve (twoK : Nat) (r1 : Row10) (r1I : Tab16 C17)
    (r2 : Row10) (r2I : Tab16 C17) (target : C17) :
    ∀ (cs : List C17) (bkt res : Tab16 (List Row10)),
      target ∉ cs → buildBktLoop twoK r1 r1I r2 r2I cs bkt = some res →
      res.get [] target = bkt.get [] target
  | [], _, _, _, h => Option.some.inj h ▸ rfl
  | c :: cs, bkt, res, hnot, h => by
    have hne : target ≠ c := fun heq ↦ hnot (heq ▸ List.mem_cons_self)
    have hnot' : target ∉ cs := fun hm ↦ hnot (List.mem_cons_of_mem _ hm)
    dsimp only [buildBktLoop] at h
    cases hs : c.beq .c0 || c.beq r1.x0 || c.beq r2.x0
    · simp only [hs, Bool.false_eq_true, ↓reduceIte] at h
      cases hp : prop3C r1 r1I r2 r2I uf32 [(.c0, c)] emptyRow falseTab with
      | outOfFuel => simp only [hp, reduceCtorEq] at h
      | incon =>
        simp only [hp] at h
        exact buildBktLoop_preserve twoK r1 r1I r2 r2I target cs bkt res hnot' h
      | ok cur used =>
        simp only [hp] at h
        cases hd : dfs3Collect twoK r1 r1I r2 r2I allJ10.tail cur used [] with
        | none => simp only [hd, reduceCtorEq] at h
        | some rows =>
          simp only [hd] at h
          exact (buildBktLoop_preserve twoK r1 r1I r2 r2I target cs _ res hnot' h).trans
            (Tab16.get_set_ne hne)
    · simp only [hs, ↓reduceIte] at h
      exact buildBktLoop_preserve twoK r1 r1I r2 r2I target cs bkt res hnot' h

private theorem buildCompatBuckets_complete {twoK : ℕ} {M : Matrix (Fin 10) (Fin 10) (Fin 16)}
    (hM : M.IsIntercalate) (hmax : ∀ i i' : Fin 10, i ≠ i' → rowInter M i i' ≤ twoK)
    {r1 r2 : Row10} {bkt : Tab16 (List Row10)}
    (hr0 : ∀ j : Fin 10, (M 0 j).val = j.val)
    (hr1 : ∀ j : Fin 10, C17.ofFin16 (M 1 j) = r1.get (C17.ofFin10 j))
    (hr2 : ∀ j : Fin 10, C17.ofFin16 (M 2 j) = r2.get (C17.ofFin10 j))
    (hbkt : buildCompatBuckets twoK r1 r2 = some bkt)
    {i₀ : Fin 10} (hi0 : i₀ ≠ 0) (hi1 : i₀ ≠ 1) (hi2 : i₀ ≠ 2) :
    (Row10.ofFn fun j ↦ C17.ofFin16 (M i₀ j)) ∈ bkt.get [] (C17.ofFin16 (M i₀ 0)) := by
  let vcol0 := C17.ofFin16 (M i₀ 0)
  suffices ∀ (cs : List C17) (b : Tab16 (List Row10)), cs.Nodup → vcol0 ∈ cs →
      buildBktLoop twoK r1 (invRow r1) r2 (invRow r2) cs b = some bkt →
      (Row10.ofFn fun j ↦ C17.ofFin16 (M i₀ j)) ∈ bkt.get [] vcol0 from
    this allC16 emptyBkt allC16_nodup ((C17.mem_allC16_iff vcol0).mpr (C17.ofFin16_ne_none _)) hbkt
  intro cs
  induction cs with
  | nil => exact fun _ _ hm _ ↦ nomatch hm
  | cons c cs ih =>
    intro b hnd hm hloop
    rcases List.nodup_cons.mp hnd with ⟨hc_not_mem, hnd_cs⟩
    rcases List.mem_cons.mp hm with rfl | htl
    · dsimp only [buildBktLoop] at hloop
      have h0c : vcol0.beq .c0 = false := entry_beq_col_false hM hi0 hr0 0
      have h1c : vcol0.beq r1.x0 = false := entry_beq_row_false hM hi1 hr1 0
      have h2c : vcol0.beq r2.x0 = false := entry_beq_row_false hM hi2 hr2 0
      simp only [h0c, h1c, h2c, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hloop
      have hp0 := prop3C_sound hM hi0 hi1 hi2 hr0 hr1 hr2 0 uf32 [(.c0, vcol0)] emptyRow falseTab
        (fun j _ ↦ Or.inl (emptyRow_get j))
        (fun c hc ↦ ⟨fun h ↦ absurd ((falseTab_get c).symm.trans h) Bool.false_ne_true,
          fun ⟨j, _, hj⟩ ↦ absurd (hj.symm.trans (emptyRow_get j)) hc⟩)
        (fun j hj ↦ by
          rw [show j = 0 from Fin.ext (Nat.lt_one_iff.mp hj)]
          exact Or.inr (List.mem_singleton_self _))
        (fun p hp ↦ List.mem_singleton.mp hp ▸ ⟨rfl, rfl⟩)
      cases hp : prop3C r1 (invRow r1) r2 (invRow r2) uf32 [(.c0, vcol0)] emptyRow falseTab with
      | outOfFuel => simp only [hp, reduceCtorEq] at hloop
      | incon => exact absurd hp hp0.1
      | ok cur used =>
        simp only [hp] at hloop
        obtain ⟨hcur', hused', hprev'⟩ := hp0.2 cur used hp
        cases hd : dfs3Collect twoK r1 (invRow r1) r2 (invRow r2) allJ10.tail cur used [] with
        | none => simp only [hd, reduceCtorEq] at hloop
        | some rows =>
          simp only [hd] at hloop
          rw [buildBktLoop_preserve twoK r1 _ r2 _ vcol0 cs (b.set vcol0 rows) bkt hc_not_mem
            hloop, Tab16.get_set_eq (C17.ofFin16_ne_none _)]
          exact dfs3Collect_complete hM hmax hi0 hi1 hi2 hr0 hr1 hr2 1 (by omega)
            cur used [] rows hcur' hused' hprev' hd
    · dsimp only [buildBktLoop] at hloop
      cases hs : c.beq .c0 || c.beq r1.x0 || c.beq r2.x0
      · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hloop
        cases hp : prop3C r1 (invRow r1) r2 (invRow r2) uf32 [(.c0, c)] emptyRow falseTab with
        | outOfFuel => simp only [hp, reduceCtorEq] at hloop
        | incon =>
          simp only [hp] at hloop
          exact ih b hnd_cs htl hloop
        | ok cur used =>
          simp only [hp] at hloop
          cases hd : dfs3Collect twoK r1 (invRow r1) r2 (invRow r2) allJ10.tail cur used [] with
          | none => simp only [hd, reduceCtorEq] at hloop
          | some rows =>
            simp only [hd] at hloop
            exact ih (b.set c rows) hnd_cs htl hloop
      · simp only [hs, ↓reduceIte] at hloop
        exact ih b hnd_cs htl hloop

private theorem compatPairC_of_intercalate {twoK : ℕ} {M : Matrix (Fin 10) (Fin 10) (Fin 16)}
    (hM : M.IsIntercalate) {i₁ i₂ : Fin 10} (hne : i₁ ≠ i₂) (hmax : rowInter M i₁ i₂ ≤ twoK) :
    compatPairC twoK (Row10.ofFn fun j ↦ C17.ofFin16 (M i₁ j))
      (invRow (Row10.ofFn fun j ↦ C17.ofFin16 (M i₁ j)))
      (usedOfRow (Row10.ofFn fun j ↦ C17.ofFin16 (M i₁ j)))
      (Row10.ofFn fun j ↦ C17.ofFin16 (M i₂ j)) = true := by
  obtain ⟨ra, hra⟩ : ∃ r, r = Row10.ofFn fun j ↦ C17.ofFin16 (M i₁ j) := ⟨_, rfl⟩
  obtain ⟨rb, hrb⟩ : ∃ r, r = Row10.ofFn fun j ↦ C17.ofFin16 (M i₂ j) := ⟨_, rfl⟩
  rw [← hra, ← hrb]
  have hone : ∀ j : Fin 10, compatPairOne (invRow ra) ra rb (C17.ofFin10 j) = true := fun j ↦ by
    simp only [compatPairOne, hra, hrb, Row10.get_ofFn]
    have hneq : (C17.ofFin16 (M i₁ j)).beq (C17.ofFin16 (M i₂ j)) = false :=
      C17.beq_eq_false_iff.mpr fun hc' ↦
        hne (hM.inj_col j (by simpa [C17.toFin16_ofFin16] using congrArg C17.toFin16 hc'))
    simp only [hneq, Bool.false_eq_true, ↓reduceIte]
    cases hj2 : ((invRow (Row10.ofFn fun k ↦ C17.ofFin16 (M i₁ k))).get .none
        (C17.ofFin16 (M i₂ j))).lt10
    · rfl
    · simp only [↓reduceIte, C17.beq_iff]
      have hm : M i₁ ((invRow (Row10.ofFn fun k ↦ C17.ofFin16 (M i₁ k))).get .none
          (C17.ofFin16 (M i₂ j))).toFin10 = M i₂ j := by
        simpa [C17.toFin16_ofFin16] using congrArg C17.toFin16 (invRow_sound hj2)
      conv_rhs => rw [← C17.ofFin10_toFin10 hj2, Row10.get_ofFn, ← hM.intercalate hm]
  have hc : ∀ c : C17, c.lt10 = true → compatPairOne (invRow ra) ra rb c = true := fun c hc ↦
    C17.ofFin10_toFin10 hc ▸ hone c.toFin10
  simp only [compatPairC, hc .c0 rfl, hc .c1 rfl, hc .c2 rfl, hc .c3 rfl, hc .c4 rfl,
    hc .c5 rfl, hc .c6 rfl, hc .c7 rfl, hc .c8 rfl, hc .c9 rfl, Bool.true_and]
  rw [hra, hrb, rowCountBy_eq_rowInter hM (fun c _ ↦ usedOfRow_ofFn _ c), Nat.ble_eq]
  exact hmax

private theorem checkOrbitC_all (oid : Fin 10) :
    ∀ c ∈ allC16, checkOrbitC oid.val [c] = true := by
  have helper : ∀ (o : Nat) (cs : List C17),
      checkOrbitC o cs = true → ∀ c ∈ cs, checkOrbitC o [c] = true := fun o cs h c hm ↦ by
    revert h
    dsimp only [checkOrbitC]
    cases buildCompatBuckets (orbitTwoK o) (r1For (orbitTwoK o)) (orbitRep o)
    · rintro ⟨⟩
    · intro h
      simp only [List.all_cons, List.all_nil, Bool.and_true]
      exact (List.all_eq_true.mp h) c hm
  have h4 : ∀ (o : Nat),
      checkOrbitC o [.c0, .c1, .c2, .c3, .c4, .c5] = true →
      checkOrbitC o [.c6, .c7, .c8] = true → checkOrbitC o [.c9, .c10, .c11] = true →
      checkOrbitC o [.c12, .c13, .c14, .c15] = true →
      ∀ c ∈ allC16, checkOrbitC o [c] = true := fun o ha hb hc' hd c hc ↦ by
    have hsplit : allC16 = [.c0, .c1, .c2, .c3, .c4, .c5] ++
        ([.c6, .c7, .c8] ++ ([.c9, .c10, .c11] ++ [.c12, .c13, .c14, .c15])) := rfl
    rw [hsplit, List.mem_append, List.mem_append, List.mem_append] at hc
    rcases hc with h | h | h | h
    exacts [helper o _ ha c h, helper o _ hb c h, helper o _ hc' c h, helper o _ hd c h]
  exact fc (helper 0 _ orbit_0_ok) (helper 1 _ orbit_1_ok) (helper 2 _ orbit_2_ok)
    (helper 3 _ orbit_3_ok) (h4 4 orbit_4a_ok orbit_4b_ok orbit_4c_ok orbit_4d_ok)
    (helper 5 _ orbit_5_ok) (helper 6 _ orbit_6_ok) (helper 7 _ orbit_7_ok)
    (h4 8 orbit_8a_ok orbit_8b_ok orbit_8c_ok orbit_8d_ok) (helper 9 _ orbit_9_ok) oid

private theorem isXorRowC_get {sig : Tab16 C17} {f : Fin 10 → Fin 16}
    (hx : isXorRowC sig (Row10.ofFn fun j ↦ C17.ofFin16 (f j)) = true) (j : Fin 10) :
    sig.get .none (C17.ofFin16 (f j)) =
      (sig.get .none (C17.ofFin16 (f 0))).xor (sig.get .none (C17.ofFin10 j)) := by
  dsimp only [isXorRowC, Row10.ofFn] at hx
  simp only [Bool.and_eq_true, C17.beq_iff] at hx
  rcases hx with ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩
  exact fc h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 j

private def checkOrbBounds : Bool := (List.finRange 10).all fun oid ↦
  let s := orbitSkipC oid.val
  Nat.ble 10 (orbitMinU oid.val) && (s.beq .none || Nat.blt s.toFin16.val (orbitMinU oid.val)) &&
  Nat.ble 5 ((([3, 4, 5, 6, 7, 8] : List (Fin 10)).filter fun i ↦ !(i == oid)).length) &&
  ((List.finRange 10).all fun j ↦
    Nat.blt ((r1For (orbitTwoK oid.val)).get (C17.ofFin10 j)).toNat (orbitMinU oid.val) &&
    Nat.blt ((orbitRep oid.val).get (C17.ofFin10 j)).toNat (orbitMinU oid.val))

private theorem checkOrbBounds_true : checkOrbBounds = true := rfl

private theorem orbBounds_props (oid : Fin 10) :
    ((10 ≤ orbitMinU oid.val ∧ (orbitSkipC oid.val = .none ∨
        (orbitSkipC oid.val).toFin16.val < orbitMinU oid.val)) ∧
      5 ≤ ((([3, 4, 5, 6, 7, 8] : List (Fin 10)).filter fun i ↦ !(i == oid)).length)) ∧
    ∀ j : Fin 10,
      ((r1For (orbitTwoK oid.val)).get (C17.ofFin10 j)).toNat < orbitMinU oid.val ∧
      ((orbitRep oid.val).get (C17.ofFin10 j)).toNat < orbitMinU oid.val := by
  have h := checkOrbBounds_true
  simp only [checkOrbBounds, List.all_eq_true, List.mem_finRange, Bool.and_eq_true, Bool.or_eq_true,
    Nat.ble_eq, Nat.blt_eq, C17.beq_iff, forall_true_left] at h
  exact h oid

private theorem row1_of_list {f : Fin 10 → Fin 16} {oid : Fin 10}
    (hl : ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9].map fun j : Fin 10 ↦ (f j).val) =
      if oid.val < 3 then [1, 0, 3, 2, 5, 4, 10, 11, 12, 13]
      else if oid.val < 8 then [1, 0, 3, 2, 5, 4, 7, 6, 10, 11]
      else [1, 0, 3, 2, 5, 4, 7, 6, 9, 8]) (j : Fin 10) :
    C17.ofFin16 (f j) = (r1For (orbitTwoK oid.val)).get (C17.ofFin10 j) := by
  have h := congrArg (fun l : List ℕ ↦ C17.ofNat16 (l.getD j.val 0)) hl
  have hj : C17.ofNat16 (([0, 1, 2, 3, 4, 5, 6, 7, 8, 9].map fun k : Fin 10 ↦ (f k).val).getD
      j.val 0) = C17.ofFin16 (f j) := fc rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl j
  rw [← hj, h]
  exact fc (fc rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl j)
    (fc rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl j) (fc rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl j)
    (fc rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl j) (fc rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl j)
    (fc rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl j) (fc rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl j)
    (fc rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl j) (fc rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl j)
    (fc rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl j) oid

private theorem row2_of_list {f : Fin 10 → Fin 16} {oid : Fin 10}
    (hl : ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9].map fun j : Fin 10 ↦ (f j).val) =
      match oid.val with
      | 0 => [2, 3, 0, 1, 14, 15, 7, 6, 13, 12] | 1 => [6, 10, 7, 11, 8, 12, 0, 2, 4, 14]
      | 2 => [6, 10, 7, 11, 14, 15, 0, 2, 9, 8] | 3 => [2, 3, 0, 1, 6, 7, 4, 5, 12, 13]
      | 4 => [2, 3, 0, 1, 8, 10, 9, 11, 4, 6]   | 5 => [2, 3, 0, 1, 8, 10, 12, 13, 4, 14]
      | 6 => [2, 3, 0, 1, 12, 13, 14, 15, 9, 8] | 7 => [8, 10, 9, 11, 12, 13, 14, 15, 0, 2]
      | 8 => [2, 3, 0, 1, 6, 7, 4, 5, 10, 11]   | _ => [2, 3, 0, 1, 10, 11, 12, 13, 14, 15])
    (j : Fin 10) : C17.ofFin16 (f j) = (orbitRep oid.val).get (C17.ofFin10 j) := by
  have h := congrArg (fun l : List ℕ ↦ C17.ofNat16 (l.getD j.val 0)) hl
  have hj : C17.ofNat16 (([0, 1, 2, 3, 4, 5, 6, 7, 8, 9].map fun k : Fin 10 ↦ (f k).val).getD
      j.val 0) = C17.ofFin16 (f j) := fc rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl j
  rw [← hj, h]
  exact fc (fc rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl j)
    (fc rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl j) (fc rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl j)
    (fc rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl j) (fc rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl j)
    (fc rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl j) (fc rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl j)
    (fc rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl j) (fc rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl j)
    (fc rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl j) oid

private theorem nes_of_mem_cand {i : Fin 10} (h : i ∈ ([3, 4, 5, 6, 7, 8] : List (Fin 10))) :
    i ≠ 0 ∧ i ≠ 1 ∧ i ≠ 2 := by
  have hge : 3 ≤ i.val := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by omega, by omega, by omega, by omega, by omega, by omega]
  exact ⟨Fin.ne_of_val_ne (by omega), Fin.ne_of_val_ne (by omega), Fin.ne_of_val_ne (by omega)⟩

private theorem isBadOrigC_true {nuRa : Nat} {r1 r2 ra : Row10} {good : C17 → Bool} {x : C17}
    (h0 : x.beq .c0 = false) (h1 : x.beq r1.x0 = false) (h2 : x.beq r2.x0 = false)
    (ha : x.beq ra.x0 = false)
    (hg : good (if Nat.blt x.toNat nuRa then x else C17.ofNat16 nuRa) = false) :
    isBadOrigC nuRa r1 r2 ra good (good (C17.ofNat16 nuRa)) x = true := by
  simp only [isBadOrigC, h0, h1, h2, ha, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  cases hb : Nat.blt x.toNat nuRa
  exacts [by simp_all, by simp_all]

private theorem map_fix_rows012 {oid : Fin 10} {A : Matrix (Fin 10) (Fin 10) (Fin 16)}
    {B : ℕ} {σ : Equiv.Perm (Fin 16)} (hmin : orbitMinU oid.val ≤ B)
    (hfix : ∀ c : Fin 16, c.val < B → σ c = c)
    (hr0 : ∀ j : Fin 10, (A 0 j).val = j.val)
    (hr1 : ∀ j : Fin 10, C17.ofFin16 (A 1 j) = (r1For (orbitTwoK oid.val)).get (C17.ofFin10 j))
    (hr2 : ∀ j : Fin 10, C17.ofFin16 (A 2 j) = (orbitRep oid.val).get (C17.ofFin10 j)) :
    (∀ j : Fin 10, ((A.map σ) 0 j).val = j.val) ∧
    (∀ j : Fin 10, C17.ofFin16 ((A.map σ) 1 j) = (r1For (orbitTwoK oid.val)).get (C17.ofFin10 j)) ∧
    (∀ j : Fin 10, C17.ofFin16 ((A.map σ) 2 j) = (orbitRep oid.val).get (C17.ofFin10 j)) := by
  have h10 : 10 ≤ orbitMinU oid.val := (orbBounds_props oid).1.1.1
  refine ⟨fun j ↦ (congrArg Fin.val (hfix (A 0 j) (hr0 j ▸ lt_of_lt_of_le j.isLt
    (le_trans h10 hmin)))).trans (hr0 j), fun j ↦ ?_, fun j ↦ ?_⟩
  · have hlt : (A 1 j).val < orbitMinU oid.val :=
      C17.toNat_ofFin16 (A 1 j) ▸ hr1 j ▸ ((orbBounds_props oid).2 j).1
    exact (congrArg C17.ofFin16 (hfix (A 1 j) (lt_of_lt_of_le hlt hmin))).trans (hr1 j)
  · have hlt : (A 2 j).val < orbitMinU oid.val :=
      C17.toNat_ofFin16 (A 2 j) ▸ hr2 j ▸ ((orbBounds_props oid).2 j).2
    exact (congrArg C17.ofFin16 (hfix (A 2 j) (lt_of_lt_of_le hlt hmin))).trans (hr2 j)

/-- Every `10 × 10` intercalate matrix with entries in `Fin 16` is isotopic via color permutation
to a dyadic exclusive-or table `(u i) ^^^ (v j)` for injective maps `u, v : Fin 10 → Fin 16`. -/
theorem exists_dyadic_of_isIntercalate_ten_sixteen
    (N : Matrix (Fin 10) (Fin 10) (Fin 16)) (hI : N.IsIntercalate) :
    ∃ (u v : Fin 10 → Fin 16) (σ : Equiv.Perm (Fin 16)),
      Function.Injective u ∧ Function.Injective v ∧
        ∀ i j : Fin 10, N i j = σ ⟨(u i).val ^^^ (v j).val,
          Nat.xor_lt_two_pow (n := 4) (u i).isLt (v j).isLt⟩ := by
  obtain ⟨oid, p₀, q₀, σ₀, hmax₀, hr0₀, hr1_list, hr2_list⟩ :=
    exists_canonical_three_rows_ten_sixteen N hI
  let A := (N.submatrix p₀ q₀).map σ₀
  have hA : A.IsIntercalate := (hI.submatrix p₀.injective q₀.injective).map σ₀.injective
  let twoK := orbitTwoK oid.val
  let minU := orbitMinU oid.val
  let skipC := orbitSkipC oid.val
  let r1 := r1For twoK
  let r2 := orbitRep oid.val
  have hr1₀ : ∀ j : Fin 10, C17.ofFin16 (A 1 j) = r1.get (C17.ofFin10 j) := row1_of_list hr1_list
  have hr2₀ : ∀ j : Fin 10, C17.ofFin16 (A 2 j) = r2.get (C17.ofFin10 j) := row2_of_list hr2_list
  have hia_ex : ∃ ia : Fin 10, ia ≠ 0 ∧ ia ≠ 1 ∧ ia ≠ 2 ∧ C17.ofFin16 (A ia 0) ≠ skipC := by
    by_cases h3 : C17.ofFin16 (A 3 0) = skipC
    · refine ⟨4, Fin.ne_of_val_ne (by omega), Fin.ne_of_val_ne (by omega),
        Fin.ne_of_val_ne (by omega), fun h4 ↦ ?_⟩
      have heq : A 3 0 = A 4 0 := by
        simpa [C17.toFin16_ofFin16] using congrArg C17.toFin16 (h3.trans h4.symm)
      exact nomatch hA.inj_col 0 heq
    · exact ⟨3, Fin.ne_of_val_ne (by omega), Fin.ne_of_val_ne (by omega),
        Fin.ne_of_val_ne (by omega), h3⟩
  obtain ⟨ia, hia0, hia1, hia2, hia_skip⟩ := hia_ex
  obtain ⟨σ_a, nuRa, hfix_a, hmin_nu, hub_a, _, hct_a⟩ :=
    exists_canonTail_perm_end minU (A ia) (hA.inj_row ia) 10 le_rfl
  let A₁ := A.map σ_a
  have hA₁ : A₁.IsIntercalate := hA.map σ_a.injective
  have hmax₁ : ∀ i i' : Fin 10, i ≠ i' → rowInter A₁ i i' ≤ twoK := fun i i' hne ↦ by
    rw [rowInter_map]
    exact hmax₀ i i' hne
  obtain ⟨hr0₁, hr1₁, hr2₁⟩ := map_fix_rows012 le_rfl hfix_a hr0₀ hr1₀ hr2₀
  have hia₁_skip : C17.ofFin16 (A₁ ia 0) ≠ skipC := fun heq ↦ by
    rcases (orbBounds_props oid).1.1.2 with hnone | hlt
    · exact C17.ofFin16_ne_none _ (heq.trans hnone)
    · have hsc_nn : skipC ≠ .none := fun h ↦ C17.ofFin16_ne_none _ (heq.trans h)
      have h1 : σ_a (A ia 0) = skipC.toFin16 :=
        (C17.toFin16_ofFin16 (A₁ ia 0)).symm.trans (congrArg C17.toFin16 heq)
      have h2 := σ_a.injective (h1.trans (hfix_a skipC.toFin16 hlt).symm)
      exact hia_skip ((congrArg C17.ofFin16 h2).trans (C17.ofFin16_toFin16 hsc_nn))
  let va0 := C17.ofFin16 (A₁ ia 0)
  have horb := checkOrbitC_all oid va0 ((C17.mem_allC16_iff va0).mpr (C17.ofFin16_ne_none _))
  simp only [checkOrbitC] at horb
  cases hbkt : buildCompatBuckets twoK r1 r2 with
  | none =>
    rw [hbkt] at horb
    contradiction
  | some bkt =>
    rw [hbkt] at horb
    simp only [List.all_cons, List.all_nil, Bool.and_true] at horb
    rw [C17.beq_eq_false_iff.mpr hia₁_skip] at horb
    simp only [Bool.false_eq_true, ↓reduceIte] at horb
    let ra := Row10.ofFn fun j ↦ C17.ofFin16 (A₁ ia j)
    have hra_mem : ra ∈ bkt.get [] va0 :=
      buildCompatBuckets_complete hA₁ hmax₁ hr0₁ hr1₁ hr2₁ hbkt hia0 hia1 hia2
    have horb_ra := (List.all_eq_true.mp horb) ra hra_mem
    have hct_ra : canonTailEnd minU ra.toList minU = some nuRa := by
      rw [← prefixC17_ten]
      exact hct_a
    rw [hct_ra] at horb_ra
    dsimp only at horb_ra
    rw [strictBool_eq, Nat.ble_eq] at horb_ra
    let validSigs := (orbitSigs oid.val).filter fun sig ↦
      isPermSig16 sig && isXorRowC sig r0C && isXorRowC sig r1 && isXorRowC sig r2
    let subBkt := filterCompatBkt (compatPairC twoK ra (invRow ra) (usedOfRow ra)) bkt
    let good := goodTargetC twoK nuRa subBkt ra validSigs
    let candRows : List (Fin 10) :=
      ([3, 4, 5, 6, 7, 8] : List (Fin 10)).filter fun i ↦ !(i == ia)
    have hcand_len : 5 ≤ candRows.length := (orbBounds_props ia).1.2
    have hcand_nd : candRows.Nodup :=
      (((List.nodup_finRange 10).sublist (List.drop_sublist 3 _)).sublist
        (List.take_sublist 6 _)).filter _
    let f_col0 : Fin 10 → C17 := fun i ↦ C17.ofFin16 (A₁ i 0)
    have hf_inj : Function.Injective f_col0 := fun i₁ i₂ h ↦
      hA₁.inj_col 0 (by simpa [f_col0, C17.toFin16_ofFin16] using congrArg C17.toFin16 h)
    have hib_ex : ∃ ib ∈ candRows,
        good (if Nat.blt (f_col0 ib).toNat nuRa then f_col0 ib else C17.ofNat16 nuRa) = true := by
      by_contra hnone_good
      have hsub : (candRows.map f_col0).toFinset ⊆
          (allC16.filter (isBadOrigC nuRa r1 r2 ra good (good (C17.ofNat16 nuRa)))).toFinset := by
        intro c hc
        rcases List.mem_map.mp (List.mem_toFinset.mp hc) with ⟨ib, hib_mem, rfl⟩
        rw [List.mem_toFinset, List.mem_filter]
        refine ⟨(C17.mem_allC16_iff _).mpr (C17.ofFin16_ne_none _), ?_⟩
        have h012 := nes_of_mem_cand (List.mem_filter.mp hib_mem).1
        have hm2 : ib ≠ ia := by simpa [beq_iff_eq] using (List.mem_filter.mp hib_mem).2
        have hnea : (C17.ofFin16 (A₁ ib 0)).beq ra.x0 = false :=
          C17.beq_eq_false_iff.mpr fun heq ↦ hm2 (hA₁.inj_col 0
            (by simpa [ra, Row10.ofFn, C17.toFin16_ofFin16] using congrArg C17.toFin16 heq))
        refine isBadOrigC_true (entry_beq_col_false hA₁ h012.1 hr0₁ 0)
          (entry_beq_row_false hA₁ h012.2.1 hr1₁ 0) (entry_beq_row_false hA₁ h012.2.2 hr2₁ 0)
          hnea ?_
        cases hgt : good (if Nat.blt (f_col0 ib).toNat nuRa then f_col0 ib else C17.ofNat16 nuRa)
        · rfl
        · exact absurd ⟨ib, hib_mem, hgt⟩ hnone_good
      have hc1 : (candRows.map f_col0).toFinset.card = candRows.length := by
        rw [List.toFinset_card_of_nodup (hcand_nd.map hf_inj), List.length_map]
      have horb_len : (allC16.filter
          (isBadOrigC nuRa r1 r2 ra good (good (C17.ofNat16 nuRa)))).length ≤ 4 := horb_ra
      have hc2 := le_trans (Finset.card_le_card hsub) (List.toFinset_card_le _)
      omega
    obtain ⟨ib, hib_mem, hib_good⟩ := hib_ex
    have hib_nes : ib ≠ 0 ∧ ib ≠ 1 ∧ ib ≠ 2 ∧ ib ≠ ia := by
      have h012 := nes_of_mem_cand (List.mem_filter.mp hib_mem).1
      exact ⟨h012.1, h012.2.1, h012.2.2,
        by simpa [beq_iff_eq] using (List.mem_filter.mp hib_mem).2⟩
    obtain ⟨σ_b, nuRb, hfix_b, _, _, _, hct_b⟩ :=
      exists_canonTail_perm_end nuRa (A₁ ib) (hA₁.inj_row ib) 10 le_rfl
    let A₂ := A₁.map σ_b
    have hA₂ : A₂.IsIntercalate := hA₁.map σ_b.injective
    have hmax₂ : ∀ i i' : Fin 10, i ≠ i' → rowInter A₂ i i' ≤ twoK := fun i i' hne ↦ by
      rw [rowInter_map]
      exact hmax₁ i i' hne
    obtain ⟨hr0₂, hr1₂, hr2₂⟩ := map_fix_rows012 hmin_nu hfix_b hr0₁ hr1₁ hr2₁
    have hra₂ : Row10.ofFn (fun j ↦ C17.ofFin16 (A₂ ia j)) = ra := Row10.ext_get fun j ↦ by
      rw [Row10.get_ofFn, Row10.get_ofFn]
      exact congrArg C17.ofFin16 (hfix_b (A₁ ia j) (hub_a j j.isLt))
    let rb := Row10.ofFn fun j ↦ C17.ofFin16 (A₂ ib j)
    have hct_rb : canonTailEnd nuRa rb.toList nuRa = some nuRb := by
      rw [← prefixC17_ten]
      exact hct_b
    have hrb_tc0 : rb.x0 =
        if Nat.blt (f_col0 ib).toNat nuRa then f_col0 ib else C17.ofNat16 nuRa := by
      dsimp only [f_col0]
      rw [C17.toNat_ofFin16]
      by_cases hlt : (A₁ ib 0).val < nuRa
      · simp only [Nat.blt_eq.mpr hlt, ↓reduceIte, rb, Row10.ofFn]
        exact congrArg C17.ofFin16 (hfix_b (A₁ ib 0) hlt)
      · rw [Bool.eq_false_iff.mpr fun hb ↦ hlt (Nat.blt_eq.mp hb)]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hge_b : nuRa ≤ (σ_b (A₁ ib 0)).val := by
          by_contra hlt_b
          have := σ_b.injective (hfix_b (σ_b (A₁ ib 0)) (Nat.lt_of_not_le hlt_b))
          omega
        have hct0' : canonTailEnd nuRa (C17.ofFin16 (A₂ ib 0) :: rb.toList.tail) nuRa =
            some nuRb := hct_rb
        simp only [canonTailEnd] at hct0'
        have hge_b' : nuRa ≤ (A₂ ib 0).val := hge_b
        rw [C17.toNat_ofFin16, Nat.ble_eq.mpr hge_b'] at hct0'
        simp only [↓reduceIte] at hct0'
        cases hbe : (A₂ ib 0).val == nuRa
        · rw [hbe] at hct0'
          cases hct0'
        · exact congrArg C17.ofNat16 (beq_iff_eq.mp hbe)
    have hrb_mem : rb ∈ bkt.get [] rb.x0 :=
      buildCompatBuckets_complete hA₂ hmax₂ hr0₂ hr1₂ hr2₂ hbkt hib_nes.1 hib_nes.2.1 hib_nes.2.2.1
    have hcp_ab : compatPairC twoK ra (invRow ra) (usedOfRow ra) rb = true := by
      rw [← hra₂]
      exact compatPairC_of_intercalate hA₂ hib_nes.2.2.2.symm (hmax₂ ia ib hib_nes.2.2.2.symm)
    have hrb_sub : rb ∈ subBkt.get [] rb.x0 := by
      change _ ∈ (filterCompatBkt _ bkt).get [] _
      rw [filterCompatBkt_get, List.mem_filter]
      exact ⟨hrb_mem, hcp_ab⟩
    simp only [good, goodTargetC] at hib_good
    rw [← hrb_tc0] at hib_good
    have hrb_ok := (List.all_eq_true.mp hib_good) rb hrb_sub
    rw [hct_rb] at hrb_ok
    dsimp only at hrb_ok
    rcases List.any_eq_true.mp hrb_ok with ⟨sig, hsig_mem, hsig_rest⟩
    rcases List.mem_filter.mp hsig_mem with ⟨_, hsig_base⟩
    simp only [Bool.and_eq_true] at hsig_base hsig_rest
    rcases hsig_base with ⟨⟨⟨hsig_perm, hxor_0⟩, hxor_1⟩, hxor_2⟩
    rcases hsig_rest with ⟨⟨hxor_a, hxor_b⟩, hxor_all⟩
    have hxor_row : ∀ i : Fin 10,
        isXorRowC sig (Row10.ofFn fun j ↦ C17.ofFin16 (A₂ i j)) = true := fun i ↦ by
      rcases eq_or_ne i 0 with rfl | hi0
      · rwa [ofFn_row0_eq hr0₂]
      · rcases eq_or_ne i 1 with rfl | hi1
        · have he1 : Row10.ofFn (fun j ↦ C17.ofFin16 (A₂ 1 j)) = r1 :=
            Row10.ext_get fun j ↦ by rw [Row10.get_ofFn, hr1₂]
          rwa [he1]
        · rcases eq_or_ne i 2 with rfl | hi2
          · have he2 : Row10.ofFn (fun j ↦ C17.ofFin16 (A₂ 2 j)) = r2 :=
              Row10.ext_get fun j ↦ by rw [Row10.get_ofFn, hr2₂]
            rwa [he2]
          · rcases eq_or_ne i ia with rfl | hia
            · rwa [hra₂]
            · rcases eq_or_ne i ib with rfl | hib
              · exact hxor_b
              · let rc := Row10.ofFn fun j ↦ C17.ofFin16 (A₂ i j)
                have hrc_mem := buildCompatBuckets_complete hA₂ hmax₂ hr0₂ hr1₂ hr2₂ hbkt
                  hi0 hi1 hi2
                have hcp_ac : compatPairC twoK ra (invRow ra) (usedOfRow ra) rc = true := by
                  rw [← hra₂]
                  exact compatPairC_of_intercalate hA₂ (Ne.symm hia) (hmax₂ ia i (Ne.symm hia))
                have hrc_sub : rc ∈ subBkt.get [] (C17.ofFin16 (A₂ i 0)) := by
                  change _ ∈ (filterCompatBkt _ bkt).get [] _
                  rw [filterCompatBkt_get, List.mem_filter]
                  exact ⟨hrc_mem, hcp_ac⟩
                have hc1 := (List.all_eq_true.mp ((List.all_eq_true.mp hxor_all)
                  (C17.ofFin16 (A₂ i 0))
                  ((C17.mem_allC16_iff _).mpr (C17.ofFin16_ne_none _)))) rc hrc_sub
                have hcp_bc : compatPairC twoK rb (invRow rb) (usedOfRow rb) rc = true :=
                  compatPairC_of_intercalate hA₂ (Ne.symm hib) (hmax₂ ib i (Ne.symm hib))
                rw [hcp_bc] at hc1
                simpa using hc1
    dsimp only [isPermSig16] at hsig_perm
    rcases (Bool.and_eq_true _ _).mp hsig_perm with ⟨hsig_nn, hsig_surj_b⟩
    have hs_get_nn : ∀ c : Fin 16, sig.get .none (C17.ofFin16 c) ≠ .none := fun c ↦ by
      have hb := (List.all_eq_true.mp hsig_nn) _
        (List.mem_map_of_mem ((C17.mem_allC16_iff _).mpr (C17.ofFin16_ne_none c)))
      cases hx : (sig.get .none (C17.ofFin16 c)).beq .none
      · exact C17.beq_eq_false_iff.mp hx
      · simp only [hx, Bool.not_true, Bool.false_eq_true] at hb
    let s_fn : Fin 16 → Fin 16 := fun c ↦ (sig.get .none (C17.ofFin16 c)).toFin16
    have hs_surj : Function.Surjective s_fn := fun y ↦ by
      have hy := (List.all_eq_true.mp hsig_surj_b) (C17.ofFin16 y)
        ((C17.mem_allC16_iff _).mpr (C17.ofFin16_ne_none y))
      rcases List.any_eq_true.mp hy with ⟨vz, hz_mem, hz_eq⟩
      rcases List.mem_map.mp hz_mem with ⟨w, hw_mem, rfl⟩
      refine ⟨w.toFin16, ?_⟩
      change (sig.get .none (C17.ofFin16 w.toFin16)).toFin16 = y
      rw [C17.ofFin16_toFin16 ((C17.mem_allC16_iff w).mp hw_mem), C17.beq_iff.mp hz_eq,
        C17.toFin16_ofFin16]
    let σ_sig : Equiv.Perm (Fin 16) :=
      Equiv.ofBijective s_fn (Finite.surjective_iff_bijective.mp hs_surj)
    have hA₂_xor : ∀ i j : Fin 10,
        (σ_sig (A₂ i j)).val = (σ_sig (A₂ i 0)).val ^^^ (σ_sig ⟨j.val, by omega⟩).val :=
      fun i j ↦ by
        have hxj := isXorRowC_get (hxor_row i) j
        have h1 : C17.ofFin16 (σ_sig (A₂ i j)) = sig.get .none (C17.ofFin16 (A₂ i j)) :=
          C17.ofFin16_toFin16 (hs_get_nn _)
        have h2 : C17.ofFin16 (σ_sig (A₂ i 0)) = sig.get .none (C17.ofFin16 (A₂ i 0)) :=
          C17.ofFin16_toFin16 (hs_get_nn _)
        have h3 : C17.ofFin16 (σ_sig ⟨j.val, by omega⟩) = sig.get .none (C17.ofFin10 j) :=
          C17.ofFin16_coe10 j ▸ C17.ofFin16_toFin16 (hs_get_nn _)
        rw [← h1, ← h2, ← h3] at hxj
        have h4 := congrArg (fun x ↦ x.toFin16.val) hxj
        rwa [C17.toFin16_ofFin16, C17.toFin16_xor] at h4
    let σ_tot : Equiv.Perm (Fin 16) := ((σ₀.trans σ_a).trans σ_b).trans σ_sig
    let u : Fin 10 → Fin 16 := fun i ↦ σ_sig (A₂ (p₀.symm i) 0)
    let v : Fin 10 → Fin 16 := fun j ↦ σ_sig ⟨(q₀.symm j).val, by omega⟩
    refine ⟨u, v, σ_tot.symm, σ_sig.injective.comp ((hA₂.inj_col 0).comp p₀.symm.injective),
      fun j₁ j₂ h ↦ q₀.symm.injective (Fin.ext (congrArg (Fin.val (n := 16)) (σ_sig.injective h))),
      fun i j ↦ ?_⟩
    apply σ_tot.injective
    rw [σ_tot.apply_symm_apply]
    have htot_ij : σ_tot (N i j) = σ_sig (A₂ (p₀.symm i) (q₀.symm j)) := by
      change σ_sig (σ_b (σ_a (σ₀ (N i j)))) =
        σ_sig (σ_b (σ_a (σ₀ (N (p₀ (p₀.symm i)) (q₀ (q₀.symm j))))))
      rw [p₀.apply_symm_apply, q₀.apply_symm_apply]
    rw [htot_ij]
    exact Fin.ext (hA₂_xor (p₀.symm i) (q₀.symm j))
end DyadicEmbedding
end Matrix
end
