module

public import PaperLib.Algebra.NonAssociative.Structurable.MalcevOctonion

/-!
# Combinatorial Basis and $\mathbb{F}_2^3$-Grading for Smirnov's Octonion Algebra

Discrete multiplication, Allison left-operator table, loop-free integer coordinate model, and
$\mathbb{F}_2^3$-grading for the $35$-element integral basis of Smirnov's octonion algebra
$T(C) = H \oplus S$.

## Main declarations

- `StructurableAlgebra.SmirnovBasis.B7`, `StructurableAlgebra.SmirnovBasis.P21`,
  `StructurableAlgebra.SmirnovBasis.B35`: finite index types for $S$ ($7$), diagonal $H$ ($7$),
  off-diagonal $H$ ($21$), and the full $35$-element basis of $T(C)$.
- `StructurableAlgebra.SmirnovBasis.Comb`, `StructurableAlgebra.SmirnovBasis.mul2`,
  `StructurableAlgebra.SmirnovBasis.leftOp2`, `StructurableAlgebra.SmirnovBasis.ModelZ`,
  `StructurableAlgebra.SmirnovBasis.evalCombZ_mul2`,
  `StructurableAlgebra.SmirnovBasis.evalCombZ_leftOp2`: exact sparse basis products and their
  agreement with the integer coordinate model of $2(x y)$ and $2 T_z(w)$.
- `StructurableAlgebra.SmirnovBasis.G8`, `StructurableAlgebra.SmirnovBasis.grade`,
  `StructurableAlgebra.SmirnovBasis.bSlot`, `StructurableAlgebra.SmirnovBasis.unslot`,
  `StructurableAlgebra.SmirnovBasis.unslot_grade_bSlot`,
  `StructurableAlgebra.SmirnovBasis.combGradeOk_mul2`,
  `StructurableAlgebra.SmirnovBasis.combGradeOk_leftOp2`: $\mathbb{F}_2^3$-homogeneity and slot
  injectivity on homogeneous components.
-/

@[expose] public section

namespace StructurableAlgebra.SmirnovBasis

/-! ### 1. Finite basis index types `B7`, `P21`, and `B35` -/

/-- Seven-element index type corresponding to the imaginary octonion basis $e_0, \dots, e_6$. -/
inductive B7 where
  /-- Index $0$. -/ | e0
  /-- Index $1$. -/ | e1
  /-- Index $2$. -/ | e2
  /-- Index $3$. -/ | e3
  /-- Index $4$. -/ | e4
  /-- Index $5$. -/ | e5
  /-- Index $6$. -/ | e6
  deriving Repr

/-- Conversion from `B7` to `Fin 7`. -/
def B7.toFin : B7 → Fin 7
  | .e0 => 0 | .e1 => 1 | .e2 => 2 | .e3 => 3 | .e4 => 4 | .e5 => 5 | .e6 => 6

/-- Conversion from `Fin 7` to `B7`. -/
def B7.ofFin : Fin 7 → B7
  | ⟨0, _⟩ => .e0 | ⟨1, _⟩ => .e1 | ⟨2, _⟩ => .e2 | ⟨3, _⟩ => .e3
  | ⟨4, _⟩ => .e4 | ⟨5, _⟩ => .e5 | ⟨_ + 6, _⟩ => .e6

@[simp] theorem B7.ofFin_toFin (a : B7) : B7.ofFin a.toFin = a := by cases a <;> rfl

@[simp] theorem B7.toFin_ofFin (i : Fin 7) : (B7.ofFin i).toFin = i := by fin_cases i <;> rfl

/-- Direct pattern-matched boolean equality on `B7`. -/
def b7Beq : B7 → B7 → Bool
  | .e0, .e0 => true | .e1, .e1 => true | .e2, .e2 => true | .e3, .e3 => true
  | .e4, .e4 => true | .e5, .e5 => true | .e6, .e6 => true | _, _ => false

/-- Equivalence between `b7Beq a b = true` and `a = b`. -/
theorem b7Beq_iff {a b : B7} : b7Beq a b = true ↔ a = b := by
  cases a <;> cases b <;> simp [b7Beq]

/-- Exposed `DecidableEq` instance on `B7` via `b7Beq`. -/
instance instDecidableEqB7 : DecidableEq B7 :=
  fun a b ↦ decidable_of_iff (b7Beq a b = true) b7Beq_iff

@[simp] theorem b7Beq_eq_decide (a b : B7) : b7Beq a b = decide (a = b) := by
  cases a <;> cases b <;> rfl

/-- Explicit list of all $7$ elements of `B7`. -/
def allB7 : List B7 := [.e0, .e1, .e2, .e3, .e4, .e5, .e6]

/-- Membership of every `a : B7` in `allB7`. -/
theorem mem_allB7 (a : B7) : a ∈ allB7 := by cases a <;> decide

/-- `Fintype` instance on `B7`. -/
instance instFintypeB7 : Fintype B7 where
  elems := ⟨allB7, by decide⟩
  complete := mem_allB7

/-- Twenty-one-element index type for off-diagonal pairs $\{i, j\}$ ($0 \le i < j < 7$). -/
inductive P21 where
  /-- Pair $(0, 1)$. -/ | p01
  /-- Pair $(0, 2)$. -/ | p02
  /-- Pair $(0, 3)$. -/ | p03
  /-- Pair $(0, 4)$. -/ | p04
  /-- Pair $(0, 5)$. -/ | p05
  /-- Pair $(0, 6)$. -/ | p06
  /-- Pair $(1, 2)$. -/ | p12
  /-- Pair $(1, 3)$. -/ | p13
  /-- Pair $(1, 4)$. -/ | p14
  /-- Pair $(1, 5)$. -/ | p15
  /-- Pair $(1, 6)$. -/ | p16
  /-- Pair $(2, 3)$. -/ | p23
  /-- Pair $(2, 4)$. -/ | p24
  /-- Pair $(2, 5)$. -/ | p25
  /-- Pair $(2, 6)$. -/ | p26
  /-- Pair $(3, 4)$. -/ | p34
  /-- Pair $(3, 5)$. -/ | p35
  /-- Pair $(3, 6)$. -/ | p36
  /-- Pair $(4, 5)$. -/ | p45
  /-- Pair $(4, 6)$. -/ | p46
  /-- Pair $(5, 6)$. -/ | p56
  deriving Repr

/-- Smaller index $i$ of an unordered pair $p = (i, j)$ ($i < j$). -/
def P21.fst : P21 → B7
  | .p01 | .p02 | .p03 | .p04 | .p05 | .p06 => .e0
  | .p12 | .p13 | .p14 | .p15 | .p16 => .e1
  | .p23 | .p24 | .p25 | .p26 => .e2
  | .p34 | .p35 | .p36 => .e3
  | .p45 | .p46 => .e4
  | .p56 => .e5

/-- Larger index $j$ of an unordered pair $p = (i, j)$ ($i < j$). -/
def P21.snd : P21 → B7
  | .p01 => .e1 | .p02 | .p12 => .e2 | .p03 | .p13 | .p23 => .e3
  | .p04 | .p14 | .p24 | .p34 => .e4 | .p05 | .p15 | .p25 | .p35 | .p45 => .e5
  | .p06 | .p16 | .p26 | .p36 | .p46 | .p56 => .e6

/-- Strict ordering `p.fst.toFin < p.snd.toFin` for every `p : P21`. -/
theorem P21.fst_lt_snd (p : P21) : p.fst.toFin < p.snd.toFin := by cases p <;> decide

/-- Distinctness `p.fst.toFin ≠ p.snd.toFin` for every `p : P21`. -/
theorem P21.fst_ne_snd (p : P21) : p.fst.toFin ≠ p.snd.toFin :=
  fun h ↦ Nat.ne_of_lt (Fin.lt_def.mp p.fst_lt_snd) (congrArg Fin.val h)

/-- Distinctness `p.fst ≠ p.snd` in `B7` for every `p : P21`. -/
theorem P21.fst_ne_snd_b7 (p : P21) : p.fst ≠ p.snd :=
  fun h ↦ p.fst_ne_snd (congrArg B7.toFin h)

/-- Unordered pair constructor on distinct `B7` indices. -/
def mkP21 : B7 → B7 → P21
  | .e0, .e1 | .e1, .e0 => .p01 | .e0, .e2 | .e2, .e0 => .p02 | .e0, .e3 | .e3, .e0 => .p03
  | .e0, .e4 | .e4, .e0 => .p04 | .e0, .e5 | .e5, .e0 => .p05 | .e0, .e6 | .e6, .e0 => .p06
  | .e1, .e2 | .e2, .e1 => .p12 | .e1, .e3 | .e3, .e1 => .p13 | .e1, .e4 | .e4, .e1 => .p14
  | .e1, .e5 | .e5, .e1 => .p15 | .e1, .e6 | .e6, .e1 => .p16 | .e2, .e3 | .e3, .e2 => .p23
  | .e2, .e4 | .e4, .e2 => .p24 | .e2, .e5 | .e5, .e2 => .p25 | .e2, .e6 | .e6, .e2 => .p26
  | .e3, .e4 | .e4, .e3 => .p34 | .e3, .e5 | .e5, .e3 => .p35 | .e3, .e6 | .e6, .e3 => .p36
  | .e4, .e5 | .e5, .e4 => .p45 | .e4, .e6 | .e6, .e4 => .p46 | _, _ => .p56

@[simp] theorem mkP21_fst_snd (p : P21) : mkP21 p.fst p.snd = p := by cases p <;> rfl

/-- Injectivity equivalence for `(P21.fst, P21.snd)`. -/
theorem P21.fst_snd_inj {p q : P21} : p.fst = q.fst ∧ p.snd = q.snd ↔ p = q :=
  ⟨fun ⟨h1, h2⟩ ↦ by rw [← mkP21_fst_snd p, h1, h2, mkP21_fst_snd],
   fun h ↦ ⟨congrArg P21.fst h, congrArg P21.snd h⟩⟩

/-- Direct boolean equality test on `P21`. -/
def p21Beq (p q : P21) : Bool := b7Beq p.fst q.fst && b7Beq p.snd q.snd

/-- Equivalence between `p21Beq p q = true` and `p = q`. -/
theorem p21Beq_iff {p q : P21} : p21Beq p q = true ↔ p = q := by
  rw [p21Beq, Bool.and_eq_true, b7Beq_iff, b7Beq_iff, P21.fst_snd_inj]

/-- Exposed `DecidableEq` instance on `P21` delegating to `p21Beq`. -/
instance instDecidableEqP21 : DecidableEq P21 :=
  fun p q ↦ decidable_of_iff (p21Beq p q = true) p21Beq_iff

/-- First $7$-element slice of `P21`. -/
def p21A : List P21 := [.p01, .p02, .p03, .p04, .p05, .p06, .p12]

/-- Second $7$-element slice of `P21`. -/
def p21B : List P21 := [.p13, .p14, .p15, .p16, .p23, .p24, .p25]

/-- Third $7$-element slice of `P21`. -/
def p21C : List P21 := [.p26, .p34, .p35, .p36, .p45, .p46, .p56]

/-- Explicit list of all $21$ elements of `P21`. -/
def allP21 : List P21 := p21A ++ p21B ++ p21C

/-- Membership of every `p : P21` in `allP21`. -/
theorem mem_allP21 (p : P21) : p ∈ allP21 := by cases p <;> decide

/-- Partition of `P21` into three $7$-element slices. -/
theorem mem_p21_parts (p : P21) : p ∈ p21A ∨ p ∈ p21B ∨ p ∈ p21C := by
  cases p <;> decide

/-- `Fintype` instance on `P21`. -/
instance instFintypeP21 : Fintype P21 where
  elems := ⟨allP21, by decide⟩
  complete := mem_allP21

/-- Thirty-five-element basis index type for Smirnov's algebra $T(C) = H \oplus S$. -/
inductive B35 where
  /-- Skew-hermitian basis element $e_a \in S$. -/
  | s : B7 → B35
  /-- Diagonal symmetric basis element $e_a \otimes e_a \in H$. -/
  | d : B7 → B35
  /-- Off-diagonal symmetric basis element $2(e_i \otimes e_j) \in H$ ($i < j$). -/
  | o : P21 → B35
  deriving Repr

/-- Direct pure-`Bool` equality test on `B35`. -/
def b35Beq : B35 → B35 → Bool
  | .s a, .s b => b7Beq a b
  | .d a, .d b => b7Beq a b
  | .o p, .o q => p21Beq p q
  | _, _ => false

/-- Equivalence between `b35Beq x y = true` and `x = y`. -/
theorem b35Beq_iff {x y : B35} : b35Beq x y = true ↔ x = y := by
  cases x <;> cases y <;> simp [b35Beq, p21Beq_iff]

/-- Exposed `DecidableEq` instance on `B35`. -/
instance instDecidableEqB35 : DecidableEq B35 :=
  fun x y ↦ decidable_of_iff (b35Beq x y = true) b35Beq_iff

/-- Explicit list of all $35$ elements of `B35`. -/
def allB35 : List B35 :=
  (allB7.map B35.s) ++ (allB7.map B35.d) ++ (allP21.map B35.o)

/-- Membership of every `b : B35` in `allB35`. -/
theorem mem_allB35 (b : B35) : b ∈ allB35 := by
  cases b with
  | s a => cases a <;> decide
  | d a => cases a <;> decide
  | o p => cases p <;> decide

/-- `Fintype` instance on `B35`. -/
instance instFintypeB35 : Fintype B35 where
  elems := ⟨allB35, by decide⟩
  complete := mem_allB35

/-! ### 2. Unboxed sparse combinations `Comb` and scaled basis operations `mul2`, `leftOp2` -/

/-- Entry of the precomputed Fano multiplication lookup table on `B7 × B7`. -/
inductive FanoCell where
  /-- Diagonal case $a = b$. -/
  | eq : FanoCell
  /-- Off-diagonal case $a \ne b$: `(sgn, target, pair_ab, pair_target_b)`. -/
  | ne : Bool → B7 → P21 → P21 → FanoCell

/-- Precomputed Fano multiplication table on `B7 × B7`. -/
def fano : B7 → B7 → FanoCell
  | .e0, .e0 => .eq | .e0, .e1 => .ne true .e2 .p01 .p12
  | .e0, .e2 => .ne false .e1 .p02 .p12 | .e0, .e3 => .ne true .e4 .p03 .p34
  | .e0, .e4 => .ne false .e3 .p04 .p34 | .e0, .e5 => .ne true .e6 .p05 .p56
  | .e0, .e6 => .ne false .e5 .p06 .p56
  | .e1, .e0 => .ne false .e2 .p01 .p02 | .e1, .e1 => .eq
  | .e1, .e2 => .ne true .e0 .p12 .p02 | .e1, .e3 => .ne false .e6 .p13 .p36
  | .e1, .e4 => .ne false .e5 .p14 .p45 | .e1, .e5 => .ne true .e4 .p15 .p45
  | .e1, .e6 => .ne true .e3 .p16 .p36
  | .e2, .e0 => .ne true .e1 .p02 .p01 | .e2, .e1 => .ne false .e0 .p12 .p01
  | .e2, .e2 => .eq | .e2, .e3 => .ne false .e5 .p23 .p35
  | .e2, .e4 => .ne true .e6 .p24 .p46 | .e2, .e5 => .ne true .e3 .p25 .p35
  | .e2, .e6 => .ne false .e4 .p26 .p46
  | .e3, .e0 => .ne false .e4 .p03 .p04 | .e3, .e1 => .ne true .e6 .p13 .p16
  | .e3, .e2 => .ne true .e5 .p23 .p25 | .e3, .e3 => .eq
  | .e3, .e4 => .ne true .e0 .p34 .p04 | .e3, .e5 => .ne false .e2 .p35 .p25
  | .e3, .e6 => .ne false .e1 .p36 .p16
  | .e4, .e0 => .ne true .e3 .p04 .p03 | .e4, .e1 => .ne true .e5 .p14 .p15
  | .e4, .e2 => .ne false .e6 .p24 .p26 | .e4, .e3 => .ne false .e0 .p34 .p03
  | .e4, .e4 => .eq | .e4, .e5 => .ne false .e1 .p45 .p15
  | .e4, .e6 => .ne true .e2 .p46 .p26
  | .e5, .e0 => .ne false .e6 .p05 .p06 | .e5, .e1 => .ne false .e4 .p15 .p14
  | .e5, .e2 => .ne false .e3 .p25 .p23 | .e5, .e3 => .ne true .e2 .p35 .p23
  | .e5, .e4 => .ne true .e1 .p45 .p14 | .e5, .e5 => .eq
  | .e5, .e6 => .ne true .e0 .p56 .p06
  | .e6, .e0 => .ne true .e5 .p06 .p05 | .e6, .e1 => .ne false .e3 .p16 .p13
  | .e6, .e2 => .ne true .e4 .p26 .p24 | .e6, .e3 => .ne true .e1 .p36 .p13
  | .e6, .e4 => .ne false .e2 .p46 .p24 | .e6, .e5 => .ne false .e0 .p56 .p05
  | .e6, .e6 => .eq

/-- Direct pattern-matched boolean negation (avoiding extra wrapper unfolds in kernel WHNF). -/
def bnot2 : Bool → Bool
  | true => false
  | false => true

/-- Direct pattern-matched boolean equivalence (`xnor`) representing sign multiplication. -/
def bxnor : Bool → Bool → Bool
  | true, b => b
  | false, b => bnot2 b

/-- Direct pattern-matched boolean conjunction. -/
def band2 : Bool → Bool → Bool
  | true, b => b
  | false, _ => false

@[simp] theorem bnot2_eq (b : Bool) : bnot2 b = !b := by cases b <;> rfl

@[simp] theorem bxnor_true_left (b : Bool) : bxnor true b = b := rfl

@[simp] theorem bxnor_false_left (b : Bool) : bxnor false b = !b := by cases b <;> rfl

@[simp] theorem band2_eq (a b : Bool) : band2 a b = (a && b) := by cases a <;> rfl

/-- Unboxed linear combination of at most $3$ signed integral basis elements of `B35`. -/
inductive Comb where
  /-- Zero combination. -/
  | c0 : Comb
  /-- Single signed term `(sgn, mag, basis)`. -/
  | c1 : Bool → Nat → B35 → Comb
  /-- Sum of two signed terms. -/
  | c2 : Bool → Nat → B35 → Bool → Nat → B35 → Comb
  /-- Sum of three signed terms. -/
  | c3 : Bool → Nat → B35 → Bool → Nat → B35 → Bool → Nat → B35 → Comb
  deriving Repr

/-- Involution sign on `B35`: `false` (`-1`) on `S` and `true` (`+1`) on `H`. -/
def starSign : B35 → Bool
  | .s _ => false
  | .d _ => true
  | .o _ => true

@[simp] theorem starSign_s (a : B7) : starSign (.s a) = false := rfl

@[simp] theorem starSign_d (a : B7) : starSign (.d a) = true := rfl

@[simp] theorem starSign_o (p : P21) : starSign (.o p) = true := rfl

/-- Scaled product $2 (b_1 b_2)$ of two basis elements in `SmirnovAlgebra`. -/
def mul2 : B35 → B35 → Comb
  | .s a, .s b =>
      match fano a b with
      | .eq => .c1 true 2 (.d a)
      | .ne sgn t pab _ => .c2 true 1 (.o pab) sgn 2 (.s t)
  | .s a, .d i =>
      match fano a i with
      | .eq => .c1 false 8 (.s a)
      | .ne sgn _ _ pti => .c2 false 4 (.s a) sgn 2 (.o pti)
  | .s a, .o p =>
      let i := p.fst; let j := p.snd
      match fano a i, fano a j with
      | .eq, .eq => .c2 false 4 (.s j) false 4 (.s i)
      | .eq, .ne s2 u2 _ _ =>
          match fano u2 i with
          | .eq => .c2 false 4 (.s j) s2 4 (.d i)
          | .ne _ _ pu2i _ => .c2 false 4 (.s j) s2 2 (.o pu2i)
      | .ne s1 u1 _ _, .eq =>
          match fano u1 j with
          | .eq => .c2 s1 4 (.d j) false 4 (.s i)
          | .ne _ _ pu1j _ => .c2 s1 2 (.o pu1j) false 4 (.s i)
      | .ne s1 u1 _ _, .ne s2 u2 _ _ =>
          match fano u1 j, fano u2 i with
          | .eq, .eq => .c2 s1 4 (.d j) s2 4 (.d i)
          | .eq, .ne _ _ pu2i _ => .c2 s1 4 (.d j) s2 2 (.o pu2i)
          | .ne _ _ pu1j _, .eq => .c2 s1 2 (.o pu1j) s2 4 (.d i)
          | .ne _ _ pu1j _, .ne _ _ pu2i _ => .c2 s1 2 (.o pu1j) s2 2 (.o pu2i)
  | .d i, .s b =>
      match fano b i with
      | .eq => .c1 false 8 (.s b)
      | .ne sgn _ _ pti => .c2 false 4 (.s b) (bnot2 sgn) 2 (.o pti)
  | .d i, .d k =>
      match fano i k with
      | .eq => .c1 false 8 (.d i)
      | .ne _ t _ _ => .c3 false 4 (.d k) false 4 (.d i) true 4 (.d t)
  | .d i, .o p =>
      let k := p.fst; let l := p.snd
      match fano i k with
      | .eq =>
          match fano i l with
          | .eq => .c0
          | .ne sl tl _ _ => .c2 false 4 (.o p) (bnot2 sl) 8 (.s tl)
      | .ne sk tk _ _ =>
          match fano i l with
          | .eq => .c2 false 4 (.o p) (bnot2 sk) 8 (.s tk)
          | .ne sl tl _ _ =>
              match fano tk tl with
              | .eq => .c0
              | .ne _ _ ptktl _ => .c2 false 4 (.o p) (bxnor sk sl) 4 (.o ptktl)
  | .o p, .s b =>
      let i := p.fst; let j := p.snd
      match fano b i, fano b j with
      | .eq, .eq => .c2 false 4 (.s j) false 4 (.s i)
      | .eq, .ne s2 u2 _ _ =>
          let ns2 := bnot2 s2
          match fano u2 i with
          | .eq => .c2 false 4 (.s j) ns2 4 (.d i)
          | .ne _ _ pu2i _ => .c2 false 4 (.s j) ns2 2 (.o pu2i)
      | .ne s1 u1 _ _, .eq =>
          let ns1 := bnot2 s1
          match fano u1 j with
          | .eq => .c2 ns1 4 (.d j) false 4 (.s i)
          | .ne _ _ pu1j _ => .c2 ns1 2 (.o pu1j) false 4 (.s i)
      | .ne s1 u1 _ _, .ne s2 u2 _ _ =>
          let ns1 := bnot2 s1; let ns2 := bnot2 s2
          match fano u1 j, fano u2 i with
          | .eq, .eq => .c2 ns1 4 (.d j) ns2 4 (.d i)
          | .eq, .ne _ _ pu2i _ => .c2 ns1 4 (.d j) ns2 2 (.o pu2i)
          | .ne _ _ pu1j _, .eq => .c2 ns1 2 (.o pu1j) ns2 4 (.d i)
          | .ne _ _ pu1j _, .ne _ _ pu2i _ => .c2 ns1 2 (.o pu1j) ns2 2 (.o pu2i)
  | .o p, .d k =>
      let i := p.fst; let j := p.snd
      match fano k i with
      | .eq =>
          match fano j i with
          | .eq => .c0
          | .ne sji tji _ _ => .c2 false 4 (.o p) (bnot2 sji) 8 (.s tji)
      | .ne sik tik _ _ =>
          match fano k j with
          | .eq =>
              match fano i j with
              | .eq => .c0
              | .ne sij tij _ _ => .c2 false 4 (.o p) (bnot2 sij) 8 (.s tij)
          | .ne sjk tjk _ _ =>
              match fano tik tjk with
              | .eq => .c0
              | .ne _ _ ptt _ => .c2 false 4 (.o p) (bxnor sik sjk) 4 (.o ptt)
  | .o p1, .o p2 =>
      let i := p1.fst; let j := p1.snd; let k := p2.fst; let l := p2.snd
      match fano i k, fano j l, fano i l, fano j k with
      | .ne sik tik _ _, .ne sjl tjl _ _, .ne sil til _ _, .ne sjk tjk _ _ =>
          let sgn1 := bxnor sik sjl; let sgn2 := bxnor sil sjk
          match fano tik tjl, fano til tjk with
          | .eq, .eq => .c2 sgn1 8 (.d tik) sgn2 8 (.d til)
          | .eq, .ne _ _ q2 _ => .c2 sgn1 8 (.d tik) sgn2 4 (.o q2)
          | .ne _ _ q1 _, .eq => .c2 sgn1 4 (.o q1) sgn2 8 (.d til)
          | .ne _ _ q1 _, .ne _ _ q2 _ => .c2 sgn1 4 (.o q1) sgn2 4 (.o q2)
      | .eq, .ne sjl tjl _ _, .ne sil til _ _, .ne sjk tjk _ _ =>
          let sgn2 := bxnor sil sjk
          match fano til tjk with
          | .eq => .c2 (bnot2 sjl) 8 (.s tjl) sgn2 8 (.d til)
          | .ne _ _ q2 _ => .c2 (bnot2 sjl) 8 (.s tjl) sgn2 4 (.o q2)
      | .ne sik tik _ _, .eq, .ne sil til _ _, .ne sjk tjk _ _ =>
          let sgn2 := bxnor sil sjk
          match fano til tjk with
          | .eq => .c2 (bnot2 sik) 8 (.s tik) sgn2 8 (.d til)
          | .ne _ _ q2 _ => .c2 (bnot2 sik) 8 (.s tik) sgn2 4 (.o q2)
      | .ne sik tik _ _, .ne sjl tjl _ _, .eq, .ne sjk tjk _ _ =>
          let sgn1 := bxnor sik sjl
          match fano tik tjl with
          | .eq => .c2 sgn1 8 (.d tik) (bnot2 sjk) 8 (.s tjk)
          | .ne _ _ q1 _ => .c2 sgn1 4 (.o q1) (bnot2 sjk) 8 (.s tjk)
      | .ne sik tik _ _, .ne sjl tjl _ _, .ne sil til _ _, .eq =>
          let sgn1 := bxnor sik sjl
          match fano tik tjl with
          | .eq => .c2 sgn1 8 (.d tik) (bnot2 sil) 8 (.s til)
          | .ne _ _ q1 _ => .c2 sgn1 4 (.o q1) (bnot2 sil) 8 (.s til)
      | .eq, .eq, .ne sil til _ _, .ne sjk tjk _ _ =>
          let sgn2 := bxnor sil sjk
          match fano til tjk with
          | .eq => .c1 sgn2 8 (.d til)
          | .ne _ _ q2 _ => .c1 sgn2 4 (.o q2)
      | .ne sik tik _ _, .ne sjl tjl _ _, .eq, .eq =>
          let sgn1 := bxnor sik sjl
          match fano tik tjl with
          | .eq => .c1 sgn1 8 (.d tik)
          | .ne _ _ q1 _ => .c1 sgn1 4 (.o q1)
      | _, _, _, _ => .c0

/-- Scaled Allison left operator $2 T_z(w)$ on basis elements in `SmirnovAlgebra`. -/
def leftOp2 : B35 → B35 → Comb
  | .s a, .s b =>
      match fano a b with
      | .eq => .c1 true 6 (.d a)
      | .ne sgn t pab _ => .c2 true 3 (.o pab) (bnot2 sgn) 2 (.s t)
  | .s a, .d i =>
      match fano a i with
      | .eq => .c1 false 24 (.s a)
      | .ne sgn _ _ pti => .c2 false 12 (.s a) (bnot2 sgn) 2 (.o pti)
  | .s a, .o p =>
      let i := p.fst; let j := p.snd
      match fano a i, fano a j with
      | .eq, .eq => .c2 false 12 (.s j) false 12 (.s i)
      | .eq, .ne s2 u2 _ _ =>
          let ns2 := bnot2 s2
          match fano u2 i with
          | .eq => .c2 false 12 (.s j) ns2 4 (.d i)
          | .ne _ _ pu2i _ => .c2 false 12 (.s j) ns2 2 (.o pu2i)
      | .ne s1 u1 _ _, .eq =>
          let ns1 := bnot2 s1
          match fano u1 j with
          | .eq => .c2 ns1 4 (.d j) false 12 (.s i)
          | .ne _ _ pu1j _ => .c2 ns1 2 (.o pu1j) false 12 (.s i)
      | .ne s1 u1 _ _, .ne s2 u2 _ _ =>
          let ns1 := bnot2 s1; let ns2 := bnot2 s2
          match fano u1 j, fano u2 i with
          | .eq, .eq => .c2 ns1 4 (.d j) ns2 4 (.d i)
          | .eq, .ne _ _ pu2i _ => .c2 ns1 4 (.d j) ns2 2 (.o pu2i)
          | .ne _ _ pu1j _, .eq => .c2 ns1 2 (.o pu1j) ns2 4 (.d i)
          | .ne _ _ pu1j _, .ne _ _ pu2i _ => .c2 ns1 2 (.o pu1j) ns2 2 (.o pu2i)
  | z, w => mul2 z w

/-! ### 3. Loop-free integer coordinate model `ModelZ` and agreement with `mul2`, `leftOp2` -/

/-- Direct Fano structure constant on `B7` avoiding `Fin 7` modular reduction in kernel WHNF. -/
def octB7 (a b c : B7) : ℤ :=
  match fano a b with
  | .eq => 0
  | .ne sgn t _ _ => cond (b7Beq c t) (cond sgn 1 (-1)) 0

@[simp] theorem octB7_eq_octStruct (a b c : B7) :
    octB7 a b c = octStruct a.toFin b.toFin c.toFin := by
  cases a <;> (revert b c; decide)

/-- Integer coordinate pair `(h, s)` on `B7` modeling $H \oplus S$ over $\mathbb{Z}$. -/
@[ext]
structure ModelZ where
  /-- Matrix entries on `B7 × B7`. -/
  h : B7 → B7 → ℤ
  /-- Vector entries on `B7`. -/
  s : B7 → ℤ

/-- Zero integer coordinate model. -/
def ModelZ.zero : ModelZ := ⟨fun _ _ ↦ 0, fun _ ↦ 0⟩

/-- Pointwise addition on `ModelZ`. -/
def ModelZ.add (x y : ModelZ) : ModelZ :=
  ⟨fun p q ↦ Int.add (x.h p q) (y.h p q), fun r ↦ Int.add (x.s r) (y.s r)⟩

/-- Scalar multiplication by `ℤ` on `ModelZ`. -/
def ModelZ.zsmul (c : ℤ) (x : ModelZ) : ModelZ :=
  ⟨fun p q ↦ Int.mul c (x.h p q), fun r ↦ Int.mul c (x.s r)⟩

@[simp] theorem ModelZ.zero_h (p q : B7) : ModelZ.zero.h p q = 0 := rfl

@[simp] theorem ModelZ.zero_s (r : B7) : ModelZ.zero.s r = 0 := rfl

@[simp] theorem ModelZ.add_h (x y : ModelZ) (p q : B7) : (x.add y).h p q = x.h p q + y.h p q := rfl

@[simp] theorem ModelZ.add_s (x y : ModelZ) (r : B7) : (x.add y).s r = x.s r + y.s r := rfl

@[simp] theorem ModelZ.zsmul_h (c : ℤ) (x : ModelZ) (p q : B7) :
    (x.zsmul c).h p q = c * x.h p q := rfl

@[simp] theorem ModelZ.zsmul_s (c : ℤ) (x : ModelZ) (r : B7) : (x.zsmul c).s r = c * x.s r := rfl

/-- Integer coordinate model of a single basis element `b : B35`. -/
def basisModelZ : B35 → ModelZ
  | .s a => ⟨fun _ _ ↦ 0, fun r ↦ cond (b7Beq r a) 1 0⟩
  | .d a => ⟨fun p q ↦ cond (band2 (b7Beq p a) (b7Beq q a)) 1 0, fun _ ↦ 0⟩
  | .o u => ⟨fun p q ↦ Int.add (cond (band2 (b7Beq p u.fst) (b7Beq q u.snd)) 1 0)
      (cond (band2 (b7Beq p u.snd) (b7Beq q u.fst)) 1 0), fun _ ↦ 0⟩

private theorem band2_decide (P Q : Prop) [Decidable P] [Decidable Q] :
    band2 (decide P) (decide Q) = decide (P ∧ Q) := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

private theorem cond_decide {α : Type*} (P : Prop) [Decidable P] (x y : α) :
    cond (decide P) x y = if P then x else y := by
  by_cases h : P <;> simp [h]

@[simp] theorem basisModelZ_s_h (a p q : B7) : (basisModelZ (.s a)).h p q = 0 := rfl

@[simp] theorem basisModelZ_s_s (a r : B7) :
    (basisModelZ (.s a)).s r = if r = a then 1 else 0 := by
  change cond (b7Beq r a) (1 : ℤ) 0 = _; rw [b7Beq_eq_decide, cond_decide]

@[simp] theorem basisModelZ_d_h (a p q : B7) :
    (basisModelZ (.d a)).h p q = if p = a ∧ q = a then 1 else 0 := by
  change cond (band2 (b7Beq p a) (b7Beq q a)) (1 : ℤ) 0 = _
  rw [b7Beq_eq_decide, b7Beq_eq_decide, band2_decide, cond_decide]

@[simp] theorem basisModelZ_d_s (a r : B7) : (basisModelZ (.d a)).s r = 0 := rfl

@[simp] theorem basisModelZ_o_h (u : P21) (p q : B7) :
    (basisModelZ (.o u)).h p q = (if p = u.fst ∧ q = u.snd then 1 else 0) +
      (if p = u.snd ∧ q = u.fst then 1 else 0) := by
  change cond (band2 (b7Beq p u.fst) (b7Beq q u.snd)) (1 : ℤ) 0 +
    cond (band2 (b7Beq p u.snd) (b7Beq q u.fst)) (1 : ℤ) 0 = _
  simp only [b7Beq_eq_decide, band2_decide, cond_decide]

@[simp] theorem basisModelZ_o_s (u : P21) (r : B7) : (basisModelZ (.o u)).s r = 0 := rfl

/-- Integer evaluation of a single signed term `(sgn, m, b)`. -/
def evalTermZ (sgn : Bool) (m : Nat) (b : B35) : ModelZ :=
  (basisModelZ b).zsmul (cond sgn (Int.ofNat m) (Int.negOfNat m))

/-- Algebraic unfolding of `evalTermZ`. -/
@[simp] theorem evalTermZ_eq (sgn : Bool) (m : Nat) (b : B35) :
    evalTermZ sgn m b = (basisModelZ b).zsmul (if sgn then (m : ℤ) else -(m : ℤ)) := by
  cases sgn <;> rfl

/-- Integer evaluation of an unboxed `Comb`. -/
def evalCombZ : Comb → ModelZ
  | .c0 => ModelZ.zero
  | .c1 s1 m1 b1 => evalTermZ s1 m1 b1
  | .c2 s1 m1 b1 s2 m2 b2 => (evalTermZ s1 m1 b1).add (evalTermZ s2 m2 b2)
  | .c3 s1 m1 b1 s2 m2 b2 s3 m3 b3 =>
      ((evalTermZ s1 m1 b1).add (evalTermZ s2 m2 b2)).add (evalTermZ s3 m3 b3)

@[simp] theorem evalCombZ_c0 : evalCombZ .c0 = ModelZ.zero := rfl

@[simp] theorem evalCombZ_c1 (s1 : Bool) (m1 : Nat) (b1 : B35) :
    evalCombZ (.c1 s1 m1 b1) = evalTermZ s1 m1 b1 := rfl

@[simp] theorem evalCombZ_c2 (s1 : Bool) (m1 : Nat) (b1 : B35) (s2 : Bool) (m2 : Nat) (b2 : B35) :
    evalCombZ (.c2 s1 m1 b1 s2 m2 b2) = (evalTermZ s1 m1 b1).add (evalTermZ s2 m2 b2) := rfl

@[simp] theorem evalCombZ_c3 (s1 : Bool) (m1 : Nat) (b1 : B35) (s2 : Bool) (m2 : Nat) (b2 : B35)
    (s3 : Bool) (m3 : Nat) (b3 : B35) :
    evalCombZ (.c3 s1 m1 b1 s2 m2 b2 s3 m3 b3) =
      ((evalTermZ s1 m1 b1).add (evalTermZ s2 m2 b2)).add (evalTermZ s3 m3 b3) := rfl

/-- Sums `f i j` over the matrix cells `(i, j)` of the $H$-part of `x : B35`. -/
def sumHCell (x : B35) (f : B7 → B7 → ℤ) : ℤ :=
  match x with
  | .s _ => 0
  | .d a => f a a
  | .o u => Int.add (f u.fst u.snd) (f u.snd u.fst)

@[simp] theorem sumHCell_s (a : B7) (f : B7 → B7 → ℤ) : sumHCell (.s a) f = 0 := rfl

@[simp] theorem sumHCell_d (a : B7) (f : B7 → B7 → ℤ) : sumHCell (.d a) f = f a a := rfl

@[simp] theorem sumHCell_o (u : P21) (f : B7 → B7 → ℤ) :
    sumHCell (.o u) f = f u.fst u.snd + f u.snd u.fst := rfl

/-- Closed-form integer contribution of cells `(a, b)` and `(c, d)` to $2(M \odot N)_{p, q}$. -/
def odotCell2Z (a b c d p q : B7) : ℤ :=
  Int.sub
    (Int.sub (Int.mul 4 (Int.mul (octB7 a c p) (octB7 b d q)))
      (cond (band2 (b7Beq a b) (band2 (b7Beq p c) (b7Beq q d))) 4 0))
    (cond (band2 (b7Beq c d) (band2 (b7Beq p a) (b7Beq q b))) 4 0)

/-- Algebraic unfolding of `odotCell2Z`. -/
theorem odotCell2Z_eq (a b c d p q : B7) :
    odotCell2Z a b c d p q =
      4 * octStruct a.toFin c.toFin p.toFin * octStruct b.toFin d.toFin q.toFin -
        (if a = b ∧ p = c ∧ q = d then 4 else 0) -
        (if c = d ∧ p = a ∧ q = b then 4 else 0) := by
  change (4 : ℤ) * (octB7 a c p * octB7 b d q) -
    cond (band2 (b7Beq a b) (band2 (b7Beq p c) (b7Beq q d))) 4 0 -
    cond (band2 (b7Beq c d) (band2 (b7Beq p a) (b7Beq q b))) 4 0 = _
  simp only [octB7_eq_octStruct, b7Beq_eq_decide, band2_decide, cond_decide, mul_assoc]

/-- Closed-form integer contribution of cells `(a, b)` and `(c, d)` to $[M, N]_r$. -/
def brHHCellZ (a b c d r : B7) : ℤ :=
  cond (b7Beq b c) (Int.mul (-8) (octB7 a d r)) 0

/-- Algebraic unfolding of `brHHCellZ`. -/
theorem brHHCellZ_eq (a b c d r : B7) :
    brHHCellZ a b c d r = if b = c then -8 * octStruct a.toFin d.toFin r.toFin else 0 := by
  change cond (b7Beq b c) (-8 * octB7 a d r) 0 = _
  rw [octB7_eq_octStruct, b7Beq_eq_decide, cond_decide]

/-- Closed-form integer contribution of `e_k` and cell `(a, b)` to $2(e_k \odot M)_r$. -/
def odotSHCell2Z (k a b r : B7) : ℤ :=
  Int.add (cond (band2 (b7Beq a b) (b7Beq r k)) (-4) 0)
    (cond (band2 (b7Beq r a) (b7Beq k b)) (-4) 0)

/-- Algebraic unfolding of `odotSHCell2Z`. -/
theorem odotSHCell2Z_eq (k a b r : B7) :
    odotSHCell2Z k a b r =
      (if a = b ∧ r = k then -4 else 0) + (if r = a ∧ k = b then -4 else 0) := by
  change cond (band2 (b7Beq a b) (b7Beq r k)) (-4 : ℤ) 0 +
    cond (band2 (b7Beq r a) (b7Beq k b)) (-4 : ℤ) 0 = _
  simp only [b7Beq_eq_decide, band2_decide, cond_decide]

/-- Closed-form integer contribution of `e_k` and cell `(a, b)` to $[e_k, M]_{p, q}$. -/
def brSHCellZ (k a b p q : B7) : ℤ :=
  Int.add (cond (b7Beq b q) (Int.mul 2 (octB7 k a p)) 0)
    (cond (b7Beq b p) (Int.mul 2 (octB7 k a q)) 0)

/-- Algebraic unfolding of `brSHCellZ`. -/
theorem brSHCellZ_eq (k a b p q : B7) :
    brSHCellZ k a b p q =
      (if b = q then 2 * octStruct k.toFin a.toFin p.toFin else 0) +
        (if b = p then 2 * octStruct k.toFin a.toFin q.toFin else 0) := by
  change cond (b7Beq b q) (2 * octB7 k a p) 0 + cond (b7Beq b p) (2 * octB7 k a q) 0 = _
  simp only [octB7_eq_octStruct, b7Beq_eq_decide, cond_decide]

/-- Loop-free integer coordinate model of $2(\mathrm{gen}(x) \cdot \mathrm{gen}(y))$. -/
def mul2ModelZ (x y : B35) : ModelZ where
  h p q :=
    let hhh := sumHCell x fun a b ↦ sumHCell y fun c d ↦ odotCell2Z a b c d p q
    let hss : ℤ := match x, y with
      | .s a, .s b => Int.add (cond (band2 (b7Beq p a) (b7Beq q b)) 1 0)
          (cond (band2 (b7Beq q a) (b7Beq p b)) 1 0)
      | _, _ => 0
    let hsh1 : ℤ := match x with
      | .s a => sumHCell y fun c d ↦ brSHCellZ a c d p q
      | _ => 0
    let hsh2 : ℤ := match y with
      | .s b => sumHCell x fun a b0 ↦ brSHCellZ b a b0 p q
      | _ => 0
    Int.sub (Int.add (Int.add hhh hss) hsh1) hsh2
  s r :=
    let shh := sumHCell x fun a b ↦ sumHCell y fun c d ↦ brHHCellZ a b c d r
    let ssh1 : ℤ := match x with
      | .s a => sumHCell y fun c d ↦ odotSHCell2Z a c d r
      | _ => 0
    let ssh2 : ℤ := match y with
      | .s b => sumHCell x fun a b0 ↦ odotSHCell2Z b a b0 r
      | _ => 0
    let sss : ℤ := match x, y with
      | .s a, .s b => Int.mul 2 (octB7 a b r)
      | _, _ => 0
    Int.add (Int.add (Int.add shh ssh1) ssh2) sss

/-- Loop-free integer coordinate model of $2 T_{\mathrm{gen}(z)}(\mathrm{gen}(w))$. -/
def leftOp2ModelZ (z w : B35) : ModelZ :=
  match z with
  | .s _ => (mul2ModelZ z w).add ((mul2ModelZ w z).zsmul 2)
  | .d _ => mul2ModelZ z w
  | .o _ => mul2ModelZ z w

/-- Direct pattern-matched boolean equality on `ℤ` via `Nat.beq`. -/
def intBeq : ℤ → ℤ → Bool
  | .ofNat a, .ofNat b => Nat.beq a b
  | .negSucc a, .negSucc b => Nat.beq a b
  | _, _ => false

/-- Equivalence between `intBeq a b = true` and `a = b`. -/
theorem intBeq_iff {a b : ℤ} : intBeq a b = true ↔ a = b := by
  cases a <;> cases b <;> simp [intBeq, Nat.beq_eq]

/-- Fast boolean equality check on `ModelZ` avoiding `Decidable` proof construction in `decide`. -/
def eqModelZ (x y : ModelZ) : Bool :=
  (allB7.all fun p ↦ allB7.all fun q ↦ intBeq (x.h p q) (y.h p q)) &&
    (allB7.all fun r ↦ intBeq (x.s r) (y.s r))

/-- Equivalence between `eqModelZ x y = true` and `x = y`. -/
theorem eqModelZ_eq_true_iff {x y : ModelZ} : eqModelZ x y = true ↔ x = y := by
  constructor
  · intro h
    obtain ⟨hh, hs⟩ := Bool.and_eq_true_iff.mp h
    ext p q
    · exact intBeq_iff.mp ((List.all_eq_true.mp
        (List.all_eq_true.mp hh p (mem_allB7 p))) q (mem_allB7 q))
    · exact intBeq_iff.mp (List.all_eq_true.mp hs p (mem_allB7 p))
  · rintro rfl
    have hrefl (z : ℤ) : intBeq z z = true := intBeq_iff.mpr rfl
    simp [eqModelZ, hrefl]

private def p21S0 : List P21 := [.p01, .p02, .p03]

private def p21S1 : List P21 := [.p04, .p05, .p06]

private def p21S2 : List P21 := [.p12, .p13, .p14]

private def p21S3 : List P21 := [.p15, .p16, .p23]

private def p21S4 : List P21 := [.p24, .p25, .p26]

private def p21S5 : List P21 := [.p34, .p35, .p36]

private def p21S6 : List P21 := [.p45, .p46, .p56]

private theorem mul2_ok_s :
    (allB7.all fun a ↦ allB35.all fun b ↦
      eqModelZ (evalCombZ (mul2 (.s a) b)) (mul2ModelZ (.s a) b)) = true := by decide

private theorem mul2_ok_d :
    (allB7.all fun a ↦ allB35.all fun b ↦
      eqModelZ (evalCombZ (mul2 (.d a) b)) (mul2ModelZ (.d a) b)) = true := by decide

private theorem mul2_ok_o0 :
    (p21S0.all fun p ↦ allB35.all fun b ↦
      eqModelZ (evalCombZ (mul2 (.o p) b)) (mul2ModelZ (.o p) b)) = true := by decide

private theorem mul2_ok_o1 :
    (p21S1.all fun p ↦ allB35.all fun b ↦
      eqModelZ (evalCombZ (mul2 (.o p) b)) (mul2ModelZ (.o p) b)) = true := by decide

private theorem mul2_ok_o2 :
    (p21S2.all fun p ↦ allB35.all fun b ↦
      eqModelZ (evalCombZ (mul2 (.o p) b)) (mul2ModelZ (.o p) b)) = true := by decide

private theorem mul2_ok_o3 :
    (p21S3.all fun p ↦ allB35.all fun b ↦
      eqModelZ (evalCombZ (mul2 (.o p) b)) (mul2ModelZ (.o p) b)) = true := by decide

private theorem mul2_ok_o4 :
    (p21S4.all fun p ↦ allB35.all fun b ↦
      eqModelZ (evalCombZ (mul2 (.o p) b)) (mul2ModelZ (.o p) b)) = true := by decide

private theorem mul2_ok_o5 :
    (p21S5.all fun p ↦ allB35.all fun b ↦
      eqModelZ (evalCombZ (mul2 (.o p) b)) (mul2ModelZ (.o p) b)) = true := by decide

private theorem mul2_ok_o6 :
    (p21S6.all fun p ↦ allB35.all fun b ↦
      eqModelZ (evalCombZ (mul2 (.o p) b)) (mul2ModelZ (.o p) b)) = true := by decide

/-- Exact agreement of `mul2 a b` with the integer coordinate model `mul2ModelZ a b`. -/
theorem evalCombZ_mul2 (a b : B35) : evalCombZ (mul2 a b) = mul2ModelZ a b := by
  apply eqModelZ_eq_true_iff.mp
  cases a with
  | s i =>
    exact List.all_eq_true.mp (List.all_eq_true.mp mul2_ok_s i (mem_allB7 i)) b (mem_allB35 b)
  | d i =>
    exact List.all_eq_true.mp (List.all_eq_true.mp mul2_ok_d i (mem_allB7 i)) b (mem_allB35 b)
  | o p =>
    have hp : p ∈ p21S0 ∨ p ∈ p21S1 ∨ p ∈ p21S2 ∨ p ∈ p21S3 ∨ p ∈ p21S4 ∨ p ∈ p21S5 ∨ p ∈ p21S6 :=
      by cases p <;> decide
    rcases hp with h | h | h | h | h | h | h
    · exact List.all_eq_true.mp (List.all_eq_true.mp mul2_ok_o0 p h) b (mem_allB35 b)
    · exact List.all_eq_true.mp (List.all_eq_true.mp mul2_ok_o1 p h) b (mem_allB35 b)
    · exact List.all_eq_true.mp (List.all_eq_true.mp mul2_ok_o2 p h) b (mem_allB35 b)
    · exact List.all_eq_true.mp (List.all_eq_true.mp mul2_ok_o3 p h) b (mem_allB35 b)
    · exact List.all_eq_true.mp (List.all_eq_true.mp mul2_ok_o4 p h) b (mem_allB35 b)
    · exact List.all_eq_true.mp (List.all_eq_true.mp mul2_ok_o5 p h) b (mem_allB35 b)
    · exact List.all_eq_true.mp (List.all_eq_true.mp mul2_ok_o6 p h) b (mem_allB35 b)

private theorem leftOp2_ok_s :
    (allB7.all fun a ↦ allB35.all fun w ↦
      eqModelZ (evalCombZ (leftOp2 (.s a) w)) (leftOp2ModelZ (.s a) w)) = true := by decide

/-- Exact agreement of `leftOp2 z w` with the integer coordinate model `leftOp2ModelZ z w`. -/
theorem evalCombZ_leftOp2 (z w : B35) : evalCombZ (leftOp2 z w) = leftOp2ModelZ z w := by
  cases z with
  | s a =>
    exact eqModelZ_eq_true_iff.mp
      (List.all_eq_true.mp (List.all_eq_true.mp leftOp2_ok_s a (mem_allB7 a)) w (mem_allB35 w))
  | d a => exact evalCombZ_mul2 (.d a) w
  | o p => exact evalCombZ_mul2 (.o p) w

/-! ### 4. $\mathbb{F}_2^3$-grading `G8`, homogeneity, and slot injectivity -/

/-- Eight-element group $\mathbb{F}_2^3$ indexing the octonion grading of `SmirnovAlgebra`. -/
inductive G8 where
  /-- Grade $0$. -/ | g0
  /-- Grade $1$. -/ | g1
  /-- Grade $2$. -/ | g2
  /-- Grade $3$. -/ | g3
  /-- Grade $4$. -/ | g4
  /-- Grade $5$. -/ | g5
  /-- Grade $6$. -/ | g6
  /-- Grade $7$. -/ | g7
  deriving Repr

/-- Conversion from `G8` to `Nat` ($0, \dots, 7$). -/
def g8ToNat : G8 → Nat
  | .g0 => 0 | .g1 => 1 | .g2 => 2 | .g3 => 3 | .g4 => 4 | .g5 => 5 | .g6 => 6 | .g7 => 7

/-- Conversion from `Nat` to `G8` ($0, \dots, 7$). -/
def g8OfNat : Nat → G8
  | 0 => .g0 | 1 => .g1 | 2 => .g2 | 3 => .g3 | 4 => .g4 | 5 => .g5 | 6 => .g6 | _ => .g7

@[simp] theorem g8OfNat_g8ToNat (a : G8) : g8OfNat (g8ToNat a) = a := by cases a <;> rfl

/-- Injectivity equivalence for `g8ToNat`. -/
theorem g8ToNat_inj {a b : G8} : g8ToNat a = g8ToNat b ↔ a = b :=
  ⟨fun h ↦ by rw [← g8OfNat_g8ToNat a, h, g8OfNat_g8ToNat], congrArg g8ToNat⟩

/-- Exposed `DecidableEq` instance on `G8`. -/
instance instDecidableEqG8 : DecidableEq G8 :=
  fun a b ↦ decidable_of_iff (g8ToNat a = g8ToNat b) g8ToNat_inj

/-- Addition (`XOR`) in $\mathbb{F}_2^3$. -/
def gxor (a b : G8) : G8 := g8OfNat (Nat.xor (g8ToNat a) (g8ToNat b))

@[simp] theorem gxor_self (a : G8) : gxor a a = .g0 := by cases a <;> rfl

@[simp] theorem gxor_g0_left (a : G8) : gxor .g0 a = a := by cases a <;> rfl

@[simp] theorem gxor_g0_right (a : G8) : gxor a .g0 = a := by cases a <;> rfl

/-- Commutativity of `gxor` on `G8`. -/
theorem gxor_comm (a b : G8) : gxor a b = gxor b a := by cases a <;> cases b <;> rfl

/-- Associativity of `gxor` on `G8`. -/
theorem gxor_assoc (a b c : G8) : gxor (gxor a b) c = gxor a (gxor b c) := by
  cases a <;> cases b <;> cases c <;> rfl

/-- Nonzero $\mathbb{F}_2^3$-grade assigned to each octonion basis index in `B7`. -/
def b7Grade : B7 → G8
  | .e0 => .g1 | .e1 => .g2 | .e2 => .g3 | .e3 => .g4 | .e4 => .g5 | .e5 => .g7 | .e6 => .g6

/-- $\mathbb{F}_2^3$-grade of each basis element in `B35`. -/
def grade : B35 → G8
  | .s a => b7Grade a
  | .d _ => .g0
  | .o p => gxor (b7Grade p.fst) (b7Grade p.snd)

/-- Slot index in `B7` separating basis elements within each homogeneous $\mathbb{F}_2^3$-grade. -/
def bSlot : B35 → B7
  | .s a => a
  | .d a => a
  | .o p => p.fst

@[simp] theorem bSlot_s (a : B7) : bSlot (.s a) = a := rfl

@[simp] theorem bSlot_d (a : B7) : bSlot (.d a) = a := rfl

@[simp] theorem bSlot_o (p : P21) : bSlot (.o p) = p.fst := rfl

/-- Inverse map reconstructing a `B35` basis element from its `G8` grade and `B7` slot. -/
def unslot : G8 → B7 → B35
  | .g0, .e0 => .d .e0 | .g0, .e1 => .d .e1 | .g0, .e2 => .d .e2
  | .g0, .e3 => .d .e3 | .g0, .e4 => .d .e4 | .g0, .e5 => .d .e5
  | .g0, .e6 => .d .e6
  | .g1, .e0 => .s .e0 | .g1, .e1 => .o .p12 | .g1, .e2 => .d .e2
  | .g1, .e3 => .o .p34 | .g1, .e4 => .d .e4 | .g1, .e5 => .o .p56
  | .g1, .e6 => .d .e6
  | .g2, .e0 => .o .p02 | .g2, .e1 => .s .e1 | .g2, .e2 => .d .e2
  | .g2, .e3 => .o .p36 | .g2, .e4 => .o .p45 | .g2, .e5 => .d .e5
  | .g2, .e6 => .d .e6
  | .g3, .e0 => .o .p01 | .g3, .e1 => .d .e1 | .g3, .e2 => .s .e2
  | .g3, .e3 => .o .p35 | .g3, .e4 => .o .p46 | .g3, .e5 => .d .e5
  | .g3, .e6 => .d .e6
  | .g4, .e0 => .o .p04 | .g4, .e1 => .o .p16 | .g4, .e2 => .o .p25
  | .g4, .e3 => .s .e3 | .g4, .e4 => .d .e4 | .g4, .e5 => .d .e5
  | .g4, .e6 => .d .e6
  | .g5, .e0 => .o .p03 | .g5, .e1 => .o .p15 | .g5, .e2 => .o .p26
  | .g5, .e3 => .d .e3 | .g5, .e4 => .s .e4 | .g5, .e5 => .d .e5
  | .g5, .e6 => .d .e6
  | .g6, .e0 => .o .p05 | .g6, .e1 => .o .p13 | .g6, .e2 => .o .p24
  | .g6, .e3 => .d .e3 | .g6, .e4 => .d .e4 | .g6, .e5 => .d .e5
  | .g6, .e6 => .s .e6
  | .g7, .e0 => .o .p06 | .g7, .e1 => .o .p14 | .g7, .e2 => .o .p23
  | .g7, .e3 => .d .e3 | .g7, .e4 => .d .e4 | .g7, .e5 => .s .e5
  | .g7, .e6 => .d .e6

/-- Within every $\mathbb{F}_2^3$-grade, `bSlot` uniquely determines the basis element `b : B35`. -/
@[simp] theorem unslot_grade_bSlot (b : B35) : unslot (grade b) (bSlot b) = b := by
  revert b; decide

/-- Predicate asserting that every term in `c : Comb` has $\mathbb{F}_2^3$-grade `g`. -/
def combGradeOk (g : G8) : Comb → Bool
  | .c0 => true
  | .c1 _ _ b1 => decide (grade b1 = g)
  | .c2 _ _ b1 _ _ b2 => decide (grade b1 = g) && decide (grade b2 = g)
  | .c3 _ _ b1 _ _ b2 _ _ b3 =>
      decide (grade b1 = g) && decide (grade b2 = g) && decide (grade b3 = g)

@[simp] theorem combGradeOk_c0 (g : G8) : combGradeOk g .c0 = true := rfl

@[simp] theorem combGradeOk_c1 (g : G8) (s1 : Bool) (m1 : Nat) (b1 : B35) :
    combGradeOk g (.c1 s1 m1 b1) = decide (grade b1 = g) := rfl

@[simp] theorem combGradeOk_c2 (g : G8) (s1 : Bool) (m1 : Nat) (b1 : B35) (s2 : Bool) (m2 : Nat)
    (b2 : B35) :
    combGradeOk g (.c2 s1 m1 b1 s2 m2 b2) = (decide (grade b1 = g) && decide (grade b2 = g)) := rfl

@[simp] theorem combGradeOk_c3 (g : G8) (s1 : Bool) (m1 : Nat) (b1 : B35) (s2 : Bool) (m2 : Nat)
    (b2 : B35) (s3 : Bool) (m3 : Nat) (b3 : B35) :
    combGradeOk g (.c3 s1 m1 b1 s2 m2 b2 s3 m3 b3) =
      (decide (grade b1 = g) && decide (grade b2 = g) && decide (grade b3 = g)) := rfl

private theorem grade_mul2_s :
    (allB7.all fun a ↦ allB35.all fun b ↦
      combGradeOk (gxor (grade (.s a)) (grade b)) (mul2 (.s a) b)) = true := by decide

private theorem grade_mul2_d :
    (allB7.all fun a ↦ allB35.all fun b ↦
      combGradeOk (gxor (grade (.d a)) (grade b)) (mul2 (.d a) b)) = true := by decide

private theorem grade_mul2_oA :
    (p21A.all fun p ↦ allB35.all fun b ↦
      combGradeOk (gxor (grade (.o p)) (grade b)) (mul2 (.o p) b)) = true := by decide

private theorem grade_mul2_oB :
    (p21B.all fun p ↦ allB35.all fun b ↦
      combGradeOk (gxor (grade (.o p)) (grade b)) (mul2 (.o p) b)) = true := by decide

private theorem grade_mul2_oC :
    (p21C.all fun p ↦ allB35.all fun b ↦
      combGradeOk (gxor (grade (.o p)) (grade b)) (mul2 (.o p) b)) = true := by decide

/-- Homogeneity of `mul2` with respect to the $\mathbb{F}_2^3$-grading `grade`. -/
theorem combGradeOk_mul2 (a b : B35) :
    combGradeOk (gxor (grade a) (grade b)) (mul2 a b) = true := by
  cases a with
  | s i =>
    exact List.all_eq_true.mp (List.all_eq_true.mp grade_mul2_s i (mem_allB7 i)) b (mem_allB35 b)
  | d i =>
    exact List.all_eq_true.mp (List.all_eq_true.mp grade_mul2_d i (mem_allB7 i)) b (mem_allB35 b)
  | o p =>
    rcases mem_p21_parts p with hp | hp | hp
    · exact List.all_eq_true.mp (List.all_eq_true.mp grade_mul2_oA p hp) b (mem_allB35 b)
    · exact List.all_eq_true.mp (List.all_eq_true.mp grade_mul2_oB p hp) b (mem_allB35 b)
    · exact List.all_eq_true.mp (List.all_eq_true.mp grade_mul2_oC p hp) b (mem_allB35 b)

private theorem grade_leftOp2_s :
    (allB7.all fun a ↦ allB35.all fun w ↦
      combGradeOk (gxor (grade (.s a)) (grade w)) (leftOp2 (.s a) w)) = true := by decide

/-- Homogeneity of `leftOp2` with respect to the $\mathbb{F}_2^3$-grading `grade`. -/
theorem combGradeOk_leftOp2 (z w : B35) :
    combGradeOk (gxor (grade z) (grade w)) (leftOp2 z w) = true := by
  cases z with
  | s a =>
    exact List.all_eq_true.mp (List.all_eq_true.mp grade_leftOp2_s a (mem_allB7 a)) w (mem_allB35 w)
  | d a => exact combGradeOk_mul2 (.d a) w
  | o p => exact combGradeOk_mul2 (.o p) w

end StructurableAlgebra.SmirnovBasis
