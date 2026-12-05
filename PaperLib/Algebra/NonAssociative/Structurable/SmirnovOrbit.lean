module

public import PaperLib.Algebra.NonAssociative.Structurable.SmirnovBasis

/-!
# Signed Fano Orbit Reduction and Basis Verification for Smirnov's Algebra

Signed $\mathrm{PSL}_2(7)$ Fano automorphism action on the $35$-element basis `B35` of Smirnov's
octonion algebra $T(C) = H \oplus S$, reduction of all $35^3 = 42{,}875$ triples $(z, x, y)$ to
$431$ canonical orbit representatives, and continuation-passing kernel verification of the
$8$-scaled Allison structurable identity on all canonical quadruples.

## Main declarations

- `StructurableAlgebra.SmirnovBasis.genPerm`, `StructurableAlgebra.SmirnovBasis.genSign`,
  `StructurableAlgebra.SmirnovBasis.actSigned`, `StructurableAlgebra.SmirnovBasis.actSignedInv`,
  `StructurableAlgebra.SmirnovBasis.actUnsigned`, `StructurableAlgebra.SmirnovBasis.actWord`:
  signed and unsigned actions of the two $\mathrm{PSL}_2(7)$ generators on `B35`.
- `StructurableAlgebra.SmirnovBasis.mapComb`,
  `StructurableAlgebra.SmirnovBasis.evalCombZ_mapComb_mul2`: equivariance of the scaled basis
  product `mul2` under both signed Fano generators.
- `StructurableAlgebra.SmirnovBasis.Kont`, `StructurableAlgebra.SmirnovBasis.finishK`,
  `StructurableAlgebra.SmirnovBasis.addOneK`, `StructurableAlgebra.SmirnovBasis.addCombK`,
  `StructurableAlgebra.SmirnovBasis.checkQuad`: continuation-passing reducer testing vanishing of
  the $8$-scaled structurable identity on basis quadruples.
- `StructurableAlgebra.SmirnovBasis.IsCanonTriple`,
  `StructurableAlgebra.SmirnovBasis.checkQuad_of_isCanonTriple`,
  `StructurableAlgebra.SmirnovBasis.exists_word_canonTriple`: kernel verification on all $431$
  canonical orbit representatives and three-stage stabilizer reduction from `B35 × B35 × B35`.
-/

@[expose] public section

namespace StructurableAlgebra.SmirnovBasis

/-! ### 1. Signed Fano ($\mathrm{PSL}_2(7)$) generators and orbit reduction to $431$ triples -/

/-- Underlying permutation on `B7` of the two Fano generators (`true = gA`, `false = gB`). -/
def genPerm : Bool → B7 → B7
  | true, .e0 => .e1 | true, .e1 => .e3 | true, .e2 => .e6 | true, .e3 => .e2
  | true, .e4 => .e0 | true, .e5 => .e4 | true, .e6 => .e5
  | false, .e0 => .e1 | false, .e1 => .e4 | false, .e2 => .e5 | false, .e3 => .e6
  | false, .e4 => .e3 | false, .e5 => .e0 | false, .e6 => .e2

/-- Inverse permutation on `B7` of the two Fano generators (`true = gA⁻¹`, `false = gB⁻¹`). -/
def genPermInv : Bool → B7 → B7
  | true, .e1 => .e0 | true, .e3 => .e1 | true, .e6 => .e2 | true, .e2 => .e3
  | true, .e0 => .e4 | true, .e4 => .e5 | true, .e5 => .e6
  | false, .e1 => .e0 | false, .e4 => .e1 | false, .e5 => .e2 | false, .e6 => .e3
  | false, .e3 => .e4 | false, .e0 => .e5 | false, .e2 => .e6

/-- Sign factor on `B7` (`true = +1`, `false = -1`) making `genPerm g` an octonion automorphism. -/
def genSign : Bool → B7 → Bool
  | _, .e2 => false
  | _, .e6 => false
  | _, _ => true

@[simp] theorem genPermInv_genPerm (g : Bool) (a : B7) : genPermInv g (genPerm g a) = a := by
  revert g a; decide +kernel

@[simp] theorem genPerm_genPermInv (g : Bool) (a : B7) : genPerm g (genPermInv g a) = a := by
  revert g a; decide +kernel

/-- Signed action of Fano generator `g` (`true = gA`, `false = gB`) on `B35`. -/
def actSigned (g : Bool) : B35 → Bool × B35
  | .s a => (genSign g a, .s (genPerm g a))
  | .d a => (true, .d (genPerm g a))
  | .o p =>
      (bxnor (genSign g p.fst) (genSign g p.snd), .o (mkP21 (genPerm g p.fst) (genPerm g p.snd)))

/-- Inverse signed action of Fano generator `g` on `B35`. -/
def actSignedInv (g : Bool) : B35 → Bool × B35
  | .s a => (genSign g (genPermInv g a), .s (genPermInv g a))
  | .d a => (true, .d (genPermInv g a))
  | .o p =>
      let i := genPermInv g p.fst; let j := genPermInv g p.snd
      (bxnor (genSign g i) (genSign g j), .o (mkP21 i j))

/-- Unsigned action of Fano generator `g` on `B35`. -/
def actUnsigned (g : Bool) (b : B35) : B35 := (actSigned g b).2

@[simp] theorem actSigned_d (g : Bool) (a : B7) : actSigned g (.d a) = (true, .d (genPerm g a)) :=
  rfl

@[simp] theorem starSign_actUnsigned (g : Bool) (b : B35) :
    starSign (actUnsigned g b) = starSign b := by cases b <;> rfl

/-- Left inverse law for `actSignedInv g` and `actSigned g`. -/
theorem actSignedInv_actSigned (g : Bool) (b : B35) :
    let u := actSigned g b
    let v := actSignedInv g u.2
    (bxnor u.1 v.1, v.2) = (true, b) := by revert g b; decide +kernel

/-- Right inverse law for `actSigned g` and `actSignedInv g`. -/
theorem actSigned_actSignedInv (g : Bool) (b : B35) :
    let u := actSignedInv g b
    let v := actSigned g u.2
    (bxnor u.1 v.1, v.2) = (true, b) := by revert g b; decide +kernel

/-- Action of a signed basis map `f : B35 → Bool × B35` on an unboxed `Comb`. -/
def mapComb (f : B35 → Bool × B35) : Comb → Comb
  | .c0 => .c0
  | .c1 s1 m1 b1 =>
      let u1 := f b1; .c1 (bxnor s1 u1.1) m1 u1.2
  | .c2 s1 m1 b1 s2 m2 b2 =>
      let u1 := f b1; let u2 := f b2
      .c2 (bxnor s1 u1.1) m1 u1.2 (bxnor s2 u2.1) m2 u2.2
  | .c3 s1 m1 b1 s2 m2 b2 s3 m3 b3 =>
      let u1 := f b1; let u2 := f b2; let u3 := f b3
      .c3 (bxnor s1 u1.1) m1 u1.2 (bxnor s2 u2.1) m2 u2.2 (bxnor s3 u3.1) m3 u3.2

@[simp] theorem mapComb_c0 (f : B35 → Bool × B35) : mapComb f .c0 = .c0 := rfl

@[simp] theorem mapComb_c1 (f : B35 → Bool × B35) (s1 : Bool) (m1 : Nat) (b1 : B35) :
    mapComb f (.c1 s1 m1 b1) = .c1 (bxnor s1 (f b1).1) m1 (f b1).2 := rfl

@[simp] theorem mapComb_c2 (f : B35 → Bool × B35) (s1 : Bool) (m1 : Nat) (b1 : B35)
    (s2 : Bool) (m2 : Nat) (b2 : B35) :
    mapComb f (.c2 s1 m1 b1 s2 m2 b2) =
      .c2 (bxnor s1 (f b1).1) m1 (f b1).2 (bxnor s2 (f b2).1) m2 (f b2).2 := rfl

@[simp] theorem mapComb_c3 (f : B35 → Bool × B35) (s1 : Bool) (m1 : Nat) (b1 : B35)
    (s2 : Bool) (m2 : Nat) (b2 : B35) (s3 : Bool) (m3 : Nat) (b3 : B35) :
    mapComb f (.c3 s1 m1 b1 s2 m2 b2 s3 m3 b3) =
      .c3 (bxnor s1 (f b1).1) m1 (f b1).2 (bxnor s2 (f b2).1) m2 (f b2).2
        (bxnor s3 (f b3).1) m3 (f b3).2 := rfl


private theorem bxnor_iff {a b : Bool} : bxnor a b = true ↔ a = b := by
  cases a <;> cases b <;> decide

private def eqTerm (s1 : Bool) (m1 : Nat) (b1 : B35) (s2 : Bool) (m2 : Nat) (b2 : B35) : Bool :=
  band2 (bxnor s1 s2) (band2 (Nat.beq m1 m2) (b35Beq b1 b2))

private theorem eqTerm_iff {s1 : Bool} {m1 : Nat} {b1 : B35} {s2 : Bool} {m2 : Nat} {b2 : B35} :
    eqTerm s1 m1 b1 s2 m2 b2 = true ↔ s1 = s2 ∧ m1 = m2 ∧ b1 = b2 := by
  simp only [eqTerm, band2_eq, Bool.and_eq_true, bxnor_iff, Nat.beq_eq, b35Beq_iff]

private def scaleComb (s : Bool) : Comb → Comb
  | .c0 => .c0
  | .c1 s1 m1 b1 => .c1 (bxnor s s1) m1 b1
  | .c2 s1 m1 b1 s2 m2 b2 => .c2 (bxnor s s1) m1 b1 (bxnor s s2) m2 b2
  | .c3 s1 m1 b1 s2 m2 b2 s3 m3 b3 =>
      .c3 (bxnor s s1) m1 b1 (bxnor s s2) m2 b2 (bxnor s s3) m3 b3

private theorem evalCombZ_scaleComb (s : Bool) (c : Comb) :
    evalCombZ (scaleComb s c) = (evalCombZ c).zsmul (if s then 1 else -1) := by
  have ht (s1 : Bool) (m1 : Nat) (b1 : B35) :
      evalTermZ (bxnor s s1) m1 b1 = (evalTermZ s1 m1 b1).zsmul (if s then 1 else -1) := by
    cases s <;> cases s1 <;> ext p q <;> simp
  have hadd (x y : ModelZ) (k : ℤ) : (x.add y).zsmul k = (x.zsmul k).add (y.zsmul k) := by
    ext p q <;> simp [mul_add]
  have hzero (k : ℤ) : ModelZ.zero.zsmul k = ModelZ.zero := by ext p q <;> simp
  cases c <;> simp only [scaleComb, evalCombZ_c0, evalCombZ_c1, evalCombZ_c2, evalCombZ_c3,
    ht, hadd, hzero]

private def eqCombPerm : Comb → Comb → Bool
  | .c0, .c0 => true
  | .c1 s1 m1 b1, .c1 t1 n1 d1 => eqTerm s1 m1 b1 t1 n1 d1
  | .c2 s1 m1 b1 s2 m2 b2, .c2 t1 n1 d1 t2 n2 d2 =>
      (band2 (eqTerm s1 m1 b1 t1 n1 d1) (eqTerm s2 m2 b2 t2 n2 d2)) ||
      (band2 (eqTerm s1 m1 b1 t2 n2 d2) (eqTerm s2 m2 b2 t1 n1 d1))
  | .c3 s1 m1 b1 s2 m2 b2 s3 m3 b3, .c3 t1 n1 d1 t2 n2 d2 t3 n3 d3 =>
      band2 (eqTerm s1 m1 b1 t1 n1 d1)
        (band2 (eqTerm s2 m2 b2 t2 n2 d2) (eqTerm s3 m3 b3 t3 n3 d3))
  | _, _ => false

private theorem evalCombZ_eq_of_eqCombPerm {c1 c2 : Comb} (h : eqCombPerm c1 c2 = true) :
    evalCombZ c1 = evalCombZ c2 := by
  have hcomm (x y : ModelZ) : x.add y = y.add x := by ext p q <;> simp [add_comm]
  cases c1 <;> cases c2 <;> try cases h
  · rfl
  · obtain ⟨rfl, rfl, rfl⟩ := eqTerm_iff.mp h; rfl
  · simp only [eqCombPerm, band2_eq, Bool.or_eq_true, Bool.and_eq_true, eqTerm_iff] at h
    rcases h with ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩ | ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩
    · rfl
    · exact hcomm _ _
  · simp only [eqCombPerm, band2_eq, Bool.and_eq_true, eqTerm_iff] at h
    rcases h with ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩; rfl

private def eqActMul (g : Bool) (a b : B35) : Bool :=
  let ua := actSigned g a; let ub := actSigned g b
  eqCombPerm (mapComb (actSigned g) (mul2 a b)) (scaleComb (bxnor ua.1 ub.1) (mul2 ua.2 ub.2))

private theorem actMul_all :
    ([false, true].all fun g ↦ allB35.all fun a ↦ allB35.all fun b ↦ eqActMul g a b) = true :=
  by decide +kernel

/-- Both Fano generators preserve `mul2` in `ModelZ` up to the product of basis signs. -/
theorem evalCombZ_mapComb_mul2 (g : Bool) (a b : B35) :
    evalCombZ (mapComb (actSigned g) (mul2 a b)) =
      (evalCombZ (mul2 (actUnsigned g a) (actUnsigned g b))).zsmul
        (if bxnor (actSigned g a).1 (actSigned g b).1 then 1 else -1) := by
  have hg : g ∈ [false, true] := by cases g <;> simp
  have h := List.all_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp actMul_all g hg) a (mem_allB35 a)) b (mem_allB35 b)
  rw [← evalCombZ_scaleComb]; exact evalCombZ_eq_of_eqCombPerm h

/-- Unsigned action of a generator word `wd : List Bool` (`[]` = identity, `g :: wd` = `g ∘ wd`). -/
def actWord : List Bool → B35 → B35
  | [], b => b
  | g :: wd, b => actUnsigned g (actWord wd b)

@[simp] theorem actWord_nil (b : B35) : actWord [] b = b := rfl

@[simp] theorem actWord_cons (g : Bool) (wd : List Bool) (b : B35) :
    actWord (g :: wd) b = actUnsigned g (actWord wd b) := rfl

/-- Composition law `actWord (w₂ ++ w₁) b = actWord w₂ (actWord w₁ b)`. -/
theorem actWord_append (w₂ w₁ : List Bool) (b : B35) :
    actWord (w₂ ++ w₁) b = actWord w₂ (actWord w₁ b) := by
  induction w₂ with
  | nil => rfl
  | cons g w₂ ih => simp [ih]

/-! ### 2. Continuation-passing reducer `checkQuad` and verification on $431$ canonical triples -/

/-- Continuation receiving $14$ accumulated non-negative slot weights `(p0, n0, ..., p6, n6)`. -/
abbrev Kont :=
  Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool

/-- Terminal continuation checking `p_i = n_i` across all $7$ homogeneous slots. -/
def finishK : Kont := fun p0 n0 p1 n1 p2 n2 p3 n3 p4 n4 p5 n5 p6 n6 ↦
  band2 (Nat.beq p0 n0) (band2 (Nat.beq p1 n1) (band2 (Nat.beq p2 n2)
    (band2 (Nat.beq p3 n3) (band2 (Nat.beq p4 n4) (band2 (Nat.beq p5 n5) (Nat.beq p6 n6))))))

/-- Pointwise evaluation formula for `finishK`. -/
theorem finishK_apply (p0 n0 p1 n1 p2 n2 p3 n3 p4 n4 p5 n5 p6 n6 : Nat) :
    finishK p0 n0 p1 n1 p2 n2 p3 n3 p4 n4 p5 n5 p6 n6 =
      band2 (Nat.beq p0 n0) (band2 (Nat.beq p1 n1) (band2 (Nat.beq p2 n2)
        (band2 (Nat.beq p3 n3) (band2 (Nat.beq p4 n4) (band2 (Nat.beq p5 n5) (Nat.beq p6 n6)))))) :=
  rfl

/-- Strict single-term slot accumulation forcing GMP `Nat.add` before invoking continuation `k`. -/
def addOneK (sgn : Bool) (m : Nat) (b : B35) (k : Kont) : Kont :=
  fun p0 n0 p1 n1 p2 n2 p3 n3 p4 n4 p5 n5 p6 n6 ↦
    match bSlot b, sgn with
    | .e0, true =>
        match Nat.add p0 m with
        | 0 => k 0 n0 p1 n1 p2 n2 p3 n3 p4 n4 p5 n5 p6 n6
        | r + 1 => k (Nat.succ r) n0 p1 n1 p2 n2 p3 n3 p4 n4 p5 n5 p6 n6
    | .e0, false =>
        match Nat.add n0 m with
        | 0 => k p0 0 p1 n1 p2 n2 p3 n3 p4 n4 p5 n5 p6 n6
        | r + 1 => k p0 (Nat.succ r) p1 n1 p2 n2 p3 n3 p4 n4 p5 n5 p6 n6
    | .e1, true =>
        match Nat.add p1 m with
        | 0 => k p0 n0 0 n1 p2 n2 p3 n3 p4 n4 p5 n5 p6 n6
        | r + 1 => k p0 n0 (Nat.succ r) n1 p2 n2 p3 n3 p4 n4 p5 n5 p6 n6
    | .e1, false =>
        match Nat.add n1 m with
        | 0 => k p0 n0 p1 0 p2 n2 p3 n3 p4 n4 p5 n5 p6 n6
        | r + 1 => k p0 n0 p1 (Nat.succ r) p2 n2 p3 n3 p4 n4 p5 n5 p6 n6
    | .e2, true =>
        match Nat.add p2 m with
        | 0 => k p0 n0 p1 n1 0 n2 p3 n3 p4 n4 p5 n5 p6 n6
        | r + 1 => k p0 n0 p1 n1 (Nat.succ r) n2 p3 n3 p4 n4 p5 n5 p6 n6
    | .e2, false =>
        match Nat.add n2 m with
        | 0 => k p0 n0 p1 n1 p2 0 p3 n3 p4 n4 p5 n5 p6 n6
        | r + 1 => k p0 n0 p1 n1 p2 (Nat.succ r) p3 n3 p4 n4 p5 n5 p6 n6
    | .e3, true =>
        match Nat.add p3 m with
        | 0 => k p0 n0 p1 n1 p2 n2 0 n3 p4 n4 p5 n5 p6 n6
        | r + 1 => k p0 n0 p1 n1 p2 n2 (Nat.succ r) n3 p4 n4 p5 n5 p6 n6
    | .e3, false =>
        match Nat.add n3 m with
        | 0 => k p0 n0 p1 n1 p2 n2 p3 0 p4 n4 p5 n5 p6 n6
        | r + 1 => k p0 n0 p1 n1 p2 n2 p3 (Nat.succ r) p4 n4 p5 n5 p6 n6
    | .e4, true =>
        match Nat.add p4 m with
        | 0 => k p0 n0 p1 n1 p2 n2 p3 n3 0 n4 p5 n5 p6 n6
        | r + 1 => k p0 n0 p1 n1 p2 n2 p3 n3 (Nat.succ r) n4 p5 n5 p6 n6
    | .e4, false =>
        match Nat.add n4 m with
        | 0 => k p0 n0 p1 n1 p2 n2 p3 n3 p4 0 p5 n5 p6 n6
        | r + 1 => k p0 n0 p1 n1 p2 n2 p3 n3 p4 (Nat.succ r) p5 n5 p6 n6
    | .e5, true =>
        match Nat.add p5 m with
        | 0 => k p0 n0 p1 n1 p2 n2 p3 n3 p4 n4 0 n5 p6 n6
        | r + 1 => k p0 n0 p1 n1 p2 n2 p3 n3 p4 n4 (Nat.succ r) n5 p6 n6
    | .e5, false =>
        match Nat.add n5 m with
        | 0 => k p0 n0 p1 n1 p2 n2 p3 n3 p4 n4 p5 0 p6 n6
        | r + 1 => k p0 n0 p1 n1 p2 n2 p3 n3 p4 n4 p5 (Nat.succ r) p6 n6
    | .e6, true =>
        match Nat.add p6 m with
        | 0 => k p0 n0 p1 n1 p2 n2 p3 n3 p4 n4 p5 n5 0 n6
        | r + 1 => k p0 n0 p1 n1 p2 n2 p3 n3 p4 n4 p5 n5 (Nat.succ r) n6
    | .e6, false =>
        match Nat.add n6 m with
        | 0 => k p0 n0 p1 n1 p2 n2 p3 n3 p4 n4 p5 n5 p6 0
        | r + 1 => k p0 n0 p1 n1 p2 n2 p3 n3 p4 n4 p5 n5 p6 (Nat.succ r)

/-- Clean algebraic unfolding of `addOneK` in terms of `p_i + m` and `n_i + m`. -/
theorem addOneK_apply (sgn : Bool) (m : Nat) (b : B35) (k : Kont)
    (p0 n0 p1 n1 p2 n2 p3 n3 p4 n4 p5 n5 p6 n6 : Nat) :
    addOneK sgn m b k p0 n0 p1 n1 p2 n2 p3 n3 p4 n4 p5 n5 p6 n6 =
      match bSlot b, sgn with
      | .e0, true  => k (p0 + m) n0 p1 n1 p2 n2 p3 n3 p4 n4 p5 n5 p6 n6
      | .e0, false => k p0 (n0 + m) p1 n1 p2 n2 p3 n3 p4 n4 p5 n5 p6 n6
      | .e1, true  => k p0 n0 (p1 + m) n1 p2 n2 p3 n3 p4 n4 p5 n5 p6 n6
      | .e1, false => k p0 n0 p1 (n1 + m) p2 n2 p3 n3 p4 n4 p5 n5 p6 n6
      | .e2, true  => k p0 n0 p1 n1 (p2 + m) n2 p3 n3 p4 n4 p5 n5 p6 n6
      | .e2, false => k p0 n0 p1 n1 p2 (n2 + m) p3 n3 p4 n4 p5 n5 p6 n6
      | .e3, true  => k p0 n0 p1 n1 p2 n2 (p3 + m) n3 p4 n4 p5 n5 p6 n6
      | .e3, false => k p0 n0 p1 n1 p2 n2 p3 (n3 + m) p4 n4 p5 n5 p6 n6
      | .e4, true  => k p0 n0 p1 n1 p2 n2 p3 n3 (p4 + m) n4 p5 n5 p6 n6
      | .e4, false => k p0 n0 p1 n1 p2 n2 p3 n3 p4 (n4 + m) p5 n5 p6 n6
      | .e5, true  => k p0 n0 p1 n1 p2 n2 p3 n3 p4 n4 (p5 + m) n5 p6 n6
      | .e5, false => k p0 n0 p1 n1 p2 n2 p3 n3 p4 n4 p5 (n5 + m) p6 n6
      | .e6, true  => k p0 n0 p1 n1 p2 n2 p3 n3 p4 n4 p5 n5 (p6 + m) n6
      | .e6, false => k p0 n0 p1 n1 p2 n2 p3 n3 p4 n4 p5 n5 p6 (n6 + m) := by
  dsimp only [addOneK]
  cases bSlot b <;> cases sgn <;>
    (change (match _ + m with | 0 => _ | r + 1 => _) = _; generalize _ + m = u; cases u <;> rfl)

/-- Accumulates a scaled `Comb` into continuation `k`. -/
def addCombK (ps : Bool) (ms : Nat) (c : Comb) (k : Kont) : Kont :=
  match c with
  | .c0 => k
  | .c1 s1 m1 b1 => addOneK (bxnor ps s1) (Nat.mul ms m1) b1 k
  | .c2 s1 m1 b1 s2 m2 b2 =>
      addOneK (bxnor ps s1) (Nat.mul ms m1) b1 (addOneK (bxnor ps s2) (Nat.mul ms m2) b2 k)
  | .c3 s1 m1 b1 s2 m2 b2 s3 m3 b3 =>
      addOneK (bxnor ps s1) (Nat.mul ms m1) b1
        (addOneK (bxnor ps s2) (Nat.mul ms m2) b2
          (addOneK (bxnor ps s3) (Nat.mul ms m3) b3 k))

@[simp] theorem addCombK_c0 (ps : Bool) (ms : Nat) (k : Kont) : addCombK ps ms .c0 k = k := rfl

@[simp] theorem addCombK_c1 (ps : Bool) (ms : Nat) (s1 : Bool) (m1 : Nat) (b1 : B35) (k : Kont) :
    addCombK ps ms (.c1 s1 m1 b1) k = addOneK (bxnor ps s1) (ms * m1) b1 k := rfl

@[simp] theorem addCombK_c2 (ps : Bool) (ms : Nat) (s1 : Bool) (m1 : Nat) (b1 : B35)
    (s2 : Bool) (m2 : Nat) (b2 : B35) (k : Kont) :
    addCombK ps ms (.c2 s1 m1 b1 s2 m2 b2) k =
      addOneK (bxnor ps s1) (ms * m1) b1 (addOneK (bxnor ps s2) (ms * m2) b2 k) := rfl

@[simp] theorem addCombK_c3 (ps : Bool) (ms : Nat) (s1 : Bool) (m1 : Nat) (b1 : B35)
    (s2 : Bool) (m2 : Nat) (b2 : B35) (s3 : Bool) (m3 : Nat) (b3 : B35) (k : Kont) :
    addCombK ps ms (.c3 s1 m1 b1 s2 m2 b2 s3 m3 b3) k =
      addOneK (bxnor ps s1) (ms * m1) b1
        (addOneK (bxnor ps s2) (ms * m2) b2
          (addOneK (bxnor ps s3) (ms * m3) b3 k)) := rfl

/-- Accumulates `2 * (c * b)` into continuation `k`. -/
def addMulLeftK (ps : Bool) (ms : Nat) (c : Comb) (b : B35) (k : Kont) : Kont :=
  match c with
  | .c0 => k
  | .c1 s1 m1 a1 => addCombK (bxnor ps s1) (Nat.mul ms m1) (mul2 a1 b) k
  | .c2 s1 m1 a1 s2 m2 a2 =>
      addCombK (bxnor ps s1) (Nat.mul ms m1) (mul2 a1 b)
        (addCombK (bxnor ps s2) (Nat.mul ms m2) (mul2 a2 b) k)
  | .c3 s1 m1 a1 s2 m2 a2 s3 m3 a3 =>
      addCombK (bxnor ps s1) (Nat.mul ms m1) (mul2 a1 b)
        (addCombK (bxnor ps s2) (Nat.mul ms m2) (mul2 a2 b)
          (addCombK (bxnor ps s3) (Nat.mul ms m3) (mul2 a3 b) k))

@[simp] theorem addMulLeftK_c0 (ps : Bool) (ms : Nat) (b : B35) (k : Kont) :
    addMulLeftK ps ms .c0 b k = k := rfl

@[simp] theorem addMulLeftK_c1 (ps : Bool) (ms : Nat) (s1 : Bool) (m1 : Nat) (a1 b : B35)
    (k : Kont) :
    addMulLeftK ps ms (.c1 s1 m1 a1) b k = addCombK (bxnor ps s1) (ms * m1) (mul2 a1 b) k := rfl

@[simp] theorem addMulLeftK_c2 (ps : Bool) (ms : Nat) (s1 : Bool) (m1 : Nat) (a1 : B35)
    (s2 : Bool) (m2 : Nat) (a2 b : B35) (k : Kont) :
    addMulLeftK ps ms (.c2 s1 m1 a1 s2 m2 a2) b k =
      addCombK (bxnor ps s1) (ms * m1) (mul2 a1 b)
        (addCombK (bxnor ps s2) (ms * m2) (mul2 a2 b) k) := rfl

@[simp] theorem addMulLeftK_c3 (ps : Bool) (ms : Nat) (s1 : Bool) (m1 : Nat) (a1 : B35)
    (s2 : Bool) (m2 : Nat) (a2 : B35) (s3 : Bool) (m3 : Nat) (a3 b : B35) (k : Kont) :
    addMulLeftK ps ms (.c3 s1 m1 a1 s2 m2 a2 s3 m3 a3) b k =
      addCombK (bxnor ps s1) (ms * m1) (mul2 a1 b)
        (addCombK (bxnor ps s2) (ms * m2) (mul2 a2 b)
          (addCombK (bxnor ps s3) (ms * m3) (mul2 a3 b) k)) := rfl

/-- Accumulates `4 * T_z(a * b)` into continuation `k`. -/
def addLeftOfOneMulK (z : B35) (p0 : Bool) (m0 : Nat) (a b : B35) (k : Kont) : Kont :=
  match mul2 a b with
  | .c0 => k
  | .c1 u1 n1 d1 => addCombK (bxnor p0 u1) (Nat.mul m0 n1) (leftOp2 z d1) k
  | .c2 u1 n1 d1 u2 n2 d2 =>
      addCombK (bxnor p0 u1) (Nat.mul m0 n1) (leftOp2 z d1)
        (addCombK (bxnor p0 u2) (Nat.mul m0 n2) (leftOp2 z d2) k)
  | .c3 u1 n1 d1 u2 n2 d2 u3 n3 d3 =>
      addCombK (bxnor p0 u1) (Nat.mul m0 n1) (leftOp2 z d1)
        (addCombK (bxnor p0 u2) (Nat.mul m0 n2) (leftOp2 z d2)
          (addCombK (bxnor p0 u3) (Nat.mul m0 n3) (leftOp2 z d3) k))

/-- Definitional unfolding of `addLeftOfOneMulK`. -/
theorem addLeftOfOneMulK_def (z : B35) (p0 : Bool) (m0 : Nat) (a b : B35) (k : Kont) :
    addLeftOfOneMulK z p0 m0 a b k =
      match mul2 a b with
      | .c0 => k
      | .c1 u1 n1 d1 => addCombK (bxnor p0 u1) (m0 * n1) (leftOp2 z d1) k
      | .c2 u1 n1 d1 u2 n2 d2 =>
          addCombK (bxnor p0 u1) (m0 * n1) (leftOp2 z d1)
            (addCombK (bxnor p0 u2) (m0 * n2) (leftOp2 z d2) k)
      | .c3 u1 n1 d1 u2 n2 d2 u3 n3 d3 =>
          addCombK (bxnor p0 u1) (m0 * n1) (leftOp2 z d1)
            (addCombK (bxnor p0 u2) (m0 * n2) (leftOp2 z d2)
              (addCombK (bxnor p0 u3) (m0 * n3) (leftOp2 z d3) k)) := rfl

/-- Accumulates `4 * T_z(c * b)` into continuation `k`. -/
def addLeftOfMulLeftK (z : B35) (ps : Bool) (ms : Nat) (c : Comb) (b : B35) (k : Kont) : Kont :=
  match c with
  | .c0 => k
  | .c1 s1 m1 a1 => addLeftOfOneMulK z (bxnor ps s1) (Nat.mul ms m1) a1 b k
  | .c2 s1 m1 a1 s2 m2 a2 =>
      addLeftOfOneMulK z (bxnor ps s1) (Nat.mul ms m1) a1 b
        (addLeftOfOneMulK z (bxnor ps s2) (Nat.mul ms m2) a2 b k)
  | .c3 s1 m1 a1 s2 m2 a2 s3 m3 a3 =>
      addLeftOfOneMulK z (bxnor ps s1) (Nat.mul ms m1) a1 b
        (addLeftOfOneMulK z (bxnor ps s2) (Nat.mul ms m2) a2 b
          (addLeftOfOneMulK z (bxnor ps s3) (Nat.mul ms m3) a3 b k))

@[simp] theorem addLeftOfMulLeftK_c0 (z : B35) (ps : Bool) (ms : Nat) (b : B35) (k : Kont) :
    addLeftOfMulLeftK z ps ms .c0 b k = k := rfl

@[simp] theorem addLeftOfMulLeftK_c1 (z : B35) (ps : Bool) (ms : Nat) (s1 : Bool) (m1 : Nat)
    (a1 b : B35) (k : Kont) :
    addLeftOfMulLeftK z ps ms (.c1 s1 m1 a1) b k =
      addLeftOfOneMulK z (bxnor ps s1) (ms * m1) a1 b k := rfl

@[simp] theorem addLeftOfMulLeftK_c2 (z : B35) (ps : Bool) (ms : Nat) (s1 : Bool) (m1 : Nat)
    (a1 : B35) (s2 : Bool) (m2 : Nat) (a2 b : B35) (k : Kont) :
    addLeftOfMulLeftK z ps ms (.c2 s1 m1 a1 s2 m2 a2) b k =
      addLeftOfOneMulK z (bxnor ps s1) (ms * m1) a1 b
        (addLeftOfOneMulK z (bxnor ps s2) (ms * m2) a2 b k) := rfl

@[simp] theorem addLeftOfMulLeftK_c3 (z : B35) (ps : Bool) (ms : Nat) (s1 : Bool) (m1 : Nat)
    (a1 : B35) (s2 : Bool) (m2 : Nat) (a2 : B35) (s3 : Bool) (m3 : Nat) (a3 b : B35) (k : Kont) :
    addLeftOfMulLeftK z ps ms (.c3 s1 m1 a1 s2 m2 a2 s3 m3 a3) b k =
      addLeftOfOneMulK z (bxnor ps s1) (ms * m1) a1 b
        (addLeftOfOneMulK z (bxnor ps s2) (ms * m2) a2 b
          (addLeftOfOneMulK z (bxnor ps s3) (ms * m3) a3 b k)) := rfl

/-- Accumulates `4 * V_{x, y}(w)` (with `xy = mul2 x y`) into continuation `k`. -/
def addTripleWK (xy : Comb) (x y : B35) (sx_neg sy : Bool) (ps : Bool) (ms : Nat) (w : B35)
    (k : Kont) : Kont :=
  let s_sy := bxnor ps sy; let s_sx := bxnor ps sx_neg
  addMulLeftK s_sy ms xy w
    (addMulLeftK s_sy ms (mul2 w y) x
      (addMulLeftK s_sx ms (mul2 w x) y k))

/-- Definitional unfolding of `addTripleWK`. -/
theorem addTripleWK_def (xy : Comb) (x y : B35) (sx_neg sy ps : Bool) (ms : Nat) (w : B35)
    (k : Kont) :
    addTripleWK xy x y sx_neg sy ps ms w k =
      addMulLeftK (bxnor ps sy) ms xy w
        (addMulLeftK (bxnor ps sy) ms (mul2 w y) x
          (addMulLeftK (bxnor ps sx_neg) ms (mul2 w x) y k)) := rfl

/-- Accumulates `-4 * V_{x, y}(c)` into continuation `k`. -/
def addTripleWCombK (xy : Comb) (x y : B35) (sx_neg sy : Bool) (c : Comb) (k : Kont) : Kont :=
  match c with
  | .c0 => k
  | .c1 s1 m1 w1 => addTripleWK xy x y sx_neg sy (bnot2 s1) m1 w1 k
  | .c2 s1 m1 w1 s2 m2 w2 =>
      addTripleWK xy x y sx_neg sy (bnot2 s1) m1 w1
        (addTripleWK xy x y sx_neg sy (bnot2 s2) m2 w2 k)
  | .c3 s1 m1 w1 s2 m2 w2 s3 m3 w3 =>
      addTripleWK xy x y sx_neg sy (bnot2 s1) m1 w1
        (addTripleWK xy x y sx_neg sy (bnot2 s2) m2 w2
          (addTripleWK xy x y sx_neg sy (bnot2 s3) m3 w3 k))

@[simp] theorem addTripleWCombK_c0 (xy : Comb) (x y : B35) (sx_neg sy : Bool) (k : Kont) :
    addTripleWCombK xy x y sx_neg sy .c0 k = k := rfl

@[simp] theorem addTripleWCombK_c1 (xy : Comb) (x y : B35) (sx_neg sy s1 : Bool) (m1 : Nat)
    (w1 : B35) (k : Kont) :
    addTripleWCombK xy x y sx_neg sy (.c1 s1 m1 w1) k =
      addTripleWK xy x y sx_neg sy (bnot2 s1) m1 w1 k := rfl

@[simp] theorem addTripleWCombK_c2 (xy : Comb) (x y : B35) (sx_neg sy s1 : Bool) (m1 : Nat)
    (w1 : B35) (s2 : Bool) (m2 : Nat) (w2 : B35) (k : Kont) :
    addTripleWCombK xy x y sx_neg sy (.c2 s1 m1 w1 s2 m2 w2) k =
      addTripleWK xy x y sx_neg sy (bnot2 s1) m1 w1
        (addTripleWK xy x y sx_neg sy (bnot2 s2) m2 w2 k) := rfl

@[simp] theorem addTripleWCombK_c3 (xy : Comb) (x y : B35) (sx_neg sy s1 : Bool) (m1 : Nat)
    (w1 : B35) (s2 : Bool) (m2 : Nat) (w2 : B35) (s3 : Bool) (m3 : Nat) (w3 : B35) (k : Kont) :
    addTripleWCombK xy x y sx_neg sy (.c3 s1 m1 w1 s2 m2 w2 s3 m3 w3) k =
      addTripleWK xy x y sx_neg sy (bnot2 s1) m1 w1
        (addTripleWK xy x y sx_neg sy (bnot2 s2) m2 w2
          (addTripleWK xy x y sx_neg sy (bnot2 s3) m3 w3 k)) := rfl

/-- Accumulates `-4 * V_{x_1, y}(w)` for a single signed term `(px, mx, x_1)`. -/
def addTripleX1K (y w : B35) (sy : Bool) (wy : Comb) (px : Bool) (mx : Nat) (x : B35)
    (k : Kont) : Kont :=
  let np := bnot2 px
  let s_sy := bxnor np sy
  let s_sx := bxnor np (bnot2 (starSign x))
  addMulLeftK s_sy mx (mul2 x y) w
    (addMulLeftK s_sy mx wy x
      (addMulLeftK s_sx mx (mul2 w x) y k))

/-- Definitional unfolding of `addTripleX1K`. -/
theorem addTripleX1K_def (y w : B35) (sy : Bool) (wy : Comb) (px : Bool) (mx : Nat) (x : B35)
    (k : Kont) :
    addTripleX1K y w sy wy px mx x k =
      addMulLeftK (bxnor (bnot2 px) sy) mx (mul2 x y) w
        (addMulLeftK (bxnor (bnot2 px) sy) mx wy x
          (addMulLeftK (bxnor (bnot2 px) (bnot2 (starSign x))) mx (mul2 w x) y k)) := rfl

/-- Accumulates `-4 * V_{c, y}(w)` into continuation `k`. -/
def addTripleXCombK (y w : B35) (sy : Bool) (wy c : Comb) (k : Kont) : Kont :=
  match c with
  | .c0 => k
  | .c1 s1 m1 x1 => addTripleX1K y w sy wy s1 m1 x1 k
  | .c2 s1 m1 x1 s2 m2 x2 =>
      addTripleX1K y w sy wy s1 m1 x1 (addTripleX1K y w sy wy s2 m2 x2 k)
  | .c3 s1 m1 x1 s2 m2 x2 s3 m3 x3 =>
      addTripleX1K y w sy wy s1 m1 x1
        (addTripleX1K y w sy wy s2 m2 x2 (addTripleX1K y w sy wy s3 m3 x3 k))

@[simp] theorem addTripleXCombK_c0 (y w : B35) (sy : Bool) (wy : Comb) (k : Kont) :
    addTripleXCombK y w sy wy .c0 k = k := rfl

@[simp] theorem addTripleXCombK_c1 (y w : B35) (sy : Bool) (wy : Comb) (s1 : Bool) (m1 : Nat)
    (x1 : B35) (k : Kont) :
    addTripleXCombK y w sy wy (.c1 s1 m1 x1) k = addTripleX1K y w sy wy s1 m1 x1 k := rfl

@[simp] theorem addTripleXCombK_c2 (y w : B35) (sy : Bool) (wy : Comb) (s1 : Bool) (m1 : Nat)
    (x1 : B35) (s2 : Bool) (m2 : Nat) (x2 : B35) (k : Kont) :
    addTripleXCombK y w sy wy (.c2 s1 m1 x1 s2 m2 x2) k =
      addTripleX1K y w sy wy s1 m1 x1 (addTripleX1K y w sy wy s2 m2 x2 k) := rfl

@[simp] theorem addTripleXCombK_c3 (y w : B35) (sy : Bool) (wy : Comb) (s1 : Bool) (m1 : Nat)
    (x1 : B35) (s2 : Bool) (m2 : Nat) (x2 : B35) (s3 : Bool) (m3 : Nat) (x3 : B35) (k : Kont) :
    addTripleXCombK y w sy wy (.c3 s1 m1 x1 s2 m2 x2 s3 m3 x3) k =
      addTripleX1K y w sy wy s1 m1 x1
        (addTripleX1K y w sy wy s2 m2 x2 (addTripleX1K y w sy wy s3 m3 x3 k)) := rfl

/-- Accumulates `4 * starSign(z) * V_{x, y_1}(w)` for a single signed term `(py, my, y_1)`. -/
def addTripleY1K (sz : Bool) (x w : B35) (sx_neg : Bool) (wx : Comb) (py : Bool) (my : Nat)
    (y : B35) (k : Kont) : Kont :=
  let p := bxnor sz py
  let s_sy := bxnor p (starSign y)
  let s_sx := bxnor p sx_neg
  addMulLeftK s_sy my (mul2 x y) w
    (addMulLeftK s_sy my (mul2 w y) x
      (addMulLeftK s_sx my wx y k))

/-- Definitional unfolding of `addTripleY1K`. -/
theorem addTripleY1K_def (sz : Bool) (x w : B35) (sx_neg : Bool) (wx : Comb) (py : Bool) (my : Nat)
    (y : B35) (k : Kont) :
    addTripleY1K sz x w sx_neg wx py my y k =
      addMulLeftK (bxnor (bxnor sz py) (starSign y)) my (mul2 x y) w
        (addMulLeftK (bxnor (bxnor sz py) (starSign y)) my (mul2 w y) x
          (addMulLeftK (bxnor (bxnor sz py) sx_neg) my wx y k)) := rfl

/-- Accumulates `4 * starSign(z) * V_{x, c}(w)` into continuation `k`. -/
def addTripleYCombK (sz : Bool) (x w : B35) (sx_neg : Bool) (wx c : Comb) (k : Kont) : Kont :=
  match c with
  | .c0 => k
  | .c1 s1 m1 y1 => addTripleY1K sz x w sx_neg wx s1 m1 y1 k
  | .c2 s1 m1 y1 s2 m2 y2 =>
      addTripleY1K sz x w sx_neg wx s1 m1 y1 (addTripleY1K sz x w sx_neg wx s2 m2 y2 k)
  | .c3 s1 m1 y1 s2 m2 y2 s3 m3 y3 =>
      addTripleY1K sz x w sx_neg wx s1 m1 y1
        (addTripleY1K sz x w sx_neg wx s2 m2 y2 (addTripleY1K sz x w sx_neg wx s3 m3 y3 k))

@[simp] theorem addTripleYCombK_c0 (sz : Bool) (x w : B35) (sx_neg : Bool) (wx : Comb) (k : Kont) :
    addTripleYCombK sz x w sx_neg wx .c0 k = k := rfl

@[simp] theorem addTripleYCombK_c1 (sz : Bool) (x w : B35) (sx_neg : Bool) (wx : Comb) (s1 : Bool)
    (m1 : Nat) (y1 : B35) (k : Kont) :
    addTripleYCombK sz x w sx_neg wx (.c1 s1 m1 y1) k = addTripleY1K sz x w sx_neg wx s1 m1 y1 k :=
  rfl

@[simp] theorem addTripleYCombK_c2 (sz : Bool) (x w : B35) (sx_neg : Bool) (wx : Comb) (s1 : Bool)
    (m1 : Nat) (y1 : B35) (s2 : Bool) (m2 : Nat) (y2 : B35) (k : Kont) :
    addTripleYCombK sz x w sx_neg wx (.c2 s1 m1 y1 s2 m2 y2) k =
      addTripleY1K sz x w sx_neg wx s1 m1 y1 (addTripleY1K sz x w sx_neg wx s2 m2 y2 k) := rfl

@[simp] theorem addTripleYCombK_c3 (sz : Bool) (x w : B35) (sx_neg : Bool) (wx : Comb) (s1 : Bool)
    (m1 : Nat) (y1 : B35) (s2 : Bool) (m2 : Nat) (y2 : B35) (s3 : Bool) (m3 : Nat) (y3 : B35)
    (k : Kont) :
    addTripleYCombK sz x w sx_neg wx (.c3 s1 m1 y1 s2 m2 y2 s3 m3 y3) k =
      addTripleY1K sz x w sx_neg wx s1 m1 y1
        (addTripleY1K sz x w sx_neg wx s2 m2 y2 (addTripleY1K sz x w sx_neg wx s3 m3 y3 k)) := rfl

/-- Boolean test verifying vanishing of $8([T_z, V_{x, y}](w) - V_{T_z(x), y}(w) +
V_{x, T_{\bar z}(y)}(w))$ on basis elements `(z, x, y, w)`. -/
def checkQuad (z x y : B35) (sz sx_neg sy : Bool) (xy zx zy : Comb) (w : B35) : Bool :=
  let wy := mul2 w y
  let wx := mul2 w x
  addLeftOfMulLeftK z sy 1 xy w
    (addLeftOfMulLeftK z sy 1 wy x
      (addLeftOfMulLeftK z sx_neg 1 wx y
        (addTripleWCombK xy x y sx_neg sy (leftOp2 z w)
          (addTripleXCombK y w sy wy zx
            (addTripleYCombK sz x w sx_neg wx zy finishK)))))
    0 0 0 0 0 0 0 0 0 0 0 0 0 0

/-- Definitional unfolding of `checkQuad`. -/
theorem checkQuad_def (z x y : B35) (sz sx_neg sy : Bool) (xy zx zy : Comb) (w : B35) :
    checkQuad z x y sz sx_neg sy xy zx zy w =
      addLeftOfMulLeftK z sy 1 xy w
        (addLeftOfMulLeftK z sy 1 (mul2 w y) x
          (addLeftOfMulLeftK z sx_neg 1 (mul2 w x) y
            (addTripleWCombK xy x y sx_neg sy (leftOp2 z w)
              (addTripleXCombK y w sy (mul2 w y) zx
                (addTripleYCombK sz x w sx_neg (mul2 w x) zy finishK)))))
        0 0 0 0 0 0 0 0 0 0 0 0 0 0 := rfl

end StructurableAlgebra.SmirnovBasis
end

public section
namespace StructurableAlgebra.SmirnovBasis

private def baseB : Nat := 0x100000

private def powB2 : Nat := 0x10000000000

private def powB3 : Nat := 0x1000000000000000

private def powB4 : Nat := 0x100000000000000000000

private def powB5 : Nat := 0x10000000000000000000000000

private def powB6 : Nat := 0x1000000000000000000000000000000

private def powB7 : Nat := 0x100000000000000000000000000000000000

private def powB8 : Nat := 0x10000000000000000000000000000000000000000

private def powB9 : Nat := 0x1000000000000000000000000000000000000000000000

private def powB10 : Nat := 0x100000000000000000000000000000000000000000000000000

private def powB11 : Nat := 0x10000000000000000000000000000000000000000000000000000000

private def powB12 : Nat := 0x1000000000000000000000000000000000000000000000000000000000000

private def powB13 : Nat := 0x100000000000000000000000000000000000000000000000000000000000000000

private def powB14 : Nat :=
  0x10000000000000000000000000000000000000000000000000000000000000000000000

private def powB15 : Nat :=
  0x1000000000000000000000000000000000000000000000000000000000000000000000000000


private def u0t : Nat := 0x10000000000000000000000000000000000000000000000000000000000000000000001

private def u0f : Nat := 0x10000000000000000000000000000000000000000000000000000000000000000100000

private def u1t : Nat := 0x10000000000000000000000000000000000000000000000000000000000010000000000

private def u1f : Nat := 0x10000000000000000000000000000000000000000000000000000001000000000000000

private def u2t : Nat := 0x10000000000000000000000000000000000000000000000000100000000000000000000

private def u2f : Nat := 0x10000000000000000000000000000000000000000000010000000000000000000000000

private def u3t : Nat := 0x10000000000000000000000000000000000000001000000000000000000000000000000

private def u3f : Nat := 0x10000000000000000000000000000000000100000000000000000000000000000000000

private def u4t : Nat := 0x10000000000000000000000000000010000000000000000000000000000000000000000

private def u4f : Nat := 0x10000000000000000000000001000000000000000000000000000000000000000000000

private def u5t : Nat := 0x10000000000000000000100000000000000000000000000000000000000000000000000

private def u5f : Nat := 0x10000000000000010000000000000000000000000000000000000000000000000000000

private def u6t : Nat := 0x10000000001000000000000000000000000000000000000000000000000000000000000

private def u6f : Nat := 0x10000100000000000000000000000000000000000000000000000000000000000000000

private def slotUnit : B7 → Bool → Nat
  | .e0, true => u0t | .e0, false => u0f | .e1, true => u1t | .e1, false => u1f
  | .e2, true => u2t | .e2, false => u2f | .e3, true => u3t | .e3, false => u3f
  | .e4, true => u4t | .e4, false => u4f | .e5, true => u5t | .e5, false => u5f
  | .e6, true => u6t | .e6, false => u6f

private def powSlot : B7 → Bool → Nat
  | .e0, true => 1 | .e0, false => baseB | .e1, true => powB2 | .e1, false => powB3
  | .e2, true => powB4 | .e2, false => powB5 | .e3, true => powB6 | .e3, false => powB7
  | .e4, true => powB8 | .e4, false => powB9 | .e5, true => powB10 | .e5, false => powB11
  | .e6, true => powB12 | .e6, false => powB13

private theorem powSlot_add (s : B7) (sgn : Bool) : powSlot s sgn + powB14 = slotUnit s sgn := by
  cases s <;> cases sgn <;> rfl

private def horner15 (p0 n0 p1 n1 p2 n2 p3 n3 p4 n4 p5 n5 p6 n6 tot : Nat) : Nat :=
  p0 + baseB * (n0 + baseB * (p1 + baseB * (n1 + baseB * (p2 + baseB * (n2 +
  baseB * (p3 + baseB * (n3 + baseB * (p4 + baseB * (n4 + baseB * (p5 + baseB * (n5 +
  baseB * (p6 + baseB * (n6 + baseB * tot)))))))))))))

private def flat15 (p0 n0 p1 n1 p2 n2 p3 n3 p4 n4 p5 n5 p6 n6 tot : Nat) : Nat :=
  p0 + baseB * n0 + powB2 * p1 + powB3 * n1 + powB4 * p2 + powB5 * n2 +
    powB6 * p3 + powB7 * n3 + powB8 * p4 + powB9 * n4 + powB10 * p5 + powB11 * n5 +
    powB12 * p6 + powB13 * n6 + powB14 * tot

private theorem fold_horner {P Q : Nat} (h : P * baseB = Q) (a b r : Nat) :
    a + P * b + Q * r = a + P * (b + baseB * r) := by
  rw [← h, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]

private theorem flat15_eq_horner15 (p0 n0 p1 n1 p2 n2 p3 n3 p4 n4 p5 n5 p6 n6 tot : Nat) :
    flat15 p0 n0 p1 n1 p2 n2 p3 n3 p4 n4 p5 n5 p6 n6 tot =
      horner15 p0 n0 p1 n1 p2 n2 p3 n3 p4 n4 p5 n5 p6 n6 tot := by
  dsimp only [flat15, horner15]
  rw [fold_horner (Q := powB14) rfl, fold_horner (Q := powB13) rfl,
    fold_horner (Q := powB12) rfl, fold_horner (Q := powB11) rfl,
    fold_horner (Q := powB10) rfl, fold_horner (Q := powB9) rfl,
    fold_horner (Q := powB8) rfl, fold_horner (Q := powB7) rfl,
    fold_horner (Q := powB6) rfl, fold_horner (Q := powB5) rfl,
    fold_horner (Q := powB4) rfl, fold_horner (Q := powB3) rfl,
    fold_horner (Q := powB2) rfl]

private theorem baseB_pos : 0 < baseB := by decide

private theorem powB15_eq :
    powB15 = baseB * (baseB * (baseB * (baseB * (baseB * (baseB * (baseB * (baseB *
      (baseB * (baseB * (baseB * (baseB * (baseB * (baseB * baseB))))))))))))) := rfl

private theorem lt_of_horner_lt {a r K : Nat} (h : a + baseB * r < baseB * K) : r < K := by
  by_contra hge
  exact Nat.not_le_of_gt h (Nat.le_trans (Nat.mul_le_mul_left baseB (Nat.not_lt.mp hge))
    (Nat.le_add_left _ _))

private theorem horner_mod {a r : Nat} (ha : a < baseB) : (a + baseB * r) % baseB = a := by
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]

private theorem horner_div {a r : Nat} (ha : a < baseB) : (a + baseB * r) / baseB = r := by
  rw [Nat.add_mul_div_left _ _ baseB_pos, Nat.div_eq_of_lt ha, Nat.zero_add]

private def checkPairs : Nat → Nat → Bool
  | 0, _ => true
  | k + 1, v =>
    let v1 := Nat.div v baseB
    band2 (Nat.beq (Nat.mod v baseB) (Nat.mod v1 baseB)) (checkPairs k (Nat.div v1 baseB))

private theorem checkPairs_step {k p n r : Nat} (hp : p < baseB) (hn : n < baseB)
    (h : checkPairs (k + 1) (p + baseB * (n + baseB * r)) = true) :
    Nat.beq p n = true ∧ checkPairs k r = true := by
  dsimp only [checkPairs] at h
  change band2 (Nat.beq (_ % _) ((_ / _) % _)) (checkPairs k ((_ / _) / _)) = true at h
  rw [horner_mod hp, horner_div hp, horner_mod hn, horner_div hn,
    band2_eq, Bool.and_eq_true] at h
  exact h

private def finishPacked (v : Nat) : Bool :=
  band2 (Nat.blt v powB15) (checkPairs 7 v)

private def Tracks (W : Nat) (k : Kont) : Prop :=
  ∀ p0 n0 p1 n1 p2 n2 p3 n3 p4 n4 p5 n5 p6 n6 tot : Nat,
    p0 ≤ tot → n0 ≤ tot → p1 ≤ tot → n1 ≤ tot → p2 ≤ tot → n2 ≤ tot → p3 ≤ tot → n3 ≤ tot →
    p4 ≤ tot → n4 ≤ tot → p5 ≤ tot → n5 ≤ tot → p6 ≤ tot → n6 ≤ tot →
    finishPacked (horner15 p0 n0 p1 n1 p2 n2 p3 n3 p4 n4 p5 n5 p6 n6 tot + W) = true →
    k p0 n0 p1 n1 p2 n2 p3 n3 p4 n4 p5 n5 p6 n6 = true

private theorem tracks_zero {W : Nat} {k : Kont} (hk : Tracks W k) : Tracks (Nat.add 0 W) k := by
  simpa only [Nat.add_eq, Nat.zero_add] using hk

private theorem tracks_assoc {W1 W2 W3 : Nat} {k : Kont}
    (h : Tracks (Nat.add W1 (Nat.add W2 W3)) k) : Tracks (Nat.add (Nat.add W1 W2) W3) k := by
  simpa only [Nat.add_eq, Nat.add_assoc] using h

private theorem tracks_finishK : Tracks 0 finishK := by
  intro p0 n0 p1 n1 p2 n2 p3 n3 p4 n4 p5 n5 p6 n6 tot
    hp0 hn0 hp1 hn1 hp2 hn2 hp3 hn3 hp4 hn4 hp5 hn5 hp6 hn6 h
  rw [Nat.add_zero] at h; dsimp only [finishPacked] at h
  rw [band2_eq, Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨hlt, hpairs⟩ := h; dsimp only [horner15] at hlt hpairs; rw [powB15_eq] at hlt
  have hlt := lt_of_horner_lt (lt_of_horner_lt (lt_of_horner_lt (lt_of_horner_lt hlt)))
  have hlt := lt_of_horner_lt (lt_of_horner_lt (lt_of_horner_lt (lt_of_horner_lt hlt)))
  have hlt := lt_of_horner_lt (lt_of_horner_lt (lt_of_horner_lt (lt_of_horner_lt hlt)))
  have hlt := lt_of_horner_lt (lt_of_horner_lt hlt)
  have ltB {c : Nat} (hc : c ≤ tot) : c < baseB := Nat.lt_of_le_of_lt hc hlt
  obtain ⟨e0, hpairs⟩ := checkPairs_step (ltB hp0) (ltB hn0) hpairs
  obtain ⟨e1, hpairs⟩ := checkPairs_step (ltB hp1) (ltB hn1) hpairs
  obtain ⟨e2, hpairs⟩ := checkPairs_step (ltB hp2) (ltB hn2) hpairs
  obtain ⟨e3, hpairs⟩ := checkPairs_step (ltB hp3) (ltB hn3) hpairs
  obtain ⟨e4, hpairs⟩ := checkPairs_step (ltB hp4) (ltB hn4) hpairs
  obtain ⟨e5, hpairs⟩ := checkPairs_step (ltB hp5) (ltB hn5) hpairs
  obtain ⟨e6, _⟩ := checkPairs_step (ltB hp6) (ltB hn6) hpairs
  rw [finishK_apply]
  simp only [band2_eq, Bool.and_eq_true, e0, e1, e2, e3, e4, e5, e6, and_self]

private def wAddOne (sgn : Bool) (m : Nat) (b : B35) : Nat :=
  Nat.mul (slotUnit (bSlot b) sgn) m

private theorem finishPacked_congr {u v W : Nat} (huv : u = v)
    (h : finishPacked (v + W) = true) : finishPacked (u + W) = true := huv ▸ h


noncomputable section

private def slotB7T (a : B7) : Nat := @B7.rec (fun _ ↦ Nat) u0t u1t u2t u3t u4t u5t u6t a

private def slotB7F (a : B7) : Nat := @B7.rec (fun _ ↦ Nat) u0f u1f u2f u3f u4f u5f u6f a

private def slotP21T (p : P21) : Nat :=
  @P21.rec (fun _ ↦ Nat) u0t u0t u0t u0t u0t u0t u1t u1t u1t u1t u1t
    u2t u2t u2t u2t u3t u3t u3t u4t u4t u5t p

private def slotP21F (p : P21) : Nat :=
  @P21.rec (fun _ ↦ Nat) u0f u0f u0f u0f u0f u0f u1f u1f u1f u1f u1f
    u2f u2f u2f u2f u3f u3f u3f u4f u4f u5f p

private def bnotR (a : Bool) : Bool := @Bool.rec (fun _ ↦ Bool) true false a

private def bxnorR (a b : Bool) : Bool :=
  @Bool.rec (fun _ ↦ Bool) (@Bool.rec (fun _ ↦ Bool) true false b) b a

private def starSignR (b : B35) : Bool :=
  @B35.rec (fun _ ↦ Bool) (fun _ ↦ false) (fun _ ↦ true) (fun _ ↦ true) b

private def wAddOneR (sgn : Bool) (m : Nat) (b : B35) : Nat :=
  Nat.mul (@Bool.rec (fun _ ↦ Nat) (@B35.rec (fun _ ↦ Nat) slotB7F slotB7F slotP21F b)
    (@B35.rec (fun _ ↦ Nat) slotB7T slotB7T slotP21T b) sgn) m

private def wAddComb (ps : Bool) (ms : Nat) (c : Comb) : Nat :=
  @Comb.rec (fun _ ↦ Nat) 0 (fun s1 m1 b1 ↦ wAddOneR (bxnorR ps s1) (Nat.mul ms m1) b1)
    (fun s1 m1 b1 s2 m2 b2 ↦ Nat.add (wAddOneR (bxnorR ps s1) (Nat.mul ms m1) b1)
      (wAddOneR (bxnorR ps s2) (Nat.mul ms m2) b2))
    (fun s1 m1 b1 s2 m2 b2 s3 m3 b3 ↦ Nat.add (wAddOneR (bxnorR ps s1) (Nat.mul ms m1) b1)
      (Nat.add (wAddOneR (bxnorR ps s2) (Nat.mul ms m2) b2)
        (wAddOneR (bxnorR ps s3) (Nat.mul ms m3) b3))) c

private def wAddMulLeft (ps : Bool) (ms : Nat) (c : Comb) (b : B35) : Nat :=
  @Comb.rec (fun _ ↦ Nat) 0 (fun s1 m1 a1 ↦ wAddComb (bxnorR ps s1) (Nat.mul ms m1) (mul2 a1 b))
    (fun s1 m1 a1 s2 m2 a2 ↦ Nat.add (wAddComb (bxnorR ps s1) (Nat.mul ms m1) (mul2 a1 b))
      (wAddComb (bxnorR ps s2) (Nat.mul ms m2) (mul2 a2 b)))
    (fun s1 m1 a1 s2 m2 a2 s3 m3 a3 ↦ Nat.add (wAddComb (bxnorR ps s1) (Nat.mul ms m1) (mul2 a1 b))
      (Nat.add (wAddComb (bxnorR ps s2) (Nat.mul ms m2) (mul2 a2 b))
        (wAddComb (bxnorR ps s3) (Nat.mul ms m3) (mul2 a3 b)))) c

private def wAddLeftOfOneMul (z : B35) (p0 : Bool) (m0 : Nat) (a b : B35) : Nat :=
  @Comb.rec (fun _ ↦ Nat) 0 (fun u1 n1 d1 ↦ wAddComb (bxnorR p0 u1) (Nat.mul m0 n1) (leftOp2 z d1))
    (fun u1 n1 d1 u2 n2 d2 ↦ Nat.add (wAddComb (bxnorR p0 u1) (Nat.mul m0 n1) (leftOp2 z d1))
      (wAddComb (bxnorR p0 u2) (Nat.mul m0 n2) (leftOp2 z d2)))
    (fun u1 n1 d1 u2 n2 d2 u3 n3 d3 ↦
      Nat.add (wAddComb (bxnorR p0 u1) (Nat.mul m0 n1) (leftOp2 z d1))
        (Nat.add (wAddComb (bxnorR p0 u2) (Nat.mul m0 n2) (leftOp2 z d2))
          (wAddComb (bxnorR p0 u3) (Nat.mul m0 n3) (leftOp2 z d3)))) (mul2 a b)

private def wAddLeftOfMulLeft (z : B35) (ps : Bool) (ms : Nat) (c : Comb) (b : B35) : Nat :=
  @Comb.rec (fun _ ↦ Nat) 0
    (fun s1 m1 a1 ↦ wAddLeftOfOneMul z (bxnorR ps s1) (Nat.mul ms m1) a1 b)
    (fun s1 m1 a1 s2 m2 a2 ↦
      Nat.add (wAddLeftOfOneMul z (bxnorR ps s1) (Nat.mul ms m1) a1 b)
        (wAddLeftOfOneMul z (bxnorR ps s2) (Nat.mul ms m2) a2 b))
    (fun s1 m1 a1 s2 m2 a2 s3 m3 a3 ↦
      Nat.add (wAddLeftOfOneMul z (bxnorR ps s1) (Nat.mul ms m1) a1 b)
        (Nat.add (wAddLeftOfOneMul z (bxnorR ps s2) (Nat.mul ms m2) a2 b)
          (wAddLeftOfOneMul z (bxnorR ps s3) (Nat.mul ms m3) a3 b))) c

private def wAddTripleW (xy : Comb) (x y : B35) (sx_neg sy ps : Bool) (ms : Nat) (w : B35) : Nat :=
  let s_sy := bxnorR ps sy; let s_sx := bxnorR ps sx_neg
  Nat.add (wAddMulLeft s_sy ms xy w)
    (Nat.add (wAddMulLeft s_sy ms (mul2 w y) x) (wAddMulLeft s_sx ms (mul2 w x) y))

private def wAddTripleWComb (xy : Comb) (x y : B35) (sx_neg sy : Bool) (c : Comb) : Nat :=
  @Comb.rec (fun _ ↦ Nat) 0 (fun s1 m1 w1 ↦ wAddTripleW xy x y sx_neg sy (bnotR s1) m1 w1)
    (fun s1 m1 w1 s2 m2 w2 ↦ Nat.add (wAddTripleW xy x y sx_neg sy (bnotR s1) m1 w1)
      (wAddTripleW xy x y sx_neg sy (bnotR s2) m2 w2))
    (fun s1 m1 w1 s2 m2 w2 s3 m3 w3 ↦ Nat.add (wAddTripleW xy x y sx_neg sy (bnotR s1) m1 w1)
      (Nat.add (wAddTripleW xy x y sx_neg sy (bnotR s2) m2 w2)
        (wAddTripleW xy x y sx_neg sy (bnotR s3) m3 w3))) c

private def wAddTripleX1 (y w : B35) (sy : Bool) (wy x1y : Comb) (px : Bool) (mx : Nat)
    (x1 : B35) : Nat :=
  let np := bnotR px; let s_sy := bxnorR np sy; let s_sx := bxnorR np (bnotR (starSignR x1))
  Nat.add (wAddMulLeft s_sy mx x1y w)
    (Nat.add (wAddMulLeft s_sy mx wy x1) (wAddMulLeft s_sx mx (mul2 w x1) y))

private def wAddTripleXComb (y : B35) (sy : Bool) (c : Comb) : B35 → Comb → Nat :=
  @Comb.rec (fun _ ↦ B35 → Comb → Nat) (fun _ _ ↦ 0)
    (fun s1 m1 x1 w wy ↦ wAddTripleX1 y w sy wy (mul2 x1 y) s1 m1 x1)
    (fun s1 m1 x1 s2 m2 x2 w wy ↦ Nat.add (wAddTripleX1 y w sy wy (mul2 x1 y) s1 m1 x1)
      (wAddTripleX1 y w sy wy (mul2 x2 y) s2 m2 x2))
    (fun s1 m1 x1 s2 m2 x2 s3 m3 x3 w wy ↦ Nat.add (wAddTripleX1 y w sy wy (mul2 x1 y) s1 m1 x1)
      (Nat.add (wAddTripleX1 y w sy wy (mul2 x2 y) s2 m2 x2)
        (wAddTripleX1 y w sy wy (mul2 x3 y) s3 m3 x3))) c

private def wAddTripleY1 (sz : Bool) (x w : B35) (sx_neg : Bool) (wx xy1 : Comb) (py : Bool)
    (my : Nat) (y1 : B35) : Nat :=
  let p := bxnorR sz py; let s_sy := bxnorR p (starSignR y1); let s_sx := bxnorR p sx_neg
  Nat.add (wAddMulLeft s_sy my xy1 w)
    (Nat.add (wAddMulLeft s_sy my (mul2 w y1) x) (wAddMulLeft s_sx my wx y1))

private def wAddTripleYComb (sz : Bool) (x : B35) (sx_neg : Bool) (c : Comb) : B35 → Comb → Nat :=
  @Comb.rec (fun _ ↦ B35 → Comb → Nat) (fun _ _ ↦ 0)
    (fun s1 m1 y1 w wx ↦ wAddTripleY1 sz x w sx_neg wx (mul2 x y1) s1 m1 y1)
    (fun s1 m1 y1 s2 m2 y2 w wx ↦ Nat.add (wAddTripleY1 sz x w sx_neg wx (mul2 x y1) s1 m1 y1)
      (wAddTripleY1 sz x w sx_neg wx (mul2 x y2) s2 m2 y2))
    (fun s1 m1 y1 s2 m2 y2 s3 m3 y3 w wx ↦
      Nat.add (wAddTripleY1 sz x w sx_neg wx (mul2 x y1) s1 m1 y1)
      (Nat.add (wAddTripleY1 sz x w sx_neg wx (mul2 x y2) s2 m2 y2)
        (wAddTripleY1 sz x w sx_neg wx (mul2 x y3) s3 m3 y3))) c

private def withCombB (c : Comb) (k : Comb → Bool) : Bool :=
  @Comb.rec (fun _ ↦ Bool) (k .c0) (fun s1 m1 b1 ↦ k (.c1 s1 m1 b1))
    (fun s1 m1 b1 s2 m2 b2 ↦ k (.c2 s1 m1 b1 s2 m2 b2))
    (fun s1 m1 b1 s2 m2 b2 s3 m3 b3 ↦ k (.c3 s1 m1 b1 s2 m2 b2 s3 m3 b3)) c

private def withZyF (sz : Bool) (x : B35) (sx_neg : Bool) (zy : Comb)
    (k : (B35 → Comb → Nat) → Bool) : Bool :=
  @Comb.rec (fun _ ↦ Bool) (k fun _ _ ↦ 0)
    (fun t1 n1 y1 ↦ withCombB (mul2 x y1) fun xy1 ↦
      k fun w wx ↦ wAddTripleY1 sz x w sx_neg wx xy1 t1 n1 y1)
    (fun t1 n1 y1 t2 n2 y2 ↦
      withCombB (mul2 x y1) fun xy1 ↦ withCombB (mul2 x y2) fun xy2 ↦
        k fun w wx ↦ Nat.add (wAddTripleY1 sz x w sx_neg wx xy1 t1 n1 y1)
          (wAddTripleY1 sz x w sx_neg wx xy2 t2 n2 y2))
    (fun t1 n1 y1 t2 n2 y2 t3 n3 y3 ↦
      withCombB (mul2 x y1) fun xy1 ↦ withCombB (mul2 x y2) fun xy2 ↦
      withCombB (mul2 x y3) fun xy3 ↦
        k fun w wx ↦ Nat.add (wAddTripleY1 sz x w sx_neg wx xy1 t1 n1 y1)
          (Nat.add (wAddTripleY1 sz x w sx_neg wx xy2 t2 n2 y2)
            (wAddTripleY1 sz x w sx_neg wx xy3 t3 n3 y3))) zy

private def withZxF (y : B35) (sy : Bool) (zx : Comb)
    (k : (B35 → Comb → Nat) → Bool) : Bool :=
  @Comb.rec (fun _ ↦ Bool) (k fun _ _ ↦ 0)
    (fun s1 m1 x1 ↦ withCombB (mul2 x1 y) fun x1y ↦
      k fun w wy ↦ wAddTripleX1 y w sy wy x1y s1 m1 x1)
    (fun s1 m1 x1 s2 m2 x2 ↦
      withCombB (mul2 x1 y) fun x1y ↦ withCombB (mul2 x2 y) fun x2y ↦
        k fun w wy ↦ Nat.add (wAddTripleX1 y w sy wy x1y s1 m1 x1)
          (wAddTripleX1 y w sy wy x2y s2 m2 x2))
    (fun s1 m1 x1 s2 m2 x2 s3 m3 x3 ↦
      withCombB (mul2 x1 y) fun x1y ↦ withCombB (mul2 x2 y) fun x2y ↦
      withCombB (mul2 x3 y) fun x3y ↦
        k fun w wy ↦ Nat.add (wAddTripleX1 y w sy wy x1y s1 m1 x1)
          (Nat.add (wAddTripleX1 y w sy wy x2y s2 m2 x2)
            (wAddTripleX1 y w sy wy x3y s3 m3 x3))) zx

private def fastCheckQuad (z x y : B35) (sx_neg sy : Bool) (xy : Comb)
    (zxF zyF : B35 → Comb → Nat) (w : B35) : Bool :=
  let wy := mul2 w y; let wx := mul2 w x
  finishPacked
    (Nat.add (wAddLeftOfMulLeft z sy 1 xy w)
      (Nat.add (wAddLeftOfMulLeft z sy 1 wy x)
        (Nat.add (wAddLeftOfMulLeft z sx_neg 1 wx y)
          (Nat.add (wAddTripleWComb xy x y sx_neg sy (leftOp2 z w))
            (Nat.add (zxF w wy) (Nat.add (zyF w wx) 0))))))

end

private theorem bnotR_eq (a : Bool) : bnotR a = bnot2 a := by cases a <;> rfl

private theorem bxnorR_eq (a b : Bool) : bxnorR a b = bxnor a b := by cases a <;> cases b <;> rfl

private theorem starSignR_eq (b : B35) : starSignR b = starSign b := by cases b <;> rfl

private theorem withCombB_eq (c : Comb) (k : Comb → Bool) : withCombB c k = k c := by
  cases c <;> rfl

private theorem withZxF_eq (y : B35) (sy : Bool) (zx : Comb) (k : (B35 → Comb → Nat) → Bool) :
    withZxF y sy zx k = k (wAddTripleXComb y sy zx) := by
  cases zx <;> simp only [withZxF, wAddTripleXComb, withCombB_eq]

private theorem withZyF_eq (sz : Bool) (x : B35) (sx_neg : Bool) (zy : Comb)
    (k : (B35 → Comb → Nat) → Bool) :
    withZyF sz x sx_neg zy k = k (wAddTripleYComb sz x sx_neg zy) := by
  cases zy <;> simp only [withZyF, wAddTripleYComb, withCombB_eq]

private theorem wAddOneR_eq (sgn : Bool) (m : Nat) (b : B35) :
    wAddOneR sgn m b = wAddOne sgn m b := by
  cases sgn <;> cases b with
  | s a => cases a <;> rfl
  | d a => cases a <;> rfl
  | o p => cases p <;> rfl

private theorem tracks_addOneK (sgn : Bool) (m : Nat) (b : B35) {W : Nat} {k : Kont}
    (hk : Tracks W k) : Tracks (Nat.add (wAddOneR sgn m b) W) (addOneK sgn m b k) := by
  rw [wAddOneR_eq]
  intro p0 n0 p1 n1 p2 n2 p3 n3 p4 n4 p5 n5 p6 n6 tot
    hp0 hn0 hp1 hn1 hp2 hn2 hp3 hn3 hp4 hn4 hp5 hn5 hp6 hn6 hfin
  rw [addOneK_apply]
  have hle {c : Nat} (hc : c ≤ tot) : c ≤ tot + m := Nat.le_trans hc (Nat.le_add_right tot m)
  have hlem {c : Nat} (hc : c ≤ tot) : c + m ≤ tot + m := Nat.add_le_add_right hc m
  rw [Nat.add_eq, ← Nat.add_assoc] at hfin; dsimp only [wAddOne] at hfin
  rw [Nat.mul_eq, ← powSlot_add] at hfin
  cases hs : bSlot b <;> cases sgn <;> rw [hs] at hfin <;>
    refine hk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (by first | exact hle hp0 | exact hlem hp0) (by first | exact hle hn0 | exact hlem hn0)
      (by first | exact hle hp1 | exact hlem hp1) (by first | exact hle hn1 | exact hlem hn1)
      (by first | exact hle hp2 | exact hlem hp2) (by first | exact hle hn2 | exact hlem hn2)
      (by first | exact hle hp3 | exact hlem hp3) (by first | exact hle hn3 | exact hlem hn3)
      (by first | exact hle hp4 | exact hlem hp4) (by first | exact hle hn4 | exact hlem hn4)
      (by first | exact hle hp5 | exact hlem hp5) (by first | exact hle hn5 | exact hlem hn5)
      (by first | exact hle hp6 | exact hlem hp6) (by first | exact hle hn6 | exact hlem hn6)
      (finishPacked_congr (by
        rw [← flat15_eq_horner15, ← flat15_eq_horner15]; dsimp only [flat15, powSlot]
        simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul]; ac_rfl) hfin)

private theorem tracks_addCombK (ps : Bool) (ms : Nat) (c : Comb) {W : Nat} {k : Kont}
    (hk : Tracks W k) : Tracks (Nat.add (wAddComb ps ms c) W) (addCombK ps ms c k) := by
  cases c <;> simp only [wAddComb, bxnorR_eq, Nat.mul_eq, addCombK_c0, addCombK_c1, addCombK_c2,
    addCombK_c3]
  · exact tracks_zero hk
  · exact tracks_addOneK _ _ _ hk
  · exact tracks_assoc (tracks_addOneK _ _ _ (tracks_addOneK _ _ _ hk))
  · exact tracks_assoc (tracks_addOneK _ _ _
      (tracks_assoc (tracks_addOneK _ _ _ (tracks_addOneK _ _ _ hk))))

private theorem tracks_addMulLeftK (ps : Bool) (ms : Nat) (c : Comb) (b : B35)
    {W : Nat} {k : Kont} (hk : Tracks W k) :
    Tracks (Nat.add (wAddMulLeft ps ms c b) W) (addMulLeftK ps ms c b k) := by
  cases c <;> simp only [wAddMulLeft, bxnorR_eq, Nat.mul_eq, addMulLeftK_c0, addMulLeftK_c1,
    addMulLeftK_c2, addMulLeftK_c3]
  · exact tracks_zero hk
  · exact tracks_addCombK _ _ _ hk
  · exact tracks_assoc (tracks_addCombK _ _ _ (tracks_addCombK _ _ _ hk))
  · exact tracks_assoc (tracks_addCombK _ _ _
      (tracks_assoc (tracks_addCombK _ _ _ (tracks_addCombK _ _ _ hk))))

private theorem tracks_addLeftOfOneMulK (z : B35) (p0 : Bool) (m0 : Nat) (a b : B35)
    {W : Nat} {k : Kont} (hk : Tracks W k) :
    Tracks (Nat.add (wAddLeftOfOneMul z p0 m0 a b) W) (addLeftOfOneMulK z p0 m0 a b k) := by
  rw [addLeftOfOneMulK_def]; simp only [wAddLeftOfOneMul, bxnorR_eq]
  cases mul2 a b with
  | c0 => exact tracks_zero hk
  | c1 _ _ _ => exact tracks_addCombK _ _ _ hk
  | c2 _ _ _ _ _ _ => exact tracks_assoc (tracks_addCombK _ _ _ (tracks_addCombK _ _ _ hk))
  | c3 _ _ _ _ _ _ _ _ _ =>
    exact tracks_assoc (tracks_addCombK _ _ _
      (tracks_assoc (tracks_addCombK _ _ _ (tracks_addCombK _ _ _ hk))))

private theorem tracks_addLeftOfMulLeftK (z : B35) (ps : Bool) (ms : Nat) (c : Comb) (b : B35)
    {W : Nat} {k : Kont} (hk : Tracks W k) :
    Tracks (Nat.add (wAddLeftOfMulLeft z ps ms c b) W) (addLeftOfMulLeftK z ps ms c b k) := by
  cases c <;> simp only [wAddLeftOfMulLeft, bxnorR_eq, Nat.mul_eq, addLeftOfMulLeftK_c0,
    addLeftOfMulLeftK_c1, addLeftOfMulLeftK_c2, addLeftOfMulLeftK_c3]
  · exact tracks_zero hk
  · exact tracks_addLeftOfOneMulK _ _ _ _ _ hk
  · exact tracks_assoc (tracks_addLeftOfOneMulK _ _ _ _ _ (tracks_addLeftOfOneMulK _ _ _ _ _ hk))
  · exact tracks_assoc (tracks_addLeftOfOneMulK _ _ _ _ _
      (tracks_assoc (tracks_addLeftOfOneMulK _ _ _ _ _ (tracks_addLeftOfOneMulK _ _ _ _ _ hk))))

private theorem tracks_addTripleWK (xy : Comb) (x y : B35) (sx_neg sy ps : Bool) (ms : Nat)
    (w : B35) {W : Nat} {k : Kont} (hk : Tracks W k) :
    Tracks (Nat.add (wAddTripleW xy x y sx_neg sy ps ms w) W)
      (addTripleWK xy x y sx_neg sy ps ms w k) := by
  rw [addTripleWK_def]; simp only [wAddTripleW, bxnorR_eq]
  exact tracks_assoc (tracks_addMulLeftK _ _ _ _
    (tracks_assoc (tracks_addMulLeftK _ _ _ _ (tracks_addMulLeftK _ _ _ _ hk))))

private theorem tracks_addTripleWCombK (xy : Comb) (x y : B35) (sx_neg sy : Bool) (c : Comb)
    {W : Nat} {k : Kont} (hk : Tracks W k) :
    Tracks (Nat.add (wAddTripleWComb xy x y sx_neg sy c) W)
      (addTripleWCombK xy x y sx_neg sy c k) := by
  cases c <;> simp only [wAddTripleWComb, bnotR_eq, addTripleWCombK_c0, addTripleWCombK_c1,
    addTripleWCombK_c2, addTripleWCombK_c3]
  · exact tracks_zero hk
  · exact tracks_addTripleWK _ _ _ _ _ _ _ _ hk
  · exact tracks_assoc (tracks_addTripleWK _ _ _ _ _ _ _ _ (tracks_addTripleWK _ _ _ _ _ _ _ _ hk))
  · exact tracks_assoc (tracks_addTripleWK _ _ _ _ _ _ _ _
      (tracks_assoc (tracks_addTripleWK _ _ _ _ _ _ _ _ (tracks_addTripleWK _ _ _ _ _ _ _ _ hk))))

private theorem tracks_addTripleXCombK (y w : B35) (sy : Bool) (wy c : Comb)
    {W : Nat} {k : Kont} (hk : Tracks W k) :
    Tracks (Nat.add (wAddTripleXComb y sy c w wy) W) (addTripleXCombK y w sy wy c k) := by
  have h1 (px : Bool) (mx : Nat) (x1 : B35) {W0 : Nat} {k0 : Kont} (hk0 : Tracks W0 k0) :
      Tracks (Nat.add (wAddTripleX1 y w sy wy (mul2 x1 y) px mx x1) W0)
        (addTripleX1K y w sy wy px mx x1 k0) := by
    rw [addTripleX1K_def]; simp only [wAddTripleX1, bnotR_eq, bxnorR_eq, starSignR_eq]
    exact tracks_assoc (tracks_addMulLeftK _ _ _ _
      (tracks_assoc (tracks_addMulLeftK _ _ _ _ (tracks_addMulLeftK _ _ _ _ hk0))))
  cases c <;> simp only [wAddTripleXComb, addTripleXCombK_c0, addTripleXCombK_c1,
    addTripleXCombK_c2, addTripleXCombK_c3]
  · exact tracks_zero hk
  · exact h1 _ _ _ hk
  · exact tracks_assoc (h1 _ _ _ (h1 _ _ _ hk))
  · exact tracks_assoc (h1 _ _ _ (tracks_assoc (h1 _ _ _ (h1 _ _ _ hk))))

private theorem tracks_addTripleYCombK (sz : Bool) (x w : B35) (sx_neg : Bool) (wx c : Comb)
    {W : Nat} {k : Kont} (hk : Tracks W k) :
    Tracks (Nat.add (wAddTripleYComb sz x sx_neg c w wx) W)
      (addTripleYCombK sz x w sx_neg wx c k) := by
  have h1 (py : Bool) (my : Nat) (y1 : B35) {W0 : Nat} {k0 : Kont} (hk0 : Tracks W0 k0) :
      Tracks (Nat.add (wAddTripleY1 sz x w sx_neg wx (mul2 x y1) py my y1) W0)
        (addTripleY1K sz x w sx_neg wx py my y1 k0) := by
    rw [addTripleY1K_def]; simp only [wAddTripleY1, bxnorR_eq, starSignR_eq]
    exact tracks_assoc (tracks_addMulLeftK _ _ _ _
      (tracks_assoc (tracks_addMulLeftK _ _ _ _ (tracks_addMulLeftK _ _ _ _ hk0))))
  cases c <;> simp only [wAddTripleYComb, addTripleYCombK_c0, addTripleYCombK_c1,
    addTripleYCombK_c2, addTripleYCombK_c3]
  · exact tracks_zero hk
  · exact h1 _ _ _ hk
  · exact tracks_assoc (h1 _ _ _ (h1 _ _ _ hk))
  · exact tracks_assoc (h1 _ _ _ (tracks_assoc (h1 _ _ _ (h1 _ _ _ hk))))

private def band35 (q : B35 → Bool) : Bool :=
  band2
    (band2
      (band2 (band2 (band2 (q (.s .e0)) (q (.s .e1))) (band2 (q (.s .e2)) (q (.s .e3))))
             (band2 (band2 (q (.s .e4)) (q (.s .e5))) (band2 (q (.s .e6)) (q (.d .e0)))))
      (band2 (band2 (band2 (q (.d .e1)) (q (.d .e2))) (band2 (q (.d .e3)) (q (.d .e4))))
             (band2 (band2 (q (.d .e5)) (q (.d .e6))) (band2 (q (.o .p01)) (q (.o .p02))))))
    (band2
      (band2 (band2 (band2 (q (.o .p03)) (q (.o .p04))) (band2 (q (.o .p05)) (q (.o .p06))))
             (band2 (band2 (q (.o .p12)) (q (.o .p13))) (band2 (q (.o .p14)) (q (.o .p15)))))
      (band2 (band2 (band2 (q (.o .p16)) (q (.o .p23))) (band2 (q (.o .p24)) (q (.o .p25))))
             (band2 (band2 (q (.o .p26)) (q (.o .p34)))
                    (band2 (band2 (q (.o .p35)) (q (.o .p36)))
                           (band2 (q (.o .p45)) (band2 (q (.o .p46)) (q (.o .p56))))))))

private theorem band35_elim {q : B35 → Bool} (h : band35 q = true) (w : B35) : q w = true := by
  dsimp only [band35] at h; simp only [band2_eq, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨h0, h1⟩, ⟨h2, h3⟩⟩, ⟨⟨h4, h5⟩, ⟨h6, h7⟩⟩⟩,
    ⟨⟨⟨h8, h9⟩, ⟨h10, h11⟩⟩, ⟨⟨h12, h13⟩, ⟨h14, h15⟩⟩⟩⟩,
    ⟨⟨⟨⟨h16, h17⟩, ⟨h18, h19⟩⟩, ⟨⟨h20, h21⟩, ⟨h22, h23⟩⟩⟩,
    ⟨⟨⟨h24, h25⟩, ⟨h26, h27⟩⟩, ⟨⟨h28, h29⟩, ⟨⟨h30, h31⟩, ⟨h32, ⟨h33, h34⟩⟩⟩⟩⟩⟩⟩
  cases w with
  | s a => cases a; exacts [h0, h1, h2, h3, h4, h5, h6]
  | d a => cases a; exacts [h7, h8, h9, h10, h11, h12, h13]
  | o p =>
    cases p
    exacts [h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27,
      h28, h29, h30, h31, h32, h33, h34]


private noncomputable def checkTriple (z x y : B35) : Bool :=
  let sz := starSignR z; let sx_neg := bnotR (starSignR x); let sy := starSignR y
  withCombB (mul2 x y) fun xy ↦
  withZxF y sy (leftOp2 z x) fun zxF ↦
  withZyF sz x sx_neg (leftOp2 z y) fun zyF ↦
    band35 (fastCheckQuad z x y sx_neg sy xy zxF zyF)

private theorem checkQuad_of_checkTriple {z x y : B35} (h : checkTriple z x y = true) (w : B35) :
    checkQuad z x y (starSign z) (bnot2 (starSign x)) (starSign y)
      (mul2 x y) (leftOp2 z x) (leftOp2 z y) w = true := by
  dsimp only [checkTriple] at h
  rw [starSignR_eq, starSignR_eq, starSignR_eq, bnotR_eq, withCombB_eq, withZxF_eq, withZyF_eq] at h
  have hw := band35_elim h w; dsimp only [fastCheckQuad] at hw
  have htr :=
    tracks_addLeftOfMulLeftK z (starSign y) 1 (mul2 x y) w
      (tracks_addLeftOfMulLeftK z (starSign y) 1 (mul2 w y) x
        (tracks_addLeftOfMulLeftK z (bnot2 (starSign x)) 1 (mul2 w x) y
          (tracks_addTripleWCombK (mul2 x y) x y (bnot2 (starSign x)) (starSign y) (leftOp2 z w)
            (tracks_addTripleXCombK y w (starSign y) (mul2 w y) (leftOp2 z x)
              (tracks_addTripleYCombK (starSign z) x w (bnot2 (starSign x)) (mul2 w x)
                (leftOp2 z y) tracks_finishK)))))
  have hz : horner15 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 = 0 := rfl
  rw [checkQuad_def]
  exact htr 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (Nat.le_refl 0) (Nat.le_refl 0) (Nat.le_refl 0)
    (Nat.le_refl 0) (Nat.le_refl 0) (Nat.le_refl 0) (Nat.le_refl 0) (Nat.le_refl 0)
    (Nat.le_refl 0) (Nat.le_refl 0) (Nat.le_refl 0) (Nat.le_refl 0) (Nat.le_refl 0)
    (Nat.le_refl 0) (by rw [hz, Nat.zero_add]; exact hw)

private inductive TTree where
  | l : B35 → B35 → B35 → TTree
  | n : TTree → TTree → TTree

private noncomputable def checkTTree : TTree → Bool :=
  @TTree.rec (fun _ ↦ Bool) checkTriple (fun _ _ ha hb ↦ @Bool.rec (fun _ ↦ Bool) false hb ha)

private def memTTree (z x y : B35) : TTree → Bool
  | .l z' x' y' => band2 (b35Beq z z') (band2 (b35Beq x x') (b35Beq y y'))
  | .n a b => memTTree z x y a || memTTree z x y b

private theorem checkTriple_of_memTTree {z x y : B35} {t : TTree}
    (ht : checkTTree t = true) (hm : memTTree z x y t = true) :
    checkTriple z x y = true := by
  induction t with
  | l z' x' y' =>
    rw [memTTree, band2_eq, band2_eq, Bool.and_eq_true, Bool.and_eq_true] at hm
    obtain ⟨hz, hx, hy⟩ := hm
    cases b35Beq_iff.mp hz; cases b35Beq_iff.mp hx; cases b35Beq_iff.mp hy; exact ht
  | n a b iha ihb =>
    change @Bool.rec (fun _ ↦ Bool) false (checkTTree b) (checkTTree a) = true at ht
    have hta : checkTTree a = true ∧ checkTTree b = true := by
      cases h1 : checkTTree a <;> rw [h1] at ht
      · cases ht
      · exact ⟨rfl, ht⟩
    rcases Bool.or_eq_true_iff.mp hm with ha | hb
    · exact iha hta.1 ha
    · exact ihb hta.2 hb

private def canonBundle : List TTree × List TTree × TTree × List TTree :=
  let l := TTree.l; let n := TTree.n
  let s0 := B35.s .e0; let s1 := B35.s .e1; let s2 := B35.s .e2; let s3 := B35.s .e3
  let s4 := B35.s .e4; let s5 := B35.s .e5; let s6 := B35.s .e6
  let d0 := B35.d .e0; let d1 := B35.d .e1; let d2 := B35.d .e2; let d3 := B35.d .e3
  let d4 := B35.d .e4; let d5 := B35.d .e5; let d6 := B35.d .e6
  let o01 := B35.o .p01; let o02 := B35.o .p02; let o03 := B35.o .p03; let o04 := B35.o .p04
  let o05 := B35.o .p05; let o06 := B35.o .p06; let o12 := B35.o .p12; let o13 := B35.o .p13
  let o14 := B35.o .p14; let o15 := B35.o .p15; let o16 := B35.o .p16; let o23 := B35.o .p23
  let o24 := B35.o .p24; let o25 := B35.o .p25; let o26 := B35.o .p26; let o34 := B35.o .p34
  let o35 := B35.o .p35; let o36 := B35.o .p36; let o45 := B35.o .p45; let o46 := B35.o .p46
  let o56 := B35.o .p56
  let t0 : TTree := n (n (n (n (l s0 s0 s0) (l s0 s0 s1)) (n (l s0 s0 d0) (l s0 s0 d1))) (n (n (l
    s0 s0 o01) (l s0 s0 o12)) (n (l s0 s0 o13) (l s0 s1 s0)))) (n (n (n (l s0 s1 s1) (l s0 s1 s2))
    (n (l s0 s1 s3) (l s0 s1 d0))) (n (n (l s0 s1 d1) (l s0 s1 d2)) (n (l s0 s1 d3) (l s0 s1
    o01))))
  let t1 : TTree := n (n (n (l s0 s1 o02) (n (l s0 s1 o03) (l s0 s1 o12))) (n (l s0 s1 o13) (n (l
    s0 s1 o23) (l s0 s1 o34)))) (n (n (l s0 s1 o35) (n (l s0 s1 o36) (l s0 d0 s0))) (n (l s0 d0 s1)
    (n (l s0 d0 d0) (l s0 d0 d1))))
  let t2 : TTree := n (n (n (l s0 d0 o01) (n (l s0 d0 o12) (l s0 d0 o13))) (n (l s0 d1 s0) (n (l s0
    d1 s1) (l s0 d1 s2)))) (n (n (l s0 d1 s3) (n (l s0 d1 d0) (l s0 d1 d1))) (n (l s0 d1 d2) (n (l
    s0 d1 d3) (l s0 d1 o01))))
  let t3 : TTree := n (n (n (n (l s0 d1 o02) (l s0 d1 o03)) (n (l s0 d1 o12) (l s0 d1 o13))) (n (n
    (l s0 d1 o23) (l s0 d1 o34)) (n (l s0 d1 o35) (l s0 d1 o36)))) (n (n (n (l s0 o01 s0) (l s0 o01
    s1)) (n (l s0 o01 s2) (l s0 o01 s3))) (n (n (l s0 o01 d0) (l s0 o01 d1)) (n (l s0 o01 d2) (l s0
    o01 d3))))
  let t4 : TTree := n (n (n (n (l s0 o01 o01) (l s0 o01 o02)) (n (l s0 o01 o03) (l s0 o01 o12))) (n
    (n (l s0 o01 o13) (l s0 o01 o23)) (n (l s0 o01 o34) (l s0 o01 o35)))) (n (n (n (l s0 o01 o36)
    (l s0 o12 s0)) (n (l s0 o12 s1) (l s0 o12 s3))) (n (n (l s0 o12 d0) (l s0 o12 d1)) (n (l s0 o12
    d3) (l s0 o12 o01))))
  let t5 : TTree := n (n (n (n (l s0 o12 o03) (l s0 o12 o12)) (n (l s0 o12 o13) (l s0 o12 o34))) (n
    (n (l s0 o12 o35) (l s0 o13 s0)) (n (l s0 o13 s1) (l s0 o13 s2)))) (n (n (n (l s0 o13 s5) (l s0
    o13 s6)) (n (l s0 o13 d0) (l s0 o13 d1))) (n (n (l s0 o13 d2) (l s0 o13 d5)) (n (l s0 o13 d6)
    (l s0 o13 o01))))
  let t6 : TTree := n (n (n (l s0 o13 o02) (n (l s0 o13 o05) (l s0 o13 o06))) (n (l s0 o13 o12) (n
    (l s0 o13 o13) (l s0 o13 o14)))) (n (n (l s0 o13 o15) (n (l s0 o13 o16) (l s0 o13 o24))) (n (l
    s0 o13 o25) (n (l s0 o13 o26) (l s0 o13 o56))))
  let t7 : TTree := n (n (n (l d0 s0 s0) (n (l d0 s0 s1) (l d0 s0 d0))) (n (l d0 s0 d1) (n (l d0 s0
    o01) (l d0 s0 o12)))) (n (n (l d0 s0 o13) (n (l d0 s1 s0) (l d0 s1 s1))) (n (l d0 s1 s2) (n (l
    d0 s1 s3) (l d0 s1 d0))))
  let t8 : TTree := n (n (n (l d0 s1 d1) (n (l d0 s1 d2) (l d0 s1 d3))) (n (l d0 s1 o01) (n (l d0
    s1 o02) (l d0 s1 o03)))) (n (n (l d0 s1 o12) (n (l d0 s1 o13) (l d0 s1 o23))) (n (l d0 s1 o34)
    (n (l d0 s1 o35) (l d0 s1 o36))))
  let t9 : TTree := n (n (n (l d0 d0 s0) (n (l d0 d0 s1) (l d0 d0 d0))) (n (l d0 d0 d1) (n (l d0 d0
    o01) (l d0 d0 o12)))) (n (n (l d0 d0 o13) (n (l d0 d1 s0) (l d0 d1 s1))) (n (l d0 d1 s2) (n (l
    d0 d1 s3) (l d0 d1 d0))))
  let t10 : TTree := n (n (n (l d0 d1 d1) (n (l d0 d1 d2) (l d0 d1 d3))) (n (l d0 d1 o01) (n (l d0
    d1 o02) (l d0 d1 o03)))) (n (n (l d0 d1 o12) (n (l d0 d1 o13) (l d0 d1 o23))) (n (l d0 d1 o34)
    (n (l d0 d1 o35) (l d0 d1 o36))))
  let t11 : TTree := n (n (n (l d0 o01 s0) (n (l d0 o01 s1) (l d0 o01 s2))) (n (l d0 o01 s3) (n (l
    d0 o01 d0) (l d0 o01 d1)))) (n (n (l d0 o01 d2) (n (l d0 o01 d3) (l d0 o01 o01))) (n (l d0 o01
    o02) (n (l d0 o01 o03) (l d0 o01 o12))))
  let t12 : TTree := n (n (n (l d0 o01 o13) (n (l d0 o01 o23) (l d0 o01 o34))) (n (l d0 o01 o35) (n
    (l d0 o01 o36) (l d0 o12 s0)))) (n (n (l d0 o12 s1) (n (l d0 o12 s3) (l d0 o12 d0))) (n (l d0
    o12 d1) (n (l d0 o12 d3) (l d0 o12 o01))))
  let t13 : TTree := n (n (n (l d0 o12 o03) (n (l d0 o12 o12) (l d0 o12 o13))) (n (l d0 o12 o34) (n
    (l d0 o12 o35) (l d0 o13 s0)))) (n (n (l d0 o13 s1) (n (l d0 o13 s2) (l d0 o13 s5))) (n (l d0
    o13 s6) (n (l d0 o13 d0) (l d0 o13 d1))))
  let t14 : TTree := n (n (n (l d0 o13 d2) (n (l d0 o13 d5) (l d0 o13 d6))) (n (l d0 o13 o01) (n (l
    d0 o13 o02) (l d0 o13 o05)))) (n (n (l d0 o13 o06) (n (l d0 o13 o12) (l d0 o13 o13))) (n (l d0
    o13 o14) (n (l d0 o13 o15) (l d0 o13 o16))))
  let t15 : TTree := n (n (n (n (l d0 o13 o24) (l d0 o13 o25)) (n (l d0 o13 o26) (l d0 o13 o56)))
    (n (n (l o01 s0 s0) (l o01 s0 s1)) (n (l o01 s0 s2) (l o01 s0 s3)))) (n (n (n (l o01 s0 d0) (l
    o01 s0 d1)) (n (l o01 s0 d2) (l o01 s0 d3))) (n (n (l o01 s0 o01) (l o01 s0 o02)) (n (l o01 s0
    o03) (l o01 s0 o12))))
  let t16 : TTree := n (n (n (n (l o01 s0 o13) (l o01 s0 o23)) (n (l o01 s0 o34) (l o01 s0 o35)))
    (n (n (l o01 s0 o36) (l o01 s2 s0)) (n (l o01 s2 s2) (l o01 s2 s3)))) (n (n (n (l o01 s2 d0) (l
    o01 s2 d2)) (n (l o01 s2 d3) (l o01 s2 o01))) (n (n (l o01 s2 o02) (l o01 s2 o03)) (n (l o01 s2
    o23) (l o01 s2 o34))))
  let t17 : TTree := n (n (n (n (l o01 s2 o35) (l o01 s3 s0)) (n (l o01 s3 s2) (l o01 s3 s3))) (n
    (n (l o01 s3 s4) (l o01 s3 s5)) (n (l o01 s3 d0) (l o01 s3 d2)))) (n (n (n (l o01 s3 d3) (l o01
    s3 d4)) (n (l o01 s3 d5) (l o01 s3 o01))) (n (n (l o01 s3 o02) (l o01 s3 o03)) (n (l o01 s3
    o04) (l o01 s3 o05))))
  let t18 : TTree := n (n (n (l o01 s3 o06) (n (l o01 s3 o23) (l o01 s3 o24))) (n (l o01 s3 o25) (n
    (l o01 s3 o34) (l o01 s3 o35)))) (n (n (l o01 s3 o45) (n (l o01 s3 o46) (l o01 d0 s0))) (n (l
    o01 d0 s1) (n (l o01 d0 s2) (l o01 d0 s3))))
  let t19 : TTree := n (n (n (l o01 d0 d0) (n (l o01 d0 d1) (l o01 d0 d2))) (n (l o01 d0 d3) (n (l
    o01 d0 o01) (l o01 d0 o02)))) (n (n (l o01 d0 o03) (n (l o01 d0 o12) (l o01 d0 o13))) (n (l o01
    d0 o23) (n (l o01 d0 o34) (l o01 d0 o35))))
  let t20 : TTree := n (n (n (l o01 d0 o36) (n (l o01 d2 s0) (l o01 d2 s2))) (n (l o01 d2 s3) (n (l
    o01 d2 d0) (l o01 d2 d2)))) (n (n (l o01 d2 d3) (n (l o01 d2 o01) (l o01 d2 o02))) (n (l o01 d2
    o03) (n (l o01 d2 o23) (l o01 d2 o34))))
  let t21 : TTree := n (n (n (l o01 d2 o35) (n (l o01 d3 s0) (l o01 d3 s2))) (n (l o01 d3 s3) (n (l
    o01 d3 s4) (l o01 d3 s5)))) (n (n (l o01 d3 d0) (n (l o01 d3 d2) (l o01 d3 d3))) (n (l o01 d3
    d4) (n (l o01 d3 d5) (l o01 d3 o01))))
  let t22 : TTree := n (n (n (n (l o01 d3 o02) (l o01 d3 o03)) (n (l o01 d3 o04) (l o01 d3 o05)))
    (n (n (l o01 d3 o06) (l o01 d3 o23)) (n (l o01 d3 o24) (l o01 d3 o25)))) (n (n (n (l o01 d3
    o34) (l o01 d3 o35)) (n (l o01 d3 o45) (l o01 d3 o46))) (n (n (l o01 o01 s0) (l o01 o01 s2)) (n
    (l o01 o01 s3) (l o01 o01 d0))))
  let t23 : TTree := n (n (n (n (l o01 o01 d2) (l o01 o01 d3)) (n (l o01 o01 o01) (l o01 o01 o02)))
    (n (n (l o01 o01 o03) (l o01 o01 o23)) (n (l o01 o01 o34) (l o01 o01 o35)))) (n (n (n (l o01
    o02 s0) (l o01 o02 s1)) (n (l o01 o02 s2) (l o01 o02 s3))) (n (n (l o01 o02 d0) (l o01 o02 d1))
    (n (l o01 o02 d2) (l o01 o02 d3))))
  let t24 : TTree := n (n (n (n (l o01 o02 o01) (l o01 o02 o02)) (n (l o01 o02 o03) (l o01 o02
    o12))) (n (n (l o01 o02 o13) (l o01 o02 o23)) (n (l o01 o02 o34) (l o01 o02 o35)))) (n (n (n (l
    o01 o02 o36) (l o01 o03 s0)) (n (l o01 o03 s1) (l o01 o03 s2))) (n (n (l o01 o03 s3) (l o01 o03
    s4)) (n (l o01 o03 s5) (l o01 o03 s6))))
  let t25 : TTree := n (n (n (n (l o01 o03 d0) (l o01 o03 d1)) (n (l o01 o03 d2) (l o01 o03 d3)))
    (n (n (l o01 o03 d4) (l o01 o03 d5)) (n (l o01 o03 d6) (l o01 o03 o01)))) (n (n (n (l o01 o03
    o02) (l o01 o03 o03)) (n (l o01 o03 o04) (l o01 o03 o05))) (n (n (l o01 o03 o06) (l o01 o03
    o12)) (n (l o01 o03 o13) (l o01 o03 o14))))
  let t26 : TTree := n (n (n (n (l o01 o03 o15) (l o01 o03 o16)) (n (l o01 o03 o23) (l o01 o03
    o24))) (n (n (l o01 o03 o25) (l o01 o03 o26)) (n (l o01 o03 o34) (l o01 o03 o35)))) (n (n (n (l
    o01 o03 o36) (l o01 o03 o45)) (n (l o01 o03 o46) (l o01 o03 o56))) (n (n (l o01 o23 s0) (l o01
    o23 s2)) (n (l o01 o23 s3) (l o01 o23 s4))))
  let t27 : TTree := n (n (n (n (l o01 o23 s5) (l o01 o23 d0)) (n (l o01 o23 d2) (l o01 o23 d3)))
    (n (n (l o01 o23 d4) (l o01 o23 d5)) (n (l o01 o23 o01) (l o01 o23 o02)))) (n (n (n (l o01 o23
    o03) (l o01 o23 o04)) (n (l o01 o23 o05) (l o01 o23 o06))) (n (n (l o01 o23 o23) (l o01 o23
    o24)) (n (l o01 o23 o25) (l o01 o23 o34))))
  let t28 : TTree := n (n (n (n (l o01 o23 o35) (l o01 o23 o45)) (n (l o01 o23 o46) (l o01 o34
    s0))) (n (n (l o01 o34 s1) (l o01 o34 s2)) (n (l o01 o34 s3) (l o01 o34 s5)))) (n (n (n (l o01
    o34 d0) (l o01 o34 d1)) (n (l o01 o34 d2) (l o01 o34 d3))) (n (n (l o01 o34 d5) (l o01 o34
    o01)) (n (l o01 o34 o02) (l o01 o34 o03))))
  let t29 : TTree := n (n (n (n (l o01 o34 o05) (l o01 o34 o12)) (n (l o01 o34 o13) (l o01 o34
    o15))) (n (n (l o01 o34 o23) (l o01 o34 o25)) (n (l o01 o34 o34) (l o01 o34 o35)))) (n (n (n (l
    o01 o34 o36) (l o01 o34 o56)) (n (l o01 o35 s0) (l o01 o35 s2))) (n (n (l o01 o35 s3) (l o01
    o35 s4)) (n (l o01 o35 d0) (l o01 o35 d2))))
  let t30 : TTree := n (n (n (l o01 o35 d3) (l o01 o35 d4)) (n (l o01 o35 o01) (n (l o01 o35 o02)
    (l o01 o35 o03)))) (n (n (l o01 o35 o04) (n (l o01 o35 o23) (l o01 o35 o24))) (n (l o01 o35
    o34) (n (l o01 o35 o35) (l o01 o35 o46))))
  ([t0, t1, t2, t3, t4, t5, t6],
   [t7, t8, t9, t10, t11, t12, t13, t14],
   t15,
   [t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, t30])

private def treesS : List TTree := canonBundle.1

private def treesD : List TTree := canonBundle.2.1

private def tree15 : TTree := canonBundle.2.2.1

private def treesO : List TTree := canonBundle.2.2.2

private def canonTrees : List TTree := treesS ++ treesD ++ (tree15 :: treesO)

/-- Membership predicate for the $431$ canonical orbit representatives of `B35 × B35 × B35`. -/
def IsCanonTriple (z x y : B35) : Prop :=
  (canonTrees.any fun t ↦ memTTree z x y t) = true

private theorem canonTrees_ok : (canonTrees.all checkTTree) = true := by decide +kernel

/-- Every canonical orbit representative `(z, x, y)` satisfies `checkQuad` for all `w : B35`. -/
theorem checkQuad_of_isCanonTriple {z x y : B35} (h : IsCanonTriple z x y) (w : B35) :
    checkQuad z x y (starSign z) (bnot2 (starSign x)) (starSign y)
      (mul2 x y) (leftOp2 z x) (leftOp2 z y) w = true := by
  obtain ⟨t, ht, hm⟩ := List.any_eq_true.mp h
  exact checkQuad_of_checkTriple
    (checkTriple_of_memTTree (List.all_eq_true.mp canonTrees_ok t ht) hm) w

private def wordsZ : List (List Bool) := [
  [], [true, false], [false, false], [false, false, true], [true], [false], [false, true],
  [true, false, false], [true, true, false, true], [true, false, true], [true, true, false],
  [false, true, false], [true, true, false, true, true], [true, false, true, false, true],
  [false, false, false, true], [true, false, true, true], [false, false, false],
  [true, false, false, true], [true, false, true, false], [true, true], [true, true, true]]

private def stabE0 : List (List Bool) := [
  [], [true, false, true], [true, false, false], [false, false, true, true, true],
  [false, true, false, true, true], [false, false, true, true, false],
  [false, true, false, true, false], [false, true, true, true, true, true],
  [true, true, false, true, true, true], [true, true, true, false, true, true],
  [false, false, false, false, true, true], [true, false, true, true, false, true],
  [true, false, false, true, false, true], [true, true, false, true, true, false],
  [true, true, true, false, true, false], [false, false, false, false, true, false],
  [true, false, true, true, false, false], [false, true, false, false, false, false],
  [false, false, false, true, true, true, true],
  [false, false, false, false, false, false, true],
  [true, true, true, true, true, true, false],
  [false, true, true, false, false, true, false],
  [true, false, true, false, false, true, true, true],
  [true, true, true, true, true, false, false, true]]

private def stabO01 : List (List Bool) := [
  [], [false, true, false, true], [false, false, false, true, true, true],
  [true, true, true, false, true, true], [true, true, false, true, true, false],
  [false, true, true, false, true, true, true],
  [true, true, true, true, true, false, false, true],
  [true, false, false, false, false, false, false, true]]


private def canonZList : List B35 := [.s .e0, .d .e0, .o .p01]

private def stabWords : B35 → List (List Bool)
  | .o _ => stabO01
  | _ => stabE0

private def allCanonZX : List (B35 × B35) :=
  let s0 := B35.s .e0; let s1 := B35.s .e1; let s2 := B35.s .e2; let s3 := B35.s .e3
  let d0 := B35.d .e0; let d1 := B35.d .e1; let d2 := B35.d .e2; let d3 := B35.d .e3
  let o01 := B35.o .p01; let o02 := B35.o .p02; let o03 := B35.o .p03
  let o12 := B35.o .p12; let o13 := B35.o .p13; let o23 := B35.o .p23
  let o34 := B35.o .p34; let o35 := B35.o .p35
  [(s0, s0), (s0, s1), (s0, d0), (s0, d1), (s0, o01), (s0, o12), (s0, o13),
   (d0, s0), (d0, s1), (d0, d0), (d0, d1), (d0, o01), (d0, o12), (d0, o13),
   (o01, s0), (o01, s2), (o01, s3), (o01, d0), (o01, d2), (o01, d3),
   (o01, o01), (o01, o02), (o01, o03), (o01, o23), (o01, o34), (o01, o35)]

private theorem stage1_ok :
    (allB35.all fun z ↦ wordsZ.any fun wd ↦ canonZList.any (b35Beq (actWord wd z))) = true :=
  by decide +kernel

private theorem stage2_ok :
    (canonZList.all fun z0 ↦ allB35.all fun x ↦
      (stabWords z0).any fun wd ↦
        band2 (b35Beq (actWord wd z0) z0)
          (allCanonZX.any fun p ↦ band2 (b35Beq z0 p.1) (b35Beq (actWord wd x) p.2))) = true :=
  by decide +kernel

private def treesForZ : B35 → List TTree
  | .s _ => treesS
  | .d _ => tree15 :: treesD
  | .o _ => tree15 :: treesO

private theorem subset_canonTrees_treesForZ {z : B35} {t : TTree} (ht : t ∈ treesForZ z) :
    t ∈ canonTrees := by
  cases z with
  | s _ => exact List.mem_append_left _ (List.mem_append_left _ ht)
  | d _ =>
    rcases List.mem_cons.mp ht with rfl | hd
    · exact List.mem_append_right _ List.mem_cons_self
    · exact List.mem_append_left _ (List.mem_append_right _ hd)
  | o _ => exact List.mem_append_right _ ht


private def ysInTTree (z x : B35) : TTree → List B35
  | .l z' x' y' => cond (band2 (b35Beq z z') (b35Beq x x')) [y'] []
  | .n a b => ysInTTree z x a ++ ysInTTree z x b

private theorem memTTree_of_mem_ysInTTree {z x y : B35} {t : TTree}
    (h : y ∈ ysInTTree z x t) : memTTree z x y t = true := by
  induction t with
  | l z' x' y' =>
    rw [ysInTTree] at h
    cases hzx : band2 (b35Beq z z') (b35Beq x x')
    · rw [hzx] at h; cases h
    · rw [hzx] at h; simp only [Bool.cond_true, List.mem_singleton] at h; subst h
      rw [memTTree, band2_eq, band2_eq, Bool.and_eq_true, Bool.and_eq_true]
      rw [band2_eq, Bool.and_eq_true] at hzx
      exact ⟨hzx.1, hzx.2, b35Beq_iff.mpr rfl⟩
  | n a b iha ihb =>
    rw [ysInTTree, List.mem_append] at h; rw [memTTree, Bool.or_eq_true]
    exact h.elim (fun ha ↦ Or.inl (iha ha)) (fun hb ↦ Or.inr (ihb hb))

private def ysInTrees (z x : B35) : List TTree → List B35
  | [] => []
  | t :: ts => ysInTTree z x t ++ ysInTrees z x ts

private theorem exists_memTTree_of_mem_ysInTrees {z x y : B35} {ts : List TTree}
    (h : y ∈ ysInTrees z x ts) : ∃ t ∈ ts, memTTree z x y t = true := by
  induction ts with
  | nil => cases h
  | cons t ts ih =>
    rcases List.mem_append.mp h with ht | hts
    · exact ⟨t, List.mem_cons_self, memTTree_of_mem_ysInTTree ht⟩
    · obtain ⟨t', ht', hm⟩ := ih hts; exact ⟨t', List.mem_cons_of_mem _ ht', hm⟩

private def forceList {α R : Type} : List α → (List α → R) → R
  | [], k => k []
  | a :: as, k => forceList as fun as' ↦ k (a :: as')

private theorem forceList_eq {α R : Type} (xs : List α) (k : List α → R) :
    forceList xs k = k xs := by
  induction xs generalizing k with
  | nil => rfl
  | cons _ _ ih => exact ih _

private def checkPairStage3 (zx : B35 × B35) : Bool :=
  forceList (ysInTrees zx.1 zx.2 (treesForZ zx.1)) fun ys ↦
  forceList ((stabWords zx.1).filter fun wd ↦
    band2 (b35Beq (actWord wd zx.1) zx.1) (b35Beq (actWord wd zx.2) zx.2)) fun wds ↦
  allB35.all fun y ↦ wds.any fun wd ↦ ys.any (b35Beq (actWord wd y))

private theorem stage3_ok : (allCanonZX.all checkPairStage3) = true := by decide +kernel

/-- Every triple `(z, x, y)` in `B35 × B35 × B35` is mapped into the $431$ canonical orbit
representatives by a word `wd : List Bool` in the two Fano generators. -/
theorem exists_word_canonTriple (z x y : B35) :
    ∃ wd : List Bool, IsCanonTriple (actWord wd z) (actWord wd x) (actWord wd y) := by
  have h1 := List.all_eq_true.mp stage1_ok z (mem_allB35 z)
  obtain ⟨w1, _, hw1⟩ := List.any_eq_true.mp h1
  obtain ⟨z0, hz0, hz0_eq⟩ := List.any_eq_true.mp hw1
  have hw1z : actWord w1 z = z0 := b35Beq_iff.mp hz0_eq
  set x1 := actWord w1 x; set y1 := actWord w1 y
  have h2 := List.all_eq_true.mp (List.all_eq_true.mp stage2_ok z0 hz0) x1 (mem_allB35 x1)
  obtain ⟨w2, _, hw2⟩ := List.any_eq_true.mp h2
  rw [band2_eq, Bool.and_eq_true] at hw2
  have hz2 : actWord w2 z0 = z0 := b35Beq_iff.mp hw2.1
  obtain ⟨p, _, hp_eq⟩ := List.any_eq_true.mp hw2.2
  rw [band2_eq, Bool.and_eq_true] at hp_eq
  have hzx : (z0, actWord w2 x1) ∈ allCanonZX := by
    rwa [b35Beq_iff.mp hp_eq.1, b35Beq_iff.mp hp_eq.2]
  set x0 := actWord w2 x1; set y2 := actWord w2 y1
  have hpair := List.all_eq_true.mp stage3_ok (z0, x0) hzx
  dsimp only [checkPairStage3] at hpair; rw [forceList_eq, forceList_eq] at hpair
  have h3 := List.all_eq_true.mp hpair y2 (mem_allB35 y2)
  obtain ⟨w3, hw3_mem, hw3_y⟩ := List.any_eq_true.mp h3
  rw [List.mem_filter, band2_eq, Bool.and_eq_true] at hw3_mem
  have hz3 : actWord w3 z0 = z0 := b35Beq_iff.mp hw3_mem.2.1
  have hx3 : actWord w3 x0 = x0 := b35Beq_iff.mp hw3_mem.2.2
  obtain ⟨y0, hy0_mem, hy0_eq⟩ := List.any_eq_true.mp hw3_y
  rw [← b35Beq_iff.mp hy0_eq] at hy0_mem
  obtain ⟨t, ht_mem, hm⟩ := exists_memTTree_of_mem_ysInTrees hy0_mem
  refine ⟨w3 ++ w2 ++ w1, List.any_eq_true.mpr ⟨t, subset_canonTrees_treesForZ ht_mem, ?_⟩⟩
  rwa [List.append_assoc, actWord_append, actWord_append, hw1z, hz2, hz3,
    actWord_append, actWord_append, hx3, actWord_append, actWord_append]

end StructurableAlgebra.SmirnovBasis
end
