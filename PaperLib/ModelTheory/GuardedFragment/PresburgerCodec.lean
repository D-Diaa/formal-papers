module

public import PaperLib.ModelTheory.GuardedFragment.PresburgerTwoVar
public import Mathlib.Computability.RE

/-!
# Binary Encoding and Satisfiability Languages for Presburger Two-Variable Logic

This module defines a self-delimiting, prefix-free binary encoding of two-variable Presburger
logic instances (`FirstOrder.PresburgerTwoVar.Pres2Instance`) into `List Bool`, its constructive
left-inverse decoder, a computability-based decidability predicate on `Pres2Instance` languages,
and the canonical finite and asymmetric finite satisfiability decision languages for
$\mathrm{GandLP}^2$, $\mathrm{GP}^2$, $\mathrm{OutP}^2$, and $\mathrm{OutGandLP}^2$, together with
fragment inclusion lemmas and positive and negative non-vacuity witnesses.
All results are proved under standard Lean axioms.

## Main declarations

- `FirstOrder.PresburgerTwoVar.Pres2Instance`: dependent pair `Σ V : RelVocab, Pres2Formula V`.
- `FirstOrder.PresburgerTwoVar.encodePres2Instance`,
  `FirstOrder.PresburgerTwoVar.decodePres2Instance`: self-delimiting binary encoder and
  constructive left-inverse decoder (`decodePres2Instance_encode`, `encodePres2Instance_injective`,
  `encodePres2Instance_nonempty`).
- `FirstOrder.PresburgerTwoVar.IsDecidablePres2Language`: decidability predicate on sets of
  `Pres2Instance`, with `isDecidablePres2Language_of_computable_decider` and
  `isDecidablePres2Language_empty`.
- `FirstOrder.PresburgerTwoVar.gandLP2SatSet`,
  `FirstOrder.PresburgerTwoVar.gandLP2AsymSatSet`,
  `FirstOrder.PresburgerTwoVar.gp2SatSet`,
  `FirstOrder.PresburgerTwoVar.outP2SatSet`,
  `FirstOrder.PresburgerTwoVar.outGandLP2SatSet`: canonical finite and asymmetric satisfiability
  decision languages, fragment inclusions, and positive/negative witnesses.
-/

namespace FirstOrder.PresburgerTwoVar

public section

/-! ### 1. Self-Delimiting Binary Codecs -/

/-- An instance of two-variable Presburger logic, pairing a relational vocabulary with a formula
over that vocabulary. -/
abbrev Pres2Instance : Type := Σ V : RelVocab, Pres2Formula V

/-- Self-delimiting bit-doubling encoding of a natural number (`0 ↦ 00`, `1 ↦ 11`, terminated by
`01`, least-significant bit first). -/
def encodeNat : ℕ → List Bool
  | 0 => [false, true]
  | n + 1 =>
    let b := decide ((n + 1) % 2 = 1)
    b :: b :: encodeNat ((n + 1) / 2)

theorem encodeNat_def (n : ℕ) :
    encodeNat n = match n with
      | 0 => [false, true]
      | m + 1 =>
        let b := decide ((m + 1) % 2 = 1)
        b :: b :: encodeNat ((m + 1) / 2) := by
  cases n <;> rw [encodeNat]

/-- Stream decoder for `encodeNat`, returning the decoded natural number and remaining bits. -/
def decodeNatAux : List Bool → Option (ℕ × List Bool)
  | false :: true :: rest => some (0, rest)
  | false :: false :: rest => (decodeNatAux rest).map fun p ↦ (2 * p.1, p.2)
  | true :: true :: rest => (decodeNatAux rest).map fun p ↦ (2 * p.1 + 1, p.2)
  | _ => none

theorem decodeNatAux_def (bs : List Bool) :
    decodeNatAux bs = match bs with
      | false :: true :: rest => some (0, rest)
      | false :: false :: rest => (decodeNatAux rest).map fun p ↦ (2 * p.1, p.2)
      | true :: true :: rest => (decodeNatAux rest).map fun p ↦ (2 * p.1 + 1, p.2)
      | _ => none := by
  rcases bs with _ | ⟨b₁, _ | ⟨b₂, rest⟩⟩
  · rfl
  · cases b₁ <;> rfl
  · cases b₁ <;> cases b₂ <;> rfl

@[simp]
private lemma decodeNatAux_encodeNat :
    ∀ (n : ℕ) (rest : List Bool), decodeNatAux (encodeNat n ++ rest) = some (n, rest)
  | 0, rest => by rw [encodeNat_def]; rfl
  | n + 1, rest => by
    have hlt : (n + 1) / 2 < n + 1 := Nat.div_lt_self (Nat.succ_pos n) (by decide)
    have ih := decodeNatAux_encodeNat ((n + 1) / 2) rest
    rw [encodeNat_def]; dsimp only
    rcases Nat.mod_two_eq_zero_or_one (n + 1) with hmod | hmod
    · have hb : decide ((n + 1) % 2 = 1) = false := by simp [hmod]
      rw [hb, List.cons_append, List.cons_append, decodeNatAux_def]; dsimp only; rw [ih]
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, and_true]; omega
    · have hb : decide ((n + 1) % 2 = 1) = true := by simp [hmod]
      rw [hb, List.cons_append, List.cons_append, decodeNatAux_def]; dsimp only; rw [ih]
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, and_true]; omega

private lemma encodeNat_ne_nil (n : ℕ) : encodeNat n ≠ [] := by
  cases n <;> rw [encodeNat_def] <;> simp

/-- Self-delimiting encoding of a bounded index `i : Fin k` via its underlying natural number. -/
def encodeFin {k : ℕ} (i : Fin k) : List Bool := encodeNat i.val

theorem encodeFin_def {k : ℕ} (i : Fin k) : encodeFin i = encodeNat i.val := by rfl

/-- Stream decoder for `Fin k`, checking the upper bound `k` after decoding a natural number. -/
def decodeFinAux (k : ℕ) (bs : List Bool) : Option (Fin k × List Bool) :=
  (decodeNatAux bs).bind fun p ↦ if h : p.1 < k then some (⟨p.1, h⟩, p.2) else none

theorem decodeFinAux_def (k : ℕ) (bs : List Bool) :
    decodeFinAux k bs =
      (decodeNatAux bs).bind fun p ↦ if h : p.1 < k then some (⟨p.1, h⟩, p.2) else none := by rfl

@[simp]
private lemma decodeFinAux_encodeFin {k : ℕ} (i : Fin k) (rest : List Bool) :
    decodeFinAux k (encodeFin i ++ rest) = some (i, rest) := by
  simp [encodeFin_def, decodeFinAux_def, i.isLt]

/-- Self-delimiting encoding of an integer `z : ℤ` using a sign bit followed by `encodeNat`. -/
def encodeInt : ℤ → List Bool
  | Int.ofNat n => false :: encodeNat n
  | Int.negSucc n => true :: encodeNat n

theorem encodeInt_def (z : ℤ) :
    encodeInt z = match z with
      | Int.ofNat n => false :: encodeNat n
      | Int.negSucc n => true :: encodeNat n := by
  cases z <;> rfl

/-- Stream decoder for `encodeInt`. -/
def decodeIntAux : List Bool → Option (ℤ × List Bool)
  | false :: bs => (decodeNatAux bs).map fun p ↦ (Int.ofNat p.1, p.2)
  | true :: bs => (decodeNatAux bs).map fun p ↦ (Int.negSucc p.1, p.2)
  | [] => none

theorem decodeIntAux_def (bs : List Bool) :
    decodeIntAux bs = match bs with
      | false :: rest => (decodeNatAux rest).map fun p ↦ (Int.ofNat p.1, p.2)
      | true :: rest => (decodeNatAux rest).map fun p ↦ (Int.negSucc p.1, p.2)
      | [] => none := by
  rcases bs with _ | ⟨b, rest⟩ <;> [rfl; cases b <;> rfl]

@[simp]
private lemma decodeIntAux_encodeInt (z : ℤ) (rest : List Bool) :
    decodeIntAux (encodeInt z ++ rest) = some (z, rest) := by
  cases z <;> rw [encodeInt_def, List.cons_append, decodeIntAux_def] <;> simp

private lemma encodeInt_length_pos (z : ℤ) : 1 ≤ (encodeInt z).length := by
  cases z <;> simp [encodeInt_def]

/-- Fixed 3-bit encoding of an arithmetic comparison operator `ArithCmp`. -/
def encodeArithCmp : ArithCmp → List Bool
  | .eq => [false, false, false]
  | .ne => [false, false, true]
  | .le => [false, true, false]
  | .ge => [false, true, true]
  | .lt => [true, false, false]
  | .gt => [true, false, true]

theorem encodeArithCmp_def (c : ArithCmp) :
    encodeArithCmp c = match c with
      | .eq => [false, false, false] | .ne => [false, false, true]
      | .le => [false, true, false] | .ge => [false, true, true]
      | .lt => [true, false, false] | .gt => [true, false, true] := by
  cases c <;> rfl

/-- Stream decoder for `encodeArithCmp`. -/
def decodeArithCmpAux : List Bool → Option (ArithCmp × List Bool)
  | false :: false :: false :: rest => some (.eq, rest)
  | false :: false :: true :: rest => some (.ne, rest)
  | false :: true :: false :: rest => some (.le, rest)
  | false :: true :: true :: rest => some (.ge, rest)
  | true :: false :: false :: rest => some (.lt, rest)
  | true :: false :: true :: rest => some (.gt, rest)
  | _ => none

theorem decodeArithCmpAux_def (bs : List Bool) :
    decodeArithCmpAux bs = match bs with
      | false :: false :: false :: rest => some (.eq, rest)
      | false :: false :: true :: rest => some (.ne, rest)
      | false :: true :: false :: rest => some (.le, rest)
      | false :: true :: true :: rest => some (.ge, rest)
      | true :: false :: false :: rest => some (.lt, rest)
      | true :: false :: true :: rest => some (.gt, rest)
      | _ => none := by rfl

@[simp]
private lemma decodeArithCmpAux_encodeArithCmp (c : ArithCmp) (rest : List Bool) :
    decodeArithCmpAux (encodeArithCmp c ++ rest) = some (c, rest) := by
  cases c <;> rfl

/-- Single-bit encoding of a variable `Var2`. -/
def encodeVar2 : Var2 → List Bool
  | .x => [false]
  | .y => [true]

theorem encodeVar2_def (v : Var2) :
    encodeVar2 v = match v with | .x => [false] | .y => [true] := by
  cases v <;> rfl

/-- Stream decoder for `encodeVar2`. -/
def decodeVar2Aux : List Bool → Option (Var2 × List Bool)
  | false :: rest => some (.x, rest)
  | true :: rest => some (.y, rest)
  | [] => none

theorem decodeVar2Aux_def (bs : List Bool) :
    decodeVar2Aux bs = match bs with
      | false :: rest => some (.x, rest) | true :: rest => some (.y, rest) | [] => none := by
  rcases bs with _ | ⟨b, rest⟩ <;> [rfl; cases b <;> rfl]

@[simp]
private lemma decodeVar2Aux_encodeVar2 (v : Var2) (rest : List Bool) :
    decodeVar2Aux (encodeVar2 v ++ rest) = some (v, rest) := by
  cases v <;> rfl

/-- Single-bit encoding of a guard orientation `GuardDir`. -/
def encodeGuardDir : GuardDir → List Bool
  | .fwd => [false]
  | .bwd => [true]

theorem encodeGuardDir_def (d : GuardDir) :
    encodeGuardDir d = match d with | .fwd => [false] | .bwd => [true] := by
  cases d <;> rfl

/-- Stream decoder for `encodeGuardDir`. -/
def decodeGuardDirAux : List Bool → Option (GuardDir × List Bool)
  | false :: rest => some (.fwd, rest)
  | true :: rest => some (.bwd, rest)
  | [] => none

theorem decodeGuardDirAux_def (bs : List Bool) :
    decodeGuardDirAux bs = match bs with
      | false :: rest => some (.fwd, rest) | true :: rest => some (.bwd, rest) | [] => none := by
  rcases bs with _ | ⟨b, rest⟩ <;> [rfl; cases b <;> rfl]

@[simp]
private lemma decodeGuardDirAux_encodeGuardDir (d : GuardDir) (rest : List Bool) :
    decodeGuardDirAux (encodeGuardDir d ++ rest) = some (d, rest) := by
  cases d <;> rfl

/-- Self-delimiting encoding of a directed binary guard `BinGuard V`. -/
def encodeBinGuard {V : RelVocab} (g : BinGuard V) : List Bool :=
  encodeFin g.rel ++ encodeGuardDir g.dir

theorem encodeBinGuard_def {V : RelVocab} (g : BinGuard V) :
    encodeBinGuard g = encodeFin g.rel ++ encodeGuardDir g.dir := by rfl

/-- Stream decoder for `BinGuard V`. -/
def decodeBinGuardAux (V : RelVocab) (bs : List Bool) : Option (BinGuard V × List Bool) :=
  (decodeFinAux V.numBinary bs).bind fun p ↦
    (decodeGuardDirAux p.2).map fun q ↦ (⟨p.1, q.1⟩, q.2)

theorem decodeBinGuardAux_def (V : RelVocab) (bs : List Bool) :
    decodeBinGuardAux V bs =
      (decodeFinAux V.numBinary bs).bind fun p ↦
        (decodeGuardDirAux p.2).map fun q ↦ (⟨p.1, q.1⟩, q.2) := by rfl

@[simp]
private lemma decodeBinGuardAux_encodeBinGuard {V : RelVocab} (g : BinGuard V) (rest : List Bool) :
    decodeBinGuardAux V (encodeBinGuard g ++ rest) = some (g, rest) := by
  rcases g with ⟨r, d⟩
  simp [encodeBinGuard_def, decodeBinGuardAux_def, List.append_assoc]

/-- Self-delimiting encoding of a relational vocabulary `RelVocab`. -/
def encodeRelVocab (V : RelVocab) : List Bool :=
  encodeNat V.numUnary ++ encodeNat V.numBinary

theorem encodeRelVocab_def (V : RelVocab) :
    encodeRelVocab V = encodeNat V.numUnary ++ encodeNat V.numBinary := by rfl

/-- Stream decoder for `RelVocab`. -/
def decodeRelVocabAux (bs : List Bool) : Option (RelVocab × List Bool) :=
  (decodeNatAux bs).bind fun p ↦ (decodeNatAux p.2).map fun q ↦ (⟨p.1, q.1⟩, q.2)

theorem decodeRelVocabAux_def (bs : List Bool) :
    decodeRelVocabAux bs =
      (decodeNatAux bs).bind fun p ↦ (decodeNatAux p.2).map fun q ↦ (⟨p.1, q.1⟩, q.2) := by rfl

@[simp]
private lemma decodeRelVocabAux_encodeRelVocab (V : RelVocab) (rest : List Bool) :
    decodeRelVocabAux (encodeRelVocab V ++ rest) = some (V, rest) := by
  rcases V with ⟨u, b⟩
  simp [encodeRelVocab_def, decodeRelVocabAux_def, List.append_assoc]

mutual
  /-- Self-delimiting encoding of a `Pres2Formula V` into `List Bool`. -/
  def encodePres2Formula {V : RelVocab} : Pres2Formula V → List Bool
    | .unary u v => [false, false, false] ++ encodeFin u ++ encodeVar2 v
    | .binary r v₁ v₂ => [false, false, true] ++ encodeFin r ++ encodeVar2 v₁ ++ encodeVar2 v₂
    | .eq v₁ v₂ => [false, true, false] ++ encodeVar2 v₁ ++ encodeVar2 v₂
    | .neg φ => [false, true, true] ++ encodePres2Formula φ
    | .and φ ψ => [true, false, false] ++ encodePres2Formula φ ++ encodePres2Formula ψ
    | .existsVar v φ => [true, false, true] ++ encodeVar2 v ++ encodePres2Formula φ
    | .guardedExists bv g φ =>
      [true, true, false] ++ encodeVar2 bv ++ encodeBinGuard g ++ encodePres2Formula φ
    | .presQuant fv localTerms globalTerms cmp rhs =>
      [true, true, true] ++ encodeVar2 fv ++
        encodeNat localTerms.length ++ encodeLocalTerms localTerms ++
        encodeNat globalTerms.length ++ encodeGlobalTerms globalTerms ++
        encodeArithCmp cmp ++ encodeInt rhs

  /-- Concatenation of encoded local Presburger counting terms. -/
  def encodeLocalTerms {V : RelVocab} : List (ℤ × BinGuard V × Pres2Formula V) → List Bool
    | [] => []
    | (c, g, ψ) :: rest =>
      encodeInt c ++ encodeBinGuard g ++ encodePres2Formula ψ ++ encodeLocalTerms rest

  /-- Concatenation of encoded global Presburger counting terms. -/
  def encodeGlobalTerms {V : RelVocab} : List (ℤ × Var2 × Pres2Formula V) → List Bool
    | [] => []
    | (c, w, ψ) :: rest =>
      encodeInt c ++ encodeVar2 w ++ encodePres2Formula ψ ++ encodeGlobalTerms rest
end

theorem encodePres2Formula_def {V : RelVocab} (φ : Pres2Formula V) :
    encodePres2Formula φ = match φ with
      | .unary u v => [false, false, false] ++ encodeFin u ++ encodeVar2 v
      | .binary r v₁ v₂ =>
        [false, false, true] ++ encodeFin r ++ encodeVar2 v₁ ++ encodeVar2 v₂
      | .eq v₁ v₂ => [false, true, false] ++ encodeVar2 v₁ ++ encodeVar2 v₂
      | .neg ψ => [false, true, true] ++ encodePres2Formula ψ
      | .and ψ₁ ψ₂ => [true, false, false] ++ encodePres2Formula ψ₁ ++ encodePres2Formula ψ₂
      | .existsVar v ψ => [true, false, true] ++ encodeVar2 v ++ encodePres2Formula ψ
      | .guardedExists bv g ψ =>
        [true, true, false] ++ encodeVar2 bv ++ encodeBinGuard g ++ encodePres2Formula ψ
      | .presQuant fv localTerms globalTerms cmp rhs =>
        [true, true, true] ++ encodeVar2 fv ++
          encodeNat localTerms.length ++ encodeLocalTerms localTerms ++
          encodeNat globalTerms.length ++ encodeGlobalTerms globalTerms ++
          encodeArithCmp cmp ++ encodeInt rhs := by
  cases φ <;> rw [encodePres2Formula]

theorem encodeLocalTerms_def {V : RelVocab} (ts : List (ℤ × BinGuard V × Pres2Formula V)) :
    encodeLocalTerms ts = match ts with
      | [] => []
      | (c, g, ψ) :: rest =>
        encodeInt c ++ encodeBinGuard g ++ encodePres2Formula ψ ++ encodeLocalTerms rest := by
  cases ts <;> rw [encodeLocalTerms]

theorem encodeGlobalTerms_def {V : RelVocab} (ts : List (ℤ × Var2 × Pres2Formula V)) :
    encodeGlobalTerms ts = match ts with
      | [] => []
      | (c, w, ψ) :: rest =>
        encodeInt c ++ encodeVar2 w ++ encodePres2Formula ψ ++ encodeGlobalTerms rest := by
  cases ts <;> rw [encodeGlobalTerms]

mutual
  /-- Fuel-bounded stream decoder for `Pres2Formula V`. -/
  def decodePres2FormulaAux (V : RelVocab) :
      ℕ → List Bool → Option (Pres2Formula V × List Bool)
    | 0, _ => none
    | _ + 1, false :: false :: false :: bs => do
      let (u, r₁) ← decodeFinAux V.numUnary bs
      let (v, r₂) ← decodeVar2Aux r₁
      return (.unary u v, r₂)
    | _ + 1, false :: false :: true :: bs => do
      let (r, r₁) ← decodeFinAux V.numBinary bs
      let (v₁, r₂) ← decodeVar2Aux r₁
      let (v₂, r₃) ← decodeVar2Aux r₂
      return (.binary r v₁ v₂, r₃)
    | _ + 1, false :: true :: false :: bs => do
      let (v₁, r₁) ← decodeVar2Aux bs
      let (v₂, r₂) ← decodeVar2Aux r₁
      return (.eq v₁ v₂, r₂)
    | fuel + 1, false :: true :: true :: bs =>
      (decodePres2FormulaAux V fuel bs).map fun p ↦ (.neg p.1, p.2)
    | fuel + 1, true :: false :: false :: bs => do
      let (φ, r₁) ← decodePres2FormulaAux V fuel bs
      let (ψ, r₂) ← decodePres2FormulaAux V fuel r₁
      return (.and φ ψ, r₂)
    | fuel + 1, true :: false :: true :: bs => do
      let (v, r₁) ← decodeVar2Aux bs
      let (φ, r₂) ← decodePres2FormulaAux V fuel r₁
      return (.existsVar v φ, r₂)
    | fuel + 1, true :: true :: false :: bs => do
      let (bv, r₁) ← decodeVar2Aux bs
      let (g, r₂) ← decodeBinGuardAux V r₁
      let (φ, r₃) ← decodePres2FormulaAux V fuel r₂
      return (.guardedExists bv g φ, r₃)
    | fuel + 1, true :: true :: true :: bs => do
      let (fv, r₁) ← decodeVar2Aux bs
      let (nLoc, r₂) ← decodeNatAux r₁
      let (localTerms, r₃) ← decodeLocalTermsAux V fuel nLoc r₂
      let (nGlob, r₄) ← decodeNatAux r₃
      let (globalTerms, r₅) ← decodeGlobalTermsAux V fuel nGlob r₄
      let (cmp, r₆) ← decodeArithCmpAux r₅
      let (rhs, r₇) ← decodeIntAux r₆
      return (.presQuant fv localTerms globalTerms cmp rhs, r₇)
    | _ + 1, _ => none

  /-- Fuel-bounded stream decoder for a fixed-length list of local Presburger terms. -/
  def decodeLocalTermsAux (V : RelVocab) (fuel : ℕ) :
      ℕ → List Bool → Option (List (ℤ × BinGuard V × Pres2Formula V) × List Bool)
    | 0, bs => some ([], bs)
    | n + 1, bs => do
      let (c, r₁) ← decodeIntAux bs
      let (g, r₂) ← decodeBinGuardAux V r₁
      let (ψ, r₃) ← decodePres2FormulaAux V fuel r₂
      let (rest, r₄) ← decodeLocalTermsAux V fuel n r₃
      return ((c, g, ψ) :: rest, r₄)

  /-- Fuel-bounded stream decoder for a fixed-length list of global Presburger terms. -/
  def decodeGlobalTermsAux (V : RelVocab) (fuel : ℕ) :
      ℕ → List Bool → Option (List (ℤ × Var2 × Pres2Formula V) × List Bool)
    | 0, bs => some ([], bs)
    | n + 1, bs => do
      let (c, r₁) ← decodeIntAux bs
      let (w, r₂) ← decodeVar2Aux r₁
      let (ψ, r₃) ← decodePres2FormulaAux V fuel r₂
      let (rest, r₄) ← decodeGlobalTermsAux V fuel n r₃
      return ((c, w, ψ) :: rest, r₄)
end

theorem decodePres2FormulaAux_def (V : RelVocab) (fuel : ℕ) (bs : List Bool) :
    decodePres2FormulaAux V fuel bs = match fuel, bs with
      | 0, _ => none
      | _ + 1, false :: false :: false :: rest => do
        let (u, r₁) ← decodeFinAux V.numUnary rest
        let (v, r₂) ← decodeVar2Aux r₁
        return (.unary u v, r₂)
      | _ + 1, false :: false :: true :: rest => do
        let (r, r₁) ← decodeFinAux V.numBinary rest
        let (v₁, r₂) ← decodeVar2Aux r₁
        let (v₂, r₃) ← decodeVar2Aux r₂
        return (.binary r v₁ v₂, r₃)
      | _ + 1, false :: true :: false :: rest => do
        let (v₁, r₁) ← decodeVar2Aux rest
        let (v₂, r₂) ← decodeVar2Aux r₁
        return (.eq v₁ v₂, r₂)
      | fuel' + 1, false :: true :: true :: rest =>
        (decodePres2FormulaAux V fuel' rest).map fun p ↦ (.neg p.1, p.2)
      | fuel' + 1, true :: false :: false :: rest => do
        let (φ, r₁) ← decodePres2FormulaAux V fuel' rest
        let (ψ, r₂) ← decodePres2FormulaAux V fuel' r₁
        return (.and φ ψ, r₂)
      | fuel' + 1, true :: false :: true :: rest => do
        let (v, r₁) ← decodeVar2Aux rest
        let (φ, r₂) ← decodePres2FormulaAux V fuel' r₁
        return (.existsVar v φ, r₂)
      | fuel' + 1, true :: true :: false :: rest => do
        let (bv, r₁) ← decodeVar2Aux rest
        let (g, r₂) ← decodeBinGuardAux V r₁
        let (φ, r₃) ← decodePres2FormulaAux V fuel' r₂
        return (.guardedExists bv g φ, r₃)
      | fuel' + 1, true :: true :: true :: rest => do
        let (fv, r₁) ← decodeVar2Aux rest
        let (nLoc, r₂) ← decodeNatAux r₁
        let (localTerms, r₃) ← decodeLocalTermsAux V fuel' nLoc r₂
        let (nGlob, r₄) ← decodeNatAux r₃
        let (globalTerms, r₅) ← decodeGlobalTermsAux V fuel' nGlob r₄
        let (cmp, r₆) ← decodeArithCmpAux r₅
        let (rhs, r₇) ← decodeIntAux r₆
        return (.presQuant fv localTerms globalTerms cmp rhs, r₇)
      | _ + 1, _ => none := by
  cases fuel with
  | zero => rw [decodePres2FormulaAux]
  | succ fuel' =>
    rcases bs with _ | ⟨b₁, _ | ⟨b₂, _ | ⟨b₃, rest⟩⟩⟩
    · rw [decodePres2FormulaAux] <;> simp
    · rw [decodePres2FormulaAux] <;> simp
    · rw [decodePres2FormulaAux] <;> simp
    · cases b₁ <;> cases b₂ <;> cases b₃ <;> rw [decodePres2FormulaAux]

theorem decodeLocalTermsAux_def (V : RelVocab) (fuel n : ℕ) (bs : List Bool) :
    decodeLocalTermsAux V fuel n bs = match n with
      | 0 => some ([], bs)
      | m + 1 => do
        let (c, r₁) ← decodeIntAux bs
        let (g, r₂) ← decodeBinGuardAux V r₁
        let (ψ, r₃) ← decodePres2FormulaAux V fuel r₂
        let (rest, r₄) ← decodeLocalTermsAux V fuel m r₃
        return ((c, g, ψ) :: rest, r₄) := by
  cases n <;> rw [decodeLocalTermsAux]

theorem decodeGlobalTermsAux_def (V : RelVocab) (fuel n : ℕ) (bs : List Bool) :
    decodeGlobalTermsAux V fuel n bs = match n with
      | 0 => some ([], bs)
      | m + 1 => do
        let (c, r₁) ← decodeIntAux bs
        let (w, r₂) ← decodeVar2Aux r₁
        let (ψ, r₃) ← decodePres2FormulaAux V fuel r₂
        let (rest, r₄) ← decodeGlobalTermsAux V fuel m r₃
        return ((c, w, ψ) :: rest, r₄) := by
  cases n <;> rw [decodeGlobalTermsAux]

mutual
  private def formulaSize {V : RelVocab} : Pres2Formula V → ℕ
    | .unary _ _ => 1
    | .binary _ _ _ => 1
    | .eq _ _ => 1
    | .neg φ => formulaSize φ + 1
    | .and φ ψ => formulaSize φ + formulaSize ψ + 1
    | .existsVar _ φ => formulaSize φ + 1
    | .guardedExists _ _ φ => formulaSize φ + 1
    | .presQuant _ localTerms globalTerms _ _ =>
      localTermsSize localTerms + globalTermsSize globalTerms + 1

  private def localTermsSize {V : RelVocab} : List (ℤ × BinGuard V × Pres2Formula V) → ℕ
    | [] => 0
    | (_, _, ψ) :: rest => formulaSize ψ + 1 + localTermsSize rest

  private def globalTermsSize {V : RelVocab} : List (ℤ × Var2 × Pres2Formula V) → ℕ
    | [] => 0
    | (_, _, ψ) :: rest => formulaSize ψ + 1 + globalTermsSize rest
end

private lemma formulaSize_pos {V : RelVocab} (φ : Pres2Formula V) : 1 ≤ formulaSize φ := by
  cases φ <;> simp [formulaSize]

mutual
  private lemma formulaSize_le_encode_length {V : RelVocab} :
      ∀ φ : Pres2Formula V, formulaSize φ ≤ (encodePres2Formula φ).length
    | .unary _ _ | .binary _ _ _ | .eq _ _ => by rw [encodePres2Formula_def]; simp [formulaSize]
    | .neg φ => by
      have h := formulaSize_le_encode_length φ; rw [encodePres2Formula_def]
      simp only [formulaSize, List.length_append, List.length_cons, List.length_nil]; omega
    | .and φ ψ => by
      have h₁ := formulaSize_le_encode_length φ; have h₂ := formulaSize_le_encode_length ψ
      rw [encodePres2Formula_def]
      simp only [formulaSize, List.length_append, List.length_cons, List.length_nil]; omega
    | .existsVar _ φ | .guardedExists _ _ φ => by
      have h := formulaSize_le_encode_length φ; rw [encodePres2Formula_def]
      simp only [formulaSize, List.length_append, List.length_cons, List.length_nil]; omega
    | .presQuant _ localTerms globalTerms _ _ => by
      have h₁ := localTermsSize_le_encode_length localTerms
      have h₂ := globalTermsSize_le_encode_length globalTerms
      rw [encodePres2Formula_def]
      simp only [formulaSize, List.length_append, List.length_cons, List.length_nil]; omega

  private lemma localTermsSize_le_encode_length {V : RelVocab} :
      ∀ ts : List (ℤ × BinGuard V × Pres2Formula V),
        localTermsSize ts ≤ (encodeLocalTerms ts).length
    | [] => by rw [encodeLocalTerms_def]; simp [localTermsSize]
    | (c, _, ψ) :: rest => by
      have hψ := formulaSize_le_encode_length ψ
      have hrest := localTermsSize_le_encode_length rest
      have hc := encodeInt_length_pos c
      rw [encodeLocalTerms_def]; simp only [localTermsSize, List.length_append]; omega

  private lemma globalTermsSize_le_encode_length {V : RelVocab} :
      ∀ ts : List (ℤ × Var2 × Pres2Formula V),
        globalTermsSize ts ≤ (encodeGlobalTerms ts).length
    | [] => by rw [encodeGlobalTerms_def]; simp [globalTermsSize]
    | (c, _, ψ) :: rest => by
      have hψ := formulaSize_le_encode_length ψ
      have hrest := globalTermsSize_le_encode_length rest
      have hc := encodeInt_length_pos c
      rw [encodeGlobalTerms_def]; simp only [globalTermsSize, List.length_append]; omega
end

mutual
  private lemma decodePres2FormulaAux_encode (V : RelVocab) :
      ∀ (φ : Pres2Formula V) (fuel : ℕ) (rest : List Bool),
        formulaSize φ ≤ fuel →
        decodePres2FormulaAux V fuel (encodePres2Formula φ ++ rest) = some (φ, rest)
    | φ, 0, _, hfuel => by have := formulaSize_pos φ; omega
    | .unary _ _, _ + 1, _, _ | .binary _ _ _, _ + 1, _, _ | .eq _ _, _ + 1, _, _ => by
      rw [encodePres2Formula_def, decodePres2FormulaAux_def]; simp [List.append_assoc]
    | .neg φ, fuel + 1, rest, hfuel => by
      simp only [formulaSize] at hfuel
      have hφ := decodePres2FormulaAux_encode V φ fuel rest (by omega)
      rw [encodePres2Formula_def, decodePres2FormulaAux_def]; simp [hφ]
    | .and φ ψ, fuel + 1, rest, hfuel => by
      simp only [formulaSize] at hfuel
      have hψ := decodePres2FormulaAux_encode V ψ fuel rest (by omega)
      have hφ := decodePres2FormulaAux_encode V φ fuel (encodePres2Formula ψ ++ rest) (by omega)
      rw [encodePres2Formula_def, decodePres2FormulaAux_def]; simp [List.append_assoc, hφ, hψ]
    | .existsVar _ φ, fuel + 1, rest, hfuel
    | .guardedExists _ _ φ, fuel + 1, rest, hfuel => by
      simp only [formulaSize] at hfuel
      have hφ := decodePres2FormulaAux_encode V φ fuel rest (by omega)
      rw [encodePres2Formula_def, decodePres2FormulaAux_def]; simp [List.append_assoc, hφ]
    | .presQuant _ localTerms globalTerms cmp rhs, fuel + 1, rest, hfuel => by
      simp only [formulaSize] at hfuel
      have hloc := decodeLocalTermsAux_encode V fuel localTerms
        (encodeNat globalTerms.length ++ encodeGlobalTerms globalTerms ++
          encodeArithCmp cmp ++ encodeInt rhs ++ rest) (by omega)
      have hglob := decodeGlobalTermsAux_encode V fuel globalTerms
        (encodeArithCmp cmp ++ encodeInt rhs ++ rest) (by omega)
      simp only [List.append_assoc] at hloc hglob
      rw [encodePres2Formula_def, decodePres2FormulaAux_def]; simp [List.append_assoc, hloc, hglob]

  private lemma decodeLocalTermsAux_encode (V : RelVocab) (fuel : ℕ) :
      ∀ (ts : List (ℤ × BinGuard V × Pres2Formula V)) (rest : List Bool),
        localTermsSize ts ≤ fuel →
        decodeLocalTermsAux V fuel ts.length (encodeLocalTerms ts ++ rest) = some (ts, rest)
    | [], rest, _ => by simp [encodeLocalTerms_def, decodeLocalTermsAux_def]
    | (_, _, ψ) :: rest, tail, hfuel => by
      simp only [localTermsSize] at hfuel
      have hψ := decodePres2FormulaAux_encode V ψ fuel (encodeLocalTerms rest ++ tail) (by omega)
      have hrest := decodeLocalTermsAux_encode V fuel rest tail (by omega)
      rw [encodeLocalTerms_def, List.length_cons, decodeLocalTermsAux_def]
      simp [List.append_assoc, hψ, hrest]

  private lemma decodeGlobalTermsAux_encode (V : RelVocab) (fuel : ℕ) :
      ∀ (ts : List (ℤ × Var2 × Pres2Formula V)) (rest : List Bool),
        globalTermsSize ts ≤ fuel →
        decodeGlobalTermsAux V fuel ts.length (encodeGlobalTerms ts ++ rest) = some (ts, rest)
    | [], rest, _ => by simp [encodeGlobalTerms_def, decodeGlobalTermsAux_def]
    | (_, _, ψ) :: rest, tail, hfuel => by
      simp only [globalTermsSize] at hfuel
      have hψ := decodePres2FormulaAux_encode V ψ fuel (encodeGlobalTerms rest ++ tail) (by omega)
      have hrest := decodeGlobalTermsAux_encode V fuel rest tail (by omega)
      rw [encodeGlobalTerms_def, List.length_cons, decodeGlobalTermsAux_def]
      simp [List.append_assoc, hψ, hrest]
end

/-- Canonical self-delimiting binary encoding of a `Pres2Instance` into `List Bool`. -/
def encodePres2Instance (p : Pres2Instance) : List Bool :=
  encodeRelVocab p.1 ++ encodePres2Formula p.2

theorem encodePres2Instance_def (p : Pres2Instance) :
    encodePres2Instance p = encodeRelVocab p.1 ++ encodePres2Formula p.2 := by rfl

@[simp]
theorem encodePres2Instance_mk (V : RelVocab) (φ : Pres2Formula V) :
    encodePres2Instance ⟨V, φ⟩ = encodeRelVocab V ++ encodePres2Formula φ := by rfl

/-- Constructive left-inverse decoder from `List Bool` to `Option Pres2Instance`. -/
def decodePres2Instance (bs : List Bool) : Option Pres2Instance :=
  match decodeRelVocabAux bs with
  | some (V, rest) =>
    match decodePres2FormulaAux V rest.length rest with
    | some (φ, []) => some ⟨V, φ⟩
    | _ => none
  | none => none

theorem decodePres2Instance_def (bs : List Bool) :
    decodePres2Instance bs =
      match decodeRelVocabAux bs with
      | some (V, rest) =>
        match decodePres2FormulaAux V rest.length rest with
        | some (φ, []) => some ⟨V, φ⟩
        | _ => none
      | none => none := by rfl

/-- Left-inverse roundtrip identity for `encodePres2Instance` and `decodePres2Instance`. -/
@[simp]
theorem decodePres2Instance_encode (p : Pres2Instance) :
    decodePres2Instance (encodePres2Instance p) = some p := by
  rcases p with ⟨V, φ⟩
  rw [encodePres2Instance_mk, decodePres2Instance_def, decodeRelVocabAux_encodeRelVocab]
  dsimp only
  have hlen := formulaSize_le_encode_length φ
  have hdec := decodePres2FormulaAux_encode V φ (encodePres2Formula φ).length [] hlen
  rw [List.append_nil] at hdec; rw [hdec]

/-- Injectivity of `encodePres2Instance`. -/
theorem encodePres2Instance_injective : Function.Injective encodePres2Instance := by
  intro p₁ p₂ heq
  have h := congrArg decodePres2Instance heq
  simpa only [decodePres2Instance_encode, Option.some.injEq] using h

/-- Every encoded `Pres2Instance` is nonempty. -/
theorem encodePres2Instance_nonempty (p : Pres2Instance) : encodePres2Instance p ≠ [] := by
  rcases p with ⟨⟨u, b⟩, φ⟩
  simp [encodePres2Instance_mk, encodeRelVocab_def, encodeNat_ne_nil u]

/-! ### 2. Decidability Predicate on `Pres2Instance` Languages -/

/-- A language `L : Set Pres2Instance` is decidable if the image of `L` under
`encodePres2Instance` is a computable predicate on `List Bool`. -/
def IsDecidablePres2Language (L : Set Pres2Instance) : Prop :=
  ComputablePred (fun bs : List Bool ↦ ∃ p ∈ L, encodePres2Instance p = bs)

theorem isDecidablePres2Language_def (L : Set Pres2Instance) :
    IsDecidablePres2Language L =
      ComputablePred (fun bs : List Bool ↦ ∃ p ∈ L, encodePres2Instance p = bs) := by rfl

@[simp]
theorem isDecidablePres2Language_iff (L : Set Pres2Instance) :
    IsDecidablePres2Language L ↔
      ComputablePred (fun bs : List Bool ↦ ∃ p ∈ L, encodePres2Instance p = bs) := Iff.rfl

/-- Any `Pres2Instance` language whose encoded image is recognized by a computable Boolean
decider `d : List Bool → Bool` is decidable. -/
theorem isDecidablePres2Language_of_computable_decider {L : Set Pres2Instance}
    (d : List Bool → Bool) (hd : Computable d)
    (hiff : ∀ bs : List Bool, (∃ p ∈ L, encodePres2Instance p = bs) ↔ d bs = true) :
    IsDecidablePres2Language L := by
  rw [isDecidablePres2Language_iff]
  exact ComputablePred.computable_iff.mpr ⟨d, hd, funext fun bs ↦ propext (hiff bs)⟩

/-- The empty `Pres2Instance` language is decidable. -/
theorem isDecidablePres2Language_empty :
    IsDecidablePres2Language (∅ : Set Pres2Instance) :=
  isDecidablePres2Language_of_computable_decider (fun _ ↦ false) (Computable.const false)
    (fun bs ↦ by simp)

/-! ### 3. Canonical Satisfiability Decision Languages, Inclusions, and Witnesses -/

/-- The finite satisfiability decision language for $\mathrm{GandLP}^2$ sentences. -/
def gandLP2SatSet : Set Pres2Instance :=
  {p | p.2.IsSentence ∧ p.2.IsGandLP2 ∧ p.2.HasFiniteModel}

theorem gandLP2SatSet_def :
    gandLP2SatSet = {p | p.2.IsSentence ∧ p.2.IsGandLP2 ∧ p.2.HasFiniteModel} := by rfl

@[simp] theorem mem_gandLP2SatSet_iff (p : Pres2Instance) :
    p ∈ gandLP2SatSet ↔ p.2.IsSentence ∧ p.2.IsGandLP2 ∧ p.2.HasFiniteModel := Iff.rfl

/-- The asymmetric finite satisfiability decision language for $\mathrm{GandLP}^2$ sentences. -/
def gandLP2AsymSatSet : Set Pres2Instance :=
  {p | p.2.IsSentence ∧ p.2.IsGandLP2 ∧ p.2.HasAsymmetricModel}

theorem gandLP2AsymSatSet_def :
    gandLP2AsymSatSet = {p | p.2.IsSentence ∧ p.2.IsGandLP2 ∧ p.2.HasAsymmetricModel} := by rfl

@[simp] theorem mem_gandLP2AsymSatSet_iff (p : Pres2Instance) :
    p ∈ gandLP2AsymSatSet ↔ p.2.IsSentence ∧ p.2.IsGandLP2 ∧ p.2.HasAsymmetricModel := Iff.rfl

/-- The finite satisfiability decision language for $\mathrm{GP}^2$ sentences. -/
def gp2SatSet : Set Pres2Instance :=
  {p | p.2.IsSentence ∧ p.2.IsGP2 ∧ p.2.HasFiniteModel}

theorem gp2SatSet_def :
    gp2SatSet = {p | p.2.IsSentence ∧ p.2.IsGP2 ∧ p.2.HasFiniteModel} := by rfl

@[simp] theorem mem_gp2SatSet_iff (p : Pres2Instance) :
    p ∈ gp2SatSet ↔ p.2.IsSentence ∧ p.2.IsGP2 ∧ p.2.HasFiniteModel := Iff.rfl

/-- The finite satisfiability decision language for $\mathrm{OutP}^2$ sentences. -/
def outP2SatSet : Set Pres2Instance :=
  {p | p.2.IsSentence ∧ p.2.IsOutP2 ∧ p.2.HasFiniteModel}

theorem outP2SatSet_def :
    outP2SatSet = {p | p.2.IsSentence ∧ p.2.IsOutP2 ∧ p.2.HasFiniteModel} := by rfl

@[simp] theorem mem_outP2SatSet_iff (p : Pres2Instance) :
    p ∈ outP2SatSet ↔ p.2.IsSentence ∧ p.2.IsOutP2 ∧ p.2.HasFiniteModel := Iff.rfl

/-- The finite satisfiability decision language for $\mathrm{OutGandLP}^2$ sentences. -/
def outGandLP2SatSet : Set Pres2Instance :=
  {p | p.2.IsSentence ∧ p.2.IsOutGandLP2 ∧ p.2.HasFiniteModel}

theorem outGandLP2SatSet_def :
    outGandLP2SatSet = {p | p.2.IsSentence ∧ p.2.IsOutGandLP2 ∧ p.2.HasFiniteModel} := by rfl

@[simp] theorem mem_outGandLP2SatSet_iff (p : Pres2Instance) :
    p ∈ outGandLP2SatSet ↔ p.2.IsSentence ∧ p.2.IsOutGandLP2 ∧ p.2.HasFiniteModel := Iff.rfl

/-- Finite satisfiability of $\mathrm{GP}^2$ embeds into $\mathrm{GandLP}^2$. -/
theorem gp2SatSet_subset_gandLP2SatSet : gp2SatSet ⊆ gandLP2SatSet := fun _ hp ↦
  ⟨hp.1, hp.2.1.isGandLP2, hp.2.2⟩

/-- Finite satisfiability of $\mathrm{OutGandLP}^2$ embeds into $\mathrm{OutP}^2$. -/
theorem outGandLP2SatSet_subset_outP2SatSet : outGandLP2SatSet ⊆ outP2SatSet := fun _ hp ↦
  ⟨hp.1, hp.2.1.isOutP2, hp.2.2⟩

/-- Finite satisfiability of $\mathrm{OutGandLP}^2$ embeds into $\mathrm{GandLP}^2$. -/
theorem outGandLP2SatSet_subset_gandLP2SatSet : outGandLP2SatSet ⊆ gandLP2SatSet := fun _ hp ↦
  ⟨hp.1, hp.2.1.isGandLP2, hp.2.2⟩

/-- Asymmetric finite satisfiability of $\mathrm{GandLP}^2$ embeds into finite satisfiability of
$\mathrm{GandLP}^2$. -/
theorem gandLP2AsymSatSet_subset_gandLP2SatSet : gandLP2AsymSatSet ⊆ gandLP2SatSet := by
  rintro p ⟨h1, h2, k, hk, G, _, hG⟩
  exact ⟨h1, h2, k, hk, G, hG⟩

/-- Positive non-vacuity witness for `outGandLP2SatSet`. -/
theorem exampleGandLP2Instance_mem_outGandLP2SatSet :
    (⟨RelVocab.coloredGraph 2, exampleGandLP2Sentence⟩ : Pres2Instance) ∈ outGandLP2SatSet := by
  rw [mem_outGandLP2SatSet_iff]
  rcases exampleGandLP2Sentence_hasAsymmetricModel with ⟨hk, G, _, hG⟩
  exact ⟨exampleGandLP2Sentence_isSentence, exampleGandLP2Sentence_isOutGandLP2, ⟨2, hk, G, hG⟩⟩

/-- Positive non-vacuity witness for `gandLP2SatSet`. -/
theorem exampleGandLP2Instance_mem_gandLP2SatSet :
    (⟨RelVocab.coloredGraph 2, exampleGandLP2Sentence⟩ : Pres2Instance) ∈ gandLP2SatSet :=
  outGandLP2SatSet_subset_gandLP2SatSet exampleGandLP2Instance_mem_outGandLP2SatSet

/-- Positive non-vacuity witness for `gandLP2AsymSatSet`. -/
theorem exampleGandLP2Instance_mem_gandLP2AsymSatSet :
    (⟨RelVocab.coloredGraph 2, exampleGandLP2Sentence⟩ : Pres2Instance) ∈ gandLP2AsymSatSet := by
  rw [mem_gandLP2AsymSatSet_iff]
  exact ⟨exampleGandLP2Sentence_isSentence, exampleGandLP2Sentence_isGandLP2,
    ⟨2, exampleGandLP2Sentence_hasAsymmetricModel⟩⟩

/-- Negative non-vacuity witness showing `⟨V, ⊥⟩ ∉ gandLP2SatSet` for every vocabulary `V`. -/
theorem botInstance_not_mem_gandLP2SatSet (V : RelVocab) :
    (⟨V, Pres2Formula.bot⟩ : Pres2Instance) ∉ gandLP2SatSet := by
  intro h
  rw [mem_gandLP2SatSet_iff] at h
  rcases h.2.2 with ⟨k, hk, G, hG⟩
  exact (Pres2Formula.satisfies_bot G (fun _ ↦ ⟨0, hk⟩)) (hG (fun _ ↦ ⟨0, hk⟩))

end

end FirstOrder.PresburgerTwoVar
