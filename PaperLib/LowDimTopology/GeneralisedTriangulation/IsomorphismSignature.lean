/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LowDimTopology.GeneralisedTriangulation.Basic

import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FinCases

/-!
# Canonical Spanning-Tree Isomorphism Signatures and Decidable Certificates

This module formalizes Burton's printable base-$64$ isomorphism signature encoding for generalised
$d$-dimensional triangulations together with decidable certificate checkers for orientability,
face injectivity, and exact $f$-vectors:

1. **Regina printable base-$64$ alphabet**: `LowDimTopology.reginaBase64Decode` and
   `LowDimTopology.reginaBase64Encode` map between printable ASCII characters
   (`a`–`z`, `A`–`Z`, `0`–`9`, `+`, `-`) and `Fin 64`, with mutual inverse theorems
   `reginaBase64Decode_encode` and `reginaBase64Encode_decode`.
2. **Lexicographic permutation ranking and unranking**: `LowDimTopology.permOfLexIndex` and
   `LowDimTopology.lexIndexOfPerm` establish a computable bijection between `{0, ..., m! - 1}` and
   `Equiv.Perm (Fin m)` ordered lexicographically by image tuples `(π 0, ..., π (m - 1))`, with
   mutual inverse theorems `lexIndexOfPerm_permOfLexIndex`, `permOfLexIndex_lexIndexOfPerm`, and
   `permOfLexIndex_zero`.
3. **Sequential isomorphism signature reconstruction**: `LowDimTopology.decodeIsomorphismSignature`
   decodes the simplex count $n < 63$, packed base-$4$ facet action trits, destination simplex
   indices, and little-endian permutation indices into a verified `GeneralisedTriangulation n d`,
   and `LowDimTopology.isFacetClosed_of_hasNoBoundaryTrit` proves closedness when no boundary trit
   occurs.
4. **Decidable orientation and local frame certificates**:
   `LowDimTopology.GeneralisedTriangulation.checkOrientation`,
   `LowDimTopology.GeneralisedTriangulation.checkLocalFrameCertificate`, and
   `LowDimTopology.GeneralisedTriangulation.checkIsFaceInjective` decide orientability,
   face injectivity, and exact $k$-face counts from finite simplex sign and local frame tables.

## Main declarations

* `LowDimTopology.reginaBase64Decode`, `LowDimTopology.reginaBase64Encode`,
  `LowDimTopology.reginaBase64Decode_encode`, `LowDimTopology.reginaBase64Encode_decode`:
  Regina printable base-$64$ alphabet and round-trip identities.
* `LowDimTopology.permOfLexIndex`, `LowDimTopology.lexIndexOfPerm`,
  `LowDimTopology.lexIndexOfPerm_permOfLexIndex`, `LowDimTopology.permOfLexIndex_lexIndexOfPerm`,
  `LowDimTopology.permOfLexIndex_zero`: lexicographic permutation ranking and unranking on `Fin m`.
* `LowDimTopology.decodeIsomorphismSignature`, `LowDimTopology.IsWellFormedIsoSig`,
  `LowDimTopology.HasNoBoundaryTrit`, `LowDimTopology.isFacetClosed_of_hasNoBoundaryTrit`:
  sequential Regina isomorphism signature reconstruction and closedness soundness.
* `LowDimTopology.GeneralisedTriangulation.checkOrientation`,
  `LowDimTopology.GeneralisedTriangulation.isOrientable_of_checkOrientation`,
  `LowDimTopology.GeneralisedTriangulation.LocalFrameCertificate`,
  `LowDimTopology.GeneralisedTriangulation.checkLocalFrameCertificate`,
  `LowDimTopology.GeneralisedTriangulation.no_self_symmetry_of_checkLocalFrameCertificate`,
  `LowDimTopology.GeneralisedTriangulation.faceNumber_eq_of_checkLocalFrameCertificate`,
  `LowDimTopology.GeneralisedTriangulation.checkIsFaceInjective`,
  `LowDimTopology.GeneralisedTriangulation.isFaceInjective_of_checkIsFaceInjective`:
  decidable certificate verification for orientability, face injectivity, and $f$-vectors.
-/

@[expose] public section

namespace LowDimTopology

/-! ### 1. Regina Printable Base-64 Alphabet -/

/-- Decode a printable ASCII character in Regina's base-64 alphabet (`a`–`z` → `0`–`25`,
`A`–`Z` → `26`–`51`, `0`–`9` → `52`–`61`, `+` → `62`, `-` → `63`). -/
def reginaBase64Decode (c : Char) : Option (Fin 64) :=
  if hlo : 97 ≤ c.toNat ∧ c.toNat ≤ 122 then
    some ⟨c.toNat - 97, by omega⟩
  else if hup : 65 ≤ c.toNat ∧ c.toNat ≤ 90 then
    some ⟨c.toNat - 65 + 26, by omega⟩
  else if hdg : 48 ≤ c.toNat ∧ c.toNat ≤ 57 then
    some ⟨c.toNat - 48 + 52, by omega⟩
  else if c = '+' then
    some ⟨62, by omega⟩
  else if c = '-' then
    some ⟨63, by omega⟩
  else
    none

/-- Encode a value in `Fin 64` as a printable ASCII character in Regina's base-64 alphabet. -/
def reginaBase64Encode (x : Fin 64) : Char :=
  if x.val < 26 then
    Char.ofNat (97 + x.val)
  else if x.val < 52 then
    Char.ofNat (65 + (x.val - 26))
  else if x.val < 62 then
    Char.ofNat (48 + (x.val - 52))
  else if x.val = 62 then
    '+'
  else
    '-'

/-- Decoding an encoded Regina base-64 symbol recovers the original element of `Fin 64`. -/
@[simp, grind =]
theorem reginaBase64Decode_encode (x : Fin 64) :
    reginaBase64Decode (reginaBase64Encode x) = some x := by
  fin_cases x <;> decide

/-- Encoding a successfully decoded character recovers the original character. -/
theorem reginaBase64Encode_decode {c : Char} {x : Fin 64} (h : reginaBase64Decode c = some x) :
    reginaBase64Encode x = c := by
  unfold reginaBase64Decode at h
  split_ifs at h with hlo hup hdg hplus hminus
  · obtain ⟨rfl⟩ := Option.some.inj h
    have h1 : c.toNat - 97 < 26 := by omega
    have h2 : 97 + (c.toNat - 97) = c.toNat := by omega
    dsimp only [reginaBase64Encode]
    simp [h1, h2]
  · obtain ⟨rfl⟩ := Option.some.inj h
    have h1 : ¬ (c.toNat - 65 + 26 < 26) := by omega
    have h2 : c.toNat - 65 + 26 < 52 := by omega
    have h3 : 65 + (c.toNat - 65) = c.toNat := by omega
    dsimp only [reginaBase64Encode]
    simp [h1, h2, h3]
  · obtain ⟨rfl⟩ := Option.some.inj h
    have h1 : ¬ (c.toNat - 48 + 52 < 26) := by omega
    have h2 : ¬ (c.toNat - 48 + 52 < 52) := by omega
    have h3 : c.toNat - 48 + 52 < 62 := by omega
    have h4 : 48 + (c.toNat - 48) = c.toNat := by omega
    dsimp only [reginaBase64Encode]
    simp [h1, h2, h3, h4]
  · obtain ⟨rfl⟩ := Option.some.inj h
    subst hplus
    decide
  · obtain ⟨rfl⟩ := Option.some.inj h
    subst hminus
    decide

/-! ### 2. Lexicographic Permutation Ranking and Unranking on `Fin m` -/

/-- Inverse of `Fin.succAbove p` on elements `x ≠ p`. -/
def predOfSuccAbove {k : ℕ} (p x : Fin (k + 1)) (hxp : x ≠ p) : Fin k :=
  if hlt : x < p then
    x.castPred (Fin.ne_last_of_lt hlt)
  else
    x.pred fun hx0 ↦
      hxp (Fin.ext (by
        have hge : p.val ≤ x.val := Fin.not_lt.mp hlt
        simp [hx0] at hge
        omega))

private theorem succAbove_predOfSuccAbove {k : ℕ} (p x : Fin (k + 1)) (hxp : x ≠ p) :
    p.succAbove (predOfSuccAbove p x hxp) = x := by
  unfold predOfSuccAbove
  split_ifs with hlt
  · rw [Fin.succAbove_of_castSucc_lt _ _ hlt, Fin.castSucc_castPred]
  · have hgt : p < x := lt_of_le_of_ne (Fin.not_lt.mp hlt) (Ne.symm hxp)
    have hx0 : x ≠ 0 := Fin.ne_zero_of_lt hgt
    have hle : p ≤ (x.pred hx0).castSucc := by
      rw [Fin.le_iff_val_le_val, Fin.val_castSucc, Fin.val_pred]
      have : p.val < x.val := hgt
      omega
    rw [Fin.succAbove_of_le_castSucc _ _ hle, Fin.succ_pred]

private theorem predOfSuccAbove_succAbove {k : ℕ} (p : Fin (k + 1)) (y : Fin k) :
    predOfSuccAbove p (p.succAbove y) (Fin.succAbove_ne p y) = y := by
  unfold predOfSuccAbove
  split_ifs with hlt
  · have hlt' : y.castSucc < p := by
      by_contra hge
      rw [Fin.succAbove_of_le_castSucc _ _ (Fin.not_lt.mp hge)] at hlt
      exact absurd hlt (not_lt_of_ge (le_trans (Fin.not_lt.mp hge) (Fin.castSucc_le_succ y)))
    have h1 : p.succAbove y = y.castSucc := Fin.succAbove_of_castSucc_lt _ _ hlt'
    ext
    simp [h1]
  · have hle : p ≤ y.castSucc := by
      by_contra hlt'
      have hlt'' : y.castSucc < p := Fin.not_le.mp hlt'
      exact hlt (by rwa [Fin.succAbove_of_castSucc_lt _ _ hlt''])
    have h1 : p.succAbove y = y.succ := Fin.succAbove_of_le_castSucc _ _ hle
    ext
    simp [h1]

/-- Prepend initial image `p : Fin (k + 1)` to a permutation `σ : Equiv.Perm (Fin k)`. -/
def consPerm {k : ℕ} (p : Fin (k + 1)) (σ : Equiv.Perm (Fin k)) :
    Equiv.Perm (Fin (k + 1)) where
  toFun := Fin.cases p (fun j ↦ p.succAbove (σ j))
  invFun x :=
    if hxp : x = p then 0
    else (σ.symm (predOfSuccAbove p x hxp)).succ
  left_inv i := by
    induction i using Fin.cases with
    | zero => simp
    | succ j =>
      simp only [Fin.cases_succ, dite_eq_right (Fin.succAbove_ne p (σ j)),
        predOfSuccAbove_succAbove, Equiv.symm_apply_apply]
  right_inv x := by
    by_cases hxp : x = p
    · simp [hxp]
    · simp [hxp, succAbove_predOfSuccAbove]

private theorem consPerm_zero {k : ℕ} (p : Fin (k + 1)) (σ : Equiv.Perm (Fin k)) :
    consPerm p σ 0 = p := rfl

private theorem consPerm_succ {k : ℕ} (p : Fin (k + 1)) (σ : Equiv.Perm (Fin k)) (j : Fin k) :
    consPerm p σ j.succ = p.succAbove (σ j) := rfl

/-- Nonzero witness for `π (j.succ)` relative to `π 0`. -/
theorem tailPerm_succ_ne_zero {k : ℕ} (π : Equiv.Perm (Fin (k + 1))) (j : Fin k) :
    π j.succ ≠ π 0 := fun h ↦ Fin.succ_ne_zero j (π.injective h)

/-- Nonzero witness for `π.symm ((π 0).succAbove y)`. -/
theorem tailPerm_ne_zero {k : ℕ} (π : Equiv.Perm (Fin (k + 1))) (y : Fin k) :
    π.symm ((π 0).succAbove y) ≠ 0 := fun h0 ↦ by
  have h := congrArg π h0
  simp only [Equiv.apply_symm_apply] at h
  exact Fin.succAbove_ne (π 0) y h

/-- Restrict a permutation `π : Equiv.Perm (Fin (k + 1))` to `Fin k` by removing `0 ↦ π 0`. -/
def tailPerm {k : ℕ} (π : Equiv.Perm (Fin (k + 1))) : Equiv.Perm (Fin k) where
  toFun j := predOfSuccAbove (π 0) (π j.succ) (tailPerm_succ_ne_zero π j)
  invFun y := (π.symm ((π 0).succAbove y)).pred (tailPerm_ne_zero π y)
  left_inv j := by
    dsimp only
    ext
    simp [succAbove_predOfSuccAbove]
  right_inv y := by
    dsimp only
    ext
    simp [predOfSuccAbove_succAbove]

private theorem consPerm_tailPerm {k : ℕ} (π : Equiv.Perm (Fin (k + 1))) :
    consPerm (π 0) (tailPerm π) = π := by
  ext i
  induction i using Fin.cases with
  | zero => rfl
  | succ j =>
    simp [consPerm_succ, tailPerm, succAbove_predOfSuccAbove]

/-- Unrank a natural number `idx` into the `idx`-th permutation of `Fin m` in lexicographic order
of image tuples `(π 0, ..., π (m - 1))` (reduced modulo `m!`). -/
def permOfLexIndex : (m : ℕ) → ℕ → Equiv.Perm (Fin m)
  | 0, _ => 1
  | k + 1, idx =>
    let f := k.factorial
    let q := idx / f
    let r := idx % f
    let p : Fin (k + 1) := ⟨q % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩
    consPerm p (permOfLexIndex k r)

/-- Rank a permutation `π : Equiv.Perm (Fin m)` to its zero-based lexicographic index in
`{0, ..., m! - 1}` via its Lehmer code. -/
def lexIndexOfPerm : (m : ℕ) → Equiv.Perm (Fin m) → ℕ
  | 0, _ => 0
  | k + 1, π => (π 0).val * k.factorial + lexIndexOfPerm k (tailPerm π)

/-- Every permutation of `Fin m` has lexicographic rank strictly below `m!`. -/
theorem lexIndexOfPerm_lt_factorial :
    ∀ (m : ℕ) (π : Equiv.Perm (Fin m)), lexIndexOfPerm m π < m.factorial
  | 0, _ => Nat.zero_lt_one
  | k + 1, π => by
    simp only [lexIndexOfPerm, Nat.factorial_succ]
    have hrem : lexIndexOfPerm k (tailPerm π) < k.factorial :=
      lexIndexOfPerm_lt_factorial k (tailPerm π)
    have hp : (π 0).val ≤ k := Nat.lt_succ_iff.mp (π 0).isLt
    calc (π 0).val * k.factorial + lexIndexOfPerm k (tailPerm π)
        < (π 0).val * k.factorial + k.factorial := Nat.add_lt_add_left hrem _
      _ = ((π 0).val + 1) * k.factorial := by ring
      _ ≤ (k + 1) * k.factorial := Nat.mul_le_mul_right _ (Nat.succ_le_succ hp)

/-- Ranking the `idx`-th permutation recovers `idx` whenever `idx < m!`. -/
theorem lexIndexOfPerm_permOfLexIndex :
    ∀ {m idx : ℕ}, idx < m.factorial → lexIndexOfPerm m (permOfLexIndex m idx) = idx
  | 0, idx, hidx => by
    rw [Nat.factorial_zero] at hidx
    simp only [lexIndexOfPerm]
    omega
  | k + 1, idx, hidx => by
    have hfpos : 0 < k.factorial := Nat.factorial_pos k
    have hq_lt : idx / k.factorial < k + 1 := by
      rw [Nat.factorial_succ, Nat.mul_comm] at hidx
      exact Nat.div_lt_of_lt_mul hidx
    have htail : tailPerm (consPerm ⟨idx / k.factorial, hq_lt⟩
        (permOfLexIndex k (idx % k.factorial))) = permOfLexIndex k (idx % k.factorial) := by
      ext j
      dsimp only [tailPerm]
      simp [consPerm_zero, consPerm_succ, predOfSuccAbove_succAbove]
    simp only [permOfLexIndex, lexIndexOfPerm, consPerm_zero, Nat.mod_eq_of_lt hq_lt]
    rw [htail, lexIndexOfPerm_permOfLexIndex (Nat.mod_lt idx hfpos), Nat.mul_comm,
      Nat.div_add_mod]

/-- Unranking the lexicographic index of `π` recovers `π`. -/
@[simp, grind =]
theorem permOfLexIndex_lexIndexOfPerm :
    ∀ (m : ℕ) (π : Equiv.Perm (Fin m)), permOfLexIndex m (lexIndexOfPerm m π) = π
  | 0, π => Subsingleton.elim _ _
  | k + 1, π => by
    have hfpos : 0 < k.factorial := Nat.factorial_pos k
    have hrem : lexIndexOfPerm k (tailPerm π) < k.factorial :=
      lexIndexOfPerm_lt_factorial k (tailPerm π)
    have hdiv : ((π 0).val * k.factorial + lexIndexOfPerm k (tailPerm π)) / k.factorial =
        (π 0).val := by
      rw [Nat.mul_comm, Nat.mul_add_div hfpos, Nat.div_eq_of_lt hrem, add_zero]
    have hmod : ((π 0).val * k.factorial + lexIndexOfPerm k (tailPerm π)) % k.factorial =
        lexIndexOfPerm k (tailPerm π) := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem]
    have hp : (⟨(π 0).val % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩ : Fin (k + 1)) = π 0 := by
      ext
      exact Nat.mod_eq_of_lt (π 0).isLt
    simp only [lexIndexOfPerm, permOfLexIndex, hdiv, hmod, hp,
      permOfLexIndex_lexIndexOfPerm k (tailPerm π)]
    exact consPerm_tailPerm π

/-- Index `0` corresponds to the identity permutation `1 : Equiv.Perm (Fin m)`. -/
@[simp, grind =]
theorem permOfLexIndex_zero : ∀ (m : ℕ), permOfLexIndex m 0 = 1
  | 0 => rfl
  | k + 1 => by
    simp only [permOfLexIndex, Nat.zero_div, Nat.zero_mod, permOfLexIndex_zero k]
    refine Equiv.Perm.ext fun i ↦ ?_
    induction i using Fin.cases with
    | zero => rfl
    | succ j =>
      simp only [consPerm_succ, Equiv.Perm.coe_one, id_eq]
      ext
      simp [Fin.succAbove]

/-! ### 3. Sequential Regina Isomorphism Signature Decoder -/

namespace GeneralisedTriangulation

/-- Empty generalised triangulation on `n` simplices with all facets unglued. -/
def empty (n d : ℕ) : GeneralisedTriangulation n d where
  gluing _ _ := none
  symm' _ _ _ h := by simp at h
  ne_self' _ _ _ h := by simp at h

/-- Symmetrically glue two distinct currently unglued facets `(s₁, f₁)` and `(s₂, π f₁)` along
vertex bijection `π`, preserving `symm'` and `ne_self'`. -/
def gluePair {n d : ℕ} (T : GeneralisedTriangulation n d)
    (s₁ : Fin n) (f₁ : Fin (d + 1)) (s₂ : Fin n) (π : Equiv.Perm (Fin (d + 1)))
    (h₁ : T.gluing s₁ f₁ = none) (h₂ : T.gluing s₂ (π f₁) = none)
    (hne : (s₂, π f₁) ≠ (s₁, f₁)) : GeneralisedTriangulation n d where
  gluing s f :=
    if s = s₁ ∧ f = f₁ then some ⟨s₂, π⟩
    else if s = s₂ ∧ f = π f₁ then some ⟨s₁, π.symm⟩
    else T.gluing s f
  symm' s f g hg := by
    split_ifs at hg with hsf1 hsf2
    · rcases hsf1 with ⟨rfl, rfl⟩
      obtain ⟨rfl⟩ := Option.some.inj hg
      have hne1 : ¬ (s₂ = s ∧ π f = f) := fun h ↦ hne (Prod.ext h.1 h.2)
      simp [hne1]
    · rcases hsf2 with ⟨rfl, rfl⟩
      obtain ⟨rfl⟩ := Option.some.inj hg
      simp
    · have hne1 : ¬ (g.simplex = s₁ ∧ g.perm f = f₁) := by
        rintro ⟨hs, hf⟩
        have hsym := T.symm' s f g hg
        rw [hs, hf, h₁] at hsym
        cases hsym
      have hne2 : ¬ (g.simplex = s₂ ∧ g.perm f = π f₁) := by
        rintro ⟨hs, hf⟩
        have hsym := T.symm' s f g hg
        rw [hs, hf, h₂] at hsym
        cases hsym
      simp [hne1, hne2, T.symm' s f g hg]
  ne_self' s f g hg := by
    split_ifs at hg with hsf1 hsf2
    · rcases hsf1 with ⟨rfl, rfl⟩
      obtain ⟨rfl⟩ := Option.some.inj hg
      exact hne
    · rcases hsf2 with ⟨rfl, rfl⟩
      obtain ⟨rfl⟩ := Option.some.inj hg
      simpa using hne.symm
    · exact T.ne_self' s f g hg

theorem gluePair_isSome_of_isSome {n d : ℕ} (T : GeneralisedTriangulation n d)
    (s₁ : Fin n) (f₁ : Fin (d + 1)) (s₂ : Fin n) (π : Equiv.Perm (Fin (d + 1)))
    (h₁ : T.gluing s₁ f₁ = none) (h₂ : T.gluing s₂ (π f₁) = none)
    (hne : (s₂, π f₁) ≠ (s₁, f₁)) (s : Fin n) (f : Fin (d + 1))
    (hsf : (T.gluing s f).isSome = true) :
    ((T.gluePair s₁ f₁ s₂ π h₁ h₂ hne).gluing s f).isSome = true := by
  simp only [gluePair]
  split_ifs <;> simp [hsf]

theorem gluePair_self_isSome {n d : ℕ} (T : GeneralisedTriangulation n d)
    (s₁ : Fin n) (f₁ : Fin (d + 1)) (s₂ : Fin n) (π : Equiv.Perm (Fin (d + 1)))
    (h₁ : T.gluing s₁ f₁ = none) (h₂ : T.gluing s₂ (π f₁) = none)
    (hne : (s₂, π f₁) ≠ (s₁, f₁)) :
    ((T.gluePair s₁ f₁ s₂ π h₁ h₂ hne).gluing s₁ f₁).isSome = true := by
  dsimp only [gluePair]
  simp

end GeneralisedTriangulation

/-- Intermediate decoder state for sequential Regina isomorphism signature parsing. -/
structure IsoSigState (n d : ℕ) where
  /-- Current partially glued triangulation. -/
  tri : GeneralisedTriangulation n d
  /-- Index of the next unvisited simplex in the spanning-tree traversal. -/
  nextNew : ℕ
  /-- Remaining decoded base-64 input symbols. -/
  chars : List (Fin 64)
  /-- Buffered unpacked base-4 action trits from the current trit character. -/
  tritBuf : List (Fin 4)
  /-- Flag recording whether all action trits encountered so far are nonzero. -/
  noBoundary : Bool

/-- Pull the next base-4 action trit from `tritBuf` or unpack a new 3-trit character from
`chars`. -/
def pullActionTrit {n d : ℕ} (st : IsoSigState n d) :
    Option (Fin 4 × IsoSigState n d) :=
  match st.tritBuf with
  | t :: rest => some (t, { st with tritBuf := rest })
  | [] =>
    match st.chars with
    | [] => none
    | v :: chars' =>
      let t₀ : Fin 4 := ⟨v.val % 4, Nat.mod_lt _ (by omega)⟩
      let t₁ : Fin 4 := ⟨(v.val / 4) % 4, Nat.mod_lt _ (by omega)⟩
      let t₂ : Fin 4 := ⟨(v.val / 16) % 4, Nat.mod_lt _ (by omega)⟩
      some (t₀, { st with chars := chars', tritBuf := [t₁, t₂] })

/-- Read a 1-character or 2-character little-endian lexicographic permutation index. -/
def readPermIndex (d : ℕ) (chars : List (Fin 64)) : Option (ℕ × List (Fin 64)) :=
  if (d + 1).factorial ≤ 64 then
    match chars with
    | [] => none
    | c :: rest => some (c.val, rest)
  else
    match chars with
    | c₀ :: c₁ :: rest => some (c₀.val + 64 * c₁.val, rest)
    | _ => none

/-- Process one facet `(s, f)` in the lexicographic scan of an isomorphism signature. -/
def scanFacet {n d : ℕ} (st : IsoSigState n d) (sf : Fin n × Fin (d + 1)) :
    Option (IsoSigState n d) :=
  match st.tri.gluing sf.1 sf.2 with
  | some _ => some st
  | none => do
    let (t, st₁) ← pullActionTrit st
    match hsf₁ : st₁.tri.gluing sf.1 sf.2 with
    | some _ => none
    | none =>
      if t.val = 0 then
        some { st₁ with noBoundary := false }
      else if t.val = 1 then
        if hnew : st₁.nextNew < n then
          let dest : Fin n := ⟨st₁.nextNew, hnew⟩
          if hne : (dest, sf.2) ≠ sf then
            match hfree : st₁.tri.gluing dest sf.2 with
            | some _ => none
            | none =>
              some { st₁ with
                tri := st₁.tri.gluePair sf.1 sf.2 dest 1 hsf₁ hfree hne
                nextNew := st₁.nextNew + 1 }
          else
            none
        else
          none
      else if t.val = 2 then
        match st₁.chars with
        | [] => none
        | cdest :: chars₁ =>
          if hdest : cdest.val < n then
            match readPermIndex d chars₁ with
            | none => none
            | some (p, chars₂) =>
              if p < (d + 1).factorial then
                let π := permOfLexIndex (d + 1) p
                let dest : Fin n := ⟨cdest.val, hdest⟩
                if hne : (dest, π sf.2) ≠ sf then
                  match hfree : st₁.tri.gluing dest (π sf.2) with
                  | some _ => none
                  | none =>
                    some { st₁ with
                      tri := st₁.tri.gluePair sf.1 sf.2 dest π hsf₁ hfree hne
                      chars := chars₂ }
                else
                  none
              else
                none
          else
            none
      else
        none

/-- All `(simplex, facet)` pairs in lexicographic order. -/
def lexFacets (n d : ℕ) : List (Fin n × Fin (d + 1)) :=
  (List.finRange n).flatMap fun s ↦ (List.finRange (d + 1)).map fun f ↦ (s, f)

/-- Internal decoder returning both the reconstructed triangulation and the no-boundary-trit
flag. -/
def decodeIsoSigAux (d : ℕ) (s : String) :
    Option ((Σ n : ℕ, GeneralisedTriangulation n d) × Bool) := do
  let cs ← s.toList.mapM reginaBase64Decode
  match cs with
  | [] => none
  | c₀ :: rest =>
    if c₀.val = 63 then
      none
    else
      let n := c₀.val
      let init : IsoSigState n d :=
        { tri := GeneralisedTriangulation.empty n d
          nextNew := min n 1
          chars := rest
          tritBuf := []
          noBoundary := true }
      let final ← (lexFacets n d).foldlM scanFacet init
      if final.nextNew = n ∧ final.chars = [] ∧ final.tritBuf.all (fun t ↦ t.val = 0) then
        some (⟨n, final.tri⟩, final.noBoundary)
      else
        none

/-- Sequentially decode a Regina isomorphism signature string `s` in dimension `d` into a
generalised triangulation `⟨n, T⟩` with `n < 63` simplices. -/
def decodeIsomorphismSignature (d : ℕ) (s : String) :
    Option (Σ n : ℕ, GeneralisedTriangulation n d) :=
  Prod.fst <$> decodeIsoSigAux d s

/-- Predicate asserting that `s` is a valid Regina isomorphism signature in dimension `d`. -/
def IsWellFormedIsoSig (d : ℕ) (s : String) : Prop :=
  (decodeIsomorphismSignature d s).isSome

/-- Predicate asserting that `s` is a valid Regina isomorphism signature in dimension `d` whose
decoded action-trit stream contains no boundary (`0`) trits. -/
def HasNoBoundaryTrit (d : ℕ) (s : String) : Prop :=
  ∃ res, decodeIsoSigAux d s = some res ∧ res.2 = true

private theorem pullActionTrit_spec {n d : ℕ} {st st₁ : IsoSigState n d} {t : Fin 4}
    (hpull : pullActionTrit st = some (t, st₁)) :
    st₁.tri = st.tri ∧ st₁.noBoundary = st.noBoundary := by
  unfold pullActionTrit at hpull
  cases hbuf : st.tritBuf with
  | cons _ _ =>
    rw [hbuf] at hpull
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hpull)
    exact ⟨rfl, rfl⟩
  | nil =>
    rw [hbuf] at hpull
    cases hch : st.chars with
    | nil => simp [hch] at hpull
    | cons _ _ =>
      rw [hch] at hpull
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hpull)
      exact ⟨rfl, rfl⟩

private theorem scanFacet_step_cases {n d : ℕ} {st st' : IsoSigState n d}
    {sf : Fin n × Fin (d + 1)} (h : scanFacet st sf = some st') :
    st' = st ∨
    (st'.tri = st.tri ∧ st'.noBoundary = false) ∨
    (∃ (s₂ : Fin n) (π : Equiv.Perm (Fin (d + 1))) (h₁ : st.tri.gluing sf.1 sf.2 = none)
      (h₂ : st.tri.gluing s₂ (π sf.2) = none) (hne : (s₂, π sf.2) ≠ sf),
      st'.tri = st.tri.gluePair sf.1 sf.2 s₂ π h₁ h₂ hne ∧ st'.noBoundary = st.noBoundary) := by
  dsimp only [scanFacet] at h
  split at h
  · obtain ⟨rfl⟩ := Option.some.inj h
    exact Or.inl rfl
  · rename_i hsf
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    rcases h with ⟨⟨t, st₁⟩, hpull, hrest⟩
    obtain ⟨htri₁, hnb₁⟩ := pullActionTrit_spec hpull
    split at hrest
    · simp at hrest
    · rename_i hsf₁
      split_ifs at hrest with ht0 ht1 hnew1 hne1 ht2
      · obtain ⟨rfl⟩ := Option.some.inj hrest
        exact Or.inr (Or.inl ⟨htri₁, rfl⟩)
      · split at hrest
        · simp at hrest
        · rename_i hfree
          obtain ⟨rfl⟩ := Option.some.inj hrest
          have hfree' : st.tri.gluing ⟨st₁.nextNew, hnew1⟩ sf.2 = none := htri₁ ▸ hfree
          refine Or.inr (Or.inr ⟨⟨st₁.nextNew, hnew1⟩, 1, hsf, hfree', hne1, ?_, hnb₁⟩)
          ext s f
          dsimp only [GeneralisedTriangulation.gluePair]
          rw [htri₁]
      · split at hrest
        · simp at hrest
        · rename_i _ cdest chars₂ _
          split_ifs at hrest with hdest
          split at hrest
          · simp at hrest
          · rename_i _ p chars₃ _
            split_ifs at hrest with hp_lt hne2
            split at hrest
            · simp at hrest
            · rename_i hfree
              obtain ⟨rfl⟩ := Option.some.inj hrest
              let π := permOfLexIndex (d + 1) p
              have hfree' : st.tri.gluing ⟨cdest.val, hdest⟩ (π sf.2) = none := htri₁ ▸ hfree
              refine Or.inr (Or.inr ⟨⟨cdest.val, hdest⟩, π, hsf, hfree', hne2, ?_, hnb₁⟩)
              ext s f
              dsimp only [GeneralisedTriangulation.gluePair]
              rw [htri₁]

private theorem scanFacet_preserves_isSome {n d : ℕ} {st st' : IsoSigState n d}
    {sf : Fin n × Fin (d + 1)} (h : scanFacet st sf = some st')
    {p : Fin n × Fin (d + 1)} (hp : (st.tri.gluing p.1 p.2).isSome = true) :
    (st'.tri.gluing p.1 p.2).isSome = true := by
  rcases scanFacet_step_cases h with rfl | ⟨htri, _⟩ | ⟨s₂, π, h₁, h₂, hne, htri, _⟩
  · exact hp
  · rw [htri]
    exact hp
  · rw [htri]
    exact st.tri.gluePair_isSome_of_isSome _ _ s₂ π h₁ h₂ hne _ _ hp

private theorem scanFacet_noBoundary {n d : ℕ} {st st' : IsoSigState n d}
    {sf : Fin n × Fin (d + 1)} (h : scanFacet st sf = some st')
    (hnb : st'.noBoundary = true) :
    st.noBoundary = true ∧ (st'.tri.gluing sf.1 sf.2).isSome = true := by
  dsimp only [scanFacet] at h
  split at h
  · rename_i g hsf
    obtain ⟨rfl⟩ := Option.some.inj h
    exact ⟨hnb, by simp [hsf]⟩
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    rcases h with ⟨⟨t, st₁⟩, hpull, hrest⟩
    obtain ⟨_, hnb₁⟩ := pullActionTrit_spec hpull
    split at hrest
    · simp at hrest
    · rename_i hsf₁
      split_ifs at hrest with ht0 ht1 hnew1 hne1 ht2
      · obtain ⟨rfl⟩ := Option.some.inj hrest
        simp at hnb
      · split at hrest
        · simp at hrest
        · rename_i hfree
          obtain ⟨rfl⟩ := Option.some.inj hrest
          exact ⟨hnb₁ ▸ hnb,
            st₁.tri.gluePair_self_isSome sf.1 sf.2 ⟨st₁.nextNew, hnew1⟩ 1 hsf₁ hfree hne1⟩
      · split at hrest
        · simp at hrest
        · rename_i _ cdest chars₂ _
          split_ifs at hrest with hdest
          split at hrest
          · simp at hrest
          · rename_i _ p chars₃ _
            split_ifs at hrest with hp_lt hne2
            split at hrest
            · simp at hrest
            · rename_i hfree
              obtain ⟨rfl⟩ := Option.some.inj hrest
              exact ⟨hnb₁ ▸ hnb,
                st₁.tri.gluePair_self_isSome sf.1 sf.2 ⟨cdest.val, hdest⟩
                  (permOfLexIndex (d + 1) p) hsf₁ hfree hne2⟩

private theorem foldlM_scanFacet_invariant {n d : ℕ} :
    ∀ (l : List (Fin n × Fin (d + 1))) (st st' : IsoSigState n d),
      l.foldlM scanFacet st = some st' →
      st'.noBoundary = true →
      ∀ p ∈ l, (st'.tri.gluing p.1 p.2).isSome = true
  | [], st, st', h, _, p, hp => by simp at hp
  | sf :: rest, st, st', h, hnb, p, hp => by
    simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    rcases h with ⟨st₁, hstep, hfold⟩
    have hrec := foldlM_scanFacet_invariant rest st₁ st' hfold hnb
    rcases List.mem_cons.mp hp with rfl | hmem
    · clear hp hrec
      have hnb₁ : st₁.noBoundary = true := by
        clear hstep
        induction rest generalizing st₁ with
        | nil =>
          obtain ⟨rfl⟩ := Option.some.inj hfold
          exact hnb
        | cons y ys ih =>
          simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at hfold
          rcases hfold with ⟨st₂, hstep₂, hfold₂⟩
          exact (scanFacet_noBoundary hstep₂ (ih st₂ hfold₂)).1
      have hglued₁ := (scanFacet_noBoundary hstep hnb₁).2
      clear hstep hnb₁
      induction rest generalizing st₁ with
      | nil =>
        obtain ⟨rfl⟩ := Option.some.inj hfold
        exact hglued₁
      | cons y ys ih =>
        simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at hfold
        rcases hfold with ⟨st₂, hstep₂, hfold₂⟩
        exact ih st₂ hfold₂ (scanFacet_preserves_isSome hstep₂ hglued₁)
    · exact hrec p hmem

/-- If a Regina isomorphism signature decodes to `⟨n, T⟩` with no boundary (`0`) action trits,
then `T` is facet-closed (`∂_real T = ∅`). -/
theorem isFacetClosed_of_hasNoBoundaryTrit {d : ℕ} {s : String} {n : ℕ}
    {T : GeneralisedTriangulation n d}
    (hdec : decodeIsomorphismSignature d s = some ⟨n, T⟩)
    (hclosed : HasNoBoundaryTrit d s) :
    T.IsFacetClosed := by
  rcases hclosed with ⟨⟨⟨n', T'⟩, b⟩, haux, hb⟩
  have hdec' : (Prod.fst <$> decodeIsoSigAux d s) = some ⟨n, T⟩ := hdec
  simp only [haux, Option.map_eq_map, Option.map_some, Option.some.injEq] at hdec'
  cases hdec'
  unfold decodeIsoSigAux at haux
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at haux
  rcases haux with ⟨cs, _, hrest⟩
  cases cs with
  | nil => simp at hrest
  | cons c₀ rest =>
    simp only at hrest
    split_ifs at hrest with h63
    simp only [Option.bind_eq_some_iff] at hrest
    rcases hrest with ⟨final, hfold, hcond⟩
    split_ifs at hcond with hok
    obtain ⟨rfl⟩ := Option.some.inj hcond
    rw [GeneralisedTriangulation.isFacetClosed_iff]
    intro sf_s sf_f
    refine foldlM_scanFacet_invariant (lexFacets c₀.val d) _ final hfold hb (sf_s, sf_f) ?_
    simp [lexFacets]

/-! ### 4. Decidable Certificates for Orientability, Face Injectivity, and Face Counts -/

namespace GeneralisedTriangulation

section Certificates

variable {n d : ℕ}

/-- Decidable certificate checker verifying that `ε : Fin n → ℤˣ` is a consistent simplex
orientation on `T`. -/
def checkOrientation (T : GeneralisedTriangulation n d) (ε : Fin n → ℤˣ) : Bool :=
  (List.finRange n).all fun s₁ ↦
    (List.finRange (d + 1)).all fun f₁ ↦
      match T.gluing s₁ f₁ with
      | none => true
      | some g => decide (ε g.simplex = -(Equiv.Perm.sign g.perm) * ε s₁)

/-- Soundness of `checkOrientation`: any accepted orientation sign vector witnesses
`T.IsOrientable`. -/
theorem isOrientable_of_checkOrientation {T : GeneralisedTriangulation n d} {ε : Fin n → ℤˣ}
    (h : T.checkOrientation ε = true) :
    T.IsOrientable := by
  refine ⟨⟨ε, fun s₁ f₁ g hg ↦ ?_⟩⟩
  unfold checkOrientation at h
  rw [List.all_eq_true] at h
  have hs₁ := h s₁ (List.mem_finRange s₁)
  rw [List.all_eq_true] at hs₁
  have hf₁ := hs₁ f₁ (List.mem_finRange f₁)
  rw [hg] at hf₁
  exact of_decide_eq_true hf₁

/-- A finite local frame certificate on `k`-subsimplices of a `d`-triangulation on `n` simplices. -/
structure LocalFrameCertificate (n d k : ℕ) where
  /-- Number of certified `k`-face equivalence classes. -/
  numClasses : ℕ
  /-- Class assignment on `k`-subsimplices. -/
  classOf : Subsimplex n d k → Fin numClasses
  /-- Canonical representative subsimplex for each class. -/
  repOf : Fin numClasses → Subsimplex n d k
  /-- Local vertex coordinate frame on each `k`-subsimplex. -/
  frameOf : Subsimplex n d k → Fin (d + 1) → Fin (k + 1)

/-- Computable enumeration of all `k`-subsimplices of an `n`-simplex `d`-triangulation. -/
def allSubsimplices (n d k : ℕ) : List (Subsimplex n d k) :=
  (List.finRange n).flatMap fun s ↦
    ((List.finRange (d + 1)).sublistsLen (k + 1)).filterMap fun l ↦
      if hl : l.Nodup ∧ l.length = k + 1 then
        some ⟨s, l.toFinset, by rw [List.toFinset_card_of_nodup hl.1, hl.2]⟩
      else
        none

private theorem sublist_finRange_of_pairwise_lt :
    ∀ {m : ℕ} {l : List (Fin m)}, l.Pairwise (· < ·) → l.Sublist (List.finRange m)
  | 0, [], _ => List.nil_sublist _
  | 0, x :: _, _ => Fin.elim0 x
  | m + 1, [], _ => List.nil_sublist _
  | m + 1, x :: xs, hp => by
    rw [List.pairwise_cons] at hp
    rcases hp with ⟨hgt, hxs⟩
    have hne0 : ∀ y ∈ xs, y ≠ 0 := fun y hy h0 ↦ by
      have hxy := hgt y hy
      subst h0
      exact not_lt_of_ge (Fin.zero_le x) hxy
    let xs' : List (Fin m) := xs.attach.map fun ⟨y, hy⟩ ↦ y.pred (hne0 y hy)
    have hxs'_map : xs'.map Fin.succ = xs := by
      simp only [xs', List.map_map, Function.comp_def, Fin.succ_pred]
      simp
    have hxs'_pair : xs'.Pairwise (· < ·) := by
      rw [← hxs'_map, List.pairwise_map] at hxs
      exact hxs.imp fun h ↦ Fin.succ_lt_succ_iff.mp h
    rw [List.finRange_succ]
    by_cases hx0 : x = 0
    · subst hx0
      exact List.Sublist.cons_cons 0
        (hxs'_map ▸ (sublist_finRange_of_pairwise_lt hxs'_pair).map Fin.succ)
    · let x' : Fin m := x.pred hx0
      have hx'_pair : (x' :: xs').Pairwise (· < ·) := by
        rw [List.pairwise_cons]
        refine ⟨fun y' hy' ↦ ?_, hxs'_pair⟩
        rw [List.mem_map] at hy'
        rcases hy' with ⟨⟨y, hy⟩, _, rfl⟩
        exact Fin.succ_lt_succ_iff.mp (by simpa [x'] using hgt y hy)
      have hmap : (x' :: xs').map Fin.succ = x :: xs := by
        simp [x', hxs'_map]
      exact List.Sublist.cons 0 (hmap ▸ (sublist_finRange_of_pairwise_lt hx'_pair).map Fin.succ)

private theorem mem_allSubsimplices {k : ℕ} (a : Subsimplex n d k) :
    a ∈ allSubsimplices n d k := by
  unfold allSubsimplices
  rw [List.mem_flatMap]
  refine ⟨a.simplex, List.mem_finRange a.simplex, ?_⟩
  rw [List.mem_filterMap]
  let l := a.vertices.sort (· ≤ ·)
  have hnodup : l.Nodup := a.vertices.sort_nodup _
  have hlen : l.length = k + 1 := by rw [Finset.length_sort, a.card_eq]
  have hle : l.Pairwise (· ≤ ·) := a.vertices.pairwise_sort (· ≤ ·)
  have hpair : l.Pairwise (· < ·) := (hnodup.and hle).imp fun h ↦ lt_of_le_of_ne h.2 h.1
  have hsub : l ∈ (List.finRange (d + 1)).sublistsLen (k + 1) :=
    List.mem_sublistsLen.mpr ⟨sublist_finRange_of_pairwise_lt hpair, hlen⟩
  refine ⟨l, hsub, ?_⟩
  rw [dite_eq_left ⟨hnodup, hlen⟩]
  congr 1
  ext v
  · rfl
  · dsimp only
    rw [List.mem_toFinset]
    exact Finset.mem_sort _

/-- Elementary `k`-face gluing neighbors of a `k`-subsimplex `x`. -/
def faceStepNeighbors (T : GeneralisedTriangulation n d) (k : ℕ)
    (x : Subsimplex n d k) : List (Subsimplex n d k) :=
  (List.finRange (d + 1)).filterMap fun f₁ ↦
    if hf₁ : f₁ ∉ x.vertices then
      match T.gluing x.simplex f₁ with
      | none => none
      | some g => some ⟨g.simplex, x.vertices.map g.perm.toEmbedding, by simp [x.card_eq]⟩
    else
      none

private theorem faceStep_of_mem_faceStepNeighbors {T : GeneralisedTriangulation n d} {k : ℕ}
    {x y : Subsimplex n d k} (hy : y ∈ T.faceStepNeighbors k x) : T.FaceStep k x y := by
  unfold faceStepNeighbors at hy
  rw [List.mem_filterMap] at hy
  rcases hy with ⟨f₁, _, hf₁_eq⟩
  split_ifs at hf₁_eq with hf₁
  split at hf₁_eq
  · cases hf₁_eq
  · rename_i g hg
    obtain ⟨rfl⟩ := Option.some.inj hf₁_eq
    exact ⟨f₁, g, hg, hf₁, rfl⟩

/-- Computable equality test on `Subsimplex n d k`. -/
def subsimplexEq {k : ℕ} (a b : Subsimplex n d k) : Bool :=
  decide (a.simplex = b.simplex ∧ a.vertices = b.vertices)

private theorem eq_of_subsimplexEq {k : ℕ} {a b : Subsimplex n d k}
    (h : subsimplexEq a b = true) : a = b := by
  obtain ⟨hs, hv⟩ := of_decide_eq_true h
  ext <;> simp [hs, hv]

/-- Bounded breadth-first frontier search in the `k`-subsimplex gluing graph. -/
def bfsReachableAux (T : GeneralisedTriangulation n d) (k : ℕ)
    (target : Subsimplex n d k) : ℕ → List (Subsimplex n d k) → Bool
  | 0, frontier => frontier.any (subsimplexEq target)
  | fuel + 1, frontier =>
    if frontier.any (subsimplexEq target) then true
    else
      let next := frontier.flatMap (T.faceStepNeighbors k)
      if next.isEmpty then false
      else bfsReachableAux T k target fuel next

/-- Bounded breadth-first reachability test in the `k`-subsimplex gluing graph. -/
def bfsReachable (T : GeneralisedTriangulation n d) (k : ℕ)
    (a target : Subsimplex n d k) : Bool :=
  bfsReachableAux T k target (Fintype.card (Subsimplex n d k)) [a]

private theorem faceRel_of_bfsReachableAux {T : GeneralisedTriangulation n d} {k : ℕ}
    {a target : Subsimplex n d k} :
    ∀ (fuel : ℕ) (frontier : List (Subsimplex n d k)),
      (∀ x ∈ frontier, T.FaceRel k a x) →
      bfsReachableAux T k target fuel frontier = true →
      T.FaceRel k a target
  | 0, frontier, hfr, h => by
    unfold bfsReachableAux at h
    rw [List.any_eq_true] at h
    rcases h with ⟨x, hx, heq⟩
    rw [eq_of_subsimplexEq heq]
    exact hfr x hx
  | fuel + 1, frontier, hfr, h => by
    unfold bfsReachableAux at h
    split_ifs at h with ht
    · rw [List.any_eq_true] at ht
      rcases ht with ⟨x, hx, heq⟩
      rw [eq_of_subsimplexEq heq]
      exact hfr x hx
    · dsimp only at h
      split_ifs at h with hempty
      apply faceRel_of_bfsReachableAux fuel (frontier.flatMap (T.faceStepNeighbors k))
      · intro y hy
        rw [List.mem_flatMap] at hy
        rcases hy with ⟨x, hx, hxy⟩
        exact Relation.EqvGen.trans _ _ _ (hfr x hx)
          (Relation.EqvGen.rel _ _ (faceStep_of_mem_faceStepNeighbors hxy))
      · exact h

private theorem faceRel_of_bfsReachable {T : GeneralisedTriangulation n d} {k : ℕ}
    {a target : Subsimplex n d k} (h : T.bfsReachable k a target = true) :
    T.FaceRel k a target :=
  faceRel_of_bfsReachableAux _ [a]
    (fun x hx ↦ by rw [List.mem_singleton.mp hx]; exact Relation.EqvGen.refl a) h

/-- Decidable verifier for a `k`-dimensional local frame certificate `(c, r, φ)`. -/
def checkLocalFrameCertificate (T : GeneralisedTriangulation n d) (k : ℕ) (numClasses : ℕ)
    (c : Subsimplex n d k → Fin numClasses)
    (r : Fin numClasses → Subsimplex n d k)
    (φ : Subsimplex n d k → Fin (d + 1) → Fin (k + 1)) : Bool :=
  (allSubsimplices n d k).all (fun a ↦
    (List.finRange (d + 1)).all fun u ↦ (List.finRange (d + 1)).all fun v ↦
      decide (u ∈ a.vertices → v ∈ a.vertices → φ a u = φ a v → u = v)) &&
  (allSubsimplices n d k).all (fun a ↦
    (List.finRange (d + 1)).all fun f₁ ↦
      match T.gluing a.simplex f₁ with
      | none => true
      | some g =>
        if hf₁ : f₁ ∉ a.vertices then
          let b : Subsimplex n d k :=
            ⟨g.simplex, a.vertices.map g.perm.toEmbedding, by simp [a.card_eq]⟩
          decide (c a = c b) &&
            (List.finRange (d + 1)).all fun v ↦ decide (v ∈ a.vertices → φ b (g.perm v) = φ a v)
        else true) &&
  (List.finRange numClasses).all (fun m ↦ decide (c (r m) = m)) &&
  (allSubsimplices n d k).all (fun a ↦ T.bfsReachable k a (r (c a)))

private theorem checkLocalFrameCertificate_spec {T : GeneralisedTriangulation n d}
    {k numClasses : ℕ}
    {c : Subsimplex n d k → Fin numClasses}
    {r : Fin numClasses → Subsimplex n d k}
    {φ : Subsimplex n d k → Fin (d + 1) → Fin (k + 1)}
    (h : T.checkLocalFrameCertificate k numClasses c r φ = true) :
    (∀ a : Subsimplex n d k, Set.InjOn (φ a) a.vertices) ∧
    (∀ a b, T.FaceStep k a b → c a = c b) ∧
    (∀ (a : Subsimplex n d k) (f₁ : Fin (d + 1)) (g : FacetGluing n d),
      T.gluing a.simplex f₁ = some g → f₁ ∉ a.vertices →
      ∀ v ∈ a.vertices,
        φ ⟨g.simplex, a.vertices.map g.perm.toEmbedding, by simp [a.card_eq]⟩ (g.perm v) = φ a v) ∧
    (∀ m : Fin numClasses, c (r m) = m) ∧
    (∀ a : Subsimplex n d k, T.FaceRel k a (r (c a))) := by
  unfold checkLocalFrameCertificate at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨hinj, hstep⟩, hcr⟩, hreach⟩
  refine ⟨fun a u hu v hv huv ↦
      hinj a (mem_allSubsimplices a) u (List.mem_finRange u) v (List.mem_finRange v) hu hv huv,
    ?_, ?_, fun m ↦ hcr m (List.mem_finRange m),
    fun a ↦ faceRel_of_bfsReachable (hreach a (mem_allSubsimplices a))⟩
  · rintro a b ⟨f₁, g, hg, hf₁, rfl⟩
    have hs := hstep a (mem_allSubsimplices a) f₁ (List.mem_finRange f₁)
    simp only [hg, dite_eq_left hf₁, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hs
    exact hs.1
  · intro a f₁ g hg hf₁ v hv
    have hs := hstep a (mem_allSubsimplices a) f₁ (List.mem_finRange f₁)
    simp only [hg, dite_eq_left hf₁, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hs
    exact hs.2 v (List.mem_finRange v) hv

/-- Soundness of `checkLocalFrameCertificate` for eliminating self-symmetries of `k`-faces. -/
theorem no_self_symmetry_of_checkLocalFrameCertificate {T : GeneralisedTriangulation n d}
    {k numClasses : ℕ}
    {c : Subsimplex n d k → Fin numClasses}
    {r : Fin numClasses → Subsimplex n d k}
    {φ : Subsimplex n d k → Fin (d + 1) → Fin (k + 1)}
    (h : T.checkLocalFrameCertificate k numClasses c r φ = true)
    {s : Fin n} {ι₁ ι₂ : Fin (k + 1) ↪ Fin (d + 1)}
    (hrange : Set.range ι₁ = Set.range ι₂)
    (hrel : T.OrderedFaceRel k ⟨s, ι₁⟩ ⟨s, ι₂⟩) :
    ι₁ = ι₂ := by
  rcases checkLocalFrameCertificate_spec h with ⟨hinj, hc, hφ, _, _⟩
  exact T.no_self_symmetry_of_localFrameCertificate c φ hinj hc hφ hrange hrel

/-- Soundness of `checkLocalFrameCertificate` for certifying the exact `k`-th face number. -/
theorem faceNumber_eq_of_checkLocalFrameCertificate {T : GeneralisedTriangulation n d}
    {k numClasses : ℕ}
    {c : Subsimplex n d k → Fin numClasses}
    {r : Fin numClasses → Subsimplex n d k}
    {φ : Subsimplex n d k → Fin (d + 1) → Fin (k + 1)}
    (h : T.checkLocalFrameCertificate k numClasses c r φ = true) :
    T.faceNumber k = numClasses := by
  rcases checkLocalFrameCertificate_spec h with ⟨_, hc, _, hcr, hreach⟩
  simpa using T.faceNumber_eq_of_localFrameCertificate c r hc hcr hreach

/-- Decidable certificate checker combining local frame certificates across `0 ≤ k ≤ d` to certify
Regina face injectivity `T.IsFaceInjective`. -/
def checkIsFaceInjective (T : GeneralisedTriangulation n d)
    (certs : ∀ k : Fin (d + 1), LocalFrameCertificate n d k.val) : Bool :=
  (List.finRange (d + 1)).all fun k ↦
    T.checkLocalFrameCertificate k.val (certs k).numClasses
      (certs k).classOf (certs k).repOf (certs k).frameOf

/-- Soundness of `checkIsFaceInjective`: accepted local frame certificates across `0 ≤ k ≤ d`
imply `T.IsFaceInjective`. -/
theorem isFaceInjective_of_checkIsFaceInjective {T : GeneralisedTriangulation n d}
    {certs : ∀ k : Fin (d + 1), LocalFrameCertificate n d k.val}
    (h : T.checkIsFaceInjective certs = true) :
    T.IsFaceInjective := by
  refine ⟨fun k hk s ι₁ ι₂ hrange hrel ↦ ?_⟩
  unfold checkIsFaceInjective at h
  rw [List.all_eq_true] at h
  let kf : Fin (d + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
  exact no_self_symmetry_of_checkLocalFrameCertificate
    (h kf (List.mem_finRange kf)) hrange hrel

end Certificates

end GeneralisedTriangulation

end LowDimTopology
