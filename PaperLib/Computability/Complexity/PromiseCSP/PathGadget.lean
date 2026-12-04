module

import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases

/-!
# Balanced Height-5 Oriented Path Gadgets

This module provides a uniform family of balanced height-5 oriented paths `gadgetPath N c`
(`c : Fin N`) of length `10 * N + 17`, proved under standard Lean axioms to satisfy endpoint-fixing
homomorphism orthogonality (`gadgetPath_hom_iff`).

## Main definitions

- `PaperLib.Computability.PCSP.OrientedPath`: a finite oriented path specified by its length,
  edge directions, and vertex levels.
- `PaperLib.Computability.PCSP.OrientedPath.Edge`, `IsBalanced5`, `HasHom`: directed edges, the
  balanced height-5 condition, and endpoint-fixing path homomorphisms.
- `PaperLib.Computability.PCSP.gadgetPath`: the uniform balanced height-5 family `P(c)` for
  `c : Fin N`.

## Main results

- `PaperLib.Computability.PCSP.gadgetPath_isBalanced5`: every `gadgetPath N c` is balanced of
  height 5.
- `PaperLib.Computability.PCSP.gadgetPath_hom_iff`: `gadgetPath N c` maps homomorphically to
  `gadgetPath N c'` (fixing endpoints) if and only if `c = c'`.

## References

- L. Barto, J. Bulín, A. Krokhin, and J. Opršal, *Algebraic approach to promise constraint
  satisfaction*, J. ACM 68(4), Article 28, 2021, doi:10.1145/3457606.
- J. Bulín, D. Delić, M. Jackson, and T. Niven, *A finer reduction of constraint problems to
  digraphs*, Log. Methods Comput. Sci. 11(4), Paper 18, 2015, doi:10.2168/LMCS-11(4:18)2015.
-/

public section

namespace PaperLib

namespace Computability

namespace PCSP

/-! ### Finite balanced height-5 oriented paths -/

/-- A finite **oriented path** of length `len` with vertices `0, …, len`, edge direction
`dir i : Bool` (`true` for `i → i + 1`, `false` for `i + 1 → i`), and vertex levels `lvl`. -/
@[ext]
structure OrientedPath where
  /-- Number of edges in the path. -/
  len : ℕ
  /-- Edge orientation at index `i < len`: `true` for `i → i + 1`, `false` for `i + 1 → i`. -/
  dir : ℕ → Bool
  /-- Vertex level at index `i ≤ len`. -/
  lvl : ℕ → ℕ

/-- The directed edge relation of an oriented path `P` on `0, …, P.len`. -/
@[expose]
def OrientedPath.Edge (P : OrientedPath) (u w : ℕ) : Prop :=
  (u < P.len ∧ w = u + 1 ∧ P.dir u = true) ∨ (w < P.len ∧ u = w + 1 ∧ P.dir w = false)

/-- An oriented path `P` is **balanced of height 5** if vertex `0` has level `0`, vertex `P.len`
has level `5`, every interior vertex `0 < i < P.len` has level in `{1, 2, 3, 4}`, and every edge
increases the level by `1`. -/
@[expose]
def OrientedPath.IsBalanced5 (P : OrientedPath) : Prop :=
  0 < P.len ∧ P.lvl 0 = 0 ∧ P.lvl P.len = 5 ∧
  (∀ i, 0 < i → i < P.len → 1 ≤ P.lvl i ∧ P.lvl i ≤ 4) ∧
  (∀ i, i < P.len →
    (P.dir i = true → P.lvl (i + 1) = P.lvl i + 1) ∧
    (P.dir i = false → P.lvl i = P.lvl (i + 1) + 1))

/-- Characterization of balanced height-5 oriented paths `P.IsBalanced5`. -/
theorem OrientedPath.isBalanced5_iff (P : OrientedPath) :
    P.IsBalanced5 ↔
      0 < P.len ∧ P.lvl 0 = 0 ∧ P.lvl P.len = 5 ∧
      (∀ i, 0 < i → i < P.len → 1 ≤ P.lvl i ∧ P.lvl i ≤ 4) ∧
      (∀ i, i < P.len →
        (P.dir i = true → P.lvl (i + 1) = P.lvl i + 1) ∧
        (P.dir i = false → P.lvl i = P.lvl (i + 1) + 1)) :=
  Iff.rfl

/-- An endpoint-fixing homomorphism between oriented paths `P` and `Q`. -/
@[expose]
def OrientedPath.HasHom (P Q : OrientedPath) : Prop :=
  ∃ h : ℕ → ℕ, h 0 = 0 ∧ h P.len = Q.len ∧
    (∀ i ≤ P.len, h i ≤ Q.len) ∧
    (∀ u w, P.Edge u w → Q.Edge (h u) (h w))

/-- Every directed edge of a balanced height-5 oriented path increases the level by `1`. -/
theorem OrientedPath.IsBalanced5.lvl_edge {P : OrientedPath} (hP : P.IsBalanced5)
    {u w : ℕ} (he : P.Edge u w) : P.lvl w = P.lvl u + 1 := by
  rcases he with ⟨hu, rfl, hd⟩ | ⟨hw, rfl, hd⟩
  · exact (hP.2.2.2.2 u hu).1 hd
  · exact (hP.2.2.2.2 w hw).2 hd

private theorem OrientedPath.IsBalanced5.hom_preserves_lvl {P Q : OrientedPath}
    (hP : P.IsBalanced5) (hQ : Q.IsBalanced5) {h : ℕ → ℕ}
    (h0 : h 0 = 0) (he : ∀ u w, P.Edge u w → Q.Edge (h u) (h w)) :
    ∀ i ≤ P.len, Q.lvl (h i) = P.lvl i := by
  intro i hi
  induction i with
  | zero => rw [h0, hP.2.1, hQ.2.1]
  | succ i ih =>
    have hi' : i < P.len := by omega
    have hih := ih (by omega)
    cases hd : P.dir i
    · have hedge : P.Edge (i + 1) i := Or.inr ⟨hi', rfl, hd⟩
      have h1 := hP.lvl_edge hedge
      have h2 := hQ.lvl_edge (he _ _ hedge)
      omega
    · have hedge : P.Edge i (i + 1) := Or.inl ⟨hi', rfl, hd⟩
      have h1 := hP.lvl_edge hedge
      have h2 := hQ.lvl_edge (he _ _ hedge)
      omega

private theorem OrientedPath.hom_lipschitz {P Q : OrientedPath} {h : ℕ → ℕ}
    (he : ∀ u w, P.Edge u w → Q.Edge (h u) (h w)) :
    ∀ a b, a ≤ b → b ≤ P.len → h b ≤ h a + (b - a) ∧ h a ≤ h b + (b - a) := by
  intro a b hab hb
  have hstep : ∀ i < P.len, h (i + 1) ≤ h i + 1 ∧ h i ≤ h (i + 1) + 1 := fun i hi => by
    cases hd : P.dir i
    · rcases he _ _ (Or.inr ⟨hi, rfl, hd⟩) with ⟨_, hEq, _⟩ | ⟨_, hEq, _⟩ <;> omega
    · rcases he _ _ (Or.inl ⟨hi, rfl, hd⟩) with ⟨_, hEq, _⟩ | ⟨_, hEq, _⟩ <;> omega
  suffices haux : ∀ d, a + d ≤ P.len → h (a + d) ≤ h a + d ∧ h a ≤ h (a + d) + d by
    have := haux (b - a) (by omega)
    simpa [show a + (b - a) = b by omega] using this
  intro d
  induction d with
  | zero => intro _; simp
  | succ d ih =>
    intro hd
    have h1 := ih (by omega)
    have h2 := hstep (a + d) (by omega)
    have heq : a + (d + 1) = a + d + 1 := by omega
    rw [heq]
    omega

/-! ### The uniform balanced height-5 family `gadgetPath N c` -/

private def bStartDir : Fin 6 → Bool
  | 0 => true | 1 => true | 2 => true | 3 => false | 4 => true | 5 => true

private def bStartLvl : Fin 7 → ℕ
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 2 | 5 => 3 | 6 => 4

private def zDownDir : Fin 5 → Bool
  | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false

private def zDownLvl : Fin 6 → ℕ
  | 0 => 4 | 1 => 3 | 2 => 2 | 3 => 3 | 4 => 2 | 5 => 1

private def uUpDir : Fin 5 → Bool
  | 0 => true | 1 => true | 2 => true | 3 => false | 4 => true

private def uUpLvl : Fin 6 → ℕ
  | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 4 | 4 => 3 | 5 => 4

private def zUpDir : Fin 5 → Bool
  | 0 => true | 1 => true | 2 => false | 3 => true | 4 => true

private def zUpLvl : Fin 6 → ℕ
  | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 2 | 4 => 3 | 5 => 4

private def bEndDir : Fin 6 → Bool
  | 0 => true | 1 => true | 2 => false | 3 => true | 4 => true | 5 => true

private def bEndLvl : Fin 7 → ℕ
  | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 2 | 4 => 3 | 5 => 4 | 6 => 5

/-- The uniform family of balanced height-5 oriented paths `P(c)` of length `10 * N + 17` for
`c : Fin N`, with unique forward length-3 path from level `1` to level `4` at vertex
`10 * c.val + 11`. -/
def gadgetPath (N : ℕ) (c : Fin N) : OrientedPath where
  len := 10 * N + 17
  dir := fun i =>
    if h1 : i < 6 then bStartDir ⟨i, h1⟩
    else if h2 : i < 6 + 10 * N then
      if h3 : (i - 6) % 10 < 5 then zDownDir ⟨(i - 6) % 10, h3⟩
      else if (i - 6) / 10 == c.val then uUpDir ⟨(i - 6) % 10 - 5, by omega⟩
      else zUpDir ⟨(i - 6) % 10 - 5, by omega⟩
    else if h4 : i < 11 + 10 * N then zDownDir ⟨i - (6 + 10 * N), by omega⟩
    else if h5 : i < 17 + 10 * N then bEndDir ⟨i - (11 + 10 * N), by omega⟩
    else false
  lvl := fun i =>
    if h1 : i < 6 then bStartLvl ⟨i, by omega⟩
    else if h2 : i < 6 + 10 * N then
      if h3 : (i - 6) % 10 < 5 then zDownLvl ⟨(i - 6) % 10, by omega⟩
      else if (i - 6) / 10 == c.val then uUpLvl ⟨(i - 6) % 10 - 5, by omega⟩
      else zUpLvl ⟨(i - 6) % 10 - 5, by omega⟩
    else if h4 : i < 11 + 10 * N then zDownLvl ⟨i - (6 + 10 * N), by omega⟩
    else if h5 : i ≤ 17 + 10 * N then bEndLvl ⟨i - (11 + 10 * N), by omega⟩
    else 0

/-- Every path `gadgetPath N c` has uniform length `10 * N + 17`. -/
theorem gadgetPath_len (N : ℕ) (c : Fin N) : (gadgetPath N c).len = 10 * N + 17 := by rfl

private theorem gadgetPath_dir_start {N : ℕ} {c : Fin N} {i : ℕ} (h : i < 6) :
    (gadgetPath N c).dir i = bStartDir ⟨i, h⟩ := by
  dsimp [gadgetPath]; simp only [h, dite_true]

private theorem gadgetPath_dir_mid_lt5 {N : ℕ} {c : Fin N} {i : ℕ} (h1 : ¬ (i < 6))
    (h2 : i < 6 + 10 * N) (h3 : (i - 6) % 10 < 5) :
    (gadgetPath N c).dir i = zDownDir ⟨(i - 6) % 10, h3⟩ := by
  dsimp [gadgetPath]; simp only [h1, h2, h3, dite_false, dite_true]

private theorem gadgetPath_dir_mid_ge5 {N : ℕ} {c : Fin N} {i : ℕ} (h1 : ¬ (i < 6))
    (h2 : i < 6 + 10 * N) (h3 : ¬ ((i - 6) % 10 < 5)) :
    (gadgetPath N c).dir i =
      if (i - 6) / 10 == c.val then uUpDir ⟨(i - 6) % 10 - 5, by omega⟩
      else zUpDir ⟨(i - 6) % 10 - 5, by omega⟩ := by
  dsimp [gadgetPath]; simp only [h1, h2, h3, dite_false, dite_true]

private theorem gadgetPath_dir_zDownEnd {N : ℕ} {c : Fin N} {i : ℕ} (h1 : ¬ (i < 6))
    (h2 : ¬ (i < 6 + 10 * N)) (h4 : i < 11 + 10 * N) :
    (gadgetPath N c).dir i = zDownDir ⟨i - (6 + 10 * N), by omega⟩ := by
  dsimp [gadgetPath]; simp only [h1, h2, h4, dite_false, dite_true]

private theorem gadgetPath_dir_end {N : ℕ} {c : Fin N} {i : ℕ} (h1 : ¬ (i < 6))
    (h2 : ¬ (i < 6 + 10 * N)) (h4 : ¬ (i < 11 + 10 * N)) (h5 : i < 17 + 10 * N) :
    (gadgetPath N c).dir i = bEndDir ⟨i - (11 + 10 * N), by omega⟩ := by
  dsimp [gadgetPath]; simp only [h1, h2, h4, h5, dite_false, dite_true]

private theorem gadgetPath_lvl_start {N : ℕ} {c : Fin N} {i : ℕ} (h : i < 6) :
    (gadgetPath N c).lvl i = bStartLvl ⟨i, by omega⟩ := by
  dsimp [gadgetPath]; simp only [h, dite_true]

private theorem gadgetPath_lvl_mid_lt5 {N : ℕ} {c : Fin N} {i : ℕ} (h1 : ¬ (i < 6))
    (h2 : i < 6 + 10 * N) (h3 : (i - 6) % 10 < 5) :
    (gadgetPath N c).lvl i = zDownLvl ⟨(i - 6) % 10, by omega⟩ := by
  dsimp [gadgetPath]; simp only [h1, h2, h3, dite_false, dite_true]

private theorem gadgetPath_lvl_mid_ge5 {N : ℕ} {c : Fin N} {i : ℕ} (h1 : ¬ (i < 6))
    (h2 : i < 6 + 10 * N) (h3 : ¬ ((i - 6) % 10 < 5)) :
    (gadgetPath N c).lvl i =
      if (i - 6) / 10 == c.val then uUpLvl ⟨(i - 6) % 10 - 5, by omega⟩
      else zUpLvl ⟨(i - 6) % 10 - 5, by omega⟩ := by
  dsimp [gadgetPath]; simp only [h1, h2, h3, dite_false, dite_true]

private theorem gadgetPath_lvl_zDownEnd {N : ℕ} {c : Fin N} {i : ℕ} (h1 : ¬ (i < 6))
    (h2 : ¬ (i < 6 + 10 * N)) (h4 : i < 11 + 10 * N) :
    (gadgetPath N c).lvl i = zDownLvl ⟨i - (6 + 10 * N), by omega⟩ := by
  dsimp [gadgetPath]; simp only [h1, h2, h4, dite_false, dite_true]

private theorem gadgetPath_lvl_end {N : ℕ} {c : Fin N} {i : ℕ} (h1 : ¬ (i < 6))
    (h2 : ¬ (i < 6 + 10 * N)) (h4 : ¬ (i < 11 + 10 * N)) (h5 : i ≤ 17 + 10 * N) :
    (gadgetPath N c).lvl i = bEndLvl ⟨i - (11 + 10 * N), by omega⟩ := by
  dsimp [gadgetPath]; simp only [h1, h2, h4, h5, dite_false, dite_true]

theorem gadgetPath_isBalanced5 (N : ℕ) (c : Fin N) : (gadgetPath N c).IsBalanced5 := by
  refine ⟨by simp [gadgetPath], by rw [gadgetPath_lvl_start (by omega)]; rfl, ?_, ?_, ?_⟩
  · have hlen : (gadgetPath N c).len = 10 * N + 17 := rfl
    rw [hlen, gadgetPath_lvl_end (by omega) (by omega) (by omega) (by omega)]
    have : (⟨10 * N + 17 - (11 + 10 * N), by omega⟩ : Fin 7) = 6 := Fin.ext (by dsimp; omega)
    rw [this]; rfl
  · intro i hi0 hiL
    dsimp [gadgetPath] at hiL
    by_cases h1 : i < 6
    · rw [gadgetPath_lvl_start h1]
      have : ∀ (j : Fin 7), 0 < j.val → j.val < 6 → 1 ≤ bStartLvl j ∧ bStartLvl j ≤ 4 := by
        intro j; fin_cases j <;> simp [bStartLvl]
      exact this ⟨i, by omega⟩ hi0 h1
    · by_cases h2 : i < 6 + 10 * N
      · by_cases h3 : (i - 6) % 10 < 5
        · rw [gadgetPath_lvl_mid_lt5 h1 h2 h3]
          have : ∀ j : Fin 6, 1 ≤ zDownLvl j ∧ zDownLvl j ≤ 4 := by
            intro j; fin_cases j <;> simp [zDownLvl]
          exact this _
        · rw [gadgetPath_lvl_mid_ge5 h1 h2 h3]
          split_ifs
          · have : ∀ j : Fin 6, 1 ≤ uUpLvl j ∧ uUpLvl j ≤ 4 := by
              intro j; fin_cases j <;> simp [uUpLvl]
            exact this _
          · have : ∀ j : Fin 6, 1 ≤ zUpLvl j ∧ zUpLvl j ≤ 4 := by
              intro j; fin_cases j <;> simp [zUpLvl]
            exact this _
      · by_cases h4 : i < 11 + 10 * N
        · rw [gadgetPath_lvl_zDownEnd h1 h2 h4]
          have : ∀ j : Fin 6, 1 ≤ zDownLvl j ∧ zDownLvl j ≤ 4 := by
            intro j; fin_cases j <;> simp [zDownLvl]
          exact this _
        · rw [gadgetPath_lvl_end h1 h2 h4 (by omega)]
          have : ∀ (j : Fin 7), j.val < 6 → 1 ≤ bEndLvl j ∧ bEndLvl j ≤ 4 := by
            intro j; fin_cases j <;> simp [bEndLvl]
          exact this _ (by dsimp; omega)
  · intro i hiL
    dsimp [gadgetPath] at hiL
    have hstep_bStart : ∀ j : Fin 6,
        (bStartDir j = true → bStartLvl ⟨j.val + 1, by omega⟩ = bStartLvl j.castSucc + 1) ∧
        (bStartDir j = false → bStartLvl j.castSucc = bStartLvl ⟨j.val + 1, by omega⟩ + 1) := by
      intro j; fin_cases j <;> simp [bStartDir, bStartLvl]
    have hstep_zDown : ∀ j : Fin 5,
        (zDownDir j = true → zDownLvl ⟨j.val + 1, by omega⟩ = zDownLvl j.castSucc + 1) ∧
        (zDownDir j = false → zDownLvl j.castSucc = zDownLvl ⟨j.val + 1, by omega⟩ + 1) := by
      intro j; fin_cases j <;> simp [zDownDir, zDownLvl]
    have hstep_uUp : ∀ j : Fin 5,
        (uUpDir j = true → uUpLvl ⟨j.val + 1, by omega⟩ = uUpLvl j.castSucc + 1) ∧
        (uUpDir j = false → uUpLvl j.castSucc = uUpLvl ⟨j.val + 1, by omega⟩ + 1) := by
      intro j; fin_cases j <;> simp [uUpDir, uUpLvl]
    have hstep_zUp : ∀ j : Fin 5,
        (zUpDir j = true → zUpLvl ⟨j.val + 1, by omega⟩ = zUpLvl j.castSucc + 1) ∧
        (zUpDir j = false → zUpLvl j.castSucc = zUpLvl ⟨j.val + 1, by omega⟩ + 1) := by
      intro j; fin_cases j <;> simp [zUpDir, zUpLvl]
    have hstep_bEnd : ∀ j : Fin 6,
        (bEndDir j = true → bEndLvl ⟨j.val + 1, by omega⟩ = bEndLvl j.castSucc + 1) ∧
        (bEndDir j = false → bEndLvl j.castSucc = bEndLvl ⟨j.val + 1, by omega⟩ + 1) := by
      intro j; fin_cases j <;> simp [bEndDir, bEndLvl]
    by_cases h1 : i < 6
    · by_cases h1' : i + 1 < 6
      · rw [gadgetPath_dir_start h1, gadgetPath_lvl_start h1, gadgetPath_lvl_start h1']
        exact hstep_bStart ⟨i, h1⟩
      · have hi5 : i = 5 := by omega
        subst hi5
        rw [gadgetPath_dir_start (by omega : 5 < 6), gadgetPath_lvl_start (by omega : 5 < 6)]
        by_cases hN0 : N = 0
        · subst hN0
          rw [gadgetPath_lvl_zDownEnd (by omega : ¬ (5 + 1 < 6)) (by omega) (by omega)]
          have h0 : (⟨5 + 1 - (6 + 10 * 0), by omega⟩ : Fin 6) = 0 := Fin.ext (by dsimp)
          rw [h0]; simp [bStartDir, bStartLvl, zDownLvl]
        · rw [gadgetPath_lvl_mid_lt5 (by omega : ¬ (5 + 1 < 6)) (by omega) (by omega)]
          simp [bStartDir, bStartLvl, zDownLvl]
    · by_cases h2 : i < 6 + 10 * N
      · by_cases h3 : (i - 6) % 10 < 5
        · have h2' : i + 1 < 6 + 10 * N := by omega
          have ho1 : (i + 1 - 6) % 10 = (i - 6) % 10 + 1 := by omega
          by_cases h3' : (i + 1 - 6) % 10 < 5
          · rw [gadgetPath_dir_mid_lt5 h1 h2 h3, gadgetPath_lvl_mid_lt5 h1 h2 h3,
              gadgetPath_lvl_mid_lt5 (by omega) h2' h3']
            have hfin : (⟨(i + 1 - 6) % 10, by omega⟩ : Fin 6) = ⟨(i - 6) % 10 + 1, by omega⟩ :=
              Fin.ext ho1
            rw [hfin]; exact hstep_zDown ⟨(i - 6) % 10, h3⟩
          · rw [gadgetPath_dir_mid_lt5 h1 h2 h3, gadgetPath_lvl_mid_lt5 h1 h2 h3,
              gadgetPath_lvl_mid_ge5 (by omega) h2' h3']
            have ho4 : (i - 6) % 10 = 4 := by omega
            have hfin5 : (⟨(i - 6) % 10, h3⟩ : Fin 5) = 4 := Fin.ext ho4
            have hfin6 : (⟨(i - 6) % 10, by omega⟩ : Fin 6) = 4 := Fin.ext ho4
            have hsub0 : (⟨(i + 1 - 6) % 10 - 5, by omega⟩ : Fin 6) = 0 :=
              Fin.ext (by dsimp; omega)
            rw [hfin5, hfin6, hsub0]
            split_ifs <;> simp [zDownDir, zDownLvl, uUpLvl, zUpLvl]
        · by_cases h9 : (i - 6) % 10 = 9
          · have ho4 : (i - 6) % 10 - 5 = 4 := by omega
            have hfin5 : (⟨(i - 6) % 10 - 5, by omega⟩ : Fin 5) = 4 := Fin.ext ho4
            have hfin6 : (⟨(i - 6) % 10 - 5, by omega⟩ : Fin 6) = 4 := Fin.ext ho4
            rw [gadgetPath_dir_mid_ge5 h1 h2 h3, gadgetPath_lvl_mid_ge5 h1 h2 h3, hfin5, hfin6]
            by_cases h2' : i + 1 < 6 + 10 * N
            · rw [gadgetPath_lvl_mid_lt5 (by omega) h2' (by omega)]
              have h0 : (⟨(i + 1 - 6) % 10, by omega⟩ : Fin 6) = 0 := Fin.ext (by dsimp; omega)
              rw [h0]; split_ifs <;> simp [uUpDir, uUpLvl, zUpDir, zUpLvl, zDownLvl]
            · rw [gadgetPath_lvl_zDownEnd (by omega) h2' (by omega)]
              have h0 : (⟨i + 1 - (6 + 10 * N), by omega⟩ : Fin 6) = 0 := Fin.ext (by dsimp; omega)
              rw [h0]; split_ifs <;> simp [uUpDir, uUpLvl, zUpDir, zUpLvl, zDownLvl]
          · have h2' : i + 1 < 6 + 10 * N := by omega
            have h3' : ¬ ((i + 1 - 6) % 10 < 5) := by omega
            have hdiv : (i + 1 - 6) / 10 = (i - 6) / 10 := by omega
            rw [gadgetPath_dir_mid_ge5 h1 h2 h3, gadgetPath_lvl_mid_ge5 h1 h2 h3,
              gadgetPath_lvl_mid_ge5 (by omega) h2' h3', hdiv]
            have hfin : (⟨(i + 1 - 6) % 10 - 5, by omega⟩ : Fin 6) =
                ⟨(i - 6) % 10 - 5 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hfin]
            split_ifs
            · exact hstep_uUp ⟨(i - 6) % 10 - 5, by omega⟩
            · exact hstep_zUp ⟨(i - 6) % 10 - 5, by omega⟩
      · by_cases h4 : i < 11 + 10 * N
        · rw [gadgetPath_dir_zDownEnd h1 h2 h4, gadgetPath_lvl_zDownEnd h1 h2 h4]
          by_cases h4' : i + 1 < 11 + 10 * N
          · rw [gadgetPath_lvl_zDownEnd (by omega) (by omega) h4']
            have hfin : (⟨i + 1 - (6 + 10 * N), by omega⟩ : Fin 6) =
                ⟨i - (6 + 10 * N) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hfin]; exact hstep_zDown ⟨i - (6 + 10 * N), by omega⟩
          · rw [gadgetPath_lvl_end (by omega) (by omega) h4' (by omega)]
            have hfin5 : (⟨i - (6 + 10 * N), by omega⟩ : Fin 5) = 4 := Fin.ext (by dsimp; omega)
            have hfin6 : (⟨i - (6 + 10 * N), by omega⟩ : Fin 6) = 4 := Fin.ext (by dsimp; omega)
            have h0 : (⟨i + 1 - (11 + 10 * N), by omega⟩ : Fin 7) = 0 := Fin.ext (by dsimp; omega)
            rw [hfin5, hfin6, h0]; simp [zDownDir, zDownLvl, bEndLvl]
        · rw [gadgetPath_dir_end h1 h2 h4 (by omega), gadgetPath_lvl_end h1 h2 h4 (by omega),
            gadgetPath_lvl_end (by omega) (by omega) (by omega) (by omega)]
          have hfin : (⟨i + 1 - (11 + 10 * N), by omega⟩ : Fin 7) =
              ⟨i - (11 + 10 * N) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hfin]; exact hstep_bEnd ⟨i - (11 + 10 * N), by omega⟩

private theorem gadgetPath_no_three_false (N : ℕ) (c : Fin N) (i : ℕ)
    (hi : i + 2 < (gadgetPath N c).len) :
    ¬ ((gadgetPath N c).dir i = false ∧ (gadgetPath N c).dir (i + 1) = false ∧
       (gadgetPath N c).dir (i + 2) = false) := by
  dsimp [gadgetPath] at hi
  rintro ⟨d0, d1, d2⟩
  by_cases ha : i < 6
  · rcases (show i < 4 ∨ i = 4 ∨ i = 5 by omega) with hlt4 | rfl | rfl
    · rw [gadgetPath_dir_start ha] at d0
      rw [gadgetPath_dir_start (by omega : i + 1 < 6)] at d1
      rw [gadgetPath_dir_start (by omega : i + 2 < 6)] at d2
      have hfin : ∀ j : Fin 4,
          ¬ (bStartDir ⟨j.val, by omega⟩ = false ∧ bStartDir ⟨j.val + 1, by omega⟩ = false ∧
            bStartDir ⟨j.val + 2, by omega⟩ = false) := by
        intro j; fin_cases j <;> simp [bStartDir]
      exact hfin ⟨i, hlt4⟩ ⟨d0, d1, d2⟩
    · rw [gadgetPath_dir_start (by omega)] at d0; simp [bStartDir] at d0
    · rw [gadgetPath_dir_start (by omega)] at d0; simp [bStartDir] at d0
  · by_cases hb : i < 6 + 10 * N
    · rcases (show (i - 6) % 10 = 0 ∨ (i - 6) % 10 = 1 ∨ (i - 6) % 10 = 2 ∨
          (i - 6) % 10 = 3 ∨ (i - 6) % 10 = 4 ∨ (i - 6) % 10 = 5 ∨ (i - 6) % 10 = 6 ∨
          (i - 6) % 10 = 7 ∨ (i - 6) % 10 = 8 ∨ (i - 6) % 10 = 9 by omega) with
        ho | ho | ho | ho | ho | ho | ho | ho | ho | ho
      · rw [gadgetPath_dir_mid_lt5 (by omega) (by omega) (by omega)] at d2
        have : (⟨(i + 2 - 6) % 10, by omega⟩ : Fin 5) = 2 := Fin.ext (by dsimp; omega)
        rw [this] at d2; simp [zDownDir] at d2
      · rw [gadgetPath_dir_mid_lt5 (by omega) (by omega) (by omega)] at d1
        have : (⟨(i + 1 - 6) % 10, by omega⟩ : Fin 5) = 2 := Fin.ext (by dsimp; omega)
        rw [this] at d1; simp [zDownDir] at d1
      · rw [gadgetPath_dir_mid_lt5 ha hb (by omega)] at d0
        have : (⟨(i - 6) % 10, by omega⟩ : Fin 5) = 2 := Fin.ext (by dsimp; omega)
        rw [this] at d0; simp [zDownDir] at d0
      · rw [gadgetPath_dir_mid_ge5 (by omega) (by omega) (by omega)] at d2
        have : (⟨(i + 2 - 6) % 10 - 5, by omega⟩ : Fin 5) = 0 := Fin.ext (by dsimp; omega)
        rw [this] at d2; split_ifs at d2 <;> simp [uUpDir, zUpDir] at d2
      · rw [gadgetPath_dir_mid_ge5 (by omega) (by omega) (by omega)] at d1
        have : (⟨(i + 1 - 6) % 10 - 5, by omega⟩ : Fin 5) = 0 := Fin.ext (by dsimp; omega)
        rw [this] at d1; split_ifs at d1 <;> simp [uUpDir, zUpDir] at d1
      · rw [gadgetPath_dir_mid_ge5 ha hb (by omega)] at d0
        have : (⟨(i - 6) % 10 - 5, by omega⟩ : Fin 5) = 0 := Fin.ext (by dsimp; omega)
        rw [this] at d0; split_ifs at d0 <;> simp [uUpDir, zUpDir] at d0
      · rw [gadgetPath_dir_mid_ge5 ha hb (by omega)] at d0
        have : (⟨(i - 6) % 10 - 5, by omega⟩ : Fin 5) = 1 := Fin.ext (by dsimp; omega)
        rw [this] at d0; split_ifs at d0 <;> simp [uUpDir, zUpDir] at d0
      · rw [gadgetPath_dir_mid_ge5 (by omega) (by omega) (by omega)] at d2
        have : (⟨(i + 2 - 6) % 10 - 5, by omega⟩ : Fin 5) = 4 := Fin.ext (by dsimp; omega)
        rw [this] at d2; split_ifs at d2 <;> simp [uUpDir, zUpDir] at d2
      · rw [gadgetPath_dir_mid_ge5 (by omega) (by omega) (by omega)] at d1
        have : (⟨(i + 1 - 6) % 10 - 5, by omega⟩ : Fin 5) = 4 := Fin.ext (by dsimp; omega)
        rw [this] at d1; split_ifs at d1 <;> simp [uUpDir, zUpDir] at d1
      · rw [gadgetPath_dir_mid_ge5 ha hb (by omega)] at d0
        have : (⟨(i - 6) % 10 - 5, by omega⟩ : Fin 5) = 4 := Fin.ext (by dsimp; omega)
        rw [this] at d0; split_ifs at d0 <;> simp [uUpDir, zUpDir] at d0
    · by_cases hc : i < 11 + 10 * N
      · rcases (show i - (6 + 10 * N) = 0 ∨ i - (6 + 10 * N) = 1 ∨ i - (6 + 10 * N) = 2 ∨
            i - (6 + 10 * N) = 3 ∨ i - (6 + 10 * N) = 4 by omega) with ho | ho | ho | ho | ho
        · rw [gadgetPath_dir_zDownEnd (by omega) (by omega) (by omega)] at d2
          have : (⟨i + 2 - (6 + 10 * N), by omega⟩ : Fin 5) = 2 := Fin.ext (by dsimp; omega)
          rw [this] at d2; simp [zDownDir] at d2
        · rw [gadgetPath_dir_zDownEnd (by omega) (by omega) (by omega)] at d1
          have : (⟨i + 1 - (6 + 10 * N), by omega⟩ : Fin 5) = 2 := Fin.ext (by dsimp; omega)
          rw [this] at d1; simp [zDownDir] at d1
        · rw [gadgetPath_dir_zDownEnd ha hb hc] at d0
          have : (⟨i - (6 + 10 * N), by omega⟩ : Fin 5) = 2 := Fin.ext (by dsimp; omega)
          rw [this] at d0; simp [zDownDir] at d0
        · rw [gadgetPath_dir_end (by omega) (by omega) (by omega) (by omega)] at d2
          have : (⟨i + 2 - (11 + 10 * N), by omega⟩ : Fin 6) = 0 := Fin.ext (by dsimp; omega)
          rw [this] at d2; simp [bEndDir] at d2
        · rw [gadgetPath_dir_end (by omega) (by omega) (by omega) (by omega)] at d1
          have : (⟨i + 1 - (11 + 10 * N), by omega⟩ : Fin 6) = 0 := Fin.ext (by dsimp; omega)
          rw [this] at d1; simp [bEndDir] at d1
      · rw [gadgetPath_dir_end ha hb hc (by omega)] at d0
        rw [gadgetPath_dir_end (by omega) (by omega) (by omega)
          (by omega : i + 1 < 17 + 10 * N)] at d1
        rw [gadgetPath_dir_end (by omega) (by omega) (by omega)
          (by omega : i + 2 < 17 + 10 * N)] at d2
        have hfin : ∀ j : Fin 4,
            ¬ (bEndDir ⟨j.val, by omega⟩ = false ∧ bEndDir ⟨j.val + 1, by omega⟩ = false ∧
              bEndDir ⟨j.val + 2, by omega⟩ = false) := by
          intro j; fin_cases j <;> simp [bEndDir]
        have h1eq : (⟨i + 1 - (11 + 10 * N), by omega⟩ : Fin 6) =
            ⟨(i - (11 + 10 * N)) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
        have h2eq : (⟨i + 2 - (11 + 10 * N), by omega⟩ : Fin 6) =
            ⟨(i - (11 + 10 * N)) + 2, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [h1eq] at d1; rw [h2eq] at d2
        exact hfin ⟨i - (11 + 10 * N), by omega⟩ ⟨d0, d1, d2⟩

private theorem gadgetPath_unique_three_true_lvl1 (N : ℕ) (c : Fin N) (i : ℕ)
    (hi : i + 2 < (gadgetPath N c).len) :
    ((gadgetPath N c).lvl i = 1 ∧ (gadgetPath N c).dir i = true ∧
     (gadgetPath N c).dir (i + 1) = true ∧ (gadgetPath N c).dir (i + 2) = true) ↔
    i = 10 * c.val + 11 := by
  constructor
  · rintro ⟨hl, d0, d1, d2⟩
    dsimp [gadgetPath] at hi
    by_cases ha : i < 6
    · rw [gadgetPath_lvl_start ha] at hl
      have hi1 : i = 1 := by
        have : ∀ j : Fin 7, j.val < 6 → bStartLvl j = 1 → j.val = 1 := by
          intro j; fin_cases j <;> simp [bStartLvl]
        exact this ⟨i, by omega⟩ ha hl
      subst hi1
      rw [gadgetPath_dir_start (by omega)] at d2; simp [bStartDir] at d2
    · by_cases hb : i < 6 + 10 * N
      · rcases (show (i - 6) % 10 = 0 ∨ (i - 6) % 10 = 1 ∨ (i - 6) % 10 = 2 ∨
            (i - 6) % 10 = 3 ∨ (i - 6) % 10 = 4 ∨ (i - 6) % 10 = 5 ∨ (i - 6) % 10 = 6 ∨
            (i - 6) % 10 = 7 ∨ (i - 6) % 10 = 8 ∨ (i - 6) % 10 = 9 by omega) with
          ho | ho | ho | ho | ho | ho | ho | ho | ho | ho
        · rw [gadgetPath_dir_mid_lt5 ha hb (by omega)] at d0
          have : (⟨(i - 6) % 10, by omega⟩ : Fin 5) = 0 := Fin.ext ho
          rw [this] at d0; simp [zDownDir] at d0
        · rw [gadgetPath_dir_mid_lt5 ha hb (by omega)] at d0
          have : (⟨(i - 6) % 10, by omega⟩ : Fin 5) = 1 := Fin.ext ho
          rw [this] at d0; simp [zDownDir] at d0
        · rw [gadgetPath_lvl_mid_lt5 ha hb (by omega)] at hl
          have : (⟨(i - 6) % 10, by omega⟩ : Fin 6) = 2 := Fin.ext ho
          rw [this] at hl; simp [zDownLvl] at hl
        · rw [gadgetPath_dir_mid_lt5 ha hb (by omega)] at d0
          have : (⟨(i - 6) % 10, by omega⟩ : Fin 5) = 3 := Fin.ext ho
          rw [this] at d0; simp [zDownDir] at d0
        · rw [gadgetPath_dir_mid_lt5 ha hb (by omega)] at d0
          have : (⟨(i - 6) % 10, by omega⟩ : Fin 5) = 4 := Fin.ext ho
          rw [this] at d0; simp [zDownDir] at d0
        · rw [gadgetPath_dir_mid_ge5 (by omega) (by omega) (by omega)] at d2
          have hdiv2 : (i + 2 - 6) / 10 = (i - 6) / 10 := by omega
          have hfin2 : (⟨(i + 2 - 6) % 10 - 5, by omega⟩ : Fin 5) = 2 := Fin.ext (by dsimp; omega)
          rw [hdiv2, hfin2] at d2
          by_cases hc : (i - 6) / 10 = c.val
          · omega
          · simp only [beq_eq_false_iff_ne.mpr hc, Bool.false_eq_true, ↓reduceIte] at d2
            simp [zUpDir] at d2
        · rw [gadgetPath_lvl_mid_ge5 ha hb (by omega)] at hl
          have : (⟨(i - 6) % 10 - 5, by omega⟩ : Fin 6) = 1 := Fin.ext (by dsimp; omega)
          rw [this] at hl; split_ifs at hl <;> simp [uUpLvl, zUpLvl] at hl
        · rw [gadgetPath_lvl_mid_ge5 ha hb (by omega)] at hl
          have : (⟨(i - 6) % 10 - 5, by omega⟩ : Fin 6) = 2 := Fin.ext (by dsimp; omega)
          rw [this] at hl; split_ifs at hl <;> simp [uUpLvl, zUpLvl] at hl
        · rw [gadgetPath_lvl_mid_ge5 ha hb (by omega)] at hl
          have : (⟨(i - 6) % 10 - 5, by omega⟩ : Fin 6) = 3 := Fin.ext (by dsimp; omega)
          rw [this] at hl; split_ifs at hl <;> simp [uUpLvl, zUpLvl] at hl
        · rw [gadgetPath_lvl_mid_ge5 ha hb (by omega)] at hl
          have : (⟨(i - 6) % 10 - 5, by omega⟩ : Fin 6) = 4 := Fin.ext (by dsimp; omega)
          rw [this] at hl; split_ifs at hl <;> simp [uUpLvl, zUpLvl] at hl
      · by_cases hc : i < 11 + 10 * N
        · rcases (show i - (6 + 10 * N) = 0 ∨ i - (6 + 10 * N) = 1 ∨ i - (6 + 10 * N) = 2 ∨
              i - (6 + 10 * N) = 3 ∨ i - (6 + 10 * N) = 4 by omega) with ho | ho | ho | ho | ho
          · rw [gadgetPath_dir_zDownEnd ha hb hc] at d0
            have : (⟨i - (6 + 10 * N), by omega⟩ : Fin 5) = 0 := Fin.ext ho
            rw [this] at d0; simp [zDownDir] at d0
          · rw [gadgetPath_dir_zDownEnd ha hb hc] at d0
            have : (⟨i - (6 + 10 * N), by omega⟩ : Fin 5) = 1 := Fin.ext ho
            rw [this] at d0; simp [zDownDir] at d0
          · rw [gadgetPath_lvl_zDownEnd ha hb hc] at hl
            have : (⟨i - (6 + 10 * N), by omega⟩ : Fin 6) = 2 := Fin.ext ho
            rw [this] at hl; simp [zDownLvl] at hl
          · rw [gadgetPath_dir_zDownEnd ha hb hc] at d0
            have : (⟨i - (6 + 10 * N), by omega⟩ : Fin 5) = 3 := Fin.ext ho
            rw [this] at d0; simp [zDownDir] at d0
          · rw [gadgetPath_dir_zDownEnd ha hb hc] at d0
            have : (⟨i - (6 + 10 * N), by omega⟩ : Fin 5) = 4 := Fin.ext ho
            rw [this] at d0; simp [zDownDir] at d0
        · rw [gadgetPath_lvl_end ha hb hc (by omega)] at hl
          rw [gadgetPath_dir_end (by omega) (by omega) (by omega) (by omega)] at d2
          have hi0 : i = 11 + 10 * N := by
            have : ∀ j : Fin 7, j.val < 6 → bEndLvl j = 1 → j.val = 0 := by
              intro j; fin_cases j <;> simp [bEndLvl]
            have := this ⟨i - (11 + 10 * N), by omega⟩ (by dsimp; omega) hl
            dsimp at this; omega
          have hfin : (⟨i + 2 - (11 + 10 * N), by omega⟩ : Fin 6) = 2 := Fin.ext (by dsimp; omega)
          rw [hfin] at d2; simp [bEndDir] at d2
  · rintro rfl
    have hc := c.isLt
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [gadgetPath_lvl_mid_ge5 (by omega) (by omega) (by omega)]
      have hdiv : (10 * c.val + 11 - 6) / 10 = c.val := by omega
      have hfin : (⟨(10 * c.val + 11 - 6) % 10 - 5, by omega⟩ : Fin 6) = 0 :=
        Fin.ext (by dsimp; omega)
      rw [hdiv, hfin]; simp [uUpLvl]
    · rw [gadgetPath_dir_mid_ge5 (by omega) (by omega) (by omega)]
      have hdiv : (10 * c.val + 11 - 6) / 10 = c.val := by omega
      have hfin : (⟨(10 * c.val + 11 - 6) % 10 - 5, by omega⟩ : Fin 5) = 0 :=
        Fin.ext (by dsimp; omega)
      rw [hdiv, hfin]; simp [uUpDir]
    · rw [gadgetPath_dir_mid_ge5 (by omega) (by omega) (by omega)]
      have hdiv : (10 * c.val + 11 + 1 - 6) / 10 = c.val := by omega
      have hfin : (⟨(10 * c.val + 11 + 1 - 6) % 10 - 5, by omega⟩ : Fin 5) = 1 :=
        Fin.ext (by dsimp; omega)
      rw [hdiv, hfin]; simp [uUpDir]
    · rw [gadgetPath_dir_mid_ge5 (by omega) (by omega) (by omega)]
      have hdiv : (10 * c.val + 11 + 2 - 6) / 10 = c.val := by omega
      have hfin : (⟨(10 * c.val + 11 + 2 - 6) % 10 - 5, by omega⟩ : Fin 5) = 2 :=
        Fin.ext (by dsimp; omega)
      rw [hdiv, hfin]; simp [uUpDir]

/-- **Path gadget orthogonality**: `gadgetPath N c` admits an endpoint-fixing homomorphism to
`gadgetPath N c'` if and only if `c = c'`. -/
theorem gadgetPath_hom_iff (N : ℕ) (c c' : Fin N) :
    (gadgetPath N c).HasHom (gadgetPath N c') ↔ c = c' := by
  constructor
  · rintro ⟨h, h0, hL, hle, he⟩
    have hP := gadgetPath_isBalanced5 N c
    have hQ := gadgetPath_isBalanced5 N c'
    have hlvl := hP.hom_preserves_lvl hQ h0 he
    let pos := 10 * c.val + 11
    have hpos_lt : pos + 2 < (gadgetPath N c).len := by
      dsimp [pos, gadgetPath]; have := c.isLt; omega
    have hu := (gadgetPath_unique_three_true_lvl1 N c pos hpos_lt).mpr rfl
    have he1 : (gadgetPath N c).Edge pos (pos + 1) := Or.inl ⟨by omega, rfl, hu.2.1⟩
    have he2 : (gadgetPath N c).Edge (pos + 1) (pos + 2) := Or.inl ⟨by omega, rfl, hu.2.2.1⟩
    have he3 : (gadgetPath N c).Edge (pos + 2) (pos + 3) := Or.inl ⟨by omega, rfl, hu.2.2.2⟩
    have hq1 := he _ _ he1
    have hq2 := he _ _ he2
    have hq3 := he _ _ he3
    have hl0 : (gadgetPath N c').lvl (h pos) = 1 := (hlvl pos (by omega)).trans hu.1
    have hl1 : (gadgetPath N c').lvl (h (pos + 1)) = 2 := by rw [hQ.lvl_edge hq1, hl0]
    have hl2 : (gadgetPath N c').lvl (h (pos + 2)) = 3 := by rw [hQ.lvl_edge hq2, hl1]
    have hl3 : (gadgetPath N c').lvl (h (pos + 3)) = 4 := by rw [hQ.lvl_edge hq3, hl2]
    have hinc : h (pos + 1) = h pos + 1 ∧ h (pos + 2) = h pos + 2 ∧ h (pos + 3) = h pos + 3 ∧
        (gadgetPath N c').dir (h pos) = true ∧ (gadgetPath N c').dir (h pos + 1) = true ∧
        (gadgetPath N c').dir (h pos + 2) = true := by
      rcases hq1 with ⟨_, h1, hd1⟩ | ⟨_, h1, hd1⟩
      · rcases hq2 with ⟨_, h2, hd2⟩ | ⟨_, h2, hd2⟩
        · rcases hq3 with ⟨_, h3, hd3⟩ | ⟨_, h3, hd3⟩
          · have hh2 : h (pos + 2) = h pos + 2 := by omega
            exact ⟨h1, hh2, by omega, hd1, by rwa [← h1], by rwa [← hh2]⟩
          · exfalso
            have hEq : h (pos + 1) = h (pos + 3) := by omega
            rw [hEq] at hl1; omega
        · exfalso
          have hEq : h pos = h (pos + 2) := by omega
          rw [hEq] at hl0; omega
      · exfalso
        rcases hq2 with ⟨_, h2, hd2⟩ | ⟨_, h2, hd2⟩
        · have hEq : h pos = h (pos + 2) := by omega
          rw [hEq] at hl0; omega
        · rcases hq3 with ⟨_, h3, hd3⟩ | ⟨_, h3, hd3⟩
          · have hEq : h (pos + 1) = h (pos + 3) := by omega
            rw [hEq] at hl1; omega
          · have hlt3 : h (pos + 3) + 2 < (gadgetPath N c').len := by omega
            have hnf := gadgetPath_no_three_false N c' (h (pos + 3)) hlt3
            have h1' : h (pos + 2) = h (pos + 3) + 1 := h3
            have h2' : h (pos + 1) = h (pos + 3) + 2 := by omega
            exact hnf ⟨hd3, by rwa [← h1'], by rwa [← h2']⟩
    have hpos_eq : h pos = 10 * c'.val + 11 := by
      have hlt' : h pos + 2 < (gadgetPath N c').len := by
        have := hle (pos + 3) (by dsimp [pos, gadgetPath]; have := c.isLt; omega)
        omega
      exact (gadgetPath_unique_three_true_lvl1 N c' (h pos) hlt').mp
        ⟨hl0, hinc.2.2.2.1, hinc.2.2.2.2.1, hinc.2.2.2.2.2⟩
    have hlip1 := (OrientedPath.hom_lipschitz he 0 pos (Nat.zero_le _)
      (by dsimp [pos, gadgetPath]; have := c.isLt; omega)).1
    have hlip2 := (OrientedPath.hom_lipschitz he (pos + 3) (gadgetPath N c).len
      (by dsimp [pos, gadgetPath]; have := c.isLt; omega) le_rfl).1
    rw [h0, hpos_eq] at hlip1
    rw [hL, hinc.2.2.1, hpos_eq] at hlip2
    dsimp [pos, gadgetPath] at hlip1 hlip2
    exact Fin.ext (by omega)
  · rintro rfl
    exact ⟨id, rfl, rfl, fun _ hi => hi, fun _ _ he => he⟩

end PCSP

end Computability

end PaperLib
