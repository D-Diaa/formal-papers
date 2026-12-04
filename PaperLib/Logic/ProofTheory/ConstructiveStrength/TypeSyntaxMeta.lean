module

public import PaperLib.Logic.ProofTheory.ConstructiveStrength.TypeSyntax

/-!
# De Bruijn Shift and Substitution Algebra for Martin-Löf Type Syntax

This module develops the syntactic De Bruijn shifting and substitution algebra for the untyped
pre-terms `PaperLib.ConstructiveStrength.MLTerm`, pre-types
`PaperLib.ConstructiveStrength.MLType`, derived eliminator type schemata, and closed-combinator
recursion helpers defined in `PaperLib.Logic.ProofTheory.ConstructiveStrength.TypeSyntax`:

- shift/substitution invariance on closed terms (`mlTerm_shift_of_hasVar_false`,
  `mlTerm_substAt_of_hasVar_false`);
- shift commutation, shift addition, and shift-substitution cancellation/commutation on terms and
  types (`mlTerm_shift_comm`, `mlType_shift_comm`, `mlTerm_shift_add`, `mlType_shift_add`,
  `mlTerm_shift_substAt_cancel`, `mlType_shift_substAt_cancel`, `mlTerm_shift_substAt`,
  `mlType_shift_substAt`, `mlTerm_substAt_substAt`, `mlType_substAt_substAt`);
- shift commutation laws for every derived type schema (`sCombType_shift`, `ctTypeFor_shift`,
  `axCovCType_shift`, `indCovQ1Type_shift`, `indCovQ2Type_shift`, `coindAx2Type_shift`,
  `coindQ2Type_shift`, `wElimStepType_shift`, `elimVStepType_shift`) and recursion combinator
  (`wElimChild_shift`, `elimVChild_shift`, `indCovChildComb_shift`, `indCovChild_shift`).

## Main results

- `PaperLib.ConstructiveStrength.mlTerm_shift_of_hasVar_false`,
  `PaperLib.ConstructiveStrength.mlTerm_substAt_of_hasVar_false`,
  `PaperLib.ConstructiveStrength.mlTerm_isAtom_shift`.
- `PaperLib.ConstructiveStrength.mlTerm_shift_comm`,
  `PaperLib.ConstructiveStrength.mlType_shift_comm`,
  `PaperLib.ConstructiveStrength.mlTerm_shift_add`,
  `PaperLib.ConstructiveStrength.mlType_shift_add`,
  `PaperLib.ConstructiveStrength.mlType_shift_zero`,
  `PaperLib.ConstructiveStrength.mlType_shift_succ`.
- `PaperLib.ConstructiveStrength.mlTerm_shift_substAt_cancel`,
  `PaperLib.ConstructiveStrength.mlType_shift_substAt_cancel`,
  `PaperLib.ConstructiveStrength.mlTerm_shift_substAt`,
  `PaperLib.ConstructiveStrength.mlType_shift_substAt`,
  `PaperLib.ConstructiveStrength.mlTerm_shift_substAt_below`,
  `PaperLib.ConstructiveStrength.mlType_shift_substAt_below`,
  `PaperLib.ConstructiveStrength.mlTerm_substAt_substAt`,
  `PaperLib.ConstructiveStrength.mlType_substAt_substAt`.
- `PaperLib.ConstructiveStrength.sCombType_shift`,
  `PaperLib.ConstructiveStrength.ctTypeFor_shift`,
  `PaperLib.ConstructiveStrength.axCovCType_shift`,
  `PaperLib.ConstructiveStrength.indCovQ1Type_shift`,
  `PaperLib.ConstructiveStrength.indCovQ2Type_shift`,
  `PaperLib.ConstructiveStrength.coindAx2Type_shift`,
  `PaperLib.ConstructiveStrength.coindQ2Type_shift`,
  `PaperLib.ConstructiveStrength.wElimStepType_shift`,
  `PaperLib.ConstructiveStrength.elimVStepType_shift`,
  `PaperLib.ConstructiveStrength.wElimChild_shift`,
  `PaperLib.ConstructiveStrength.elimVChild_shift`,
  `PaperLib.ConstructiveStrength.indCovChildComb_shift`,
  `PaperLib.ConstructiveStrength.indCovChild_shift`.

## References

- N. G. de Bruijn, *Lambda calculus notation with nameless dummies, a tool for automatic formula
  manipulation, with application to the Church-Rosser theorem*, Indagationes Mathematicae (1972),
  `doi:10.1016/1385-7258(72)90034-0`.
- M. E. Maietti, S. Maschio, and M. Rathjen, *A realizability semantics for inductive formal
  topologies, Church's Thesis and Axiom of Choice*, Logical Methods in Computer Science (2021),
  `doi:10.23638/lmcs-17(2:21)2021`.

## Tags

proof theory, Martin-Löf type theory, De Bruijn syntax, substitution algebra, realizability
-/

public section

namespace PaperLib.ConstructiveStrength

/-! ### 1. De Bruijn Shift and Substitution Algebra -/

/-- Shifting `t` by `d` at cutoff `c` is the identity when no variable `k ≥ c` occurs free in
`t`. -/
theorem mlTerm_shift_of_hasVar_false (t : MLTerm) :
    ∀ (d c : ℕ), (∀ k ≥ c, t.hasVar k = false) → t.shift d c = t := by
  induction t with
  | var i =>
    intro d c h; by_cases hlt : i < c
    · simp [hlt]
    · have hi := h i (Nat.le_of_not_lt hlt); simp at hi
  | iComb | kComb | sComb | star | zero | codeEmpty | codeUnit | codeNat
  | uEmpty | uUnit | uNat => intro _ _ _; rfl
  | lam b ih =>
    intro d c h
    exact congrArg MLTerm.lam (ih d (c + 1) fun k hk ↦ by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
      simpa [Nat.add_comm 1, Nat.add_assoc] using h (c + j) (Nat.le_add_right c j))
  | primrecApp p u ih =>
    intro d c h; exact congrArg (MLTerm.primrecApp p) (ih d c h)
  | abort _ ih | succ _ ih | fst _ ih | snd _ ih | inl _ ih | inr _ ih
  | refl _ ih | subInj _ ih | uDom _ ih | ctWitness _ ih =>
    intro d c h; exact congrArg _ (ih d c h)
  | _ =>
    intro d c h
    simp at h
    dsimp; congr 1 <;> apply_assumption <;> intro k hk <;> simp [h k hk]

/-- Substituting `s` at cutoff `c` in `t` is the identity when no variable `k ≥ c` occurs free
in `t`. -/
theorem mlTerm_substAt_of_hasVar_false (t : MLTerm) :
    ∀ (c : ℕ) (s : MLTerm), (∀ k ≥ c, t.hasVar k = false) → t.substAt c s = t := by
  induction t with
  | var i =>
    intro c s h; by_cases hlt : i < c
    · simp [hlt]
    · have hi := h i (Nat.le_of_not_lt hlt); simp at hi
  | iComb | kComb | sComb | star | zero | codeEmpty | codeUnit | codeNat
  | uEmpty | uUnit | uNat => intro _ _ _; rfl
  | lam b ih =>
    intro c s h
    exact congrArg MLTerm.lam (ih (c + 1) s fun k hk ↦ by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
      simpa [Nat.add_comm 1, Nat.add_assoc] using h (c + j) (Nat.le_add_right c j))
  | primrecApp p u ih =>
    intro c s h; exact congrArg (MLTerm.primrecApp p) (ih c s h)
  | abort _ ih | succ _ ih | fst _ ih | snd _ ih | inl _ ih | inr _ ih
  | refl _ ih | subInj _ ih | uDom _ ih | ctWitness _ ih =>
    intro c s h; exact congrArg _ (ih c s h)
  | _ =>
    intro c s h
    simp at h
    dsimp; congr 1 <;> apply_assumption <;> intro k hk <;> simp [h k hk]

/-- De Bruijn term shifts commute when `c₁ ≤ c₂`: shifting by `d₁` at `c₁` then `d₂` at
`c₂ + d₁` equals shifting by `d₂` at `c₂` then `d₁` at `c₁`. -/
theorem mlTerm_shift_comm (t : MLTerm) :
    ∀ (d₁ d₂ c₁ c₂ : ℕ), c₁ ≤ c₂ →
      (t.shift d₁ c₁).shift d₂ (c₂ + d₁) = (t.shift d₂ c₂).shift d₁ c₁ := by
  induction t with
  | var i =>
    intro d₁ d₂ c₁ c₂ hle
    by_cases h1 : i < c₁
    · have h2 : i < c₂ + d₁ := by omega
      have h3 : i < c₂ := by omega
      simp [h1, h2, h3]
    · by_cases h2 : i < c₂
      · have h3 : i + d₁ < c₂ + d₁ := by omega
        simp [h1, h2, h3]
      · have h3 : ¬ i + d₁ < c₂ + d₁ := by omega
        have h4 : ¬ i + d₂ < c₁ := by omega
        simp [h1, h2, h3, h4, Nat.add_right_comm]
  | lam b ih =>
    intro d₁ d₂ c₁ c₂ hle
    have heq : c₂ + 1 + d₁ = c₂ + d₁ + 1 := by omega
    simp [← heq, ih d₁ d₂ (c₁ + 1) (c₂ + 1) (by omega)]
  | _ => intro d₁ d₂ c₁ c₂ hle; simp [*]

/-- De Bruijn type shifts commute when `c₁ ≤ c₂`: shifting by `d₁` at `c₁` then `d₂` at
`c₂ + d₁` equals shifting by `d₂` at `c₂` then `d₁` at `c₁`. -/
theorem mlType_shift_comm :
    ∀ (A : MLType) (d₁ d₂ c₁ c₂ : ℕ), c₁ ≤ c₂ →
      (A.shift d₁ c₁).shift d₂ (c₂ + d₁) = (A.shift d₂ c₂).shift d₁ c₁
  | .empty, _, _, _, _, _ | .unit, _, _, _, _, _ | .nat, _, _, _, _, _
  | .univ, _, _, _, _, _ | .iterSet, _, _, _, _, _ => rfl
  | .pi A B, d₁, d₂, c₁, c₂, hle => by
    have heq : c₂ + 1 + d₁ = c₂ + d₁ + 1 := by omega
    simp [mlType_shift_comm A d₁ d₂ c₁ c₂ hle,
      ← heq, mlType_shift_comm B d₁ d₂ (c₁ + 1) (c₂ + 1) (by omega)]
  | .sigma A B, d₁, d₂, c₁, c₂, hle => by
    have heq : c₂ + 1 + d₁ = c₂ + d₁ + 1 := by omega
    simp [mlType_shift_comm A d₁ d₂ c₁ c₂ hle,
      ← heq, mlType_shift_comm B d₁ d₂ (c₁ + 1) (c₂ + 1) (by omega)]
  | .sum A B, d₁, d₂, c₁, c₂, hle => by
    simp [mlType_shift_comm A d₁ d₂ c₁ c₂ hle, mlType_shift_comm B d₁ d₂ c₁ c₂ hle]
  | .idType A a b, d₁, d₂, c₁, c₂, hle => by
    simp [mlType_shift_comm A d₁ d₂ c₁ c₂ hle,
      mlTerm_shift_comm a d₁ d₂ c₁ c₂ hle, mlTerm_shift_comm b d₁ d₂ c₁ c₂ hle]
  | .el u, d₁, d₂, c₁, c₂, hle => by
    simp [mlTerm_shift_comm u d₁ d₂ c₁ c₂ hle]

/-- Consecutive De Bruijn term shifts at the same cutoff `c` add: `d₁` then `d₂` equals
`d₁ + d₂`. -/
theorem mlTerm_shift_add (t : MLTerm) :
    ∀ (d₁ d₂ c : ℕ), (t.shift d₁ c).shift d₂ c = t.shift (d₁ + d₂) c := by
  induction t with
  | var i =>
    intro d₁ d₂ c
    by_cases h : i < c
    · simp [h]
    · have h2 : ¬ i + d₁ < c := by omega
      simp [h, h2, Nat.add_assoc]
  | _ => intro d₁ d₂ c; simp [*]

/-- Consecutive De Bruijn type shifts at the same cutoff `c` add: `d₁` then `d₂` equals
`d₁ + d₂`. -/
theorem mlType_shift_add :
    ∀ (A : MLType) (d₁ d₂ c : ℕ), (A.shift d₁ c).shift d₂ c = A.shift (d₁ + d₂) c
  | .empty, _, _, _ | .unit, _, _, _ | .nat, _, _, _ | .univ, _, _, _ | .iterSet, _, _, _ => rfl
  | .pi A B, d₁, d₂, c => by
    simp [mlType_shift_add A, mlType_shift_add B]
  | .sigma A B, d₁, d₂, c => by
    simp [mlType_shift_add A, mlType_shift_add B]
  | .sum A B, d₁, d₂, c => by
    simp [mlType_shift_add A, mlType_shift_add B]
  | .idType A a b, d₁, d₂, c => by
    simp [mlType_shift_add A, mlTerm_shift_add a, mlTerm_shift_add b]
  | .el u, d₁, d₂, c => by simp [mlTerm_shift_add u]

/-- Substituting `s` at cutoff `c` cancels an immediately preceding term shift by `1` at `c`. -/
theorem mlTerm_shift_substAt_cancel (t : MLTerm) :
    ∀ (c : ℕ) (s : MLTerm), (t.shift 1 c).substAt c s = t := by
  induction t with
  | var i =>
    intro c s
    by_cases h : i < c
    · simp [h]
    · have h1 : ¬ i + 1 < c := by omega
      have h2 : i + 1 ≠ c := by omega
      simp [h, h1, h2]
  | _ => intro c s; simp [*]

/-- Substituting `s` at cutoff `c` cancels an immediately preceding type shift by `1` at `c`. -/
theorem mlType_shift_substAt_cancel :
    ∀ (A : MLType) (c : ℕ) (s : MLTerm), (A.shift 1 c).substAt c s = A
  | .empty, _, _ | .unit, _, _ | .nat, _, _ | .univ, _, _ | .iterSet, _, _ => rfl
  | .pi A B, c, s => by
    simp [mlType_shift_substAt_cancel A,
      mlType_shift_substAt_cancel B]
  | .sigma A B, c, s => by
    simp [mlType_shift_substAt_cancel A,
      mlType_shift_substAt_cancel B]
  | .sum A B, c, s => by
    simp [mlType_shift_substAt_cancel A,
      mlType_shift_substAt_cancel B]
  | .idType A a b, c, s => by
    simp [mlType_shift_substAt_cancel A,
      mlTerm_shift_substAt_cancel a, mlTerm_shift_substAt_cancel b]
  | .el u, c, s => by simp [mlTerm_shift_substAt_cancel u]

/-- Substituting `s` at index `0` cancels `MLType.shift 1 0`. -/
@[simp]
theorem mlType_shift1_subst0 (A : MLType) (s : MLTerm) : (A.shift 1 0).subst0 s = A :=
  mlType_shift_substAt_cancel A 0 s

/-- Substituting `s` at index `0` cancels `MLTerm.shift 1 0`. -/
@[simp]
theorem mlTerm_shift1_subst0 (t : MLTerm) (s : MLTerm) : (t.shift 1 0).subst0 s = t :=
  mlTerm_shift_substAt_cancel t 0 s

/-- Shifting a pre-term by `d` at `c + k` after substituting `u` at `k` equals shifting by `d`
at `c + k + 1` and substituting `u.shift d c` at `k`. -/
theorem mlTerm_shift_substAt (t : MLTerm) :
    ∀ (d c k : ℕ) (u : MLTerm),
      (t.substAt k u).shift d (c + k) = (t.shift d (c + k + 1)).substAt k (u.shift d c) := by
  induction t with
  | var i =>
    intro d c k u
    by_cases h1 : i < k
    · have h2 : i < c + k := by omega
      have h3 : i < c + k + 1 := by omega
      simp [h1, h2, h3]
    · by_cases h2 : i = k
      · subst h2
        have h3 : i < c + i + 1 := by omega
        simpa [h3] using mlTerm_shift_comm u i d 0 c (Nat.zero_le c)
      · by_cases h3 : i < c + k + 1
        · have h4 : i - 1 < c + k := by omega
          simp [h1, h2, h3, h4]
        · have h4 : ¬ i - 1 < c + k := by omega
          have h5 : ¬ i + d < k := by omega
          have h6 : i + d ≠ k := by omega
          have h7 : i - 1 + d = i + d - 1 := by omega
          simp [h1, h2, h3, h4, h5, h6, h7]
  | lam b ih =>
    intro d c k u
    have h1 : c + (k + 1) = c + k + 1 := by omega
    have h2 : c + (k + 1) + 1 = c + k + 1 + 1 := by omega
    simpa [h1, h2] using ih d c (k + 1) u
  | _ => intro d c k u; simp [*]

/-- Shifting a pre-type by `d` at `c + k` after substituting `u` at `k` equals shifting by `d`
at `c + k + 1` and substituting `u.shift d c` at `k`. -/
theorem mlType_shift_substAt :
    ∀ (A : MLType) (d c k : ℕ) (u : MLTerm),
      (A.substAt k u).shift d (c + k) = (A.shift d (c + k + 1)).substAt k (u.shift d c)
  | .empty, _, _, _, _ | .unit, _, _, _, _ | .nat, _, _, _, _
  | .univ, _, _, _, _ | .iterSet, _, _, _, _ => rfl
  | .pi A B, d, c, k, u => by
    have h1 : c + (k + 1) = c + k + 1 := by omega
    simp [mlType_shift_substAt A d c k u,
      ← h1, mlType_shift_substAt B d c (k + 1) u]
  | .sigma A B, d, c, k, u => by
    have h1 : c + (k + 1) = c + k + 1 := by omega
    simp [mlType_shift_substAt A d c k u,
      ← h1, mlType_shift_substAt B d c (k + 1) u]
  | .sum A B, d, c, k, u => by
    simp [mlType_shift_substAt A d c k u,
      mlType_shift_substAt B d c k u]
  | .idType A a b, d, c, k, u => by
    simp [mlType_shift_substAt A d c k u,
      mlTerm_shift_substAt a d c k u, mlTerm_shift_substAt b d c k u]
  | .el v, d, c, k, u => by
    simp [mlTerm_shift_substAt v d c k u]

/-- Shifting a pre-term by `d` at `c` commutes with `subst0 u` by shifting `t` at `c + 1` and
`u` at `c`. -/
theorem mlTerm_shift_subst0 (t : MLTerm) (d c : ℕ) (u : MLTerm) :
    (t.subst0 u).shift d c = (t.shift d (c + 1)).subst0 (u.shift d c) :=
  mlTerm_shift_substAt t d c 0 u

/-- Shifting a pre-type by `d` at `c` commutes with `subst0 u` by shifting `A` at `c + 1` and
`u` at `c`. -/
theorem mlType_shift_subst0 (A : MLType) (d c : ℕ) (u : MLTerm) :
    (A.subst0 u).shift d c = (A.shift d (c + 1)).subst0 (u.shift d c) :=
  mlType_shift_substAt A d c 0 u

private theorem mlTerm_shift_between (u : MLTerm) :
    ∀ (k d m c : ℕ), m ≤ c → c ≤ m + k →
      (u.shift k m).shift d c = u.shift (k + d) m := by
  induction u with
  | var j =>
    intro k d m c hm hc
    by_cases hj : j < m
    · have hjc : j < c := Nat.lt_of_lt_of_le hj hm
      simp [hj, hjc]
    · have hjc : ¬ j + k < c := by omega
      simp [hj, hjc, Nat.add_assoc]
  | lam b ih =>
    intro k d m c hm hc
    exact congrArg MLTerm.lam (ih k d (m + 1) (c + 1) (by omega) (by omega))
  | _ => intro k d m c hm hc; simp [*]

/-- Shifting a pre-term by `d` at `c ≤ k` commutes with substituting `u` at `k` by substituting
`u` at `k + d`. -/
theorem mlTerm_shift_substAt_below (t : MLTerm) :
    ∀ (d c k : ℕ) (u : MLTerm), c ≤ k →
      (t.substAt k u).shift d c = (t.shift d c).substAt (k + d) u := by
  induction t with
  | var i =>
    intro d c k u hle
    by_cases h1 : i < c
    · have h2 : i < k := by omega
      have h3 : i < k + d := by omega
      simp [h1, h2, h3]
    · by_cases h2 : i < k
      · have h3 : i + d < k + d := by omega
        simp [h1, h2, h3]
      · by_cases h3 : i = k
        · subst h3
          simpa [h1] using mlTerm_shift_between u i d 0 c (Nat.zero_le c) (by omega)
        · have h4 : ¬ i - 1 < c := by omega
          have h5 : ¬ i + d < k + d := by omega
          have h7 : i - 1 + d = i + d - 1 := by omega
          simp [h1, h2, h3, h4, h5, h7]
  | lam b ih =>
    intro d c k u hle
    have heq : k + 1 + d = k + d + 1 := by omega
    simp [← heq, ih d (c + 1) (k + 1) u (by omega)]
  | _ => intro d c k u hle; simp [*]

/-- Shifting a pre-type by `d` at `c ≤ k` commutes with substituting `u` at `k` by substituting
`u` at `k + d`. -/
theorem mlType_shift_substAt_below :
    ∀ (A : MLType) (d c k : ℕ) (u : MLTerm), c ≤ k →
      (A.substAt k u).shift d c = (A.shift d c).substAt (k + d) u
  | .empty, _, _, _, _, _ | .unit, _, _, _, _, _ | .nat, _, _, _, _, _
  | .univ, _, _, _, _, _ | .iterSet, _, _, _, _, _ => rfl
  | .pi A B, d, c, k, u, hle => by
    have heq : k + 1 + d = k + d + 1 := by omega
    simp [mlType_shift_substAt_below A d c k u hle,
      ← heq, mlType_shift_substAt_below B d (c + 1) (k + 1) u (by omega)]
  | .sigma A B, d, c, k, u, hle => by
    have heq : k + 1 + d = k + d + 1 := by omega
    simp [mlType_shift_substAt_below A d c k u hle,
      ← heq, mlType_shift_substAt_below B d (c + 1) (k + 1) u (by omega)]
  | .sum A B, d, c, k, u, hle => by
    simp [mlType_shift_substAt_below A d c k u hle,
      mlType_shift_substAt_below B d c k u hle]
  | .idType A a b, d, c, k, u, hle => by
    simp [mlType_shift_substAt_below A d c k u hle,
      mlTerm_shift_substAt_below a d c k u hle, mlTerm_shift_substAt_below b d c k u hle]
  | .el v, d, c, k, u, hle => by
    simp [mlTerm_shift_substAt_below v d c k u hle]

/-- Iterated substitution on pre-terms: substituting `y` then `a` at `c` equals substituting
`a` at `c + 1` then `y.subst0 a` at `c`. -/
theorem mlTerm_substAt_substAt (t : MLTerm) :
    ∀ (c : ℕ) (y a : MLTerm),
      (t.substAt c y).substAt c a = (t.substAt (c + 1) a).substAt c (y.subst0 a) := by
  induction t with
  | var i =>
    intro c y a
    by_cases h1 : i < c
    · have h2 : i < c + 1 := by omega
      simp [h1, h2]
    · by_cases h2 : i = c
      · subst h2
        have h3 : i < i + 1 := Nat.lt_succ_self i
        have hsh := mlTerm_shift_substAt_below y i 0 0 a (Nat.le_refl 0)
        simpa [h3, MLTerm.subst0_def] using hsh.symm
      · by_cases h3 : i = c + 1
        · subst h3
          have h4 : ¬ c + 1 < c := by omega
          have h5 : c + 1 ≠ c := by omega
          have hcan : ((a.shift c 0).shift 1 c).substAt c (y.subst0 a) = a.shift c 0 :=
            mlTerm_shift_substAt_cancel (a.shift c 0) c (y.subst0 a)
          have hadd : (a.shift c 0).shift 1 c = a.shift (c + 1) 0 := by
            have := mlTerm_shift_comm a c 1 0 0 (Nat.zero_le 0)
            simpa [mlTerm_shift_add, Nat.add_comm 1 c] using this
          simpa [h4, h5, ← hadd] using hcan.symm
        · have h4 : ¬ i < c + 1 := by omega
          have h5 : ¬ i - 1 < c := by omega
          have h6 : i - 1 ≠ c := by omega
          simp [h1, h2, h3, h4, h5, h6]
  | lam b ih =>
    intro c y a; simp [ih (c + 1) y a]
  | _ => intro c y a; simp [*]

/-- Iterated substitution on pre-types: substituting `y` then `a` at `c` equals substituting
`a` at `c + 1` then `y.subst0 a` at `c`. -/
theorem mlType_substAt_substAt :
    ∀ (A : MLType) (c : ℕ) (y a : MLTerm),
      (A.substAt c y).substAt c a = (A.substAt (c + 1) a).substAt c (y.subst0 a)
  | .empty, _, _, _ | .unit, _, _, _ | .nat, _, _, _ | .univ, _, _, _ | .iterSet, _, _, _ => rfl
  | .pi A B, c, y, a => by
    simp [mlType_substAt_substAt A c y a, mlType_substAt_substAt B (c + 1) y a]
  | .sigma A B, c, y, a => by
    simp [mlType_substAt_substAt A c y a, mlType_substAt_substAt B (c + 1) y a]
  | .sum A B, c, y, a => by
    simp [mlType_substAt_substAt A c y a, mlType_substAt_substAt B c y a]
  | .idType A u v, c, y, a => by
    simp [mlType_substAt_substAt A c y a,
      mlTerm_substAt_substAt u c y a, mlTerm_substAt_substAt v c y a]
  | .el u, c, y, a => by simp [mlTerm_substAt_substAt u c y a]

/-- Substitution lemma at index `0` for pre-types: `(A.subst0 y).subst0 a` equals
`(A.substAt 1 a).subst0 (y.subst0 a)`. -/
theorem mlType_subst0_subst0 (A : MLType) (y a : MLTerm) :
    (A.subst0 y).subst0 a = (A.substAt 1 a).subst0 (y.subst0 a) :=
  mlType_substAt_substAt A 0 y a

/-- Shifting commutes structurally with non-dependent function types `nonDepPi P Q`. -/
theorem mlType_nonDepPi_shift (P Q : MLType) (d c : ℕ) :
    (nonDepPi P Q).shift d c = nonDepPi (P.shift d c) (Q.shift d c) := by
  simp [nonDepPi_def, mlType_shift_comm Q 1 d 0 c (Nat.zero_le c)]

/-- Shifting commutes structurally with non-dependent product types `nonDepSigma P Q`. -/
theorem mlType_nonDepSigma_shift (P Q : MLType) (d c : ℕ) :
    (nonDepSigma P Q).shift d c = nonDepSigma (P.shift d c) (Q.shift d c) := by
  simp [nonDepSigma_def, mlType_shift_comm Q 1 d 0 c (Nat.zero_le c)]

/-- Substitution distributes structurally across non-dependent function types `nonDepPi P Q`. -/
theorem mlType_nonDepPi_substAt (P Q : MLType) (c : ℕ) (s : MLTerm) :
    (nonDepPi P Q).substAt c s = nonDepPi (P.substAt c s) (Q.substAt c s) := by
  simp [nonDepPi_def, ← mlType_shift_substAt_below Q 1 0 c s (Nat.zero_le c)]

/-- Substitution distributes structurally across non-dependent product types `nonDepSigma P Q`. -/
theorem mlType_nonDepSigma_substAt (P Q : MLType) (c : ℕ) (s : MLTerm) :
    (nonDepSigma P Q).substAt c s = nonDepSigma (P.substAt c s) (Q.substAt c s) := by
  simp [nonDepSigma_def, ← mlType_shift_substAt_below Q 1 0 c s (Nat.zero_le c)]

/-- De Bruijn shifting preserves the `MLTerm.IsAtom` predicate. -/
theorem mlTerm_isAtom_shift (t : MLTerm) (d c : ℕ) : (t.shift d c).IsAtom = t.IsAtom := by
  cases t with
  | var i => by_cases h : i < c <;> simp [h]
  | _ => rfl

/-- Absence of a free variable `k` implies absence of `k` under any $\lambda$-binder. -/
theorem noVarUnderLam_of_hasVar_false (t : MLTerm) :
    ∀ k : ℕ, t.hasVar k = false → t.NoVarUnderLam k = true := by
  induction t with
  | var _ => intro _ _; rfl
  | lam _ _ => intro k h; simp at h; simp [h]
  | _ => intro k h; simp_all

/-- Shifting a term by `d` at cutoff `c` leaves the gap `[c, c + d)` free of occurrences. -/
theorem hasVar_shift_false (t : MLTerm) :
    ∀ d c k : ℕ, c ≤ k → k < c + d → (t.shift d c).hasVar k = false := by
  induction t with
  | var i =>
    intro d c k hck hkd
    by_cases hlt : i < c <;> simp [hlt] <;> omega
  | lam _ ih =>
    intro d c k hck hkd; exact ih d (c + 1) (k + 1) (by omega) (by omega)
  | _ =>
    intro d c k hck hkd
    simp [*]

/-- Shifting at cutoff `c > k` preserves absence of variable `k`. -/
theorem hasVar_shift_lt_false (t : MLTerm) :
    ∀ d c k : ℕ, k < c → t.hasVar k = false → (t.shift d c).hasVar k = false := by
  induction t with
  | var i =>
    intro d c k hkc h
    by_cases hlt : i < c
    · simpa [hlt] using h
    · simp [hlt]; omega
  | lam b ih =>
    intro d c k hkc h; exact ih d (c + 1) (k + 1) (Nat.succ_lt_succ hkc) h
  | _ =>
    intro d c k hkc h
    simp_all

/-- Substituting at cutoff `c > k` preserves absence of variable `k`. -/
theorem hasVar_substAt_false (s t : MLTerm) :
    ∀ c k : ℕ, k < c → t.hasVar k = false → (t.substAt c s).hasVar k = false := by
  induction t with
  | var i =>
    intro c k hkc h
    by_cases hlt : i < c
    · simpa [hlt] using h
    · by_cases heq : i = c
      · subst heq; simpa using hasVar_shift_false s i 0 k (Nat.zero_le k) (by omega)
      · simp [hlt, heq]; omega
  | lam b ih =>
    intro c k hkc h; exact ih (c + 1) (k + 1) (Nat.succ_lt_succ hkc) h
  | _ =>
    intro c k hkc h
    simp_all

/-- Substituting at cutoff `c > k` preserves `MLTerm.NoVarUnderLam k`. -/
theorem term_noVarUnderLam_substAt_lt (s t : MLTerm) :
    ∀ c k : ℕ, k < c → t.NoVarUnderLam k = true → (t.substAt c s).NoVarUnderLam k = true := by
  induction t with
  | var i =>
    intro c k hkc _
    by_cases hlt : i < c
    · simp [hlt]
    · by_cases heq : i = c
      · subst heq
        simpa using noVarUnderLam_of_hasVar_false _ k
          (hasVar_shift_false s i 0 k (Nat.zero_le k) (by omega))
      · simp [hlt, heq]
  | lam b _ =>
    intro c k hkc h; simp at h
    simp [hasVar_substAt_false s b (c + 1) (k + 1) (Nat.succ_lt_succ hkc) h]
  | _ =>
    intro c k hkc h
    simp_all

/-- Substituting at cutoff `c > k` preserves `MLType.NoVarUnderLam k`. -/
theorem noVarUnderLam_substAt_lt (s : MLTerm) :
    ∀ (A : MLType) (c k : ℕ), k < c → A.NoVarUnderLam k = true →
      (A.substAt c s).NoVarUnderLam k = true
  | .empty, _, _, _, _ | .unit, _, _, _, _ | .nat, _, _, _, _
  | .univ, _, _, _, _ | .iterSet, _, _, _, _ => rfl
  | .pi A B, c, k, hkc, h | .sigma A B, c, k, hkc, h => by
    simp at h
    simp [noVarUnderLam_substAt_lt s A c k hkc h.1,
      noVarUnderLam_substAt_lt s B (c + 1) (k + 1) (Nat.succ_lt_succ hkc) h.2]
  | .sum A B, c, k, hkc, h => by
    simp at h
    simp [noVarUnderLam_substAt_lt s A c k hkc h.1, noVarUnderLam_substAt_lt s B c k hkc h.2]
  | .idType A a b, c, k, hkc, h => by
    simp at h
    simp [noVarUnderLam_substAt_lt s A c k hkc h.1.1,
      term_noVarUnderLam_substAt_lt s a c k hkc h.1.2,
      term_noVarUnderLam_substAt_lt s b c k hkc h.2]
  | .el u, c, k, hkc, h => term_noVarUnderLam_substAt_lt s u c k hkc h

/-- Shifting at cutoff `c > k` preserves `MLTerm.NoVarUnderLam k`. -/
theorem term_noVarUnderLam_shift_lt (t : MLTerm) :
    ∀ d c k : ℕ, k < c → t.NoVarUnderLam k = true → (t.shift d c).NoVarUnderLam k = true := by
  induction t with
  | var i => intro d c _ _ _; by_cases hlt : i < c <;> simp [hlt]
  | lam b _ =>
    intro d c k hkc h; simp at h
    simp [hasVar_shift_lt_false b d (c + 1) (k + 1) (Nat.succ_lt_succ hkc) h]
  | _ =>
    intro d c k hkc h
    simp_all

/-- Shifting at cutoff `c > k` preserves `MLType.NoVarUnderLam k`. -/
theorem noVarUnderLam_shift_lt :
    ∀ (A : MLType) (d c k : ℕ), k < c → A.NoVarUnderLam k = true →
      (A.shift d c).NoVarUnderLam k = true
  | .empty, _, _, _, _, _ | .unit, _, _, _, _, _ | .nat, _, _, _, _, _
  | .univ, _, _, _, _, _ | .iterSet, _, _, _, _, _ => rfl
  | .pi A B, d, c, k, hkc, h | .sigma A B, d, c, k, hkc, h => by
    simp at h
    simp [noVarUnderLam_shift_lt A d c k hkc h.1,
      noVarUnderLam_shift_lt B d (c + 1) (k + 1) (Nat.succ_lt_succ hkc) h.2]
  | .sum A B, d, c, k, hkc, h => by
    simp at h
    simp [noVarUnderLam_shift_lt A d c k hkc h.1, noVarUnderLam_shift_lt B d c k hkc h.2]
  | .idType A a b, d, c, k, hkc, h => by
    simp at h
    simp [noVarUnderLam_shift_lt A d c k hkc h.1.1,
      term_noVarUnderLam_shift_lt a d c k hkc h.1.2,
      term_noVarUnderLam_shift_lt b d c k hkc h.2]
  | .el u, d, c, k, hkc, h => term_noVarUnderLam_shift_lt u d c k hkc h

/-- Shifting a pre-type by `0` is the identity. -/
theorem mlType_shift_zero (A : MLType) : ∀ c : ℕ, A.shift 0 c = A := by
  have ht : ∀ (t : MLTerm) (c : ℕ), t.shift 0 c = t := by
    intro t; induction t <;> intro c <;> simp [*]
  induction A with
  | idType _ _ _ ih => intro c; simp [ih, ht]
  | el _ => intro c; simp [ht]
  | _ => intro c; simp [*]

/-- Shifting a pre-type by `k + 1` decomposes into shifting by `k` then by `1`. -/
theorem mlType_shift_succ (A : MLType) (k : ℕ) :
    ∀ c : ℕ, A.shift (k + 1) c = (A.shift k c).shift 1 c := by
  have ht : ∀ (t : MLTerm) (c : ℕ), t.shift (k + 1) c = (t.shift k c).shift 1 c := by
    intro t; induction t with
    | var j =>
      intro c
      by_cases hj : j < c
      · simp [hj]
      · have h2 : ¬ j + k < c := by omega
        simp [hj, h2, Nat.add_assoc]
    | _ => intro c; simp [*]
  induction A with
  | idType _ _ _ ih => intro c; simp [ih, ht]
  | el _ => intro c; simp [ht]
  | _ => intro c; simp [*]

/-- Shifting a pre-type by `1` at `0` ensures variable `0` does not occur under any `λ`-binder. -/
theorem mlType_noVarUnderLam_shift1_zero (A : MLType) : (A.shift 1 0).NoVarUnderLam 0 = true := by
  have ht : ∀ (t : MLTerm) (c : ℕ), (t.shift 1 c).NoVarUnderLam c = true := fun t c ↦
    noVarUnderLam_of_hasVar_false _ c (hasVar_shift_false t 1 c c (Nat.le_refl c) (by omega))
  let rec go : ∀ (B : MLType) (c : ℕ), (B.shift 1 c).NoVarUnderLam c = true
    | .empty, _ | .unit, _ | .nat, _ | .univ, _ | .iterSet, _ => rfl
    | .pi B₁ B₂, c | .sigma B₁ B₂, c => by
      simp [go B₁ c, go B₂ (c + 1)]
    | .sum B₁ B₂, c => by simp [go B₁ c, go B₂ c]
    | .idType B₁ a b, c => by simp [go B₁ c, ht a c, ht b c]
    | .el u, c => ht u c
  exact go A 0

/-! ### 2. Derived Type-Schema and Recursion-Combinator Shift Lemmas -/

/-- Shifting `sCombType A B C` by `d` at `c` shifts `A` at `c`, `B` at `c + 1`, and `C` at
`c + 2`. -/
theorem sCombType_shift (A B C : MLType) (d c : ℕ) :
    (sCombType A B C).shift d c =
      sCombType (A.shift d c) (B.shift d (c + 1)) (C.shift d (c + 2)) := by
  rw [sCombType_def, sCombType_def, mlType_nonDepPi_shift]
  refine congrArg₂ nonDepPi rfl (congrArg₂ MLType.pi rfl
    (congrArg₂ MLType.pi (mlType_shift_comm A 1 d 0 c (Nat.zero_le c)) ?_))
  have h1 := mlType_shift_substAt (C.shift 1 2) d (c + 2) 0 (.app (.var 1) (.var 0))
  have hvar : (MLTerm.app (.var 1) (.var 0)).shift d (c + 2) = .app (.var 1) (.var 0) := by
    have hlt1 : 1 < c + 2 := by omega
    have hlt0 : 0 < c + 2 := by omega
    simp [hlt1, hlt0]
  have h2 : ((C.shift 1 2).shift d (c + 3)) = (C.shift d (c + 2)).shift 1 2 := by
    have := mlType_shift_comm C 1 d 2 (c + 2) (by omega)
    simpa [Nat.add_assoc] using this
  have h0 : c + 1 + 1 = c + 2 + 0 := by omega
  rw [MLType.subst0_def, MLType.subst0_def, h0, h1, hvar, h2]

/-- Shifting `ctTypeFor f` by `d` at `c` commutes with `ctTypeFor` by shifting `f` at `c`. -/
theorem ctTypeFor_shift (f : MLTerm) (d c : ℕ) :
    (ctTypeFor f).shift d c = ctTypeFor (f.shift d c) := by
  have h0 : 0 < c + 1 + 1 + 1 := by omega
  have h1 : 1 < c + 1 + 1 + 1 := by omega
  have h2 : 2 < c + 1 + 1 + 1 := by omega
  have hf : (f.shift 3 0).shift d (c + 1 + 1 + 1) = (f.shift d c).shift 3 0 := by
    have := mlTerm_shift_comm f 3 d 0 c (Nat.zero_le c)
    simpa [Nat.add_assoc] using this
  simp [ctTypeFor_def, kleeneTType_def, mlType_nonDepSigma_shift, h0, h1, h2, hf]

/-- Shifting `axCovCType s i` by `d` at `c` commutes with shifting `s` and `i` at `c`. -/
theorem axCovCType_shift (s i : MLTerm) (d c : ℕ) :
    (axCovCType s i).shift d c = axCovCType (s.shift d c) (i.shift d c) := by
  have h0 : 0 < c + 1 := by omega
  have hi := mlTerm_shift_comm i 1 d 0 c (Nat.zero_le c)
  have hs := mlTerm_shift_comm s 1 d 0 c (Nat.zero_le c)
  simp [axCovCType_def, mlType_nonDepPi_shift, h0, hi, hs]

/-- Shifting `indCovQ1Type s v P` by `d` at `c` shifts `s` and `v` at `c` and `P` at
`c + 2`. -/
theorem indCovQ1Type_shift (s v : MLTerm) (P : MLType) (d c : ℕ) :
    (indCovQ1Type s v P).shift d c =
      indCovQ1Type (s.shift d c) (v.shift d c) (P.shift d (c + 2)) := by
  rw [indCovQ1Type_def, indCovQ1Type_def, MLType.subst2_def, MLType.subst2_def]
  have h0 : 0 < c + 1 := by omega
  have hv : (v.shift 1 0).shift d (c + 1) = (v.shift d c).shift 1 0 :=
    mlTerm_shift_comm v 1 d 0 c (Nat.zero_le c)
  refine congrArg₂ MLType.pi rfl (congrArg₂ MLType.pi ?_ ?_)
  · simp [h0, hv]
  have hs0 := mlType_shift_substAt ((P.shift 2 2).substAt 1 (.var 1)) d (c + 2) 0
    (.indCovRf (.var 1) (.var 0))
  have hs1 := mlType_shift_substAt (P.shift 2 2) d (c + 2) 1 (.var 1)
  have hp : (P.shift 2 2).shift d (c + 4) = (P.shift d (c + 2)).shift 2 2 := by
    have := mlType_shift_comm P 2 d 2 (c + 2) (by omega)
    simpa [Nat.add_assoc] using this
  have hr1 : (MLTerm.indCovRf (.var 1) (.var 0)).shift d (c + 2) = .indCovRf (.var 1) (.var 0) := by
    have ha : 1 < c + 2 := by omega
    have hb : 0 < c + 2 := by omega
    simp [ha, hb]
  have hr2 : (MLTerm.var 1).shift d (c + 2) = .var 1 := by
    have ha : 1 < c + 2 := by omega
    simp [ha]
  have hc2 : c + 1 + 1 = c + 2 + 0 := by omega
  have hc3 : c + 2 + 1 + 1 = c + 4 := by omega
  · rw [MLType.subst0_def, MLType.subst0_def, hc2, hs0, hr1, hs1, hr2, hc3, hp]

/-- Shifting `indCovQ2Type s i u v P` by `d` at `c` shifts `s, i, u, v` at `c` and `P` at
`c + 2`. -/
theorem indCovQ2Type_shift (s i u v : MLTerm) (P : MLType) (d c : ℕ) :
    (indCovQ2Type s i u v P).shift d c =
      indCovQ2Type (s.shift d c) (i.shift d c) (u.shift d c) (v.shift d c) (P.shift d (c + 2)) := by
  rw [indCovQ2Type_def, indCovQ2Type_def]
  simp only [MLType.subst2_def]
  have hi1 : (i.shift 1 0).shift d (c + 1) = (i.shift d c).shift 1 0 :=
    mlTerm_shift_comm i 1 d 0 c (Nat.zero_le c)
  have hs2 : (s.shift 2 0).shift d (c + 1 + 1) = (s.shift d c).shift 2 0 := by
    simpa [Nat.add_assoc] using mlTerm_shift_comm s 2 d 0 c (Nat.zero_le c)
  have hs3 : ((s.shift 2 0).shift 1 0).shift d (c + 1 + 1 + 1) =
      ((s.shift d c).shift 2 0).shift 1 0 := by
    rw [mlTerm_shift_add, mlTerm_shift_add]
    simpa [Nat.add_assoc] using mlTerm_shift_comm s 3 d 0 c (Nat.zero_le c)
  have hi3 : ((i.shift 2 0).shift 1 0).shift d (c + 1 + 1 + 1) =
      ((i.shift d c).shift 2 0).shift 1 0 := by
    rw [mlTerm_shift_add, mlTerm_shift_add]
    simpa [Nat.add_assoc] using mlTerm_shift_comm i 3 d 0 c (Nat.zero_le c)
  have hu3 : ((u.shift 2 0).shift 1 0).shift d (c + 1 + 1 + 1) =
      ((u.shift d c).shift 2 0).shift 1 0 := by
    rw [mlTerm_shift_add, mlTerm_shift_add]
    simpa [Nat.add_assoc] using mlTerm_shift_comm u 3 d 0 c (Nat.zero_le c)
  have hv3 : ((v.shift 2 0).shift 1 0).shift d (c + 1 + 1 + 1) =
      ((v.shift d c).shift 2 0).shift 1 0 := by
    rw [mlTerm_shift_add, mlTerm_shift_add]
    simpa [Nat.add_assoc] using mlTerm_shift_comm v 3 d 0 c (Nat.zero_le c)
  have hs3' : (s.shift 3 0).shift d (c + 1 + 1 + 1) = (s.shift d c).shift 3 0 := by
    simpa [Nat.add_assoc] using mlTerm_shift_comm s 3 d 0 c (Nat.zero_le c)
  have hu4 : ((u.shift 3 0).shift 1 0).shift d (c + 1 + 1 + 1 + 1) =
      ((u.shift d c).shift 3 0).shift 1 0 := by
    rw [mlTerm_shift_add, mlTerm_shift_add]
    simpa [Nat.add_assoc] using mlTerm_shift_comm u 4 d 0 c (Nat.zero_le c)
  have hp5 : ((((P.shift 5 2).substAt 1 (.var 1)).subst0
        (.app (.app (.var 2) (.var 1)) (.var 0))).shift d (c + 1 + 1 + 1 + 1 + 1)) =
      (((P.shift d (c + 2)).shift 5 2).substAt 1 (.var 1)).subst0
        (.app (.app (.var 2) (.var 1)) (.var 0)) := by
    have hc5 : c + 1 + 1 + 1 + 1 + 1 = (c + 5) + 0 := by omega
    rw [hc5, MLType.subst0_def, mlType_shift_substAt, mlType_shift_substAt]
    have hlt2 : 2 < c + 5 := by omega
    have hlt1 : 1 < c + 5 := by omega
    have hlt0 : 0 < c + 5 := by omega
    have hp_c : (P.shift 5 2).shift d (c + 5 + 1 + 1) = (P.shift d (c + 2)).shift 5 2 := by
      have := mlType_shift_comm P 5 d 2 (c + 2) (by omega)
      simpa [Nat.add_assoc] using this
    simp [hlt2, hlt1, hlt0, hp_c, MLType.subst0_def]
  have hp3 : ((((P.shift 3 2).substAt 1 (.var 2)).subst0
        (.indCovTr (.var 2) (.var 1) (.var 0))).shift d (c + 1 + 1 + 1)) =
      (((P.shift d (c + 2)).shift 3 2).substAt 1 (.var 2)).subst0
        (.indCovTr (.var 2) (.var 1) (.var 0)) := by
    have hc3 : c + 1 + 1 + 1 = (c + 3) + 0 := by omega
    rw [hc3, MLType.subst0_def, mlType_shift_substAt, mlType_shift_substAt]
    have hlt2 : 2 < c + 3 := by omega
    have hlt1 : 1 < c + 3 := by omega
    have hlt0 : 0 < c + 3 := by omega
    have hp_c : (P.shift 3 2).shift d (c + 3 + 1 + 1) = (P.shift d (c + 2)).shift 3 2 := by
      have := mlType_shift_comm P 3 d 2 (c + 2) (by omega)
      simpa [Nat.add_assoc] using this
    simp [hlt2, hlt1, hlt0, hp_c, MLType.subst0_def]
  have ha0 : 0 < c + 1 := by omega
  have hb0 : 0 < c + 1 + 1 + 1 := by omega
  have hb1 : 1 < c + 1 + 1 + 1 := by omega
  have hb2 : 2 < c + 1 + 1 + 1 := by omega
  have hc0 : 0 < c + 1 + 1 + 1 + 1 := by omega
  have hc2 : 2 < c + 1 + 1 + 1 + 1 := by omega
  have hc3 : 3 < c + 1 + 1 + 1 + 1 := by omega
  simp [mlType_nonDepPi_shift, hi1, hs2, hs3, hi3, hu3, hv3, hs3', hu4, hp5, hp3,
    ha0, hb0, hb1, hb2, hc0, hc2, hc3]

/-- Shifting `coindAx2Type s i u v a j` by `d` at `c` shifts all term arguments `s, i, u, v, a, j`
at `c`. -/
theorem coindAx2Type_shift (s i u v a j : MLTerm) (d c : ℕ) :
    (coindAx2Type s i u v a j).shift d c =
      coindAx2Type (s.shift d c) (i.shift d c) (u.shift d c) (v.shift d c)
        (a.shift d c) (j.shift d c) := by
  have hs := mlTerm_shift_comm s 1 d 0 c (Nat.zero_le c)
  have hi := mlTerm_shift_comm i 1 d 0 c (Nat.zero_le c)
  have hu := mlTerm_shift_comm u 1 d 0 c (Nat.zero_le c)
  have hv := mlTerm_shift_comm v 1 d 0 c (Nat.zero_le c)
  have ha := mlTerm_shift_comm a 1 d 0 c (Nat.zero_le c)
  have hj := mlTerm_shift_comm j 1 d 0 c (Nat.zero_le c)
  have h0 : 0 < c + 1 := by omega
  simp [coindAx2Type_def, mlType_nonDepSigma_shift, h0, hs, hi, hu, hv, ha, hj]

/-- Shifting `coindQ2Type s i u P` by `d` at `c` shifts `s, i, u` at `c` and `P` at
`c + 1`. -/
theorem coindQ2Type_shift (s i u : MLTerm) (P : MLType) (d c : ℕ) :
    (coindQ2Type s i u P).shift d c =
      coindQ2Type (s.shift d c) (i.shift d c) (u.shift d c) (P.shift d (c + 1)) := by
  have hi2 : (i.shift 2 0).shift d (c + 1 + 1) = (i.shift d c).shift 2 0 := by
    simpa [Nat.add_assoc] using mlTerm_shift_comm i 2 d 0 c (Nat.zero_le c)
  have hs3 : (s.shift 3 0).shift d (c + 1 + 1 + 1) = (s.shift d c).shift 3 0 := by
    simpa [Nat.add_assoc] using mlTerm_shift_comm s 3 d 0 c (Nat.zero_le c)
  have hu4 : (u.shift 4 0).shift d (c + 1 + 1 + 1 + 1) = (u.shift d c).shift 4 0 := by
    simpa [Nat.add_assoc] using mlTerm_shift_comm u 4 d 0 c (Nat.zero_le c)
  have hp3 : (P.shift 3 1).shift d (c + 1 + 1 + 1 + 1) = (P.shift d (c + 1)).shift 3 1 := by
    have := mlType_shift_comm P 3 d 1 (c + 1) (by omega)
    simpa [Nat.add_assoc] using this
  have h1 : 1 < c + 1 + 1 := by omega
  have h0 : 0 < c + 1 + 1 + 1 + 1 := by omega
  have h1' : 1 < c + 1 + 1 + 1 + 1 := by omega
  have h3' : 3 < c + 1 + 1 + 1 + 1 := by omega
  simp [coindQ2Type_def, mlType_nonDepSigma_shift, hi2, hs3, hu4, hp3, h1, h0, h1', h3']

/-- Shifting `wElimStepType a b C` by `d` at `c` shifts `a` and `b` at `c` and `C` at
`c + 1`. -/
theorem wElimStepType_shift (a b : MLTerm) (C : MLType) (d c : ℕ) :
    (wElimStepType a b C).shift d c =
      wElimStepType (a.shift d c) (b.shift d c) (C.shift d (c + 1)) := by
  have ha1 : (a.shift 1 0).shift d (c + 1) = (a.shift d c).shift 1 0 :=
    mlTerm_shift_comm a 1 d 0 c (Nat.zero_le c)
  have hb1 : (b.shift 1 0).shift d (c + 1) = (b.shift d c).shift 1 0 :=
    mlTerm_shift_comm b 1 d 0 c (Nat.zero_le c)
  have hb2 : (b.shift 2 0).shift d (c + 1 + 1) = (b.shift d c).shift 2 0 := by
    simpa [Nat.add_assoc] using mlTerm_shift_comm b 2 d 0 c (Nat.zero_le c)
  have hc3 : ((C.shift 3 1).subst0 (.app (.var 1) (.var 0))).shift d (c + 1 + 1 + 1) =
      ((C.shift d (c + 1)).shift 3 1).subst0 (.app (.var 1) (.var 0)) := by
    have heq : c + 1 + 1 + 1 = (c + 3) + 0 := by omega
    rw [heq, MLType.subst0_def, mlType_shift_substAt]
    have hlt1 : 1 < c + 3 := by omega
    have hlt0 : 0 < c + 3 := by omega
    have hcomm : (C.shift 3 1).shift d (c + 3 + 1) = (C.shift d (c + 1)).shift 3 1 := by
      have := mlType_shift_comm C 3 d 1 (c + 1) (by omega)
      simpa [Nat.add_assoc] using this
    simp [hlt1, hlt0, hcomm, MLType.subst0_def]
  have hc2 : ((C.shift 2 1).subst0 (.wSup (.var 1) (.var 0))).shift d (c + 1 + 1) =
      ((C.shift d (c + 1)).shift 2 1).subst0 (.wSup (.var 1) (.var 0)) := by
    have heq : c + 1 + 1 = (c + 2) + 0 := by omega
    rw [heq, MLType.subst0_def, mlType_shift_substAt]
    have hlt1 : 1 < c + 2 := by omega
    have hlt0 : 0 < c + 2 := by omega
    have hcomm : (C.shift 2 1).shift d (c + 2 + 1) = (C.shift d (c + 1)).shift 2 1 := by
      have := mlType_shift_comm C 2 d 1 (c + 1) (by omega)
      simpa [Nat.add_assoc] using this
    simp [hlt1, hlt0, hcomm, MLType.subst0_def]
  have h0 : 0 < c + 1 := by omega
  have h1 : 1 < c + 1 + 1 := by omega
  simp [wElimStepType_def, mlType_nonDepPi_shift, ha1, hb1, hb2, hc3, hc2, h0, h1]

/-- Shifting `elimVStepType C` by `d` at `c` shifts `C` at `c + 1`. -/
theorem elimVStepType_shift (C : MLType) (d c : ℕ) :
    (elimVStepType C).shift d c = elimVStepType (C.shift d (c + 1)) := by
  have hc3 : ((C.shift 3 1).subst0 (.app (.var 1) (.var 0))).shift d (c + 1 + 1 + 1) =
      ((C.shift d (c + 1)).shift 3 1).subst0 (.app (.var 1) (.var 0)) := by
    have heq : c + 1 + 1 + 1 = (c + 3) + 0 := by omega
    rw [heq, MLType.subst0_def, mlType_shift_substAt]
    have hlt1 : 1 < c + 3 := by omega
    have hlt0 : 0 < c + 3 := by omega
    have hcomm : (C.shift 3 1).shift d (c + 3 + 1) = (C.shift d (c + 1)).shift 3 1 := by
      have := mlType_shift_comm C 3 d 1 (c + 1) (by omega)
      simpa [Nat.add_assoc] using this
    simp [hlt1, hlt0, hcomm, MLType.subst0_def]
  have hc2 : ((C.shift 2 1).subst0 (.supV (.var 1) (.var 0))).shift d (c + 1 + 1) =
      ((C.shift d (c + 1)).shift 2 1).subst0 (.supV (.var 1) (.var 0)) := by
    have heq : c + 1 + 1 = (c + 2) + 0 := by omega
    rw [heq, MLType.subst0_def, mlType_shift_substAt]
    have hlt1 : 1 < c + 2 := by omega
    have hlt0 : 0 < c + 2 := by omega
    have hcomm : (C.shift 2 1).shift d (c + 2 + 1) = (C.shift d (c + 1)).shift 2 1 := by
      have := mlType_shift_comm C 2 d 1 (c + 1) (by omega)
      simpa [Nat.add_assoc] using this
    simp [hlt1, hlt0, hcomm, MLType.subst0_def]
  have h0 : 0 < c + 1 := by omega
  have h1 : 1 < c + 1 + 1 := by omega
  simp [elimVStepType_def, mlType_nonDepPi_shift, hc3, hc2, h0, h1]

/-- Shifting `wElimChild h f` by `d` at `c` shifts `h` and `f` at `c`. -/
theorem wElimChild_shift (h f : MLTerm) (d c : ℕ) :
    (wElimChild h f).shift d c = wElimChild (h.shift d c) (f.shift d c) := by
  have h0 : 0 < c + 1 + 1 := by omega
  have h1 : 1 < c + 1 + 1 := by omega
  simp [wElimChild_def, h0, h1]

/-- Shifting `elimVChild h f` by `d` at `c` shifts `h` and `f` at `c`. -/
theorem elimVChild_shift (h f : MLTerm) (d c : ℕ) :
    (elimVChild h f).shift d c = elimVChild (h.shift d c) (f.shift d c) := by
  have h0 : 0 < c + 1 + 1 := by omega
  have h1 : 1 < c + 1 + 1 := by omega
  simp [elimVChild_def, h0, h1]

/-- The closed combinator `indCovChildComb` is invariant under De Bruijn shifting. -/
theorem indCovChildComb_shift (d c : ℕ) :
    indCovChildComb.shift d c = indCovChildComb :=
  mlTerm_shift_of_hasVar_false indCovChildComb d c fun _ _ ↦ rfl

/-- Shifting `indCovChild q₁ q₂ k` by `d` at `c` shifts `q₁`, `q₂`, and `k` at `c`. -/
theorem indCovChild_shift (q₁ q₂ k : MLTerm) (d c : ℕ) :
    (indCovChild q₁ q₂ k).shift d c =
      indCovChild (q₁.shift d c) (q₂.shift d c) (k.shift d c) := by
  simp [indCovChild_def, indCovChildComb_shift]

end PaperLib.ConstructiveStrength
