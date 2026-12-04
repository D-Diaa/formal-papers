module

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Order.PiLex
public import Mathlib.SetTheory.Ordinal.Veblen

import Mathlib.Data.DFinsupp.WellFounded
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases

/-!
# Finite-Arity Multivariate Veblen Hierarchy

This module develops the finite-arity (multivariate) Veblen hierarchy in `namespace Ordinal` under
standard Lean axioms:

1. **Multivariate Veblen normal families and tuple evaluation**:
   We define the $(n + 1)$-ary Veblen normal function family `Ordinal.mvVeblenFam` associated to a
   prefix tuple `init : Fin n → Ordinal.{u}` by well-founded recursion on `Lex (Fin n → Ordinal)`
   via `Ordinal.derivFamily`, together with the finite-arity Veblen function
   `Ordinal.mvVeblen : ∀ {n : ℕ}, (Fin n → Ordinal.{u}) → Ordinal.{u}` (`mvVeblen ![] = 1`, and
   `mvVeblen v = mvVeblenFam (Fin.init v) (v (Fin.last m))` on `(m + 1)`-tuples).

2. **Normality, fixed-point derivative laws, and principal properties**:
   We prove that every `mvVeblenFam init` (and every slice `γ ↦ mvVeblenFam (update p m γ) 0` when
   `p` vanishes on coordinates `≥ m`) is a normal ordinal function, establish the unified
   `derivFamily` formula (`Ordinal.mvVeblenFam_eq_derivFamily`) and range characterization
   (`Ordinal.mem_range_mvVeblenFam`), prove the last-coordinate successor derivative identity
   (`Ordinal.mvVeblenFam_update_last_add_one`), and show that every value `mvVeblen v` is a power
   of $\omega$ and additively indecomposable.

3. **Low-arity specializations and leading-zero invariance**:
   We prove `mvVeblen ![a] = ω ^ a`, `mvVeblen ![a, b] = veblen a b`, leading-zero invariance
   (`mvVeblen (Fin.cons 0 v) = mvVeblen v` and `mvVeblen_append_zero`), and the ternary
   Feferman–Schütte specialization `mvVeblen ![1, 0, o] = Γ_ o` (`mvVeblen ![1, 0, 0] = Γ₀`).

## Main declarations

- `Ordinal.mvVeblenFam`, `Ordinal.mvVeblen`: finite-arity Veblen normal function families and
  finite-arity Veblen function on `Fin n → Ordinal`.
- `Ordinal.mvVeblenFam_eq_derivFamily`, `Ordinal.mem_range_mvVeblenFam`,
  `Ordinal.mvVeblenFam_update_last_add_one`: unified fixed-point derivative and range formulas.
- `Ordinal.isNormal_mvVeblenFam`, `Ordinal.isNormal_mvVeblenFam_update_zero`,
  `Ordinal.mvVeblen_mem_range_opow`, `Ordinal.isPrincipal_add_mvVeblen`: normality, $\omega$-power
  range membership, and additive indecomposability.
- `Ordinal.mvVeblen_singleton`, `Ordinal.mvVeblen_pair`, `Ordinal.mvVeblen_cons_zero`,
  `Ordinal.mvVeblen_append_zero`, `Ordinal.mvVeblen_one_zero_apply`,
  `Ordinal.mvVeblen_one_zero_zero`: low-arity specializations and leading-zero invariance.
-/

public section

noncomputable section

open Order Set
open scoped Ordinal

universe u

namespace Ordinal

section MultivariateVeblen

/-! ### 1. Recursive definition of `mvVeblenFam` and `mvVeblen` -/

/-- Every tuple `init : Fin n → Ordinal` with at least one nonzero entry has a largest nonzero
coordinate `k`. -/
lemma exists_last_ne_zero {n : ℕ} {init : Fin n → Ordinal.{u}} (h : ∃ i, init i ≠ 0) :
    ∃ k : Fin n, init k ≠ 0 ∧ ∀ j : Fin n, k < j → init j = 0 := by
  classical
  obtain ⟨i₀, hi₀⟩ := h
  let s : Finset (Fin n) := Finset.univ.filter fun i ↦ init i ≠ 0
  have hs : s.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩⟩
  refine ⟨s.max' hs, (Finset.mem_filter.mp (Finset.max'_mem s hs)).2, fun j hj ↦ ?_⟩
  by_contra hj₀
  exact hj.not_ge (Finset.le_max' s j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀⟩))

/-- Uniqueness of the largest nonzero coordinate of `init : Fin n → Ordinal`. -/
lemma last_ne_zero_unique {n : ℕ} {init : Fin n → Ordinal.{u}} {k₁ k₂ : Fin n}
    (h₁ : init k₁ ≠ 0) (h₁max : ∀ j, k₁ < j → init j = 0)
    (h₂ : init k₂ ≠ 0) (h₂max : ∀ j, k₂ < j → init j = 0) :
    k₁ = k₂ := by
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · exact absurd (h₁max k₂ hlt) h₂
  · rfl
  · exact absurd (h₂max k₁ hgt) h₁

/-- Decreasing `init k` to `x < init k` while updating coordinate `k + 1` to any `γ` strictly
decreases `init` in the lexicographic order on `Fin n → Ordinal`. -/
lemma toLex_update_update_lt {n : ℕ} (init : Fin n → Ordinal.{u}) (k : Fin n)
    (hk : k.val + 1 < n) {x : Ordinal.{u}} (hx : x < init k) (γ : Ordinal.{u}) :
    toLex (Function.update (Function.update init k x) ⟨k.val + 1, hk⟩ γ) < toLex init := by
  refine ⟨k, fun j hj ↦ ?_, ?_⟩
  · have hjk1 : j ≠ ⟨k.val + 1, hk⟩ := fun hEq ↦ by
      have : j.val = k.val + 1 := congrArg Fin.val hEq
      omega
    simp [Function.update_of_ne hjk1, Function.update_of_ne hj.ne]
  · have hkk1 : k ≠ ⟨k.val + 1, hk⟩ := fun hEq ↦ by
      have : k.val = k.val + 1 := congrArg Fin.val hEq
      omega
    simp [Function.update_of_ne hkk1, hx]

/-- The normal function family `Ordinal.mvVeblenFam init : Ordinal → Ordinal` associated to a
prefix tuple `init : Fin n → Ordinal`, defined by well-founded recursion on `Lex (Fin n → Ordinal)`:
- If `init` is identically `0`, `mvVeblenFam init = (ω ^ ·)`.
- Otherwise, let `k : Fin n` be the largest coordinate with `init k ≠ 0`.
  - If `k` is the last coordinate of `Fin n` (`¬ (k.val + 1 < n)`), `mvVeblenFam init` enumerates
    the common fixed points of `mvVeblenFam (Function.update init k α')` over `α' < init k`.
  - If `k.val + 1 < n`, `mvVeblenFam init` enumerates the common fixed points of
    `γ ↦ mvVeblenFam (Function.update (Function.update init k α') ⟨k.val + 1, hk⟩ γ) 0` over
    `α' < init k`. -/
@[pp_nodot]
noncomputable def mvVeblenFam {n : ℕ} (init : Fin n → Ordinal.{u}) :
    Ordinal.{u} → Ordinal.{u} :=
  WellFounded.fix (wellFounded_lt (α := Lex (Fin n → Ordinal.{u})))
    (fun q rec ↦
      let u : Fin n → Ordinal.{u} := ofLex q
      if h : ∃ i : Fin n, u i ≠ 0 then
        let k : Fin n := Classical.choose (exists_last_ne_zero h)
        if hk : k.val + 1 < n then
          derivFamily fun x : Set.Iio (u k) ↦ fun γ ↦
            rec (toLex (Function.update (Function.update u k x.1) ⟨k.val + 1, hk⟩ γ))
              (toLex_update_update_lt u k hk x.2 γ) 0
        else
          derivFamily fun x : Set.Iio (u k) ↦
            rec (toLex (Function.update u k x.1))
              (Pi.toLex_update_lt_self_iff.mpr (show x.1 < u k from x.2))
      else
        fun β ↦ ω ^ β)
    (toLex init)

/-- Recursive unfolding identity for `Ordinal.mvVeblenFam`. -/
theorem mvVeblenFam_def {n : ℕ} (init : Fin n → Ordinal.{u}) :
    mvVeblenFam init =
      if h : ∃ i : Fin n, init i ≠ 0 then
        let k : Fin n := Classical.choose (exists_last_ne_zero h)
        if hk : k.val + 1 < n then
          derivFamily fun x : Set.Iio (init k) ↦ fun γ ↦
            mvVeblenFam (Function.update (Function.update init k x.1) ⟨k.val + 1, hk⟩ γ) 0
        else
          derivFamily fun x : Set.Iio (init k) ↦
            mvVeblenFam (Function.update init k x.1)
      else
        fun β ↦ ω ^ β := by
  change WellFounded.fix _ _ (toLex init) = _
  rw [WellFounded.fix_eq]
  rfl

/-- The finite-arity (multivariate) Veblen function `Ordinal.mvVeblen v` on an `n`-tuple
`v : Fin n → Ordinal`:
- For `n = 0`, `mvVeblen v = 1` (`= ω ^ 0`).
- For `n = m + 1`, `mvVeblen v = mvVeblenFam (Fin.init v) (v (Fin.last m))`. -/
@[pp_nodot]
noncomputable def mvVeblen : {n : ℕ} → (Fin n → Ordinal.{u}) → Ordinal.{u}
  | 0, _ => 1
  | _ + 1, v => mvVeblenFam (Fin.init v) (v (Fin.last _))

/-- Definitional unfolding of `Ordinal.mvVeblen` on `(m + 1)`-tuples. -/
theorem mvVeblen_def {m : ℕ} (v : Fin (m + 1) → Ordinal.{u}) :
    mvVeblen v = mvVeblenFam (Fin.init v) (v (Fin.last m)) := by
  rfl

/-- On the empty `0`-tuple, `Ordinal.mvVeblen` evaluates to `1`. -/
@[simp, grind =]
theorem mvVeblen_fin_zero (v : Fin 0 → Ordinal.{u}) : mvVeblen v = 1 := by
  rfl

/-- Compatibility between `Ordinal.mvVeblen` on `Fin.snoc` and `Ordinal.mvVeblenFam`. -/
@[simp, grind =]
theorem mvVeblen_snoc {n : ℕ} (init : Fin n → Ordinal.{u}) (β : Ordinal.{u}) :
    mvVeblen (Fin.snoc (α := fun _ ↦ Ordinal.{u}) init β) = mvVeblenFam init β := by
  simp [mvVeblen]

/-! ### 2. Normality, fixed-point derivative laws, and $\omega$-power values -/

/-- When all entries of `init` are zero, `mvVeblenFam init` is base-`ω` exponentiation. -/
theorem mvVeblenFam_of_forall_eq_zero {n : ℕ} {init : Fin n → Ordinal.{u}}
    (h : ∀ i : Fin n, init i = 0) :
    mvVeblenFam init = fun β ↦ ω ^ β := by
  have hnot : ¬ ∃ i : Fin n, init i ≠ 0 := by
    rintro ⟨i, hi⟩
    exact hi (h i)
  rw [mvVeblenFam_def, dite_eq_right_iff]
  exact fun h' ↦ absurd h' hnot

/-- At the zero prefix `0 : Fin n → Ordinal`, `mvVeblenFam 0` is `(ω ^ ·)`. -/
@[simp, grind =]
theorem mvVeblenFam_zero {n : ℕ} :
    mvVeblenFam (0 : Fin n → Ordinal.{u}) = fun β ↦ ω ^ β :=
  mvVeblenFam_of_forall_eq_zero fun _ ↦ rfl

/-- On the zero `n`-tuple `0 : Fin n → Ordinal`, `mvVeblen 0 = 1`. -/
@[simp, grind =]
theorem mvVeblen_zero_tuple {n : ℕ} : mvVeblen (0 : Fin n → Ordinal.{u}) = 1 := by
  cases n with
  | zero => exact mvVeblen_fin_zero 0
  | succ m =>
    have hz : ∀ i : Fin m, Fin.init (0 : Fin (m + 1) → Ordinal.{u}) i = 0 := fun _ ↦ rfl
    rw [mvVeblen_def, mvVeblenFam_of_forall_eq_zero hz]
    simp only [Pi.zero_apply, opow_zero]

/-- Unfolding of `mvVeblenFam` when the largest nonzero coordinate `k` satisfies `k.val + 1 < n`. -/
theorem mvVeblenFam_of_lt_ne_zero {n : ℕ} (init : Fin n → Ordinal.{u}) (k : Fin n)
    (hk₀ : init k ≠ 0) (hkmax : ∀ j : Fin n, k < j → init j = 0) (hk : k.val + 1 < n) :
    mvVeblenFam init =
      derivFamily fun x : Set.Iio (init k) ↦ fun γ ↦
        mvVeblenFam (Function.update (Function.update init k x.1) ⟨k.val + 1, hk⟩ γ) 0 := by
  have hex : ∃ i : Fin n, init i ≠ 0 := ⟨k, hk₀⟩
  have hchoose := Classical.choose_spec (exists_last_ne_zero hex)
  have hk_eq : Classical.choose (exists_last_ne_zero hex) = k :=
    last_ne_zero_unique hchoose.1 hchoose.2 hk₀ hkmax
  rw [mvVeblenFam_def, dite_eq_left_of_eq_true (eq_true hex)]
  dsimp only
  have hfn : ∀ (k₁ k₂ : Fin n) (hk₁ : k₁.val + 1 < n) (hk₂ : k₂.val + 1 < n), k₁ = k₂ →
      (if hk' : k₁.val + 1 < n then
        derivFamily fun x : Set.Iio (init k₁) ↦ fun γ ↦
          mvVeblenFam (Function.update (Function.update init k₁ x.1) ⟨k₁.val + 1, hk'⟩ γ) 0
      else
        derivFamily fun x : Set.Iio (init k₁) ↦
          mvVeblenFam (Function.update init k₁ x.1)) =
      derivFamily fun x : Set.Iio (init k₂) ↦ fun γ ↦
        mvVeblenFam (Function.update (Function.update init k₂ x.1) ⟨k₂.val + 1, hk₂⟩ γ) 0 := by
    rintro k₁ k₂ hk₁ hk₂ rfl
    exact dite_eq_left_of_eq_true (eq_true hk₁)
  exact hfn _ k (hk_eq ▸ hk) hk hk_eq

/-- Unfolding of `mvVeblenFam` when the largest nonzero coordinate `k` is the final coordinate
(`¬ (k.val + 1 < n)`). -/
theorem mvVeblenFam_of_isMax_ne_zero {n : ℕ} (init : Fin n → Ordinal.{u}) (k : Fin n)
    (hk₀ : init k ≠ 0) (hkmax : ∀ j : Fin n, k < j → init j = 0) (hk : ¬ (k.val + 1 < n)) :
    mvVeblenFam init =
      derivFamily fun x : Set.Iio (init k) ↦ mvVeblenFam (Function.update init k x.1) := by
  have hex : ∃ i : Fin n, init i ≠ 0 := ⟨k, hk₀⟩
  have hchoose := Classical.choose_spec (exists_last_ne_zero hex)
  have hk_eq : Classical.choose (exists_last_ne_zero hex) = k :=
    last_ne_zero_unique hchoose.1 hchoose.2 hk₀ hkmax
  rw [mvVeblenFam_def, dite_eq_left_of_eq_true (eq_true hex)]
  dsimp only
  have hfn : ∀ (k₁ k₂ : Fin n) (hk₁ : ¬ (k₁.val + 1 < n)) (hk₂ : ¬ (k₂.val + 1 < n)), k₁ = k₂ →
      (if hk' : k₁.val + 1 < n then
        derivFamily fun x : Set.Iio (init k₁) ↦ fun γ ↦
          mvVeblenFam (Function.update (Function.update init k₁ x.1) ⟨k₁.val + 1, hk'⟩ γ) 0
      else
        derivFamily fun x : Set.Iio (init k₁) ↦
          mvVeblenFam (Function.update init k₁ x.1)) =
      derivFamily fun x : Set.Iio (init k₂) ↦
        mvVeblenFam (Function.update init k₂ x.1) := by
    rintro k₁ k₂ hk₁ hk₂ rfl
    exact dite_eq_right_of_eq_false (eq_false hk₁)
  exact hfn _ k (hk_eq ▸ hk) hk hk_eq

private lemma init_update_update_snoc_of_lt {n : ℕ} (init : Fin n → Ordinal.{u}) (k : Fin n)
    (hk : k.val + 1 < n) (α' γ : Ordinal.{u}) :
    Fin.init (Function.update
      (Function.update (Fin.snoc (α := fun _ ↦ Ordinal.{u}) init 0) k.castSucc α')
      k.succ γ) =
      Function.update (Function.update init k α') ⟨k.val + 1, hk⟩ γ := by
  ext i
  simp only [Fin.init]
  let k₁ : Fin n := ⟨k.val + 1, hk⟩
  have hks : k₁.castSucc = k.succ := by ext; rfl
  rcases eq_or_ne i k₁ with rfl | hi1
  · rw [hks, Function.update_self, Function.update_self]
  · have hi1' : i.castSucc ≠ k.succ := by
      rw [← hks]
      exact fun hEq ↦ hi1 (Fin.castSucc_injective n hEq)
    rw [Function.update_of_ne hi1', Function.update_of_ne hi1]
    rcases eq_or_ne i k with rfl | hi2
    · rw [Function.update_self, Function.update_self]
    · have hi2' : i.castSucc ≠ k.castSucc := fun hEq ↦ hi2 (Fin.castSucc_injective n hEq)
      rw [Function.update_of_ne hi2', Function.update_of_ne hi2, Fin.snoc_castSucc]

/-- Unified fixed-point derivative formula for `Ordinal.mvVeblenFam` in terms of
`Ordinal.mvVeblen`: whenever `k : Fin n` is the largest nonzero coordinate of `init`,
`mvVeblenFam init` is the `derivFamily` of
`γ ↦ mvVeblen (update (update (Fin.snoc init 0) k.castSucc α') k.succ γ)` over `α' < init k`. -/
theorem mvVeblenFam_eq_derivFamily {n : ℕ} (init : Fin n → Ordinal.{u}) (k : Fin n)
    (hk₀ : init k ≠ 0) (hkmax : ∀ j : Fin n, k < j → init j = 0) :
    mvVeblenFam init = derivFamily fun x : Set.Iio (init k) ↦ fun γ ↦
      mvVeblen (Function.update
        (Function.update (Fin.snoc (α := fun _ ↦ Ordinal.{u}) init 0) k.castSucc x.1)
        k.succ γ) := by
  by_cases hk : k.val + 1 < n
  · rw [mvVeblenFam_of_lt_ne_zero init k hk₀ hkmax hk]
    congr 1; ext x γ
    rw [mvVeblen_def]
    have hlast : (Function.update
        (Function.update (Fin.snoc (α := fun _ ↦ Ordinal.{u}) init 0) k.castSucc x.1)
        k.succ γ) (Fin.last n) = 0 := by
      have h1 : Fin.last n ≠ k.succ := by
        intro hEq; have := congrArg Fin.val hEq; simp at this; omega
      have h2 : Fin.last n ≠ k.castSucc := Fin.ne_of_gt (Fin.castSucc_lt_last k)
      simp [Function.update_of_ne h1, Function.update_of_ne h2]
    rw [hlast, init_update_update_snoc_of_lt init k hk x.1 γ]
  · rw [mvVeblenFam_of_isMax_ne_zero init k hk₀ hkmax hk]
    congr 1; ext x γ
    rw [mvVeblen_def]
    have hklast : k.succ = Fin.last n := by ext; simp; omega
    rw [hklast]
    have hlast : (Function.update
        (Function.update (Fin.snoc (α := fun _ ↦ Ordinal.{u}) init 0) k.castSucc x.1)
        (Fin.last n) γ) (Fin.last n) = γ := by
      simp
    have hinit : Fin.init (Function.update
        (Function.update (Fin.snoc (α := fun _ ↦ Ordinal.{u}) init 0) k.castSucc x.1)
        (Fin.last n) γ) =
        Function.update init k x.1 := by
      ext i
      simp only [Fin.init]
      have hne : i.castSucc ≠ Fin.last n := Fin.ne_of_lt (Fin.castSucc_lt_last i)
      rw [Function.update_of_ne hne]
      rcases eq_or_ne i k with rfl | hik
      · rw [Function.update_self, Function.update_self]
      · have hik' : i.castSucc ≠ k.castSucc := fun hEq ↦ hik (Fin.castSucc_injective n hEq)
        rw [Function.update_of_ne hik', Function.update_of_ne hik, Fin.snoc_castSucc]
    rw [hlast, hinit]

/-- For every prefix tuple `init : Fin n → Ordinal`, `mvVeblenFam init` is a normal ordinal
function. -/
theorem isNormal_mvVeblenFam {n : ℕ} (init : Fin n → Ordinal.{u}) :
    IsNormal (mvVeblenFam init) := by
  rw [mvVeblenFam_def]
  split_ifs with h
  · dsimp only
    split_ifs with hk
    · exact isNormal_derivFamily _
    · exact isNormal_derivFamily _
  · exact isNormal_opow one_lt_omega0

/-- Strict monotonicity of `mvVeblenFam init` in its argument. -/
theorem strictMono_mvVeblenFam {n : ℕ} (init : Fin n → Ordinal.{u}) :
    StrictMono (mvVeblenFam init) :=
  (isNormal_mvVeblenFam init).strictMono

/-- Monotonicity of `mvVeblenFam init` in its argument. -/
theorem monotone_mvVeblenFam {n : ℕ} (init : Fin n → Ordinal.{u}) :
    Monotone (mvVeblenFam init) :=
  (isNormal_mvVeblenFam init).monotone

/-- Strict inequality invariance for `mvVeblenFam init`. -/
@[simp, grind =]
theorem mvVeblenFam_lt_mvVeblenFam_iff {n : ℕ} {init : Fin n → Ordinal.{u}}
    {a b : Ordinal.{u}} :
    mvVeblenFam init a < mvVeblenFam init b ↔ a < b :=
  (strictMono_mvVeblenFam init).lt_iff_lt

/-- Weak inequality invariance for `mvVeblenFam init`. -/
@[simp, grind =]
theorem mvVeblenFam_le_mvVeblenFam_iff {n : ℕ} {init : Fin n → Ordinal.{u}}
    {a b : Ordinal.{u}} :
    mvVeblenFam init a ≤ mvVeblenFam init b ↔ a ≤ b :=
  (strictMono_mvVeblenFam init).le_iff_le

/-- Injectivity equivalence for `mvVeblenFam init`. -/
@[simp, grind =]
theorem mvVeblenFam_inj {n : ℕ} {init : Fin n → Ordinal.{u}} {a b : Ordinal.{u}} :
    mvVeblenFam init a = mvVeblenFam init b ↔ a = b :=
  (strictMono_mvVeblenFam init).injective.eq_iff

/-- Lower bound `β ≤ mvVeblenFam init β`. -/
theorem right_le_mvVeblenFam {n : ℕ} (init : Fin n → Ordinal.{u}) (β : Ordinal.{u}) :
    β ≤ mvVeblenFam init β :=
  (strictMono_mvVeblenFam init).id_le β

/-- Every value `mvVeblenFam init β` is strictly positive. -/
theorem mvVeblenFam_pos {n : ℕ} (init : Fin n → Ordinal.{u}) (β : Ordinal.{u}) :
    0 < mvVeblenFam init β := by
  suffices ∀ q : Lex (Fin n → Ordinal.{u}), ∀ b : Ordinal.{u}, 0 < mvVeblenFam (ofLex q) b from
    this (toLex init) β
  intro q
  induction q using WellFoundedLT.induction with
  | ind q ih =>
    intro b
    let u := ofLex q
    by_cases h : ∃ i : Fin n, u i ≠ 0
    · obtain ⟨k, hk₀, hkmax⟩ := exists_last_ne_zero h
      let i₀ : Set.Iio (u k) := ⟨0, pos_iff_ne_zero.mpr hk₀⟩
      by_cases hk : k.val + 1 < n
      · rw [mvVeblenFam_of_lt_ne_zero u k hk₀ hkmax hk]
        have hpos : 0 < mvVeblenFam
            (Function.update (Function.update u k 0) ⟨k.val + 1, hk⟩ 0) 0 :=
          ih (toLex _) (toLex_update_update_lt u k hk i₀.2 0) 0
        exact hpos.trans_le <|
          (foldr_le_nfpFamily _ 0 [i₀]).trans <|
            derivFamily_zero _ ▸ (isNormal_derivFamily _).monotone (zero_le : 0 ≤ b)
      · rw [mvVeblenFam_of_isMax_ne_zero u k hk₀ hkmax hk]
        have hpos : 0 < mvVeblenFam (Function.update u k 0) 0 :=
          ih (toLex _) (Pi.toLex_update_lt_self_iff.mpr i₀.2) 0
        exact hpos.trans_le <|
          (foldr_le_nfpFamily _ 0 [i₀]).trans <|
            derivFamily_zero _ ▸ (isNormal_derivFamily _).monotone (zero_le : 0 ≤ b)
    · push Not at h
      rw [mvVeblenFam_of_forall_eq_zero h]
      exact opow_pos b omega0_pos

/-- Every value `mvVeblen v` is strictly positive. -/
@[simp]
theorem mvVeblen_pos {n : ℕ} (v : Fin n → Ordinal.{u}) : 0 < mvVeblen v := by
  cases n with
  | zero => exact zero_lt_one
  | succ m => exact mvVeblenFam_pos (Fin.init v) (v (Fin.last m))

/-- Every value `mvVeblen v` is nonzero. -/
theorem mvVeblen_ne_zero {n : ℕ} (v : Fin n → Ordinal.{u}) : mvVeblen v ≠ 0 :=
  (mvVeblen_pos v).ne'

/-- When `p : Fin n → Ordinal` vanishes on all coordinates `≥ m`, the slice
`γ ↦ mvVeblenFam (Function.update p m γ) 0` is a normal ordinal function. -/
theorem isNormal_mvVeblenFam_update_zero {n : ℕ} (p : Fin n → Ordinal.{u}) (m : Fin n)
    (hp : ∀ j : Fin n, m ≤ j → p j = 0) :
    IsNormal (fun γ ↦ mvVeblenFam (Function.update p m γ) 0) := by
  suffices ∀ d : ℕ, ∀ (m : Fin n) (p : Fin n → Ordinal.{u}),
      n - 1 - m.val = d → (∀ j : Fin n, m ≤ j → p j = 0) →
      IsNormal (fun γ ↦ mvVeblenFam (Function.update p m γ) 0) from
    this (n - 1 - m.val) m p rfl hp
  intro d
  induction d with
  | zero =>
    intro m p hd hp
    have hm : ¬ (m.val + 1 < n) := by omega
    have hunf : ∀ γ : Ordinal.{u}, γ ≠ 0 →
        mvVeblenFam (Function.update p m γ) =
          derivFamily fun x : Set.Iio γ ↦ mvVeblenFam (Function.update p m x.1) := by
      have haux : ∀ (q : Fin n → Ordinal.{u}) (γ : Ordinal.{u}),
          q = Function.update p m γ → q m = γ → γ ≠ 0 →
          mvVeblenFam q =
            derivFamily fun x : Set.Iio γ ↦ mvVeblenFam (Function.update p m x.1) := by
        rintro q _ hq rfl hγ
        have hmax : ∀ j : Fin n, m < j → q j = 0 := fun j hj ↦ by
          rw [hq, Function.update_of_ne hj.ne', hp j hj.le]
        have hqp : ∀ z : Ordinal.{u}, Function.update q m z = Function.update p m z :=
          fun z ↦ by rw [hq, Function.update_idem]
        rw [mvVeblenFam_of_isMax_ne_zero q m hγ hmax hm]
        congr 1; funext x
        rw [hqp x.1]
      exact fun γ hγ ↦ haux _ γ rfl (Function.update_self m γ p) hγ
    have hsm : StrictMono (fun γ ↦ mvVeblenFam (Function.update p m γ) 0) := by
      intro γ₁ γ₂ hlt
      have hγ₂ : γ₂ ≠ 0 := (bot_le.trans_lt hlt).ne'
      have hfp : mvVeblenFam (Function.update p m γ₁)
          (mvVeblenFam (Function.update p m γ₂) 0) =
          mvVeblenFam (Function.update p m γ₂) 0 := by
        rw [hunf γ₂ hγ₂]
        exact derivFamily_fp (f := fun x : Set.Iio γ₂ ↦ mvVeblenFam (Function.update p m x.1))
          (i := ⟨γ₁, hlt⟩) (isNormal_mvVeblenFam _) 0
      change mvVeblenFam (Function.update p m γ₁) 0 < mvVeblenFam (Function.update p m γ₂) 0
      rw [← hfp]
      exact mvVeblenFam_lt_mvVeblenFam_iff.mpr (mvVeblenFam_pos _ 0)
    rw [isNormal_iff]
    refine ⟨hsm, fun o ho a IH ↦ ?_⟩
    rw [hunf o ho.ne_bot, derivFamily_zero]
    apply nfpFamily_le fun l ↦ ?_
    suffices ∃ b < o, List.foldr
        (fun x : Set.Iio o ↦ mvVeblenFam (Function.update p m x.1)) 0 l ≤
        mvVeblenFam (Function.update p m b) 0 by
      obtain ⟨b, hb, hb'⟩ := this
      exact hb'.trans (IH b hb)
    induction l with
    | nil => exact ⟨0, ho.bot_lt, bot_le⟩
    | cons x l ihl =>
      obtain ⟨b, hb, hb'⟩ := ihl
      let c := Order.succ (max x.1 b)
      have hc : c < o := ho.succ_lt (max_lt x.2 hb)
      have hxc : x.1 < c := (le_max_left x.1 b).trans_lt (lt_succ _)
      have hbc : b ≤ c := (le_max_right x.1 b).trans (le_succ _)
      have hc0 : c ≠ 0 := (bot_le.trans_lt hxc).ne'
      have hfp : mvVeblenFam (Function.update p m x.1)
          (mvVeblenFam (Function.update p m c) 0) =
          mvVeblenFam (Function.update p m c) 0 := by
        rw [hunf c hc0]
        exact derivFamily_fp (f := fun y : Set.Iio c ↦ mvVeblenFam (Function.update p m y.1))
          (i := ⟨x.1, hxc⟩) (isNormal_mvVeblenFam _) 0
      refine ⟨c, hc, ?_⟩
      calc mvVeblenFam (Function.update p m x.1) (List.foldr _ 0 l)
          ≤ mvVeblenFam (Function.update p m x.1) (mvVeblenFam (Function.update p m b) 0) :=
            (monotone_mvVeblenFam _) hb'
        _ ≤ mvVeblenFam (Function.update p m x.1) (mvVeblenFam (Function.update p m c) 0) :=
            (monotone_mvVeblenFam _) (hsm.monotone hbc)
        _ = mvVeblenFam (Function.update p m c) 0 := hfp
  | succ d ih =>
    intro m p hd hp
    have hm : m.val + 1 < n := by omega
    let m' : Fin n := ⟨m.val + 1, hm⟩
    have hd' : n - 1 - m'.val = d := by simp [m']; omega
    have hF_norm : ∀ γ' : Ordinal.{u},
        IsNormal (fun δ ↦ mvVeblenFam (Function.update (Function.update p m γ') m' δ) 0) := by
      intro γ'
      refine ih m' (Function.update p m γ') hd' fun j hj ↦ ?_
      have hjm : j ≠ m := fun hEq ↦ by
        have hle : m'.val ≤ m.val := by rw [← hEq]; exact hj
        simp [m'] at hle
      rw [Function.update_of_ne hjm]
      exact hp j ((Fin.lt_def.mpr (Nat.lt_succ_self m.val)).le.trans hj)
    have hunf : ∀ γ : Ordinal.{u}, γ ≠ 0 →
        mvVeblenFam (Function.update p m γ) =
          derivFamily fun x : Set.Iio γ ↦ fun δ ↦
            mvVeblenFam (Function.update (Function.update p m x.1) m' δ) 0 := by
      have haux : ∀ (q : Fin n → Ordinal.{u}) (γ : Ordinal.{u}),
          q = Function.update p m γ → q m = γ → γ ≠ 0 →
          mvVeblenFam q =
            derivFamily fun x : Set.Iio γ ↦ fun δ ↦
              mvVeblenFam (Function.update (Function.update p m x.1) m' δ) 0 := by
        rintro q _ hq rfl hγ
        have hmax : ∀ j : Fin n, m < j → q j = 0 := fun j hj ↦ by
          rw [hq, Function.update_of_ne hj.ne', hp j hj.le]
        have hqp : ∀ z : Ordinal.{u}, Function.update q m z = Function.update p m z :=
          fun z ↦ by rw [hq, Function.update_idem]
        rw [mvVeblenFam_of_lt_ne_zero q m hγ hmax hm]
        congr 1; funext x δ
        rw [hqp x.1]
      exact fun γ hγ ↦ haux _ γ rfl (Function.update_self m γ p) hγ
    have hsm : StrictMono (fun γ ↦ mvVeblenFam (Function.update p m γ) 0) := by
      intro γ₁ γ₂ hlt
      have hγ₂ : γ₂ ≠ 0 := (bot_le.trans_lt hlt).ne'
      have hfp : mvVeblenFam (Function.update (Function.update p m γ₁) m'
          (mvVeblenFam (Function.update p m γ₂) 0)) 0 =
          mvVeblenFam (Function.update p m γ₂) 0 := by
        rw [hunf γ₂ hγ₂]
        exact derivFamily_fp
          (f := fun x : Set.Iio γ₂ ↦ fun δ ↦
            mvVeblenFam (Function.update (Function.update p m x.1) m' δ) 0)
          (i := ⟨γ₁, hlt⟩) (hF_norm γ₁) 0
      have hupd0 : Function.update (Function.update p m γ₁) m' 0 = Function.update p m γ₁ := by
        ext j
        by_cases hjm' : j = m'
        · subst hjm'
          have hmm' : m' ≠ m := by intro hEq; have := congrArg Fin.val hEq; simp [m'] at this
          simp [Function.update_of_ne hmm', hp m' (Fin.lt_def.mpr (Nat.lt_succ_self m.val)).le]
        · simp [Function.update_of_ne hjm']
      change mvVeblenFam (Function.update p m γ₁) 0 < mvVeblenFam (Function.update p m γ₂) 0
      rw [← hupd0, ← hfp]
      exact (hF_norm γ₁).strictMono (mvVeblenFam_pos _ 0)
    rw [isNormal_iff]
    refine ⟨hsm, fun o ho a IH ↦ ?_⟩
    rw [hunf o ho.ne_bot, derivFamily_zero]
    apply nfpFamily_le fun l ↦ ?_
    suffices ∃ b < o, List.foldr
        (fun x : Set.Iio o ↦ fun δ ↦
          mvVeblenFam (Function.update (Function.update p m x.1) m' δ) 0) 0 l ≤
        mvVeblenFam (Function.update p m b) 0 by
      obtain ⟨b, hb, hb'⟩ := this
      exact hb'.trans (IH b hb)
    induction l with
    | nil => exact ⟨0, ho.bot_lt, bot_le⟩
    | cons x l ihl =>
      obtain ⟨b, hb, hb'⟩ := ihl
      let c := Order.succ (max x.1 b)
      have hc : c < o := ho.succ_lt (max_lt x.2 hb)
      have hxc : x.1 < c := (le_max_left x.1 b).trans_lt (lt_succ _)
      have hbc : b ≤ c := (le_max_right x.1 b).trans (le_succ _)
      have hc0 : c ≠ 0 := (bot_le.trans_lt hxc).ne'
      have hfp : mvVeblenFam (Function.update (Function.update p m x.1) m'
          (mvVeblenFam (Function.update p m c) 0)) 0 =
          mvVeblenFam (Function.update p m c) 0 := by
        rw [hunf c hc0]
        exact derivFamily_fp
          (f := fun y : Set.Iio c ↦ fun δ ↦
            mvVeblenFam (Function.update (Function.update p m y.1) m' δ) 0)
          (i := ⟨x.1, hxc⟩) (hF_norm x.1) 0
      refine ⟨c, hc, ?_⟩
      calc mvVeblenFam (Function.update (Function.update p m x.1) m' (List.foldr _ 0 l)) 0
          ≤ mvVeblenFam (Function.update (Function.update p m x.1) m'
              (mvVeblenFam (Function.update p m b) 0)) 0 :=
            (hF_norm x.1).monotone hb'
        _ ≤ mvVeblenFam (Function.update (Function.update p m x.1) m'
              (mvVeblenFam (Function.update p m c) 0)) 0 :=
            (hF_norm x.1).monotone (hsm.monotone hbc)
        _ = mvVeblenFam (Function.update p m c) 0 := hfp

/-- Normality of each branch function in the unified `derivFamily` representation of
`mvVeblenFam init`. -/
lemma isNormal_mvVeblen_branch {n : ℕ} (init : Fin n → Ordinal.{u}) (k : Fin n)
    (hkmax : ∀ j : Fin n, k < j → init j = 0) (α' : Ordinal.{u}) :
    IsNormal (fun γ ↦ mvVeblen (Function.update
      (Function.update (Fin.snoc (α := fun _ ↦ Ordinal.{u}) init 0) k.castSucc α')
      k.succ γ)) := by
  by_cases hk : k.val + 1 < n
  · have hEq : (fun γ ↦ mvVeblen (Function.update
        (Function.update (Fin.snoc (α := fun _ ↦ Ordinal.{u}) init 0) k.castSucc α')
        k.succ γ)) =
        (fun γ ↦ mvVeblenFam
          (Function.update (Function.update init k α') ⟨k.val + 1, hk⟩ γ) 0) := by
      ext γ
      rw [mvVeblen_def]
      have hlast : (Function.update
          (Function.update (Fin.snoc (α := fun _ ↦ Ordinal.{u}) init 0) k.castSucc α')
          k.succ γ) (Fin.last n) = 0 := by
        have h1 : Fin.last n ≠ k.succ := by
          intro hEq'; have := congrArg Fin.val hEq'; simp at this; omega
        have h2 : Fin.last n ≠ k.castSucc := Fin.ne_of_gt (Fin.castSucc_lt_last k)
        simp [Function.update_of_ne h1, Function.update_of_ne h2]
      rw [hlast, init_update_update_snoc_of_lt init k hk α' γ]
    rw [hEq]
    refine isNormal_mvVeblenFam_update_zero (Function.update init k α') ⟨k.val + 1, hk⟩
      fun j hj ↦ ?_
    have hjk : k < j := Fin.lt_def.mpr (Nat.lt_of_succ_le hj)
    rw [Function.update_of_ne hjk.ne', hkmax j hjk]
  · have hEq : (fun γ ↦ mvVeblen (Function.update
        (Function.update (Fin.snoc (α := fun _ ↦ Ordinal.{u}) init 0) k.castSucc α')
        k.succ γ)) =
        mvVeblenFam (Function.update init k α') := by
      ext γ
      rw [mvVeblen_def]
      have hklast : k.succ = Fin.last n := by ext; simp; omega
      rw [hklast]
      have hinit : Fin.init (Function.update
          (Function.update (Fin.snoc (α := fun _ ↦ Ordinal.{u}) init 0) k.castSucc α')
          (Fin.last n) γ) =
          Function.update init k α' := by
        ext i
        simp only [Fin.init]
        have hne : i.castSucc ≠ Fin.last n := Fin.ne_of_lt (Fin.castSucc_lt_last i)
        rw [Function.update_of_ne hne]
        rcases eq_or_ne i k with rfl | hik
        · rw [Function.update_self, Function.update_self]
        · have hik' : i.castSucc ≠ k.castSucc := fun hEq' ↦ hik (Fin.castSucc_injective n hEq')
          rw [Function.update_of_ne hik', Function.update_of_ne hik, Fin.snoc_castSucc]
      simp [hinit]
    rw [hEq]
    exact isNormal_mvVeblenFam _

/-- Range characterization of `mvVeblenFam init` when `k` is the largest nonzero coordinate of
`init`: an ordinal `a` belongs to `Set.range (mvVeblenFam init)` if and only if `a` is a common
fixed point of `γ ↦ mvVeblen (update (update (Fin.snoc init 0) k.castSucc b) k.succ γ)` for all
`b < init k`. -/
theorem mem_range_mvVeblenFam {n : ℕ} (init : Fin n → Ordinal.{u}) (k : Fin n)
    (hk₀ : init k ≠ 0) (hkmax : ∀ j : Fin n, k < j → init j = 0) {a : Ordinal.{u}} :
    a ∈ Set.range (mvVeblenFam init) ↔
      ∀ b < init k,
        mvVeblen (Function.update
          (Function.update (Fin.snoc (α := fun _ ↦ Ordinal.{u}) init 0) k.castSucc b)
          k.succ a) = a := by
  rw [mvVeblenFam_eq_derivFamily init k hk₀ hkmax]
  exact (mem_range_derivFamily (f := fun x : Set.Iio (init k) ↦ fun γ ↦
      mvVeblen (Function.update
        (Function.update (Fin.snoc (α := fun _ ↦ Ordinal.{u}) init 0) k.castSucc x.1)
        k.succ γ))
    (fun x ↦ isNormal_mvVeblen_branch init k hkmax x.1)).trans Subtype.forall

/-- Fixed-point invariance for values of `mvVeblenFam init` at the largest nonzero coordinate `k`
of `init`. -/
theorem mvVeblen_branch_mvVeblenFam_eq {n : ℕ} (init : Fin n → Ordinal.{u}) (k : Fin n)
    (hk₀ : init k ≠ 0) (hkmax : ∀ j : Fin n, k < j → init j = 0)
    {b : Ordinal.{u}} (hb : b < init k) (β : Ordinal.{u}) :
    mvVeblen (Function.update
      (Function.update (Fin.snoc (α := fun _ ↦ Ordinal.{u}) init 0) k.castSucc b)
      k.succ (mvVeblenFam init β)) =
      mvVeblenFam init β :=
  (mem_range_mvVeblenFam init k hk₀ hkmax).mp ⟨β, rfl⟩ b hb

/-- Derivative law at the last prefix entry: incrementing the final coordinate of
`init : Fin (m + 1) → Ordinal` by `1` corresponds to taking `Ordinal.deriv` of
`mvVeblenFam init`. -/
theorem mvVeblenFam_update_last_add_one {m : ℕ} (init : Fin (m + 1) → Ordinal.{u}) :
    mvVeblenFam (Function.update init (Fin.last m) (init (Fin.last m) + 1)) =
      deriv (mvVeblenFam init) := by
  let l := Fin.last m
  let init' := Function.update init l (init l + 1)
  have hl₀ : init' l ≠ 0 := by simp [init', l]
  have hlmax : ∀ j : Fin (m + 1), l < j → init' j = 0 := fun j hj ↦
    absurd (hj.trans_le (Fin.le_last j)) (lt_irrefl l)
  have hnot : ¬ (l.val + 1 < m + 1) := by simp [l]
  rw [mvVeblenFam_of_isMax_ne_zero init' l hl₀ hlmax hnot,
    deriv_eq_enumOrd (isNormal_mvVeblenFam init),
    derivFamily_eq_enumOrd (fun x ↦ isNormal_mvVeblenFam _)]
  congr 1
  ext a
  simp only [Set.mem_iInter, Function.mem_fixedPoints_iff]
  constructor
  · intro ha
    have hmem := ha ⟨init l, by simp [init', l]⟩
    simpa [init', l] using hmem
  · intro ha ⟨b, hb⟩
    have hlt : b < init l + 1 := by simpa [init', l] using hb
    rw [← succ_eq_add_one, lt_succ_iff] at hlt
    rcases hlt.eq_or_lt with rfl | hblt
    · simpa [init', l] using ha
    · have hlmax0 : ∀ j : Fin (m + 1), l < j → init j = 0 := fun j hj ↦
        absurd (hj.trans_le (Fin.le_last j)) (lt_irrefl l)
      have hrange : a ∈ Set.range (mvVeblenFam init) := by
        rw [← ha]
        exact ⟨a, rfl⟩
      have hfp := (mem_range_mvVeblenFam init l (bot_le.trans_lt hblt).ne' hlmax0).mp
        hrange b hblt
      have hEq : Function.update init' l b =
          Fin.init (Function.update
            (Function.update (Fin.snoc (α := fun _ ↦ Ordinal.{u}) init 0) l.castSucc b)
            l.succ a) := by
        ext i
        have hls : l.succ = Fin.last (m + 1) := by ext; simp [l]
        simp only [Fin.init]
        rw [hls]
        have hne : i.castSucc ≠ Fin.last (m + 1) := Fin.ne_of_lt (Fin.castSucc_lt_last i)
        rw [Function.update_of_ne hne]
        rcases eq_or_ne i l with rfl | hil
        · simp [init']
        · have hil' : i.castSucc ≠ l.castSucc := fun hEq' ↦ hil (Fin.castSucc_injective _ hEq')
          simp [init', Function.update_of_ne hil, Function.update_of_ne hil']
      have hlast : (Function.update
            (Function.update (Fin.snoc (α := fun _ ↦ Ordinal.{u}) init 0) l.castSucc b)
            l.succ a) (Fin.last (m + 1)) = a := by
        have hls : l.succ = Fin.last (m + 1) := by ext; simp [l]
        rw [hls, Function.update_self]
      rw [mvVeblen_def, ← hEq, hlast] at hfp
      exact hfp

/-- Whenever `init` has at least one nonzero entry, `mvVeblenFam init β` is an epsilon number,
i.e., a fixed point of `(ω ^ ·)`. -/
theorem omega0_opow_mvVeblenFam_of_ne_zero {n : ℕ} {init : Fin n → Ordinal.{u}}
    (hinit : ∃ i : Fin n, init i ≠ 0) (β : Ordinal.{u}) :
    ω ^ mvVeblenFam init β = mvVeblenFam init β := by
  suffices ∀ q : Lex (Fin n → Ordinal.{u}), (∃ i : Fin n, ofLex q i ≠ 0) →
      ∀ y : Ordinal.{u}, ω ^ mvVeblenFam (ofLex q) y = mvVeblenFam (ofLex q) y from
    this (toLex init) hinit β
  intro q
  induction q using WellFoundedLT.induction with
  | ind q ih =>
    intro hne y
    let u := ofLex q
    obtain ⟨k, hk₀, hkmax⟩ := exists_last_ne_zero hne
    have hpos : 0 < u k := pos_iff_ne_zero.mpr hk₀
    by_cases hk : k.val + 1 < n
    · have hfp : mvVeblenFam
          (Function.update (Function.update u k 0) ⟨k.val + 1, hk⟩ (mvVeblenFam u y)) 0 =
          mvVeblenFam u y := by
        rw [mvVeblenFam_of_lt_ne_zero u k hk₀ hkmax hk]
        exact derivFamily_fp
          (f := fun z : Set.Iio (u k) ↦ fun γ ↦
            mvVeblenFam (Function.update (Function.update u k z.1) ⟨k.val + 1, hk⟩ γ) 0)
          (i := ⟨0, hpos⟩) (by
            refine isNormal_mvVeblenFam_update_zero _ ⟨k.val + 1, hk⟩ fun j hj ↦ ?_
            have hjk : k < j := Fin.lt_def.mpr (Nat.lt_of_succ_le hj)
            exact (Function.update_of_ne hjk.ne' 0 u).trans (hkmax j hjk))
          y
      let u' := Function.update (Function.update u k 0) ⟨k.val + 1, hk⟩ (mvVeblenFam u y)
      have hu' : ∃ i : Fin n, u' i ≠ 0 :=
        ⟨⟨k.val + 1, hk⟩, by simp [u', (mvVeblenFam_pos u y).ne']⟩
      have hih := ih (toLex u') (toLex_update_update_lt u k hk hpos (mvVeblenFam u y)) hu' 0
      change ω ^ mvVeblenFam u' 0 = mvVeblenFam u' 0 at hih
      rwa [hfp] at hih
    · have hfp : mvVeblenFam (Function.update u k 0) (mvVeblenFam u y) = mvVeblenFam u y := by
        rw [mvVeblenFam_of_isMax_ne_zero u k hk₀ hkmax hk]
        exact derivFamily_fp (f := fun z : Set.Iio (u k) ↦ mvVeblenFam (Function.update u k z.1))
          (i := ⟨0, hpos⟩) (isNormal_mvVeblenFam _) y
      let u' := Function.update u k 0
      by_cases hu' : ∃ i : Fin n, u' i ≠ 0
      · have hih := ih (toLex u') (Pi.toLex_update_lt_self_iff.mpr hpos) hu' (mvVeblenFam u y)
        change ω ^ mvVeblenFam u' (mvVeblenFam u y) = mvVeblenFam u' (mvVeblenFam u y) at hih
        rwa [hfp] at hih
      · push Not at hu'
        have hzero : mvVeblenFam u' = fun γ ↦ ω ^ γ := mvVeblenFam_of_forall_eq_zero hu'
        have hfp' := hfp
        rw [hzero] at hfp'
        exact hfp'

/-- Every fixed point of `mvVeblenFam init` is a nonzero limit ordinal (`IsSuccLimit`). -/
theorem isSuccLimit_of_mvVeblenFam_eq_self {n : ℕ} (init : Fin n → Ordinal.{u}) {x : Ordinal.{u}}
    (hx : mvVeblenFam init x = x) : IsSuccLimit x := by
  have hopow : ω ^ x = x := by
    by_cases h : ∃ i : Fin n, init i ≠ 0
    · conv_rhs => rw [← hx]
      exact (congrArg (ω ^ ·) hx).symm.trans (omega0_opow_mvVeblenFam_of_ne_zero h x)
    · push Not at h
      rwa [mvVeblenFam_of_forall_eq_zero h] at hx
  have hx2 : 2 < x := by
    have h1 : (1 : Ordinal.{u}) < x := by
      rcases eq_or_ne x 0 with rfl | hx0
      · simp at hopow
      · rcases eq_or_ne x 1 with rfl | hx1
        · have hne : (ω ^ (1 : Ordinal.{u})) ≠ 1 := by
            rw [opow_one]
            exact one_lt_omega0.ne'
          exact absurd hopow hne
        · exact lt_of_le_of_ne (one_le_iff_ne_zero.mpr hx0) hx1.symm
    have hω : ω ≤ ω ^ x :=
      (opow_one ω).symm.le.trans ((opow_le_opow_iff_right one_lt_omega0).mpr h1.le)
    rw [hopow] at hω
    exact (natCast_lt_omega0 2).trans_le hω
  exact isSuccLimit_of_isPrincipal_opow hx2 (omega0_lt_and_isPrincipal_opow_iff.mpr hopow).2

/-- Every value `mvVeblen v` is a power of `ω`. -/
theorem mvVeblen_mem_range_opow {n : ℕ} (v : Fin n → Ordinal.{u}) :
    mvVeblen v ∈ Set.range (ω ^ · : Ordinal.{u} → Ordinal.{u}) := by
  cases n with
  | zero => exact ⟨0, by simp⟩
  | succ m =>
    rw [mvVeblen_def]
    by_cases h : ∃ i : Fin m, Fin.init v i ≠ 0
    · exact ⟨mvVeblenFam (Fin.init v) (v (Fin.last m)),
        omega0_opow_mvVeblenFam_of_ne_zero h (v (Fin.last m))⟩
    · push Not at h
      rw [mvVeblenFam_of_forall_eq_zero h]
      exact ⟨v (Fin.last m), rfl⟩

/-- Every value `mvVeblen v` is additively indecomposable (`IsPrincipal (· + ·)`). -/
theorem isPrincipal_add_mvVeblen {n : ℕ} (v : Fin n → Ordinal.{u}) :
    IsPrincipal (· + ·) (mvVeblen v) := by
  obtain ⟨γ, hγ⟩ := mvVeblen_mem_range_opow v
  rw [← hγ]
  exact isPrincipal_add_omega0_opow γ

/-! ### 3. Low-arity specializations and leading-zero invariance -/

/-- Reindexing a prefix tuple along an equality of lengths preserves `mvVeblenFam`. -/
lemma mvVeblenFam_cast {n m : ℕ} (h : n = m) (init : Fin m → Ordinal.{u}) :
    mvVeblenFam (init ∘ Fin.cast h) = mvVeblenFam init := by
  subst h
  rfl

/-- Reindexing a tuple along an equality of lengths preserves `Ordinal.mvVeblen`. -/
lemma mvVeblen_cast {n m : ℕ} (h : n = m) (v : Fin m → Ordinal.{u}) :
    mvVeblen (v ∘ Fin.cast h) = mvVeblen v := by
  subst h
  rfl

/-- On `1`-tuples, `mvVeblen` evaluates to `ω ^ v 0`. -/
theorem mvVeblen_fin_one (v : Fin 1 → Ordinal.{u}) : mvVeblen v = ω ^ v 0 := by
  rw [mvVeblen_def, mvVeblenFam_of_forall_eq_zero (fun i ↦ Fin.elim0 i)]
  rfl

/-- `mvVeblen ![a] = ω ^ a`. -/
@[simp, grind =]
theorem mvVeblen_singleton (a : Ordinal.{u}) : mvVeblen ![a] = ω ^ a :=
  mvVeblen_fin_one ![a]

/-- On `1`-element prefixes `![a]`, `mvVeblenFam ![a]` coincides with `Ordinal.veblen a`. -/
@[simp, grind =]
theorem mvVeblenFam_singleton (a : Ordinal.{u}) : mvVeblenFam ![a] = veblen a := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    rcases eq_or_ne a 0 with rfl | ha
    · rw [mvVeblenFam_of_forall_eq_zero (by simp), veblen_zero]
    · have hmax : ∀ j : Fin 1, (0 : Fin 1) < j → (![a] : Fin 1 → Ordinal.{u}) j = 0 := by
        intro j hj; omega
      rw [mvVeblenFam_of_isMax_ne_zero ![a] 0 (by simpa using ha) hmax (by omega),
        veblen_of_ne_zero ha]
      congr 1; funext x
      have hupd : Function.update (![a] : Fin 1 → Ordinal.{u}) 0 x.1 = ![x.1] := by
        ext i; fin_cases i; simp
      rw [hupd, ih x.1 x.2]

/-- On `2`-tuples, `mvVeblen` coincides with the binary Veblen function `Ordinal.veblen`. -/
theorem mvVeblen_fin_two (v : Fin 2 → Ordinal.{u}) : mvVeblen v = veblen (v 0) (v 1) := by
  rw [mvVeblen_def]
  have hinit : Fin.init v = ![v 0] := by ext i; fin_cases i; rfl
  rw [hinit, mvVeblenFam_singleton]
  rfl

/-- `mvVeblen ![a, b] = veblen a b`. -/
@[simp, grind =]
theorem mvVeblen_pair (a b : Ordinal.{u}) : mvVeblen ![a, b] = veblen a b :=
  mvVeblen_fin_two ![a, b]

/-- Prepending a leading zero to `init` leaves `mvVeblenFam` unchanged. -/
@[simp, grind =]
theorem mvVeblenFam_cons_zero {n : ℕ} (init : Fin n → Ordinal.{u}) :
    mvVeblenFam (Fin.cons 0 init) = mvVeblenFam init := by
  suffices ∀ q : Lex (Fin n → Ordinal.{u}),
      mvVeblenFam (Fin.cons 0 (ofLex q)) = mvVeblenFam (ofLex q) from
    this (toLex init)
  intro q
  induction q using WellFoundedLT.induction with
  | ind q ih =>
    let u := ofLex q
    by_cases h : ∃ i : Fin n, u i ≠ 0
    · obtain ⟨k, hk₀, hkmax⟩ := exists_last_ne_zero h
      let c0 : Fin (n + 1) → Ordinal.{u} := Fin.cons 0 u
      have hk₀' : c0 k.succ ≠ 0 := by simpa [c0] using hk₀
      have hkmax' : ∀ j : Fin (n + 1), k.succ < j → c0 j = 0 := by
        intro j hj
        cases j using Fin.cases with
        | zero => exact absurd hj (Fin.not_lt_zero _)
        | succ j' =>
          simp only [c0, Fin.cons_succ]
          exact hkmax j' (Fin.succ_lt_succ_iff.mp hj)
      by_cases hk : k.val + 1 < n
      · have hk' : (k.succ).val + 1 < n + 1 := by simp; omega
        rw [mvVeblenFam_of_lt_ne_zero c0 k.succ hk₀' hkmax' hk',
          mvVeblenFam_of_lt_ne_zero u k hk₀ hkmax hk]
        congr 1; funext x γ
        have hEq : Function.update (Function.update c0 k.succ x.1)
            ⟨(k.succ).val + 1, hk'⟩ γ =
            Fin.cons 0 (Function.update (Function.update u k x.1) ⟨k.val + 1, hk⟩ γ) := by
          ext j
          let k₁ : Fin n := ⟨k.val + 1, hk⟩
          have hmEq : (⟨(k.succ).val + 1, hk'⟩ : Fin (n + 1)) = k₁.succ := by
            ext; simp [k₁]
          rw [hmEq]
          cases j using Fin.cases with
          | zero =>
            rw [Function.update_of_ne (Fin.succ_ne_zero k₁).symm,
              Function.update_of_ne (Fin.succ_ne_zero k).symm]
            rfl
          | succ j' =>
            simp only [Fin.cons_succ]
            rcases eq_or_ne j' k₁ with rfl | h1
            · rw [Function.update_self, Function.update_self]
            · have h1' : j'.succ ≠ k₁.succ := fun hEq' ↦ h1 (Fin.succ_injective _ hEq')
              rw [Function.update_of_ne h1', Function.update_of_ne h1]
              rcases eq_or_ne j' k with rfl | h2
              · rw [Function.update_self, Function.update_self]
              · have h2' : j'.succ ≠ k.succ := fun hEq' ↦ h2 (Fin.succ_injective _ hEq')
                rw [Function.update_of_ne h2', Function.update_of_ne h2]
                rfl
        rw [hEq]
        exact congrFun (ih (toLex _) (toLex_update_update_lt u k hk x.2 γ)) 0
      · have hk' : ¬ ((k.succ).val + 1 < n + 1) := by simp; omega
        rw [mvVeblenFam_of_isMax_ne_zero c0 k.succ hk₀' hkmax' hk',
          mvVeblenFam_of_isMax_ne_zero u k hk₀ hkmax hk]
        congr 1; funext x
        have hEq : Function.update c0 k.succ x.1 =
            Fin.cons 0 (Function.update u k x.1) := by
          ext j
          cases j using Fin.cases with
          | zero =>
            rw [Function.update_of_ne (Fin.succ_ne_zero k).symm]
            rfl
          | succ j' =>
            simp only [Fin.cons_succ]
            rcases eq_or_ne j' k with rfl | hj
            · rw [Function.update_self, Function.update_self]
            · have hj' : j'.succ ≠ k.succ := fun hEq' ↦ hj (Fin.succ_injective _ hEq')
              rw [Function.update_of_ne hj', Function.update_of_ne hj]
              rfl
        rw [hEq]
        exact ih (toLex _) (Pi.toLex_update_lt_self_iff.mpr (show x.1 < u k from x.2))
    · push Not at h
      let c0 : Fin (n + 1) → Ordinal.{u} := Fin.cons 0 u
      have h' : ∀ j : Fin (n + 1), c0 j = 0 := by
        intro j
        cases j using Fin.cases with
        | zero => rfl
        | succ j' => exact h j'
      rw [mvVeblenFam_of_forall_eq_zero h', mvVeblenFam_of_forall_eq_zero h]

/-- Prepending a leading zero to any `n`-tuple `v : Fin n → Ordinal` leaves `mvVeblen` unchanged. -/
@[simp, grind =]
theorem mvVeblen_cons_zero {n : ℕ} (v : Fin n → Ordinal.{u}) :
    mvVeblen (Fin.cons 0 v) = mvVeblen v := by
  cases n with
  | zero => simp [mvVeblen_fin_one]
  | succ m =>
    rw [mvVeblen_def, mvVeblen_def]
    have hinit : Fin.init (Fin.cons (α := fun _ ↦ Ordinal.{u}) 0 v) =
        Fin.cons (α := fun _ ↦ Ordinal.{u}) 0 (Fin.init v) := by
      ext i
      cases i using Fin.cases <;> rfl
    have hlast : (Fin.cons (α := fun _ ↦ Ordinal.{u}) 0 v) (Fin.last (m + 1)) =
        v (Fin.last m) := rfl
    rw [hinit, hlast, mvVeblenFam_cons_zero]

/-- Prepending `k` leading zeros via `Fin.append` leaves `mvVeblen` unchanged. -/
@[simp, grind =]
theorem mvVeblen_append_zero {k n : ℕ} (v : Fin n → Ordinal.{u}) :
    mvVeblen (Fin.append (fun _ : Fin k ↦ (0 : Ordinal.{u})) v) = mvVeblen v := by
  induction k with
  | zero =>
    have hEq : Fin.append (fun _ : Fin 0 ↦ (0 : Ordinal.{u})) v =
        v ∘ Fin.cast (Nat.zero_add n) := by
      ext i
      simp [Fin.append, Fin.addCases]
    rw [hEq, mvVeblen_cast]
  | succ k ih =>
    rw [← mvVeblen_cast (Nat.succ_add k n).symm]
    have hEq : (Fin.append (fun _ : Fin (k + 1) ↦ (0 : Ordinal.{u})) v) ∘
          Fin.cast (Nat.succ_add k n).symm =
        Fin.cons (α := fun _ ↦ Ordinal.{u}) 0
          (Fin.append (fun _ : Fin k ↦ (0 : Ordinal.{u})) v) := by
      ext i
      cases i using Fin.cases with
      | zero => simp [Fin.append, Fin.addCases]
      | succ j =>
        simp only [Function.comp_apply, Fin.cons_succ]
        by_cases hj : j.val < k
        · simp [Fin.append, Fin.addCases, hj]
        · simp [Fin.append, Fin.addCases, hj, Fin.subNat]
    rw [hEq, mvVeblen_cons_zero, ih]

/-- On `3`-tuples `(1, 0, o)`, `mvVeblen ![1, 0, o]` coincides with the Feferman–Schütte gamma
function `Γ_ o`. -/
@[simp, grind =]
theorem mvVeblen_one_zero_apply (o : Ordinal.{u}) :
    mvVeblen ![1, 0, o] = Γ_ o := by
  have hkmax : ∀ j : Fin 2, (0 : Fin 2) < j → (![1, 0] : Fin 2 → Ordinal.{u}) j = 0 := by
    intro j hj; fin_cases j <;> simp_all
  have hmv : (fun x : Ordinal.{u} ↦ mvVeblen ![1, 0, x]) =
      mvVeblenFam (![1, 0] : Fin 2 → Ordinal.{u}) := by
    ext x
    rw [mvVeblen_def]
    have hinit : Fin.init ![1, 0, x] = ![1, 0] := by
      ext i; fin_cases i <;> rfl
    rw [hinit]
    rfl
  rw [gamma, deriv_eq_enumOrd isNormal_veblen_zero]
  have h1 : mvVeblenFam (![1, 0] : Fin 2 → Ordinal.{u}) =
      derivFamily fun x : Set.Iio (1 : Ordinal.{u}) ↦ fun γ ↦
        mvVeblenFam (Function.update (Function.update ![1, 0] 0 x.1) 1 γ) 0 :=
    mvVeblenFam_of_lt_ne_zero ![1, 0] 0 (by simp) hkmax (by decide)
  have h2 : (fun x : Set.Iio (1 : Ordinal.{u}) ↦ fun γ ↦
        mvVeblenFam (Function.update (Function.update ![1, 0] 0 x.1) 1 γ) 0) =
      fun _ : Set.Iio (1 : Ordinal.{u}) ↦ fun γ ↦ veblen γ 0 := by
    ext ⟨x, hx⟩ γ
    have hx0 : x = 0 := lt_one_iff.mp hx
    subst hx0
    have hupd : Function.update (Function.update (![1, 0] : Fin 2 → Ordinal.{u}) 0 0) 1 γ =
        ![0, γ] := by
      ext i; fin_cases i <;> simp
    rw [hupd]
    have hcons : (![0, γ] : Fin 2 → Ordinal.{u}) = Fin.cons 0 ![γ] := by
      ext i; fin_cases i <;> rfl
    rw [hcons, mvVeblenFam_cons_zero, mvVeblenFam_singleton]
  have h3 : (fun x : Ordinal.{u} ↦ mvVeblen ![1, 0, x]) =
      enumOrd (⋂ x : Set.Iio (1 : Ordinal.{u}), Function.fixedPoints (fun γ ↦ veblen γ 0)) := by
    rw [hmv, h1, h2]
    exact derivFamily_eq_enumOrd (fun _ ↦ isNormal_veblen_zero)
  have h4 : (⋂ x : Set.Iio (1 : Ordinal.{u}), Function.fixedPoints (fun γ ↦ veblen γ 0)) =
      Function.fixedPoints (veblen · 0) := by
    ext a
    simp only [Set.mem_iInter, Function.mem_fixedPoints_iff]
    exact ⟨fun ha ↦ ha ⟨0, Set.mem_Iio.mpr zero_lt_one⟩, fun ha _ ↦ ha⟩
  rw [h4] at h3
  exact congrFun h3 o

/-- `mvVeblen ![1, 0, 0] = Γ₀`, the Feferman–Schütte ordinal. -/
theorem mvVeblen_one_zero_zero : mvVeblen ![1, 0, 0] = Γ₀ :=
  mvVeblen_one_zero_apply 0

end MultivariateVeblen

end Ordinal
