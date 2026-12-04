module

public import PaperLib.Algebra.DifferentialGraded.LInfinity.ThreeBracket
public import Mathlib.Algebra.CharP.Invertible

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Ring.NegOnePow

/-!
# Maurer--Cartan Twisting for 3-Bracket $L_\infty$-Algebras

This module develops **Getzler's Maurer--Cartan twisting** (`PaperLib.LInfty.twistThreeOps`) on
$3$-bracket $L_\infty$-algebras `(L, ℒ, l)` over a commutative ring `R` with `2` and `3`
invertible, under standard Lean axioms:

1. **Twisted operations (`PaperLib.LInfty.twistThreeOps`)**: twisting a `3`-bracket $L_\infty$
   family `l` by an element `α : L` via `l₁^α(x) = l₁(x) + l₂(α, x) + ⅟2 • l₃(α, α, x)`,
   `l₂^α(x, y) = l₂(x, y) + l₃(α, x, y)`, `l₃^α = l₃`, and `lₖ^α = 0` for `k = 0` or `k ≥ 4`.
2. **Twisting theorem (`PaperLib.LInfty.isLInftyAlgebra_twistThreeOps`)**: if `α ∈ ℒ 1` satisfies
   the $3$-bracket Maurer--Cartan equation `linftyMCCurvatureThree l α = 0`, then
   `twistThreeOps l α` is a $3$-bracket $L_\infty$-algebra structure on `(L, ℒ)`.
3. **Curvature shift and Maurer--Cartan equivalence**:
   `PaperLib.LInfty.linftyMCCurvature_twistThreeOps` expresses
   `linftyMCCurvatureThree (twistThreeOps l α)` at `β` as
   `linftyMCCurvatureThree l (α + β) - linftyMCCurvatureThree l α`, and over a field `K` with
   `2, 3 ≠ 0`, `PaperLib.LInfty.isLInftyMC_twistThreeOps_iff` shows `β` is Maurer--Cartan for
   `twistThreeOps l α` if and only if `α + β` is Maurer--Cartan for `l`.
4. **Nontrivial witness**: private rational witness constructing a concrete nonzero $3$-bracket
   $L_\infty$-algebra over `ℚ` and nonzero Maurer--Cartan element `α = ![1, 0]` whose twisted
   operations in arities `1, 2, 3` are all nonzero.

## Main declarations

- `PaperLib.LInfty.twistThreeOps`, `PaperLib.LInfty.twistThreeOps_zero`,
  `PaperLib.LInfty.twistThreeOps_one_def`, `PaperLib.LInfty.twistThreeOps_one_apply`,
  `PaperLib.LInfty.twistThreeOps_two_def`, `PaperLib.LInfty.twistThreeOps_two_apply`,
  `PaperLib.LInfty.twistThreeOps_three`, `PaperLib.LInfty.twistThreeOps_of_four_le`
- `PaperLib.LInfty.isLInftyAlgebra_twistThreeOps`,
  `PaperLib.LInfty.linftyMCCurvature_twistThreeOps`,
  `PaperLib.LInfty.isLInftyMC_twistThreeOps_iff`
-/

public section

open scoped BigOperators

namespace PaperLib.LInfty

/-! ### 1. Twisted 3-bracket operations -/

section TwistingDef

variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]

/-- **Getzler's Maurer--Cartan twisting** of a `3`-bracket $L_\infty$-algebra structure `l` by an
element `α : L`:
- `k = 1`: `x ↦ l 1 x + l 2 ![α, x 0] + ⅟(2 : R) • l 3 ![α, α, x 0]`
- `k = 2`: `x ↦ l 2 x + l 3 ![α, x 0, x 1]`
- `k = 3`: `l 3`
- `k = 0` or `4 ≤ k`: `0`. -/
def twistThreeOps [Invertible (2 : R)]
    (l : ∀ k : ℕ, MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ L) L) (α : L) :
    ∀ k : ℕ, MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ L) L
  | 1 => l 1 + ofUnary (multilinearTwoOfAlpha (l 2) α +
      ⅟(2 : R) • multilinearThreeOfAlpha2 (l 3) α)
  | 2 => l 2 + ofBinary (multilinearThreeOfAlpha (l 3) α)
  | 3 => l 3
  | 0 | _ + 4 => 0

/-- Definitional formula for `twistThreeOps l α 0`. -/
@[simp]
theorem twistThreeOps_zero [Invertible (2 : R)]
    (l : ∀ k : ℕ, MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ L) L) (α : L) :
    twistThreeOps l α 0 = 0 := by
  simp [twistThreeOps]

/-- Definitional formula for `twistThreeOps l α 1`. -/
theorem twistThreeOps_one_def [Invertible (2 : R)]
    (l : ∀ k : ℕ, MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ L) L) (α : L) :
    twistThreeOps l α 1 =
      l 1 + ofUnary (multilinearTwoOfAlpha (l 2) α +
        ⅟(2 : R) • multilinearThreeOfAlpha2 (l 3) α) := by
  simp [twistThreeOps]

/-- Evaluation formula for `twistThreeOps l α 1`. -/
@[simp, grind =]
theorem twistThreeOps_one_apply [Invertible (2 : R)]
    (l : ∀ k : ℕ, MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ L) L) (α : L) (x : Fin 1 → L) :
    twistThreeOps l α 1 x = l 1 x + l 2 ![α, x 0] + ⅟(2 : R) • l 3 ![α, α, x 0] := by
  rw [twistThreeOps_one_def]
  simp [add_assoc]

/-- Definitional formula for `twistThreeOps l α 2`. -/
theorem twistThreeOps_two_def [Invertible (2 : R)]
    (l : ∀ k : ℕ, MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ L) L) (α : L) :
    twistThreeOps l α 2 = l 2 + ofBinary (multilinearThreeOfAlpha (l 3) α) := by
  simp [twistThreeOps]

/-- Evaluation formula for `twistThreeOps l α 2`. -/
@[simp, grind =]
theorem twistThreeOps_two_apply [Invertible (2 : R)]
    (l : ∀ k : ℕ, MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ L) L) (α : L) (x : Fin 2 → L) :
    twistThreeOps l α 2 x = l 2 x + l 3 ![α, x 0, x 1] := by
  rw [twistThreeOps_two_def]
  simp

/-- Definitional formula for `twistThreeOps l α 3`. -/
@[simp]
theorem twistThreeOps_three [Invertible (2 : R)]
    (l : ∀ k : ℕ, MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ L) L) (α : L) :
    twistThreeOps l α 3 = l 3 := by
  simp [twistThreeOps]

/-- Vanishing of `twistThreeOps l α k` for `4 ≤ k`. -/
@[simp]
theorem twistThreeOps_of_four_le [Invertible (2 : R)]
    (l : ∀ k : ℕ, MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ L) L) (α : L)
    {k : ℕ} (hk : 4 ≤ k) :
    twistThreeOps l α k = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; simp [twistThreeOps]

end TwistingDef

/-! ### 2. Homotopy Jacobi expansions for `twistThreeOps` -/

section TwistingProofs

variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
  {ℒ : ℤ → Submodule R L} {l : ∀ k : ℕ, MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ L) L}

private lemma fin1_eq_vec {A : Type*} (x : Fin 1 → A) : x = ![x 0] := by
  ext i; fin_cases i; rfl

private lemma fin2_eq_vec {A : Type*} (x : Fin 2 → A) : x = ![x 0, x 1] := by
  ext i; fin_cases i <;> rfl

private lemma m1_add (f : MultilinearMap (RingHom.id R) (fun _ : Fin 1 ↦ L) L) (u v : L) :
    f ![u + v] = f ![u] + f ![v] := by
  simpa [show ∀ y : L, Function.update ![u] 0 y = ![y] from fun y ↦ by ext j; fin_cases j; rfl]
    using f.map_update_add ![u] 0 u v

private lemma m1_smul (f : MultilinearMap (RingHom.id R) (fun _ : Fin 1 ↦ L) L) (c : R) (u : L) :
    f ![c • u] = c • f ![u] := by
  simpa [show ∀ y : L, Function.update ![u] 0 y = ![y] from fun y ↦ by ext j; fin_cases j; rfl]
    using f.map_update_smul ![u] 0 c u

private lemma m2_add_left (f : MultilinearMap (RingHom.id R) (fun _ : Fin 2 ↦ L) L) (u₁ u₂ v : L) :
    f ![u₁ + u₂, v] = f ![u₁, v] + f ![u₂, v] := by
  simpa [show ∀ y : L, Function.update ![u₁, v] 0 y = ![y, v] from
    fun y ↦ by ext j; fin_cases j <;> rfl] using f.map_update_add ![u₁, v] 0 u₁ u₂

private lemma m2_add_right (f : MultilinearMap (RingHom.id R) (fun _ : Fin 2 ↦ L) L) (u v₁ v₂ : L) :
    f ![u, v₁ + v₂] = f ![u, v₁] + f ![u, v₂] := by
  simpa only [multilinearTwoOfAlpha_apply] using (multilinearTwoOfAlpha f u).map_add v₁ v₂

private lemma m2_smul_left (f : MultilinearMap (RingHom.id R) (fun _ : Fin 2 ↦ L) L)
    (c : R) (u v : L) :
    f ![c • u, v] = c • f ![u, v] := by
  simpa [show ∀ y : L, Function.update ![u, v] 0 y = ![y, v] from
    fun y ↦ by ext j; fin_cases j <;> rfl] using f.map_update_smul ![u, v] 0 c u

private lemma m3_add_left (f : MultilinearMap (RingHom.id R) (fun _ : Fin 3 ↦ L) L)
    (u₁ u₂ v w : L) :
    f ![u₁ + u₂, v, w] = f ![u₁, v, w] + f ![u₂, v, w] := by
  simpa [show ∀ y : L, Function.update ![u₁, v, w] 0 y = ![y, v, w] from
    fun y ↦ by ext j; fin_cases j <;> rfl] using f.map_update_add ![u₁, v, w] 0 u₁ u₂

private lemma m3_add_mid (f : MultilinearMap (RingHom.id R) (fun _ : Fin 3 ↦ L) L) (u v₁ v₂ w : L) :
    f ![u, v₁ + v₂, w] = f ![u, v₁, w] + f ![u, v₂, w] := by
  simpa only [multilinearThreeOfAlpha_apply, LinearMap.add_apply] using
    LinearMap.congr_fun ((multilinearThreeOfAlpha f u).map_add v₁ v₂) w

private lemma m3_add_right (f : MultilinearMap (RingHom.id R) (fun _ : Fin 3 ↦ L) L)
    (u v w₁ w₂ : L) :
    f ![u, v, w₁ + w₂] = f ![u, v, w₁] + f ![u, v, w₂] := by
  simpa only [multilinearThreeOfAlpha_apply] using
    (multilinearThreeOfAlpha f u v).map_add w₁ w₂

private lemma m3_smul_left (f : MultilinearMap (RingHom.id R) (fun _ : Fin 3 ↦ L) L)
    (c : R) (u v w : L) :
    f ![c • u, v, w] = c • f ![u, v, w] := by
  simpa [show ∀ y : L, Function.update ![u, v, w] 0 y = ![y, v, w] from
    fun y ↦ by ext j; fin_cases j <;> rfl] using f.map_update_smul ![u, v, w] 0 c u

private lemma m3_smul_mid (f : MultilinearMap (RingHom.id R) (fun _ : Fin 3 ↦ L) L)
    (c : R) (u v w : L) :
    f ![u, c • v, w] = c • f ![u, v, w] := by
  simpa only [multilinearThreeOfAlpha_apply, LinearMap.smul_apply, RingHom.id_apply] using
    LinearMap.congr_fun ((multilinearThreeOfAlpha f u).map_smul c v) w

private lemma smul_units_comm (c : R) (u : ℤˣ) (y : L) : c • (u • y) = u • (c • y) := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma units_nsmul_comm (n : ℕ) (u : ℤˣ) (y : L) : u • (n • y) = n • (u • y) := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

variable (R) in
private lemma two_rsmul (x : L) : (2 : R) • x = (2 : ℕ) • x := by
  rw [← Nat.cast_smul_eq_nsmul R 2 x, Nat.cast_ofNat]

variable (R) in
private lemma three_rsmul (x : L) : (3 : R) • x = (3 : ℕ) • x := by
  rw [← Nat.cast_smul_eq_nsmul R 3 x, Nat.cast_ofNat]

variable (R) in
private lemma four_rsmul (x : L) : (4 : R) • x = (4 : ℕ) • x := by
  rw [← Nat.cast_smul_eq_nsmul R 4 x, Nat.cast_ofNat]

variable (R) in
private lemma six_rsmul (x : L) : (6 : R) • x = (6 : ℕ) • x := by
  rw [← Nat.cast_smul_eq_nsmul R 6 x, Nat.cast_ofNat]

private lemma six_mul_invTwo [Invertible (2 : R)] : (6 : R) * ⅟(2 : R) = 3 := by
  calc (6 : R) * ⅟(2 : R) = 3 * (2 * ⅟(2 : R)) := by ring
    _ = 3 := by simp

private lemma six_mul_invSix [Invertible (2 : R)] [Invertible (3 : R)] :
    (6 : R) * (⅟(2 : R) * ⅟(3 : R)) = 1 := by
  calc (6 : R) * (⅟(2 : R) * ⅟(3 : R)) = (2 * ⅟(2 : R)) * (3 * ⅟(3 : R)) := by ring
    _ = 1 := by simp

private lemma invSix_mul_six [Invertible (2 : R)] [Invertible (3 : R)] :
    (⅟(2 : R) * ⅟(3 : R)) * 6 = 1 := by
  rw [mul_comm, six_mul_invSix]

private lemma c24_mul_inv24 [Invertible (2 : R)] [Invertible (3 : R)] :
    (24 : R) * (⅟(2 : R) * ⅟(2 : R) * ⅟(2 : R) * ⅟(3 : R)) = 1 := by
  calc (24 : R) * (⅟(2 : R) * ⅟(2 : R) * ⅟(2 : R) * ⅟(3 : R))
      = (2 * ⅟(2 : R)) * (2 * ⅟(2 : R)) * (2 * ⅟(2 : R)) * (3 * ⅟(3 : R)) := by ring
    _ = 1 := by simp

private lemma inv24_mul_c24 [Invertible (2 : R)] [Invertible (3 : R)] :
    (⅟(2 : R) * ⅟(2 : R) * ⅟(2 : R) * ⅟(3 : R)) * 24 = 1 := by
  rw [mul_comm, c24_mul_inv24]

private lemma c24_mul_invSix [Invertible (2 : R)] [Invertible (3 : R)] :
    (24 : R) * (⅟(2 : R) * ⅟(3 : R)) = 4 := by
  calc (24 : R) * (⅟(2 : R) * ⅟(3 : R)) = 4 * ((2 * ⅟(2 : R)) * (3 * ⅟(3 : R))) := by ring
    _ = 4 := by simp

private lemma c24_mul_invFour [Invertible (2 : R)] :
    (24 : R) * (⅟(2 : R) * ⅟(2 : R)) = 6 := by
  calc (24 : R) * (⅟(2 : R) * ⅟(2 : R)) = 6 * ((2 * ⅟(2 : R)) * (2 * ⅟(2 : R))) := by ring
    _ = 6 := by simp

variable (R) in
private lemma eq_of_two_smul_eq [Invertible (2 : R)] {x y : L}
    (h : (2 : R) • x = (2 : R) • y) : x = y := by
  have h' := congrArg (⅟(2 : R) • ·) h
  simpa [smul_smul] using h'

variable (R) in
private lemma eq_of_six_smul_eq [Invertible (2 : R)] [Invertible (3 : R)] {x y : L}
    (h : (6 : R) • x = (6 : R) • y) : x = y := by
  have h' := congrArg ((⅟(2 : R) * ⅟(3 : R)) • ·) h
  simpa [smul_smul, invSix_mul_six] using h'

variable (R) in
private lemma eq_of_c24_smul_eq [Invertible (2 : R)] [Invertible (3 : R)] {x y : L}
    (h : (24 : R) • x = (24 : R) • y) : x = y := by
  have h' := congrArg ((⅟(2 : R) * ⅟(2 : R) * ⅟(2 : R) * ⅟(3 : R)) • ·) h
  simpa [smul_smul, inv24_mul_c24] using h'

private lemma l3_swap_α01 (hL : IsLInftyAlgebra ℒ l) {p q : ℤ} {α y z : L}
    (hα : α ∈ ℒ 1) (hy : y ∈ ℒ p) (hz : z ∈ ℒ q) :
    l 3 ![y, α, z] = -p.negOnePow • l 3 ![α, y, z] := by
  simpa only [one_mul] using hL.three_swap_01 hα hy hz

private lemma l3_swap_α01_pred (hL : IsLInftyAlgebra ℒ l) {p q : ℤ} {α y z : L}
    (hα : α ∈ ℒ 1) (hy : y ∈ ℒ (p - 1)) (hz : z ∈ ℒ q) :
    l 3 ![y, α, z] = p.negOnePow • l 3 ![α, y, z] := by
  rw [l3_swap_α01 hL hα hy hz, sub_eq_add_neg, Int.negOnePow_add, Int.negOnePow_neg,
    Int.negOnePow_one]; simp

private lemma l3_swap_α01_succ (hL : IsLInftyAlgebra ℒ l) {p q : ℤ} {α y z : L}
    (hα : α ∈ ℒ 1) (hy : y ∈ ℒ (p + 1)) (hz : z ∈ ℒ q) :
    l 3 ![y, α, z] = p.negOnePow • l 3 ![α, y, z] := by
  rw [l3_swap_α01 hL hα hy hz, Int.negOnePow_add, Int.negOnePow_one]; simp

private lemma l3_move_αα (hL : IsLInftyAlgebra ℒ l) {p : ℤ} {α y : L}
    (hα : α ∈ ℒ 1) (hy : y ∈ ℒ p) : l 3 ![y, α, α] = l 3 ![α, α, y] := by
  rw [hL.three_cycle_120 hα hα hy]
  simp only [one_mul, ← two_mul, Int.negOnePow_even _ (even_two_mul p), one_smul]

private lemma l2_swap_α (hL : IsLInftyAlgebra ℒ l) {p : ℤ} {α y : L}
    (hα : α ∈ ℒ 1) (hy : y ∈ ℒ p) : l 2 ![y, α] = -p.negOnePow • l 2 ![α, y] := by
  simpa only [one_mul] using hL.two_swap hα hy

private lemma l2_swap_α_pred (hL : IsLInftyAlgebra ℒ l) {p : ℤ} {α y : L}
    (hα : α ∈ ℒ 1) (hy : y ∈ ℒ (p - 1)) : l 2 ![y, α] = p.negOnePow • l 2 ![α, y] := by
  rw [l2_swap_α hL hα hy, sub_eq_add_neg, Int.negOnePow_add, Int.negOnePow_neg,
    Int.negOnePow_one]; simp

private lemma l2_swap_α_succ (hL : IsLInftyAlgebra ℒ l) {p : ℤ} {α y : L}
    (hα : α ∈ ℒ 1) (hy : y ∈ ℒ (p + 1)) : l 2 ![y, α] = p.negOnePow • l 2 ![α, y] := by
  rw [l2_swap_α hL hα hy, Int.negOnePow_add, Int.negOnePow_one]; simp

private lemma linftyJacobiTerm_twistThreeOps_four [Invertible (2 : R)]
    (hL : IsLInftyAlgebra ℒ l) (hge4 : ∀ ⦃k : ℕ⦄, 4 ≤ k → l k = 0)
    {α : L} (hα : α ∈ ℒ 1) {d : Fin 4 → ℤ} {x : Fin 4 → L} (hx : ∀ a, x a ∈ ℒ (d a)) :
    linftyJacobiTerm (twistThreeOps l α) 4 d x =
      linftyJacobiTerm l 4 d x - linftyJacobiTerm l 5 ![1, d 0, d 1, d 2, d 3]
        ![α, x 0, x 1, x 2, x 3] := by
  rw [linftyJacobiTerm_four_eq _ (fun _ hk ↦ twistThreeOps_of_four_le l α hk),
    linftyJacobiTerm_four_eq _ hge4, linftyJacobiTerm_five_eq _ hge4]
  simp only [twistThreeOps_three, twistThreeOps_two_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Matrix.head_cons, Matrix.tail_cons, m3_add_left]
  rw [l3_swap_α01_pred hL hα (hL.mem_three (hx 0) (hx 1) (hx 2)) (hx 3),
    l3_swap_α01_pred hL hα (hL.mem_three (hx 0) (hx 1) (hx 3)) (hx 2),
    l3_swap_α01_pred hL hα (hL.mem_three (hx 0) (hx 2) (hx 3)) (hx 1),
    l3_swap_α01_pred hL hα (hL.mem_three (hx 1) (hx 2) (hx 3)) (hx 0)]
  simp only [one_mul, smul_add, smul_smul, Int.units_mul_self, one_smul]
  rw [TauCeti.negOnePow_mul_negOnePow_of_even (c := d 2 * d 3) ⟨d 0 + d 1 + d 3, by ring⟩,
    TauCeti.negOnePow_mul_negOnePow_of_even (c := d 1 * d 2 + d 1 * d 3)
      ⟨d 0 + d 2 + d 3, by ring⟩,
    TauCeti.negOnePow_mul_negOnePow_of_even (c := d 0 * d 1 + d 0 * d 2 + d 0 * d 3)
      ⟨d 1 + d 2 + d 3, by ring⟩]
  abel

private lemma jacobi_five_αα [Invertible (2 : R)]
    (hL : IsLInftyAlgebra ℒ l) (hge4 : ∀ ⦃k : ℕ⦄, 4 ≤ k → l k = 0)
    {α : L} (hα : α ∈ ℒ 1) {p q r : ℤ} {a b c : L}
    (ha : a ∈ ℒ p) (hb : b ∈ ℒ q) (hc : c ∈ ℒ r) :
    ⅟(2 : R) • linftyJacobiTerm l 5 ![1, 1, p, q, r] ![α, α, a, b, c] =
      -(⅟(2 : R) • l 3 ![l 3 ![α, α, a], b, c] -
          (p * q).negOnePow • (⅟(2 : R) • l 3 ![l 3 ![α, α, b], a, c]) +
          (p * r + q * r).negOnePow • (⅟(2 : R) • l 3 ![l 3 ![α, α, c], a, b])) +
        (l 3 ![α, l 3 ![α, a, b], c] -
          (q * r).negOnePow • l 3 ![α, l 3 ![α, a, c], b] +
          (p * q + p * r).negOnePow • l 3 ![α, l 3 ![α, b, c], a]) -
        ⅟(2 : R) • l 3 ![α, α, l 3 ![a, b, c]] := by
  refine eq_of_two_smul_eq R ?_
  rw [linftyJacobiTerm_five_eq _ hge4]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, one_mul]
  rw [l3_swap_α01_pred hL hα (hL.mem_three hα ha hb) hc,
    l3_swap_α01_pred hL hα (hL.mem_three hα ha hc) hb,
    l3_swap_α01_pred hL hα (hL.mem_three hα hb hc) ha, l3_move_αα hL hα (hL.mem_three ha hb hc)]
  simp only [smul_smul, smul_add, smul_sub, smul_neg, smul_units_comm,
    mul_invOf_self, one_smul]
  rw [show (p + q).negOnePow * (1 + p + q).negOnePow = -1 by
      rw [← Int.negOnePow_add]; exact Int.negOnePow_odd _ ⟨p + q, by ring⟩,
    Int.units_mul_self,
    show (p + r + q * r).negOnePow * (1 + p + r).negOnePow = -(q * r).negOnePow by
      rw [← Int.negOnePow_add]; exact Int.negOnePow_eq_neg_of_odd_sub ⟨p + r, by ring⟩,
    show (q + r + p * q + p * r).negOnePow * (1 + q + r).negOnePow =
        -(p * q + p * r).negOnePow by
      rw [← Int.negOnePow_add]; exact Int.negOnePow_eq_neg_of_odd_sub ⟨q + r, by ring⟩,
    TauCeti.negOnePow_mul_negOnePow_of_even (c := q * r) ⟨1 + p + r, by ring⟩,
    TauCeti.negOnePow_mul_negOnePow_of_even (c := p * q + p * r) ⟨1 + q + r, by ring⟩,
    Int.negOnePow_even (p + q + r + p + q + r) ⟨p + q + r, by ring⟩]
  simp only [Units.neg_smul, one_smul, two_rsmul R, units_nsmul_comm]
  abel

private lemma linftyJacobiTerm_twistThreeOps_three [Invertible (2 : R)]
    (hL : IsLInftyAlgebra ℒ l) (hge4 : ∀ ⦃k : ℕ⦄, 4 ≤ k → l k = 0)
    {α : L} (hα : α ∈ ℒ 1) {d : Fin 3 → ℤ} {x : Fin 3 → L} (hx : ∀ a, x a ∈ ℒ (d a)) :
    linftyJacobiTerm (twistThreeOps l α) 3 d x =
      linftyJacobiTerm l 3 d x - linftyJacobiTerm l 4 ![1, d 0, d 1, d 2] ![α, x 0, x 1, x 2] +
        ⅟(2 : R) • linftyJacobiTerm l 5 ![1, 1, d 0, d 1, d 2] ![α, α, x 0, x 1, x 2] := by
  rw [linftyJacobiTerm_three_eq, linftyJacobiTerm_three_eq, linftyJacobiTerm_four_eq _ hge4,
    jacobi_five_αα hL hge4 hα (hx 0) (hx 1) (hx 2)]
  simp only [twistThreeOps_one_apply, twistThreeOps_two_apply, twistThreeOps_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons, m3_add_left, m3_smul_left, m2_add_left, one_mul]
  rw [l3_swap_α01 hL hα (hL.mem_two (hx 0) (hx 1)) (hx 2),
    l3_swap_α01 hL hα (hL.mem_two (hx 0) (hx 2)) (hx 1),
    l3_swap_α01 hL hα (hL.mem_two (hx 1) (hx 2)) (hx 0),
    l2_swap_α_pred hL hα (hL.mem_three (hx 0) (hx 1) (hx 2))]
  simp only [smul_add, smul_neg, smul_smul, Units.neg_smul, Int.units_mul_self, one_smul,
    add_assoc]
  rw [TauCeti.negOnePow_mul_negOnePow_of_even (c := d 1 * d 2) ⟨d 0 + d 2, by ring⟩,
    TauCeti.negOnePow_mul_negOnePow_of_even (c := d 0 * d 1 + d 0 * d 2) ⟨d 1 + d 2, by ring⟩]
  abel

private lemma jacobi_four_αα [Invertible (2 : R)]
    (hL : IsLInftyAlgebra ℒ l) (hge4 : ∀ ⦃k : ℕ⦄, 4 ≤ k → l k = 0)
    {α : L} (hα : α ∈ ℒ 1) {p q : ℤ} {a b : L} (ha : a ∈ ℒ p) (hb : b ∈ ℒ q) :
    ⅟(2 : R) • linftyJacobiTerm l 4 ![1, 1, p, q] ![α, α, a, b] =
      (⅟(2 : R) • l 3 ![l 2 ![α, α], a, b] - l 3 ![α, l 2 ![α, a], b] +
          (p * q).negOnePow • l 3 ![α, l 2 ![α, b], a] +
          ⅟(2 : R) • l 3 ![α, α, l 2 ![a, b]]) -
        (⅟(2 : R) • l 2 ![l 3 ![α, α, a], b] -
          (p * q).negOnePow • (⅟(2 : R) • l 2 ![l 3 ![α, α, b], a]) -
          l 2 ![α, l 3 ![α, a, b]]) := by
  refine eq_of_two_smul_eq R ?_
  rw [linftyJacobiTerm_four_eq _ hge4]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, one_mul]
  rw [l3_swap_α01 hL hα (hL.mem_two hα ha) hb, l3_swap_α01 hL hα (hL.mem_two hα hb) ha,
    l3_move_αα hL hα (hL.mem_two ha hb), l2_swap_α_pred hL hα (hL.mem_three hα ha hb)]
  simp only [smul_smul, mul_neg, smul_sub, smul_add, smul_units_comm,
    mul_invOf_self, one_smul]
  rw [show p.negOnePow * (1 + p).negOnePow = -1 by
      rw [← Int.negOnePow_add]; exact Int.negOnePow_odd _ ⟨p, by ring⟩,
    Int.units_mul_self,
    show (q + p * q).negOnePow * (1 + q).negOnePow = -(p * q).negOnePow by
      rw [← Int.negOnePow_add]; exact Int.negOnePow_eq_neg_of_odd_sub ⟨q, by ring⟩,
    TauCeti.negOnePow_mul_negOnePow_of_even (c := p * q) ⟨1 + q, by ring⟩,
    show (p + q).negOnePow * (1 + p + q).negOnePow = -1 by
      rw [← Int.negOnePow_add]; exact Int.negOnePow_odd _ ⟨p + q, by ring⟩,
    Int.negOnePow_even (p + q + p + q) ⟨p + q, by ring⟩, Int.units_mul_self]
  simp only [Units.neg_smul, neg_neg, one_smul, two_rsmul R, units_nsmul_comm]
  abel

private lemma jacobi_five_ααα [Invertible (2 : R)] [Invertible (3 : R)]
    (hL : IsLInftyAlgebra ℒ l) (hge4 : ∀ ⦃k : ℕ⦄, 4 ≤ k → l k = 0)
    {α : L} (hα : α ∈ ℒ 1) {p q : ℤ} {a b : L} (ha : a ∈ ℒ p) (hb : b ∈ ℒ q) :
    (⅟(2 : R) * ⅟(3 : R)) • linftyJacobiTerm l 5 ![1, 1, 1, p, q] ![α, α, α, a, b] =
      -((⅟(2 : R) * ⅟(3 : R)) • l 3 ![l 3 ![α, α, α], a, b]) +
        ⅟(2 : R) • l 3 ![α, l 3 ![α, α, a], b] -
        (p * q).negOnePow • (⅟(2 : R) • l 3 ![α, l 3 ![α, α, b], a]) -
        ⅟(2 : R) • l 3 ![α, α, l 3 ![α, a, b]] := by
  refine eq_of_six_smul_eq R ?_
  rw [linftyJacobiTerm_five_eq _ hge4]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, one_mul]
  have h3αa : l 3 ![α, α, a] ∈ ℒ (p + 1) := by convert hL.mem_three hα hα ha using 2; ring
  have h3αb : l 3 ![α, α, b] ∈ ℒ (q + 1) := by convert hL.mem_three hα hα hb using 2; ring
  rw [l3_swap_α01_succ hL hα h3αa hb, l3_swap_α01_succ hL hα h3αb ha,
    l3_move_αα hL hα (hL.mem_three hα ha hb)]
  simp only [smul_smul, Int.negOnePow_add, Int.negOnePow_one, mul_assoc,
    Int.units_mul_self, mul_one, one_mul, mul_neg, neg_mul, neg_neg]
  simp only [mul_left_comm q.negOnePow, Int.units_mul_self, mul_one, Units.neg_smul, one_smul]
  simp only [smul_neg, smul_add, smul_sub, smul_units_comm, smul_smul,
    six_mul_invSix, six_mul_invTwo, one_smul]
  simp only [three_rsmul R, units_nsmul_comm]
  abel

private lemma linftyJacobiTerm_twistThreeOps_two [Invertible (2 : R)] [Invertible (3 : R)]
    (hL : IsLInftyAlgebra ℒ l) (hge4 : ∀ ⦃k : ℕ⦄, 4 ≤ k → l k = 0)
    {α : L} (hα : α ∈ ℒ 1) {d : Fin 2 → ℤ} {x : Fin 2 → L} (hx : ∀ a, x a ∈ ℒ (d a)) :
    linftyJacobiTerm (twistThreeOps l α) 2 d x =
      linftyJacobiTerm l 2 d x - linftyJacobiTerm l 3 ![1, d 0, d 1] ![α, x 0, x 1] +
        ⅟(2 : R) • linftyJacobiTerm l 4 ![1, 1, d 0, d 1] ![α, α, x 0, x 1] -
        (⅟(2 : R) * ⅟(3 : R)) •
          linftyJacobiTerm l 5 ![1, 1, 1, d 0, d 1] ![α, α, α, x 0, x 1] -
        l 3 ![linftyMCCurvatureThree l α, x 0, x 1] := by
  rw [linftyJacobiTerm_two_eq, linftyJacobiTerm_two_eq, linftyJacobiTerm_three_eq,
    jacobi_four_αα hL hge4 hα (hx 0) (hx 1), jacobi_five_ααα hL hge4 hα (hx 0) (hx 1)]
  have hf1 : (fun _ : Fin 1 ↦ α) = ![α] := by ext i; fin_cases i; rfl
  have hf2 : (fun _ : Fin 2 ↦ α) = ![α, α] := by ext i; fin_cases i <;> rfl
  have hf3 : (fun _ : Fin 3 ↦ α) = ![α, α, α] := by ext i; fin_cases i <;> rfl
  simp only [linftyMCCurvatureThree_def, hf1, hf2, hf3, twistThreeOps_one_apply,
    twistThreeOps_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, m3_add_left, m3_smul_left, m2_add_left, m2_smul_left,
    m1_add, one_mul]
  rw [l3_swap_α01_succ hL hα (hL.mem_one (hx 0)) (hx 1),
    l3_swap_α01_succ hL hα (hL.mem_one (hx 1)) (hx 0),
    l2_swap_α hL hα (hL.mem_two (hx 0) (hx 1))]
  simp only [smul_add, smul_neg, smul_smul, Units.neg_smul, Int.units_mul_self, one_smul,
    add_assoc]
  rw [TauCeti.negOnePow_mul_negOnePow_of_even (c := d 0 * d 1) ⟨d 1, by ring⟩]
  abel

private lemma jacobi_three_αα [Invertible (2 : R)]
    (hL : IsLInftyAlgebra ℒ l) {α : L} (hα : α ∈ ℒ 1) {p : ℤ} {a : L} (ha : a ∈ ℒ p) :
    ⅟(2 : R) • linftyJacobiTerm l 3 ![1, 1, p] ![α, α, a] =
      l 3 ![α, l 1 ![α], a] - ⅟(2 : R) • l 3 ![α, α, l 1 ![a]] +
        ⅟(2 : R) • l 2 ![l 2 ![α, α], a] - l 2 ![α, l 2 ![α, a]] -
        ⅟(2 : R) • l 1 ![l 3 ![α, α, a]] := by
  refine eq_of_two_smul_eq R ?_
  rw [linftyJacobiTerm_three_eq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, one_mul, mul_one, Int.negOnePow_one]
  have h2 : l 2 ![α, a] ∈ ℒ (p + 1) := by convert hL.mem_two hα ha using 2; ring
  rw [l3_swap_α01_succ hL hα (hL.mem_one hα) ha, l3_move_αα hL hα (hL.mem_one ha),
    l2_swap_α_succ hL hα h2]
  simp only [smul_smul, Int.negOnePow_add, Int.negOnePow_one, Int.units_mul_self, one_mul,
    neg_mul, neg_neg, Units.neg_smul, one_smul, smul_sub, smul_add, mul_invOf_self]
  simp only [two_rsmul R]
  abel

private lemma jacobi_four_ααα [Invertible (2 : R)] [Invertible (3 : R)]
    (hL : IsLInftyAlgebra ℒ l) (hge4 : ∀ ⦃k : ℕ⦄, 4 ≤ k → l k = 0)
    {α : L} (hα : α ∈ ℒ 1) {p : ℤ} {a : L} (ha : a ∈ ℒ p) :
    (⅟(2 : R) * ⅟(3 : R)) • linftyJacobiTerm l 4 ![1, 1, 1, p] ![α, α, α, a] =
      -(⅟(2 : R) • l 3 ![α, l 2 ![α, α], a]) + ⅟(2 : R) • l 3 ![α, α, l 2 ![α, a]] -
        (⅟(2 : R) * ⅟(3 : R)) • l 2 ![l 3 ![α, α, α], a] +
        ⅟(2 : R) • l 2 ![α, l 3 ![α, α, a]] := by
  refine eq_of_six_smul_eq R ?_
  rw [linftyJacobiTerm_four_eq _ hge4]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, one_mul, mul_one]
  have h3 : l 3 ![α, α, a] ∈ ℒ (p + 1) := by convert hL.mem_three hα hα ha using 2; ring
  rw [l3_swap_α01_succ hL hα (hL.mem_two hα hα) ha, l3_move_αα hL hα (hL.mem_two hα ha),
    l2_swap_α_succ hL hα h3]
  simp only [Int.negOnePow_add, Int.negOnePow_one, Int.units_mul_self, mul_one,
    one_mul, mul_neg, neg_mul, neg_neg, Units.neg_smul, one_smul]
  simp only [smul_smul, Int.units_mul_self, smul_add, smul_sub, smul_neg,
    six_mul_invSix, six_mul_invTwo, one_smul]
  simp only [three_rsmul R]
  abel

private lemma jacobi_five_αααα [Invertible (2 : R)] [Invertible (3 : R)]
    (hL : IsLInftyAlgebra ℒ l) (hge4 : ∀ ⦃k : ℕ⦄, 4 ≤ k → l k = 0)
    {α : L} (hα : α ∈ ℒ 1) {p : ℤ} {a : L} (ha : a ∈ ℒ p) :
    (⅟(2 : R) * ⅟(2 : R) * ⅟(2 : R) * ⅟(3 : R)) •
        linftyJacobiTerm l 5 ![1, 1, 1, 1, p] ![α, α, α, α, a] =
      (⅟(2 : R) * ⅟(3 : R)) • l 3 ![α, l 3 ![α, α, α], a] -
        (⅟(2 : R) * ⅟(2 : R)) • l 3 ![α, α, l 3 ![α, α, a]] := by
  refine eq_of_c24_smul_eq R ?_
  rw [linftyJacobiTerm_five_eq _ hge4]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons,
    one_mul, mul_one]
  have h3α : l 3 ![α, α, α] ∈ ℒ (1 + 1) := by convert hL.mem_three hα hα hα using 2; ring
  have h3a : l 3 ![α, α, a] ∈ ℒ (p + 1) := by convert hL.mem_three hα hα ha using 2; ring
  rw [l3_swap_α01_succ hL hα h3α ha, l3_move_αα hL hα h3a]
  simp only [Int.negOnePow_add, Int.negOnePow_one, Int.units_mul_self, mul_one, one_mul,
    mul_neg, neg_mul, neg_neg, Units.neg_smul, one_smul, smul_sub, smul_add, smul_neg,
    smul_smul, c24_mul_inv24, c24_mul_invSix, c24_mul_invFour, one_smul]
  simp only [four_rsmul R, six_rsmul R]
  abel

private lemma linftyJacobiTerm_twistThreeOps_one [Invertible (2 : R)] [Invertible (3 : R)]
    (hL : IsLInftyAlgebra ℒ l) (hge4 : ∀ ⦃k : ℕ⦄, 4 ≤ k → l k = 0)
    {α : L} (hα : α ∈ ℒ 1) {d : Fin 1 → ℤ} {x : Fin 1 → L} (hx : ∀ a, x a ∈ ℒ (d a)) :
    linftyJacobiTerm (twistThreeOps l α) 1 d x =
      linftyJacobiTerm l 1 d x - linftyJacobiTerm l 2 ![1, d 0] ![α, x 0] +
        ⅟(2 : R) • linftyJacobiTerm l 3 ![1, 1, d 0] ![α, α, x 0] -
        (⅟(2 : R) * ⅟(3 : R)) • linftyJacobiTerm l 4 ![1, 1, 1, d 0] ![α, α, α, x 0] +
        (⅟(2 : R) * ⅟(2 : R) * ⅟(2 : R) * ⅟(3 : R)) •
          linftyJacobiTerm l 5 ![1, 1, 1, 1, d 0] ![α, α, α, α, x 0] -
        l 2 ![linftyMCCurvatureThree l α, x 0] -
        l 3 ![α, linftyMCCurvatureThree l α, x 0] := by
  rw [linftyJacobiTerm_one_eq, linftyJacobiTerm_one_eq, linftyJacobiTerm_two_eq,
    jacobi_three_αα hL hα (hx 0), jacobi_four_ααα hL hge4 hα (hx 0),
    jacobi_five_αααα hL hge4 hα (hx 0)]
  have hf1 : (fun _ : Fin 1 ↦ α) = ![α] := by ext i; fin_cases i; rfl
  have hf2 : (fun _ : Fin 2 ↦ α) = ![α, α] := by ext i; fin_cases i <;> rfl
  have hf3 : (fun _ : Fin 3 ↦ α) = ![α, α, α] := by ext i; fin_cases i <;> rfl
  simp only [linftyMCCurvatureThree_def, hf1, hf2, hf3, twistThreeOps_one_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, m1_add, m1_smul, m2_add_left, m2_smul_left,
    m3_add_mid, m3_smul_mid, smul_add, smul_smul, one_mul]
  rw [l2_swap_α_succ hL hα (hL.mem_one (hx 0)), smul_smul, Int.units_mul_self, one_smul]
  abel

end TwistingProofs

/-! ### 3. Main twisting theorems -/

section TwistingMain

/-- **Getzler's Maurer--Cartan twisting theorem**: for a `3`-bracket $L_\infty$-algebra
`(L, ℒ, l)` over a commutative ring `R` with `2` and `3` invertible, twisting by a degree-`1`
Maurer--Cartan element `α ∈ ℒ 1` (`linftyMCCurvatureThree l α = 0`) yields a `3`-bracket
$L_\infty$-algebra `twistThreeOps l α`. -/
theorem isLInftyAlgebra_twistThreeOps {R L : Type*} [CommRing R] [Invertible (2 : R)]
    [Invertible (3 : R)] [AddCommGroup L] [Module R L]
    {ℒ : ℤ → Submodule R L} {l : ∀ k : ℕ, MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ L) L}
    (hL : IsLInftyAlgebra ℒ l) (hge4 : ∀ ⦃k : ℕ⦄, 4 ≤ k → l k = 0)
    {α : L} (hα : α ∈ ℒ 1) (hMC : linftyMCCurvatureThree l α = 0) :
    IsLInftyAlgebra ℒ (twistThreeOps l α) := by
  refine isLInftyAlgebra_of_three ℒ (twistThreeOps l α) (twistThreeOps_zero l α)
    (fun k hk ↦ twistThreeOps_of_four_le l α hk) ?_ ?_ ?_
  · intro k hk1 hk3 d x hx
    rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl
    · rw [fin1_eq_vec x, twistThreeOps_one_apply]
      simpa [Fin.sum_univ_one] using add_mem
        (add_mem (hL.mem_one (hx 0)) (by convert hL.mem_two hα (hx 0) using 2; ring))
        (Submodule.smul_mem _ _ (by convert hL.mem_three hα hα (hx 0) using 2; ring))
    · rw [fin2_eq_vec x, twistThreeOps_two_apply]
      simpa [Fin.sum_univ_two] using add_mem (hL.mem_two (hx 0) (hx 1))
        (by convert hL.mem_three hα (hx 0) (hx 1) using 2; ring)
    · rw [twistThreeOps_three]; exact hL.bracket_mem (k := 3) (by decide) hx
  · intro k hk1 hk3 σ d x hx
    rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl
    · obtain rfl : σ = 1 := Subsingleton.elim σ 1; simp
    · refine skew_of_swap2 (twistThreeOps l α 2) (fun d x hx ↦ ?_) σ hx
      simp only [twistThreeOps_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hL.two_swap (hx 0) (hx 1), hL.three_swap_12 hα (hx 0) (hx 1), smul_add]
    · rw [twistThreeOps_three]; exact hL.skew (k := 3) (by decide) σ hx
  · intro n hn1 hn5 d x hx
    rcases (by omega : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5) with
      rfl | rfl | rfl | rfl | rfl
    · rw [linftyJacobiTerm_twistThreeOps_one hL hge4 hα hx, hMC,
        (l 2).map_coord_zero 0 rfl, (l 3).map_coord_zero 1 rfl,
        hL.jacobi (n := 1) (by decide) hx,
        hL.jacobi (n := 2) (by decide) (d := ![1, d 0]) (x := ![α, x 0])
          (fun i ↦ by fin_cases i <;> first | exact hα | exact hx 0),
        hL.jacobi (n := 3) (by decide) (d := ![1, 1, d 0]) (x := ![α, α, x 0])
          (fun i ↦ by fin_cases i <;> first | exact hα | exact hx 0),
        hL.jacobi (n := 4) (by decide) (d := ![1, 1, 1, d 0]) (x := ![α, α, α, x 0])
          (fun i ↦ by fin_cases i <;> first | exact hα | exact hx 0),
        hL.jacobi (n := 5) (by decide) (d := ![1, 1, 1, 1, d 0]) (x := ![α, α, α, α, x 0])
          (fun i ↦ by fin_cases i <;> first | exact hα | exact hx 0)]
      simp
    · rw [linftyJacobiTerm_twistThreeOps_two hL hge4 hα hx, hMC, (l 3).map_coord_zero 0 rfl,
        hL.jacobi (n := 2) (by decide) hx,
        hL.jacobi (n := 3) (by decide) (d := ![1, d 0, d 1]) (x := ![α, x 0, x 1])
          (fun i ↦ by fin_cases i <;> first | exact hα | exact hx _),
        hL.jacobi (n := 4) (by decide) (d := ![1, 1, d 0, d 1]) (x := ![α, α, x 0, x 1])
          (fun i ↦ by fin_cases i <;> first | exact hα | exact hx _),
        hL.jacobi (n := 5) (by decide) (d := ![1, 1, 1, d 0, d 1]) (x := ![α, α, α, x 0, x 1])
          (fun i ↦ by fin_cases i <;> first | exact hα | exact hx _)]
      simp
    · rw [linftyJacobiTerm_twistThreeOps_three hL hge4 hα hx, hL.jacobi (n := 3) (by decide) hx,
        hL.jacobi (n := 4) (by decide) (d := ![1, d 0, d 1, d 2]) (x := ![α, x 0, x 1, x 2])
          (fun i ↦ by fin_cases i <;> first | exact hα | exact hx _),
        hL.jacobi (n := 5) (by decide) (d := ![1, 1, d 0, d 1, d 2])
          (x := ![α, α, x 0, x 1, x 2])
          (fun i ↦ by fin_cases i <;> first | exact hα | exact hx _)]
      simp
    · rw [linftyJacobiTerm_twistThreeOps_four hL hge4 hα hx, hL.jacobi (n := 4) (by decide) hx,
        hL.jacobi (n := 5) (by decide) (d := ![1, d 0, d 1, d 2, d 3])
          (x := ![α, x 0, x 1, x 2, x 3])
          (fun i ↦ by fin_cases i <;> first | exact hα | exact hx _)]
      simp
    · have h5 := hL.jacobi (n := 5) (by decide) hx
      rwa [linftyJacobiTerm_five_eq _ (fun k hk ↦ twistThreeOps_of_four_le l α hk),
        twistThreeOps_three, ← linftyJacobiTerm_five_eq _ hge4]

/-- **Curvature shift identity** for `twistThreeOps`: for homogeneous degree-`1` elements
`α, β ∈ ℒ 1` of an $L_\infty$-algebra `(L, ℒ, l)` with `2` and `3` invertible,
`linftyMCCurvatureThree (twistThreeOps l α) β =
linftyMCCurvatureThree l (α + β) - linftyMCCurvatureThree l α`. -/
theorem linftyMCCurvature_twistThreeOps {R L : Type*} [CommRing R] [Invertible (2 : R)]
    [Invertible (3 : R)] [AddCommGroup L] [Module R L]
    {ℒ : ℤ → Submodule R L} {l : ∀ k : ℕ, MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ L) L}
    (hL : IsLInftyAlgebra ℒ l) {α β : L} (hα : α ∈ ℒ 1) (hβ : β ∈ ℒ 1) :
    linftyMCCurvatureThree (twistThreeOps l α) β =
      linftyMCCurvatureThree l (α + β) - linftyMCCurvatureThree l α := by
  refine eq_of_six_smul_eq R ?_
  have hf1 : ∀ v : L, (fun _ : Fin 1 ↦ v) = ![v] := fun v ↦ by ext i; fin_cases i; rfl
  have hf2 : ∀ v : L, (fun _ : Fin 2 ↦ v) = ![v, v] := fun v ↦ by ext i; fin_cases i <;> rfl
  have hf3 : ∀ v : L, (fun _ : Fin 3 ↦ v) = ![v, v, v] := fun v ↦ by ext i; fin_cases i <;> rfl
  have h2swap : l 2 ![β, α] = l 2 ![α, β] := by rw [hL.two_swap hα hβ]; simp
  have h3_αβα : l 3 ![α, β, α] = l 3 ![α, α, β] := by rw [hL.three_swap_12 hα hα hβ]; simp
  have h3_βαα : l 3 ![β, α, α] = l 3 ![α, α, β] := l3_move_αα hL hα hβ
  have h3_βαβ : l 3 ![β, α, β] = l 3 ![α, β, β] := by rw [hL.three_swap_01 hα hβ hβ]; simp
  have h3_ββα : l 3 ![β, β, α] = l 3 ![α, β, β] := (l3_move_αα hL hβ hα).symm
  simp only [linftyMCCurvatureThree_def, hf1, hf2, hf3, twistThreeOps_one_apply,
    twistThreeOps_two_apply, twistThreeOps_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    m1_add, m2_add_left, m2_add_right, m3_add_left, m3_add_mid, m3_add_right,
    h2swap, h3_αβα, h3_βαα, h3_βαβ, h3_ββα, smul_add, smul_sub, smul_smul,
    six_mul_invSix, six_mul_invTwo, one_smul]
  simp only [three_rsmul R, six_rsmul R]
  abel

/-- Over a field `K` with `2` and `3` invertible, if `α` is a Maurer--Cartan element of a
`3`-bracket $L_\infty$-algebra `(L, ℒ, l)`, then `β` is a Maurer--Cartan element of the twisted
$L_\infty$-algebra `twistThreeOps l α` if and only if `α + β` is a Maurer--Cartan element
of `l`. -/
theorem isLInftyMC_twistThreeOps_iff {K L : Type*} [Field K] [Invertible (2 : K)]
    [Invertible (3 : K)] [AddCommGroup L] [Module K L]
    {ℒ : ℤ → Submodule K L} {l : ∀ k : ℕ, MultilinearMap (RingHom.id K) (fun _ : Fin k ↦ L) L}
    (hL : IsLInftyAlgebra ℒ l) (hge4 : ∀ ⦃k : ℕ⦄, 4 ≤ k → l k = 0)
    {α : L} (hMC : IsLInftyMC K ℒ l α) (β : L) :
    IsLInftyMC K ℒ (twistThreeOps l α) β ↔ IsLInftyMC K ℒ l (α + β) := by
  have hge4' : ∀ ⦃k : ℕ⦄, 4 ≤ k → twistThreeOps l α k = 0 := fun k hk ↦
    twistThreeOps_of_four_le l α hk
  rw [isLInftyMC_iff_three hge4', isLInftyMC_iff_three hge4]
  have h6 : (2 : K)⁻¹ * (3 : K)⁻¹ = (6 : K)⁻¹ := by
    rw [← mul_inv, show (2 : K) * 3 = 6 by norm_num]
  have hcurv : ∀ (m : ∀ k : ℕ, MultilinearMap (RingHom.id K) (fun _ : Fin k ↦ L) L) (v : L),
      m 1 (fun _ ↦ v) + (2 : K)⁻¹ • m 2 (fun _ ↦ v) + (6 : K)⁻¹ • m 3 (fun _ ↦ v) =
        linftyMCCurvatureThree m v := fun m v ↦ by
    simp only [linftyMCCurvatureThree_def, invOf_eq_inv, h6]
  have hα : α ∈ ℒ 1 := ((isLInftyMC_iff_three hge4 α).mp hMC).1
  have hMC3 : linftyMCCurvatureThree l α = 0 := by
    simpa only [hcurv] using ((isLInftyMC_iff_three hge4 α).mp hMC).2
  rw [hcurv, hcurv]
  refine ⟨fun ⟨hβ, hc⟩ ↦ ⟨add_mem hα hβ, ?_⟩, fun ⟨hαβ, hc⟩ ↦ ?_⟩
  · have hs := linftyMCCurvature_twistThreeOps hL hα hβ
    rw [hc, hMC3, sub_zero] at hs; exact hs.symm
  · have hβ : β ∈ ℒ 1 := by simpa using sub_mem hαβ hα
    have hs := linftyMCCurvature_twistThreeOps hL hα hβ
    rw [hc, hMC3, sub_self] at hs; exact ⟨hβ, hs⟩

end TwistingMain

/-! ### 3. Nontrivial witness over `ℚ` -/

section Witnesses

private def subCoordZero (n : ℕ) (j : Fin n) : Submodule ℚ (Fin n → ℚ) where
  carrier := {x | x j = 0}
  zero_mem' := rfl
  add_mem' := by intro a b ha hb; simp_all
  smul_mem' := by intro c a ha; simp_all

private lemma mem_subCoordZero {n : ℕ} {j : Fin n} {x : Fin n → ℚ} :
    x ∈ subCoordZero n j ↔ x j = 0 :=
  Iff.rfl

private def gradingTwo : ℤ → Submodule ℚ (Fin 2 → ℚ)
  | 1 => subCoordZero 2 1
  | 2 => subCoordZero 2 0
  | _ => ⊥

private lemma mem_gradingTwo_one {x : Fin 2 → ℚ} : x ∈ gradingTwo 1 ↔ x 1 = 0 :=
  mem_subCoordZero

private lemma mem_gradingTwo_two {x : Fin 2 → ℚ} : x ∈ gradingTwo 2 ↔ x 0 = 0 :=
  mem_subCoordZero

private lemma mem_gradingTwo_ne_one {p : ℤ} {x : Fin 2 → ℚ} (hx : x ∈ gradingTwo p)
    (hp : p ≠ 1) : x 0 = 0 := by
  by_cases hp2 : p = 2
  · subst hp2; exact mem_gradingTwo_two.mp hx
  · have hbot : gradingTwo p = ⊥ := by rcases p with (_ | _ | n) | n <;> simp_all [gradingTwo]
    rw [hbot, Submodule.mem_bot] at hx; simp [hx]

private def lin1 (c : ℚ) : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) :=
  (LinearMap.proj 0).smulRight ![0, c]

private def lin2 (c : ℚ) : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) :=
  (LinearMap.proj 0).smulRight (lin1 c)

private def lin3 (c : ℚ) :
    (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) :=
  (LinearMap.proj 0).smulRight (lin2 c)

@[simp] private lemma lin1_apply (c : ℚ) (x : Fin 2 → ℚ) : lin1 c x = ![0, x 0 * c] := by
  ext i; fin_cases i <;> simp [lin1]

@[simp] private lemma lin2_apply (c : ℚ) (x y : Fin 2 → ℚ) :
    lin2 c x y = ![0, x 0 * (y 0 * c)] := by
  ext i; fin_cases i <;> simp [lin2]

@[simp] private lemma lin3_apply (c : ℚ) (x y z : Fin 2 → ℚ) :
    lin3 c x y z = ![0, x 0 * (y 0 * (z 0 * c))] := by
  ext i; fin_cases i <;> simp [lin3]

/-- Nontrivial witness for Getzler's Maurer--Cartan twisting over `ℚ`: a `3`-bracket
$L_\infty$-algebra `(Fin 2 → ℚ, ℒ, l)` and a nonzero Maurer--Cartan element `α = ![1, 0]` whose
twisted structure `twistThreeOps l α` is a `3`-bracket $L_\infty$-algebra with all three brackets
`1, 2, 3` nonzero. -/
private theorem witness_twistThreeOps_rat :
    ∃ (ℒ : ℤ → Submodule ℚ (Fin 2 → ℚ))
      (l : ∀ k : ℕ, MultilinearMap (RingHom.id ℚ) (fun _ : Fin k ↦ (Fin 2 → ℚ)) (Fin 2 → ℚ))
      (α : Fin 2 → ℚ),
      α ≠ 0 ∧ IsLInftyAlgebra ℒ l ∧ (∀ ⦃k : ℕ⦄, 4 ≤ k → l k = 0) ∧
        IsLInftyMC ℚ ℒ l α ∧ IsLInftyAlgebra ℒ (twistThreeOps l α) ∧
        twistThreeOps l α 1 ≠ 0 ∧ twistThreeOps l α 2 ≠ 0 ∧ twistThreeOps l α 3 ≠ 0 := by
  let l : ∀ k : ℕ, MultilinearMap (RingHom.id ℚ) (fun _ : Fin k ↦ (Fin 2 → ℚ)) (Fin 2 → ℚ)
    | 1 => ofUnary (lin1 1) | 2 => ofBinary (lin2 (-6)) | 3 => ofTernary (lin3 12)
    | 0 | _ + 4 => 0
  have hge4 : ∀ ⦃k : ℕ⦄, 4 ≤ k → l k = 0 := fun {k} hk ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; rfl
  have h2z : ∀ {d : Fin 2 → ℤ} {x : Fin 2 → (Fin 2 → ℚ)},
      (∀ i, x i ∈ gradingTwo (d i)) → ¬(d 0 = 1 ∧ d 1 = 1) → l 2 x = 0 := fun {d x} hx hd ↦ by
    have : x 0 0 = 0 ∨ x 1 0 = 0 := by
      by_cases h0 : d 0 = 1
      · exact Or.inr (mem_gradingTwo_ne_one (hx 1) fun h1 ↦ hd ⟨h0, h1⟩)
      · exact Or.inl (mem_gradingTwo_ne_one (hx 0) h0)
    rcases this with h | h <;> ext i <;> fin_cases i <;> simp [l, ofBinary_apply, h]
  have h3z : ∀ {d : Fin 3 → ℤ} {x : Fin 3 → (Fin 2 → ℚ)},
      (∀ i, x i ∈ gradingTwo (d i)) → ¬(d 0 = 1 ∧ d 1 = 1 ∧ d 2 = 1) → l 3 x = 0 :=
    fun {d x} hx hd ↦ by
      have : x 0 0 = 0 ∨ x 1 0 = 0 ∨ x 2 0 = 0 := by
        by_cases h0 : d 0 = 1
        · by_cases h1 : d 1 = 1
          · exact Or.inr (Or.inr (mem_gradingTwo_ne_one (hx 2) fun h2 ↦ hd ⟨h0, h1, h2⟩))
          · exact Or.inr (Or.inl (mem_gradingTwo_ne_one (hx 1) h1))
        · exact Or.inl (mem_gradingTwo_ne_one (hx 0) h0)
      rcases this with h | h | h <;> ext i <;> fin_cases i <;> simp [l, ofTernary_apply, h]
  have hL : IsLInftyAlgebra gradingTwo l := by
    refine isLInftyAlgebra_of_three gradingTwo l rfl hge4 ?_ ?_ ?_
    · intro k hk1 hk3 d x hx
      rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl
      · by_cases hd : d 0 = 1
        · rw [show (∑ a : Fin 1, d a) + (2 - ↑(1 : ℕ)) = 2 by simp [hd], mem_gradingTwo_two]
          simp [l, ofUnary_apply]
        · have h0 := mem_gradingTwo_ne_one (hx 0) hd
          have : l 1 x = 0 := by ext i; fin_cases i <;> simp [l, ofUnary_apply, h0]
          rw [this]; exact zero_mem _
      · by_cases hd : d 0 = 1 ∧ d 1 = 1
        · rw [show (∑ a : Fin 2, d a) + (2 - ↑(2 : ℕ)) = 2 by
            simp [Fin.sum_univ_two, hd.1, hd.2], mem_gradingTwo_two]
          simp [l, ofBinary_apply]
        · rw [h2z hx hd]; exact zero_mem _
      · by_cases hd : d 0 = 1 ∧ d 1 = 1 ∧ d 2 = 1
        · rw [show (∑ a : Fin 3, d a) + (2 - ↑(3 : ℕ)) = 2 by
            simp [Fin.sum_univ_three, hd.1, hd.2.1, hd.2.2], mem_gradingTwo_two]
          simp [l, ofTernary_apply]
        · rw [h3z hx hd]; exact zero_mem _
    · intro k hk1 hk3 σ d x hx
      rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl
      · obtain rfl : σ = 1 := Subsingleton.elim σ 1; simp
      · refine skew_of_swap2 (l 2) (fun d x hx ↦ ?_) σ hx
        by_cases hd : d 0 = 1 ∧ d 1 = 1
        · rw [hd.1, hd.2, mul_one, Int.negOnePow_one, neg_neg, one_smul]
          ext i; fin_cases i <;> simp [l, ofBinary_apply]; ring
        · rw [h2z (d := ![d 1, d 0]) (x := ![x 1, x 0])
            (fun i ↦ by fin_cases i <;> [exact hx 1; exact hx 0]) (fun ⟨h1, h0⟩ ↦ hd ⟨h0, h1⟩),
            h2z (d := d) (x := ![x 0, x 1])
            (fun i ↦ by fin_cases i <;> [exact hx 0; exact hx 1]) hd, smul_zero]
      · refine skew_of_swap3 (l 3) (fun d x hx ↦ ?_) (fun d x hx ↦ ?_) σ hx
        · by_cases hd : d 0 = 1 ∧ d 1 = 1 ∧ d 2 = 1
          · rw [hd.1, hd.2.1, mul_one, Int.negOnePow_one, neg_neg, one_smul]
            ext i; fin_cases i <;> simp [l, ofTernary_apply]; ring
          · rw [h3z (d := ![d 1, d 0, d 2]) (x := ![x 1, x 0, x 2])
              (fun i ↦ by fin_cases i <;> [exact hx 1; exact hx 0; exact hx 2])
              (fun ⟨h1, h0, h2⟩ ↦ hd ⟨h0, h1, h2⟩),
              h3z (d := d) (x := ![x 0, x 1, x 2])
              (fun i ↦ by fin_cases i <;> [exact hx 0; exact hx 1; exact hx 2]) hd, smul_zero]
        · by_cases hd : d 0 = 1 ∧ d 1 = 1 ∧ d 2 = 1
          · rw [hd.2.1, hd.2.2, mul_one, Int.negOnePow_one, neg_neg, one_smul]
            ext i; fin_cases i <;> simp [l, ofTernary_apply, -mul_eq_mul_left_iff]; ring
          · rw [h3z (d := ![d 0, d 2, d 1]) (x := ![x 0, x 2, x 1])
              (fun i ↦ by fin_cases i <;> [exact hx 0; exact hx 2; exact hx 1])
              (fun ⟨h0, h2, h1⟩ ↦ hd ⟨h0, h1, h2⟩),
              h3z (d := d) (x := ![x 0, x 1, x 2])
              (fun i ↦ by fin_cases i <;> [exact hx 0; exact hx 1; exact hx 2]) hd, smul_zero]
    · intro n _ _ d x _
      have hl0 : ∀ (k : ℕ) (y : Fin k → (Fin 2 → ℚ)), (l k y) 0 = 0 := fun k y ↦ by
        rcases k with _ | _ | _ | _ | m
        · rfl
        · simp [l, ofUnary_apply]
        · simp [l, ofBinary_apply]
        · simp [l, ofTernary_apply]
        · rw [hge4 (k := m + 4) (by omega)]; rfl
      have hz_all : ∀ (m : ℕ) (hm : 0 < m) (y : Fin m → (Fin 2 → ℚ)),
          y ⟨0, hm⟩ 0 = 0 → l m y = 0 := fun m hm y hy0 ↦ by
        rcases (by omega : m = 1 ∨ m = 2 ∨ m = 3 ∨ 4 ≤ m) with rfl | rfl | rfl | hm4
        · have hy : y 0 0 = 0 := hy0; ext r; fin_cases r <;> simp [l, ofUnary_apply, hy]
        · have hy : y 0 0 = 0 := hy0; ext r; fin_cases r <;> simp [l, ofBinary_apply, hy]
        · have hy : y 0 0 = 0 := hy0; ext r; fin_cases r <;> simp [l, ofTernary_apply, hy]
        · rw [hge4 hm4]; rfl
      have hcomp : ∀ (k : ℕ) (σ : Equiv.Perm (Fin n)) (hk : k ≤ n),
          linftyJacobiSummand l k hk σ x = 0 := fun k σ hk ↦ by
        rw [linftyJacobiSummand_def]
        exact hz_all (n + 1 - k) (by omega) _ (hl0 k _)
      rw [linftyJacobiTerm_def]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [Finset.sum_eq_zero fun σ _ ↦ by rw [hcomp (j.1 + 1) σ (by omega), smul_zero], smul_zero]
  let α : Fin 2 → ℚ := ![1, 0]
  have hα : α ∈ gradingTwo 1 := mem_gradingTwo_one.mpr rfl
  have hMC3 : linftyMCCurvatureThree l α = 0 := by
    ext i; fin_cases i <;>
      simp [linftyMCCurvatureThree_def, l, ofUnary_apply, ofBinary_apply, ofTernary_apply, α]
    norm_num
  have hMC : IsLInftyMC ℚ gradingTwo l α := (isLInftyMC_iff_three hge4 α).mpr
    ⟨hα, by norm_num [linftyMCCurvatureThree_def] at hMC3 ⊢; exact hMC3⟩
  refine ⟨gradingTwo, l, α, fun h ↦ by simpa [α] using congrFun h 0, hL, hge4, hMC,
    isLInftyAlgebra_twistThreeOps hL hge4 hα hMC3, ?_, ?_, ?_⟩
  · intro h; have := congrFun (congrArg (fun m ↦ m ![α]) h) 1
    simp [twistThreeOps_one_apply, l, ofUnary_apply, ofBinary_apply, ofTernary_apply, α] at this
    norm_num at this
  · intro h; have := congrFun (congrArg (fun m ↦ m ![α, α]) h) 1
    simp [twistThreeOps_two_apply, l, ofBinary_apply, ofTernary_apply, α] at this
    norm_num at this
  · intro h; have := congrFun (congrArg (fun m ↦ m ![α, α, α]) h) 1
    simp [twistThreeOps_three, l, ofTernary_apply, α] at this

end Witnesses

end PaperLib.LInfty
