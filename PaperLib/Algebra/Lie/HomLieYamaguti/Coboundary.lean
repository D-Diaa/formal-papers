module

public import PaperLib.Algebra.Lie.HomLieYamaguti.Cochain
import PaperLib.Algebra.Lie.LieYamaguti.Derivation
import Mathlib.Tactic.Abel

/-!
# Yamaguti Coboundary Operators and `δ² = 0` for Hom-Lie-Yamaguti Algebras

Formalizes the Yamaguti coboundary operators `deltaI`, `deltaII`, `delta`, and `deltaOne` for a
multiplicative Hom-Lie-Yamaguti algebra `(L : HomLieYamaguti R A)` with coefficients in a
representation `(M : HomLieYamagutiRepresentation L V)`, together with explicit low-degree
evaluation formulas and the all-degree cochain complex identity `δ² = 0` (`delta_comp_delta` and
`delta_comp_deltaOne`).

All declarations are proved under standard Lean axioms.
-/

public section

namespace PaperLib.Algebra.Lie

universe u v w

/-! ### Twist Iterates, Snoc Cochains, and Pair Helpers -/

section TwistHelpers
open LieYamagutiCochain (pairTuple pairOddTuple)
open Function (update)
open Fin (removeNth init last castSucc)
variable {R : Type u} {A : Type v} {V : Type w}
variable [CommRing R] [AddCommGroup A] [Module R A] [AddCommGroup V] [Module R V]
private lemma twist_pow_succ_apply (T : Module.End R A) (k : ℕ) (x : A) :
    (T ^ (k + 1)) x = T ((T ^ k) x) := by rw [pow_succ']; rfl
private lemma twist_pow_comm (T : Module.End R A) (k : ℕ) (x : A) :
    (T ^ k) (T x) = T ((T ^ k) x) := by
  rw [← mul_apply_eq_comp, ← pow_succ, pow_succ', mul_apply_eq_comp]
private lemma twist_pow_add_two (T : Module.End R A) (d : ℕ) (x : A) :
    (T ^ d) ((T ^ 2) x) = (T ^ (d + 2)) x := by rw [← mul_apply_eq_comp, ← pow_add]
private lemma twist_twist_pow (T : Module.End R A) (d : ℕ) (x : A) :
    T (T ((T ^ d) x)) = (T ^ (d + 2)) x := by rw [← twist_pow_succ_apply, ← twist_pow_succ_apply]
private lemma twist_sq_eq (T : Module.End R A) : T ^ 2 = T ∘ₗ T := by rw [sq]; rfl
private lemma twist_pow_bracket (L : HomLieYamaguti R A) [L.IsMultiplicative] (k : ℕ) (x y : A) :
    (L.twist ^ k) (L.bracket x y) = L.bracket ((L.twist ^ k) x) ((L.twist ^ k) y) := by
  induction k with | zero => simp | succ k ih =>
    simp only [twist_pow_succ_apply, ih, HomLieYamaguti.IsMultiplicative.map_bracket]
private lemma twist_pow_ternary (L : HomLieYamaguti R A) [L.IsMultiplicative] (k : ℕ)
    (x y z : A) : (L.twist ^ k) (L.ternary x y z) =
      L.ternary ((L.twist ^ k) x) ((L.twist ^ k) y) ((L.twist ^ k) z) := by
  induction k with | zero => simp | succ k ih =>
    simp only [twist_pow_succ_apply, ih, HomLieYamaguti.IsMultiplicative.map_ternary]
private lemma cochain_map_twist_pow {L : HomLieYamaguti R A}
    {M : HomLieYamagutiRepresentation L V} {m : ℕ} (f : HomLieYamagutiCochain L M m) (k : ℕ)
    (x : Fin m → A) : f.1 ((L.twist ^ k) ∘ x) = (M.twist ^ k) (f.1 x) := by
  induction k with | zero => simp | succ k ih =>
    have hcomp : (L.twist ^ (k + 1)) ∘ x = L.twist ∘ ((L.twist ^ k) ∘ x) :=
      funext fun i ↦ twist_pow_succ_apply L.twist k (x i)
    rw [hcomp, HomLieYamagutiCochain.map_twist, ih, pow_succ', mul_apply_eq_comp]
private def pairMap {n : ℕ} (S : A →ₗ[R] A) (Y : Fin n → A × A) : Fin n → A × A :=
  fun i ↦ (S (Y i).1, S (Y i).2)
private lemma pairMap_comp {n : ℕ} (S₁ S₂ : A →ₗ[R] A) (Y : Fin n → A × A) :
    pairMap S₁ (pairMap S₂ Y) = pairMap (S₁ ∘ₗ S₂) Y := rfl
private lemma pairMap_init {n : ℕ} (S : A →ₗ[R] A) (X : Fin (n + 1) → A × A) :
    pairMap S (init X) = init (pairMap S X) := rfl
private lemma pairMap_removeNth {n : ℕ} (S : A →ₗ[R] A) (k : Fin (n + 1))
    (X : Fin (n + 1) → A × A) : pairMap S (removeNth k X) = removeNth k (pairMap S X) := rfl
private lemma pairMap_update {n : ℕ} (S : A →ₗ[R] A) (Y : Fin n → A × A) (r : Fin n) (u : A × A) :
    pairMap S (update Y r u) = update (pairMap S Y) r (S u.1, S u.2) := by
  funext k; by_cases hk : k = r <;> simp [pairMap, hk]
private lemma pairMap_update_mk {n : ℕ} (S : A →ₗ[R] A) (Y : Fin n → A × A) (r : Fin n) (a b : A) :
    update (pairMap S Y) r (S a, S b) = pairMap S (update Y r (a, b)) :=
  (pairMap_update S Y r (a, b)).symm
private lemma pairTuple_pairMap {n : ℕ} (S : A →ₗ[R] A) (Y : Fin n → A × A) :
    pairTuple (pairMap S Y) = S ∘ pairTuple Y := (LieYamagutiCochain.pairTuple_comp S Y).symm
private lemma pairOddTuple_pairMap {n : ℕ} (S : A →ₗ[R] A) (Y : Fin n → A × A) (z : A) :
    pairOddTuple (pairMap S Y) (S z) = S ∘ pairOddTuple Y z :=
  (LieYamagutiCochain.pairOddTuple_comp S Y z).symm
private lemma cochain_pairOddTuple_twist_pow {L : HomLieYamaguti R A}
    {M : HomLieYamagutiRepresentation L V} {n : ℕ} (g : HomLieYamagutiCochain L M (2 * n + 1))
    (k : ℕ) (Y : Fin n → A × A) (z : A) :
    g.1 (pairOddTuple (pairMap (L.twist ^ k) Y) ((L.twist ^ k) z)) =
      (M.twist ^ k) (g.1 (pairOddTuple Y z)) := by rw [pairOddTuple_pairMap, cochain_map_twist_pow]
private lemma cochain_pairOddTuple_twist_sq {L : HomLieYamaguti R A}
    {M : HomLieYamagutiRepresentation L V} {n : ℕ} (g : HomLieYamagutiCochain L M (2 * n + 1))
    (Y : Fin n → A × A) (z : A) :
    g.1 (pairOddTuple (pairMap (L.twist ^ 2) Y) ((L.twist ^ 2) z)) =
      (M.twist ∘ₗ M.twist) (g.1 (pairOddTuple Y z)) := by
  rw [cochain_pairOddTuple_twist_pow, sq, mul_apply_eq_comp]; rfl
private lemma cochain_pairTuple_twist_sq {L : HomLieYamaguti R A}
    {M : HomLieYamagutiRepresentation L V} {n : ℕ} (f : HomLieYamagutiCochain L M (2 * n))
    (Y : Fin n → A × A) : f.1 (pairTuple (pairMap (L.twist ^ 2) Y)) =
      (M.twist ∘ₗ M.twist) (f.1 (pairTuple Y)) := by
  rw [pairTuple_pairMap, cochain_map_twist_pow, sq, mul_apply_eq_comp]; rfl
omit [AddCommGroup A] in
private lemma fin_snoc_update {m : ℕ} (y : Fin m → A) (w : A) (i : Fin m) (u : A) :
    (Fin.snoc (update y i u) w : Fin (m + 1) → A) =
      update (Fin.snoc y w : Fin (m + 1) → A) i.castSucc u := by
  ext j; refine Fin.lastCases ?_ (fun k ↦ by by_cases hk : k = i <;> simp [hk]) j
  rw [Fin.snoc_last, Function.update_of_ne (Fin.castSucc_ne_last i).symm, Fin.snoc_last]
omit [AddCommGroup A] in
private lemma fin_snoc_eq_update_last {m : ℕ} (y : Fin m → A) (w₀ u : A) :
    (Fin.snoc y u : Fin (m + 1) → A) = update (Fin.snoc y w₀ : Fin (m + 1) → A) (last m) u := by
  ext j; exact Fin.lastCases (by simp) (fun k ↦ by simp) j
private def snocCochain {n : ℕ} (g : LieYamagutiCochain R A V (2 * n + 1)) (w : A) :
    LieYamagutiCochain R A V (2 * n) where
  toFun y := g (Fin.snoc y w)
  map_update_add' {inst} y i a b := by
    rw [Subsingleton.elim inst (instDecidableEqFin (2 * n)), fin_snoc_update, g.map_update_add,
      ← fin_snoc_update, ← fin_snoc_update]
  map_update_smul' {inst} y i r a := by
    rw [Subsingleton.elim inst (instDecidableEqFin (2 * n)), fin_snoc_update, g.map_update_smul,
      ← fin_snoc_update]; rfl
  map_pair_eq_zero' y i hi heq := by
    apply g.map_pair_eq_zero (i := i) (by omega)
    have h0 : (⟨2 * i, by omega⟩ : Fin (2 * n + 1)) =
        (⟨2 * i, Nat.lt_of_succ_lt hi⟩ : Fin (2 * n)).castSucc := rfl
    have h1 : (⟨2 * i + 1, by omega⟩ : Fin (2 * n + 1)) =
        (⟨2 * i + 1, hi⟩ : Fin (2 * n)).castSucc := rfl
    rw [h0, h1, Fin.snoc_castSucc, Fin.snoc_castSucc]; exact heq
@[simp] private lemma snocCochain_pairTuple {n : ℕ} (g : LieYamagutiCochain R A V (2 * n + 1))
    (w : A) (Y : Fin n → A × A) : snocCochain g w (pairTuple Y) = g (pairOddTuple Y w) :=
  congrArg g (funext fun j ↦ Fin.lastCases (by simp [LieYamagutiCochain.pairOddTuple_last])
    (fun i ↦ by simp [LieYamagutiCochain.pairOddTuple_castSucc]) j)
private lemma snocCochain_add_cochain {n : ℕ} (g₁ g₂ : LieYamagutiCochain R A V (2 * n + 1))
    (w : A) : snocCochain (g₁ + g₂) w = snocCochain g₁ w + snocCochain g₂ w := rfl
private lemma snocCochain_smul_cochain {n : ℕ} (c : R) (g : LieYamagutiCochain R A V (2 * n + 1))
    (w : A) : snocCochain (c • g) w = c • snocCochain g w := rfl
private lemma snocCochain_add_last {n : ℕ} (g : LieYamagutiCochain R A V (2 * n + 1))
    (w₁ w₂ : A) : snocCochain g (w₁ + w₂) = snocCochain g w₁ + snocCochain g w₂ := by
  ext y; change g (Fin.snoc y (w₁ + w₂)) = g (Fin.snoc y w₁) + g (Fin.snoc y w₂)
  rw [fin_snoc_eq_update_last y w₁ (w₁ + w₂), g.map_update_add,
    ← fin_snoc_eq_update_last y w₁ w₁, ← fin_snoc_eq_update_last y w₁ w₂]
private lemma snocCochain_smul_last {n : ℕ} (g : LieYamagutiCochain R A V (2 * n + 1)) (c : R)
    (w : A) : snocCochain g (c • w) = c • snocCochain g w := by
  ext y; change g (Fin.snoc y (c • w)) = c • g (Fin.snoc y w)
  rw [fin_snoc_eq_update_last y w (c • w), g.map_update_smul, ← fin_snoc_eq_update_last y w w]
private lemma fin_init_update_last {α : Type*} {m : ℕ} (X : Fin (m + 1) → α) (u : α) :
    init (update X (last m) u) = init X := funext fun k ↦ by simp [Fin.init_def]
private lemma fin_init_update_castSucc {α : Type*} {m : ℕ} (X : Fin (m + 1) → α) (i : Fin m)
    (u : α) : init (update X i.castSucc u) = update (init X) i u :=
  funext fun k ↦ by by_cases hk : k = i <;> simp [Fin.init_def, hk]
private lemma fin_init_removeNth_castSucc {α : Type*} {m : ℕ} (X : Fin (m + 2) → α)
    (k : Fin (m + 1)) : init (removeNth k.castSucc X) = removeNth k (init X) := by
  funext i; simp only [Fin.init_def, Fin.removeNth_apply]; congr 1; ext
  simp only [Fin.succAbove, Fin.val_castSucc, Fin.lt_def]; split_ifs <;> simp
private lemma fin_removeNth_castSucc_last {α : Type*} {m : ℕ} (X : Fin (m + 2) → α)
    (k : Fin (m + 1)) : removeNth k.castSucc X (last m) = X (last (m + 1)) := by
  simp only [Fin.removeNth_apply]; congr 1; ext
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_last]
  split_ifs with h
  · exfalso; have := Fin.isLt k; omega
  · simp
private lemma fin_removeNth_castSucc_castSucc {α : Type*} {m : ℕ} (X : Fin (m + 2) → α)
    (k : Fin (m + 1)) (s : Fin m) : removeNth k.castSucc X s.castSucc = removeNth k (init X) s := by
  rw [← fin_init_removeNth_castSucc]; rfl
private lemma cochain_ext_pairEven {n : ℕ} {f₁ f₂ : LieYamagutiCochain R A V (2 * n)}
    (h : ∀ X : Fin n → A × A, f₁ (pairTuple X) = f₂ (pairTuple X)) : f₁ = f₂ :=
  LieYamagutiCochain.ext fun x ↦ by
    rw [← LieYamagutiCochain.pairTuple_tuplePairs (n := n) x]; exact h _
private lemma cochain_ext_pairOdd {n : ℕ} {g₁ g₂ : LieYamagutiCochain R A V (2 * n + 1)}
    (h : ∀ (X : Fin n → A × A) (z : A), g₁ (pairOddTuple X z) = g₂ (pairOddTuple X z)) :
    g₁ = g₂ :=
  LieYamagutiCochain.ext fun x ↦ by
    rw [← LieYamagutiCochain.pairOddTuple_init_last (n := n) x]; exact h _ _
end TwistHelpers

/-! ### Hom-Pair-Contraction and Tail Operators -/

section HomOperators
open LieYamagutiCochain (pairTuple pairOddTuple tuplePairs ofPairsEven ofPairsOdd)
open Function (update update_self update_of_ne)
open Fin (removeNth init last castSucc castSucc_ne_last removeNth_update
  removeNth_update_succAbove ne_succAbove exists_succAbove_eq)
open Finset (sum_add_distrib smul_sum sum_const_zero)
open HomLieYamaguti (IsMultiplicative)
variable {R : Type u} {A : Type v} {V : Type w}
variable [CommRing R] [AddCommGroup A] [Module R A] [AddCommGroup V] [Module R V]
private def homPairTripleOp (L : HomLieYamaguti R A) (X : A × A) : A →ₗ[R] A := L.ternary X.1 X.2
@[simp] private lemma homPairTripleOp_apply (L : HomLieYamaguti R A) (X : A × A) (z : A) :
    homPairTripleOp L X z = L.ternary X.1 X.2 z := rfl
@[simp] private lemma homPairTripleOp_add_left (L : HomLieYamaguti R A) (a₁ a₂ b : A) :
    homPairTripleOp L (a₁ + a₂, b) = homPairTripleOp L (a₁, b) + homPairTripleOp L (a₂, b) :=
  LinearMap.ext fun _ ↦ by simp
@[simp] private lemma homPairTripleOp_smul_left (L : HomLieYamaguti R A) (c : R) (a b : A) :
    homPairTripleOp L (c • a, b) = c • homPairTripleOp L (a, b) := LinearMap.ext fun _ ↦ by simp
@[simp] private lemma homPairTripleOp_add_right (L : HomLieYamaguti R A) (a b₁ b₂ : A) :
    homPairTripleOp L (a, b₁ + b₂) = homPairTripleOp L (a, b₁) + homPairTripleOp L (a, b₂) :=
  LinearMap.ext fun _ ↦ by simp
@[simp] private lemma homPairTripleOp_smul_right (L : HomLieYamaguti R A) (c : R) (a b : A) :
    homPairTripleOp L (a, c • b) = c • homPairTripleOp L (a, b) := LinearMap.ext fun _ ↦ by simp
@[simp] private lemma homPairTripleOp_self (L : HomLieYamaguti R A) (a : A) :
    homPairTripleOp L (a, a) = 0 := LinearMap.ext fun _ ↦ by simp
@[simp] private lemma dOp_add_left {L : HomLieYamaguti R A}
    (M : HomLieYamagutiRepresentation L V) (x₁ x₂ y : A) :
    M.dOp (x₁ + x₂) y = M.dOp x₁ y + M.dOp x₂ y :=
  LinearMap.ext fun _ ↦ by simp [HomLieYamagutiRepresentation.dOp_apply]; abel
@[simp] private lemma dOp_smul_left {L : HomLieYamaguti R A}
    (M : HomLieYamagutiRepresentation L V) (c : R) (x y : A) :
    M.dOp (c • x) y = c • M.dOp x y :=
  LinearMap.ext fun _ ↦ by simp [HomLieYamagutiRepresentation.dOp_apply]; module
@[simp] private lemma dOp_add_right {L : HomLieYamaguti R A}
    (M : HomLieYamagutiRepresentation L V) (x y₁ y₂ : A) :
    M.dOp x (y₁ + y₂) = M.dOp x y₁ + M.dOp x y₂ :=
  LinearMap.ext fun _ ↦ by simp [HomLieYamagutiRepresentation.dOp_apply]; abel
@[simp] private lemma dOp_smul_right {L : HomLieYamaguti R A}
    (M : HomLieYamagutiRepresentation L V) (c : R) (x y : A) :
    M.dOp x (c • y) = c • M.dOp x y :=
  LinearMap.ext fun _ ↦ by simp [HomLieYamagutiRepresentation.dOp_apply]; module
@[simp] private lemma dOp_self {L : HomLieYamaguti R A}
    (M : HomLieYamagutiRepresentation L V) (a : A) : M.dOp a a = 0 :=
  LinearMap.ext fun _ ↦ by simp [HomLieYamagutiRepresentation.dOp_apply]
private lemma twist_sq_comp_homPairTripleOp (L : HomLieYamaguti R A) [L.IsMultiplicative]
    (X : A × A) : (L.twist ^ 2) ∘ₗ homPairTripleOp L X =
      homPairTripleOp L ((L.twist ^ 2) X.1, (L.twist ^ 2) X.2) ∘ₗ (L.twist ^ 2) :=
  LinearMap.ext fun _ ↦ by
    simp only [LinearMap.comp_apply, homPairTripleOp_apply, twist_pow_ternary]
private lemma homPairTripleOp_comm_twist (L : HomLieYamaguti R A) (X Y : A × A) (t : A) :
    L.ternary ((L.twist ^ 2) X.1) ((L.twist ^ 2) X.2) (L.ternary Y.1 Y.2 t) -
      L.ternary ((L.twist ^ 2) Y.1) ((L.twist ^ 2) Y.2) (L.ternary X.1 X.2 t) =
      L.ternary (L.ternary X.1 X.2 Y.1) ((L.twist ^ 2) Y.2) ((L.twist ^ 2) t) +
        L.ternary ((L.twist ^ 2) Y.1) (L.ternary X.1 X.2 Y.2) ((L.twist ^ 2) t) := by
  have h := L.ternary_leibniz X.1 X.2 Y.1 Y.2 t; simp only [← twist_sq_eq] at h; rw [h]; abel
private def homPairActEven {n : ℕ} (f : LieYamagutiCochain R A V (2 * n))
    (S T : A →ₗ[R] A) (r : Fin n) (Y : Fin n → A × A) : V :=
  f (pairTuple (update (pairMap S Y) r (T (Y r).1, S (Y r).2))) +
    f (pairTuple (update (pairMap S Y) r (S (Y r).1, T (Y r).2)))
private lemma homPairActEven_zero_op {n : ℕ} (f : LieYamagutiCochain R A V (2 * n))
    (S : A →ₗ[R] A) (r : Fin n) (Y : Fin n → A × A) : homPairActEven f S 0 r Y = 0 := by
  simp only [homPairActEven, LinearMap.zero_apply]
  rw [f.map_coord_zero ⟨2 * r.val, by omega⟩ (by simp),
    f.map_coord_zero ⟨2 * r.val + 1, by omega⟩ (by simp), add_zero]
private lemma homPairActEven_add_op {n : ℕ} (f : LieYamagutiCochain R A V (2 * n))
    (S T₁ T₂ : A →ₗ[R] A) (r : Fin n) (Y : Fin n → A × A) :
    homPairActEven f S (T₁ + T₂) r Y = homPairActEven f S T₁ r Y + homPairActEven f S T₂ r Y := by
  simp only [homPairActEven, LinearMap.add_apply]
  rw [f.map_pairTuple_update_add_left, f.map_pairTuple_update_add_right]; abel
private lemma homPairActEven_smul_op {n : ℕ} (f : LieYamagutiCochain R A V (2 * n))
    (S : A →ₗ[R] A) (c : R) (T : A →ₗ[R] A) (r : Fin n) (Y : Fin n → A × A) :
    homPairActEven f S (c • T) r Y = c • homPairActEven f S T r Y := by
  simp only [homPairActEven, LinearMap.smul_apply]
  rw [f.map_pairTuple_update_smul_left, f.map_pairTuple_update_smul_right, smul_add]
private lemma homPairActEven_add_cochain {n : ℕ} (f₁ f₂ : LieYamagutiCochain R A V (2 * n))
    (S T : A →ₗ[R] A) (r : Fin n) (Y : Fin n → A × A) :
    homPairActEven (f₁ + f₂) S T r Y = homPairActEven f₁ S T r Y + homPairActEven f₂ S T r Y := by
  simp only [homPairActEven, LieYamagutiCochain.add_apply]; abel
private lemma homPairActEven_smul_cochain {n : ℕ} (c : R) (f : LieYamagutiCochain R A V (2 * n))
    (S T : A →ₗ[R] A) (r : Fin n) (Y : Fin n → A × A) :
    homPairActEven (c • f) S T r Y = c • homPairActEven f S T r Y := by
  simp only [homPairActEven, LieYamagutiCochain.smul_apply, smul_add]
private lemma homPairActEven_update_add_left {n : ℕ} (f : LieYamagutiCochain R A V (2 * n))
    (S T : A →ₗ[R] A) (r Yk : Fin n) (Y : Fin n → A × A) (a₁ a₂ b : A) :
    homPairActEven f S T r (update Y Yk (a₁ + a₂, b)) =
      homPairActEven f S T r (update Y Yk (a₁, b)) +
        homPairActEven f S T r (update Y Yk (a₂, b)) := by
  simp only [homPairActEven, pairMap_update]; rcases eq_or_ne r Yk with rfl | h
  · simp [f.map_pairTuple_update_add_left]; abel
  · simp [update_of_ne h, Function.update_comm h.symm, f.map_pairTuple_update_add_left]; abel
private lemma homPairActEven_update_smul_left {n : ℕ} (f : LieYamagutiCochain R A V (2 * n))
    (S T : A →ₗ[R] A) (r Yk : Fin n) (Y : Fin n → A × A) (c : R) (a b : A) :
    homPairActEven f S T r (update Y Yk (c • a, b)) =
      c • homPairActEven f S T r (update Y Yk (a, b)) := by
  simp only [homPairActEven, pairMap_update]; rcases eq_or_ne r Yk with rfl | h
  · simp [f.map_pairTuple_update_smul_left, smul_add]
  · simp [update_of_ne h, Function.update_comm h.symm, f.map_pairTuple_update_smul_left, smul_add]
private lemma homPairActEven_update_add_right {n : ℕ} (f : LieYamagutiCochain R A V (2 * n))
    (S T : A →ₗ[R] A) (r Yk : Fin n) (Y : Fin n → A × A) (a b₁ b₂ : A) :
    homPairActEven f S T r (update Y Yk (a, b₁ + b₂)) =
      homPairActEven f S T r (update Y Yk (a, b₁)) +
        homPairActEven f S T r (update Y Yk (a, b₂)) := by
  simp only [homPairActEven, pairMap_update]; rcases eq_or_ne r Yk with rfl | h
  · simp [f.map_pairTuple_update_add_right]; abel
  · simp [update_of_ne h, Function.update_comm h.symm, f.map_pairTuple_update_add_right]; abel
private lemma homPairActEven_update_smul_right {n : ℕ} (f : LieYamagutiCochain R A V (2 * n))
    (S T : A →ₗ[R] A) (r Yk : Fin n) (Y : Fin n → A × A) (c : R) (a b : A) :
    homPairActEven f S T r (update Y Yk (a, c • b)) =
      c • homPairActEven f S T r (update Y Yk (a, b)) := by
  simp only [homPairActEven, pairMap_update]; rcases eq_or_ne r Yk with rfl | h
  · simp [f.map_pairTuple_update_smul_right, smul_add]
  · simp [update_of_ne h, Function.update_comm h.symm, f.map_pairTuple_update_smul_right, smul_add]
private lemma homPairActEven_pair_zero {n : ℕ} (f : LieYamagutiCochain R A V (2 * n))
    (S T : A →ₗ[R] A) (r Yk : Fin n) (Y : Fin n → A × A) (a : A) :
    homPairActEven f S T r (update Y Yk (a, a)) = 0 := by
  simp only [homPairActEven, pairMap_update]; rcases eq_or_ne r Yk with rfl | h
  · simp only [Function.update_idem, update_self]
    rw [f.map_pairTuple_pair_antisymm (pairMap S Y) r (T a) (S a), add_neg_cancel]
  · simp [update_of_ne h, Function.update_comm h.symm, f.map_pairTuple_pair_zero]
private def homTailBI {L : HomLieYamaguti R A} (M : HomLieYamagutiRepresentation L V)
    (d : ℕ) {n : ℕ} :
    LieYamagutiCochain R A V (2 * n + 1) →ₗ[R] LieYamagutiCochain R A V (2 * n + 2) where
  toFun g := ofPairsEven
    (fun X ↦ M.rho ((L.twist ^ d) (X (last n)).1) (g (pairOddTuple (init X) (X (last n)).2)) -
        M.rho ((L.twist ^ d) (X (last n)).2) (g (pairOddTuple (init X) (X (last n)).1)) -
        g (pairOddTuple (pairMap L.twist (init X)) (L.bracket (X (last n)).1 (X (last n)).2)))
    (fun _ k _ _ _ ↦ Fin.lastCases (by simp only [fin_init_update_last, update_self, map_add,
        LinearMap.add_apply, g.map_pairOddTuple_update_add_last]; abel)
      (fun i ↦ by simp only [fin_init_update_castSucc, update_of_ne (castSucc_ne_last i).symm,
        pairMap_update, map_add, g.map_pairOddTuple_update_add_left]; abel) k)
    (fun _ k _ _ _ ↦ Fin.lastCases (by simp only [fin_init_update_last, update_self, map_smul,
        LinearMap.smul_apply, g.map_pairOddTuple_update_smul_last, smul_sub])
      (fun i ↦ by simp only [fin_init_update_castSucc, update_of_ne (castSucc_ne_last i).symm,
        pairMap_update, map_smul, g.map_pairOddTuple_update_smul_left, smul_sub]) k)
    (fun _ k _ _ _ ↦ Fin.lastCases (by simp only [fin_init_update_last, update_self, map_add,
        LinearMap.add_apply, g.map_pairOddTuple_update_add_last]; abel)
      (fun i ↦ by simp only [fin_init_update_castSucc, update_of_ne (castSucc_ne_last i).symm,
        pairMap_update, map_add, g.map_pairOddTuple_update_add_right]; abel) k)
    (fun _ k _ _ _ ↦ Fin.lastCases (by simp only [fin_init_update_last, update_self, map_smul,
        LinearMap.smul_apply, g.map_pairOddTuple_update_smul_last, smul_sub])
      (fun i ↦ by simp only [fin_init_update_castSucc, update_of_ne (castSucc_ne_last i).symm,
        pairMap_update, map_smul, g.map_pairOddTuple_update_smul_right, smul_sub]) k)
    (fun _ k _ ↦ Fin.lastCases (by
        simp only [fin_init_update_last, update_self, sub_self, HomLieYamaguti.bracket_self_apply,
          zero_sub]
        rw [LieYamagutiCochain.map_coord_zero _ (last (2 * n)) (by simp), neg_zero])
      (fun i ↦ by simp only [fin_init_update_castSucc, update_of_ne (castSucc_ne_last i).symm,
        pairMap_update, g.map_pairOddTuple_pair_zero, map_zero, sub_self]) k)
  map_add' _ _ := LieYamagutiCochain.ext fun _ ↦ by simp; abel
  map_smul' _ _ := LieYamagutiCochain.ext fun _ ↦ by simp; module
@[simp] private lemma homTailBI_pairTuple {L : HomLieYamaguti R A}
    (M : HomLieYamagutiRepresentation L V) (d : ℕ) {n : ℕ}
    (g : LieYamagutiCochain R A V (2 * n + 1)) (X : Fin (n + 1) → A × A) :
    homTailBI M d g (pairTuple X) =
      M.rho ((L.twist ^ d) (X (last n)).1) (g (pairOddTuple (init X) (X (last n)).2)) -
        M.rho ((L.twist ^ d) (X (last n)).2) (g (pairOddTuple (init X) (X (last n)).1)) -
        g (pairOddTuple (pairMap L.twist (init X)) (L.bracket (X (last n)).1 (X (last n)).2)) := by
  rw [homTailBI, LinearMap.coe_mk, AddHom.coe_mk, LieYamagutiCochain.ofPairsEven_pairTuple]
private def homTailBII {L : HomLieYamaguti R A} (M : HomLieYamagutiRepresentation L V)
    (d : ℕ) {n : ℕ} :
    LieYamagutiCochain R A V (2 * n + 1) →ₗ[R] LieYamagutiCochain R A V (2 * n + 3) where
  toFun g := ofPairsOdd
    (fun X z ↦ M.theta ((L.twist ^ d) (X (last n)).2) ((L.twist ^ d) z)
          (g (pairOddTuple (init X) (X (last n)).1)) -
        M.theta ((L.twist ^ d) (X (last n)).1) ((L.twist ^ d) z)
          (g (pairOddTuple (init X) (X (last n)).2)))
    (fun _ _ k _ _ _ ↦ Fin.lastCases (by simp only [fin_init_update_last, update_self, map_add,
        LinearMap.add_apply, g.map_pairOddTuple_update_add_last]; abel)
      (fun i ↦ by simp only [fin_init_update_castSucc, update_of_ne (castSucc_ne_last i).symm,
        g.map_pairOddTuple_update_add_left, map_add]; abel) k)
    (fun _ _ k _ _ _ ↦ Fin.lastCases (by simp only [fin_init_update_last, update_self, map_smul,
        LinearMap.smul_apply, g.map_pairOddTuple_update_smul_last, smul_sub])
      (fun i ↦ by simp only [fin_init_update_castSucc, update_of_ne (castSucc_ne_last i).symm,
        g.map_pairOddTuple_update_smul_left, map_smul, smul_sub]) k)
    (fun _ _ k _ _ _ ↦ Fin.lastCases (by simp only [fin_init_update_last, update_self, map_add,
        LinearMap.add_apply, g.map_pairOddTuple_update_add_last]; abel)
      (fun i ↦ by simp only [fin_init_update_castSucc, update_of_ne (castSucc_ne_last i).symm,
        g.map_pairOddTuple_update_add_right, map_add]; abel) k)
    (fun _ _ k _ _ _ ↦ Fin.lastCases (by simp only [fin_init_update_last, update_self, map_smul,
        LinearMap.smul_apply, g.map_pairOddTuple_update_smul_last, smul_sub])
      (fun i ↦ by simp only [fin_init_update_castSucc, update_of_ne (castSucc_ne_last i).symm,
        g.map_pairOddTuple_update_smul_right, map_smul, smul_sub]) k)
    (fun _ _ _ ↦ by simp; abel) (fun _ _ _ ↦ by simp; module)
    (fun _ _ k _ ↦ Fin.lastCases (by simp only [fin_init_update_last, update_self, sub_self])
      (fun i ↦ by simp only [fin_init_update_castSucc, update_of_ne (castSucc_ne_last i).symm,
        g.map_pairOddTuple_pair_zero, map_zero, sub_self]) k)
  map_add' _ _ := LieYamagutiCochain.ext fun _ ↦ by simp; abel
  map_smul' _ _ := LieYamagutiCochain.ext fun _ ↦ by simp; module
@[simp] private lemma homTailBII_pairOddTuple {L : HomLieYamaguti R A}
    (M : HomLieYamagutiRepresentation L V) (d : ℕ) {n : ℕ}
    (g : LieYamagutiCochain R A V (2 * n + 1)) (X : Fin (n + 1) → A × A) (z : A) :
    homTailBII M d g (pairOddTuple X z) =
      M.theta ((L.twist ^ d) (X (last n)).2) ((L.twist ^ d) z)
          (g (pairOddTuple (init X) (X (last n)).1)) -
        M.theta ((L.twist ^ d) (X (last n)).1) ((L.twist ^ d) z)
          (g (pairOddTuple (init X) (X (last n)).2)) := by
  rw [homTailBII, LinearMap.coe_mk, AddHom.coe_mk, LieYamagutiCochain.ofPairsOdd_pairOddTuple]
private def homPairDerivEven {L : HomLieYamaguti R A}
    (M : HomLieYamagutiRepresentation L V) {n : ℕ} (d : ℕ) (k : Fin (n + 1)) :
    LieYamagutiCochain R A V (2 * n) →ₗ[R] LieYamagutiCochain R A V (2 * n + 2) where
  toFun f := ofPairsEven
    (fun X ↦ M.dOp ((L.twist ^ d) (X k).1) ((L.twist ^ d) (X k).2) (f (pairTuple (removeNth k X)))
      - ∑ r ∈ Finset.univ.filter (fun r : Fin n ↦ k.val ≤ r.val),
          homPairActEven f (L.twist ^ 2) (homPairTripleOp L (X k)) r (removeNth k X))
    (fun _ j _ _ _ ↦ by
      rcases eq_or_ne j k with rfl | hj
      · simp only [update_self, removeNth_update, map_add, dOp_add_left, LinearMap.add_apply,
          homPairTripleOp_add_left, homPairActEven_add_op, sum_add_distrib]; abel
      · obtain ⟨r₀, rfl⟩ := exists_succAbove_eq hj
        simp only [update_of_ne (ne_succAbove k r₀), removeNth_update_succAbove, map_add,
          f.map_pairTuple_update_add_left, homPairActEven_update_add_left, sum_add_distrib]; abel)
    (fun _ j _ _ _ ↦ by
      rcases eq_or_ne j k with rfl | hj
      · simp only [update_self, removeNth_update, map_smul, dOp_smul_left, LinearMap.smul_apply,
          homPairTripleOp_smul_left, homPairActEven_smul_op, smul_sum, smul_sub]
      · obtain ⟨r₀, rfl⟩ := exists_succAbove_eq hj
        simp only [update_of_ne (ne_succAbove k r₀), removeNth_update_succAbove, map_smul,
          f.map_pairTuple_update_smul_left, homPairActEven_update_smul_left, smul_sum, smul_sub])
    (fun _ j _ _ _ ↦ by
      rcases eq_or_ne j k with rfl | hj
      · simp only [update_self, removeNth_update, map_add, dOp_add_right, LinearMap.add_apply,
          homPairTripleOp_add_right, homPairActEven_add_op, sum_add_distrib]; abel
      · obtain ⟨r₀, rfl⟩ := exists_succAbove_eq hj
        simp only [update_of_ne (ne_succAbove k r₀), removeNth_update_succAbove, map_add,
          f.map_pairTuple_update_add_right, homPairActEven_update_add_right, sum_add_distrib]; abel)
    (fun _ j _ _ _ ↦ by
      rcases eq_or_ne j k with rfl | hj
      · simp only [update_self, removeNth_update, map_smul, dOp_smul_right, LinearMap.smul_apply,
          homPairTripleOp_smul_right, homPairActEven_smul_op, smul_sum, smul_sub]
      · obtain ⟨r₀, rfl⟩ := exists_succAbove_eq hj
        simp only [update_of_ne (ne_succAbove k r₀), removeNth_update_succAbove, map_smul,
          f.map_pairTuple_update_smul_right, homPairActEven_update_smul_right, smul_sum, smul_sub])
    (fun _ j _ ↦ by
      rcases eq_or_ne j k with rfl | hj
      · simp only [update_self, removeNth_update, dOp_self, LinearMap.zero_apply,
          homPairTripleOp_self, homPairActEven_zero_op, sum_const_zero, sub_self]
      · obtain ⟨r₀, rfl⟩ := exists_succAbove_eq hj
        simp only [update_of_ne (ne_succAbove k r₀), removeNth_update_succAbove, map_zero,
          f.map_pairTuple_pair_zero, homPairActEven_pair_zero, sum_const_zero, sub_self])
  map_add' _ _ := LieYamagutiCochain.ext fun _ ↦ by
    simp [homPairActEven_add_cochain, sum_add_distrib]; abel
  map_smul' _ _ := LieYamagutiCochain.ext fun _ ↦ by
    simp [homPairActEven_smul_cochain, smul_sum, smul_sub]
@[simp] private lemma homPairDerivEven_pairTuple {L : HomLieYamaguti R A}
    (M : HomLieYamagutiRepresentation L V) {n : ℕ} (d : ℕ) (k : Fin (n + 1))
    (f : LieYamagutiCochain R A V (2 * n)) (X : Fin (n + 1) → A × A) :
    homPairDerivEven M d k f (pairTuple X) =
      M.dOp ((L.twist ^ d) (X k).1) ((L.twist ^ d) (X k).2) (f (pairTuple (removeNth k X))) -
        ∑ r ∈ Finset.univ.filter (fun r : Fin n ↦ k.val ≤ r.val),
          homPairActEven f (L.twist ^ 2) (homPairTripleOp L (X k)) r (removeNth k X) := by
  rw [homPairDerivEven, LinearMap.coe_mk, AddHom.coe_mk, LieYamagutiCochain.ofPairsEven_pairTuple]
private def homPairDerivOdd {L : HomLieYamaguti R A}
    (M : HomLieYamagutiRepresentation L V) {n : ℕ} (d : ℕ) (k : Fin (n + 1)) :
    LieYamagutiCochain R A V (2 * n + 1) →ₗ[R] LieYamagutiCochain R A V (2 * n + 3) where
  toFun g := ofPairsOdd
    (fun X z ↦ M.dOp ((L.twist ^ d) (X k).1) ((L.twist ^ d) (X k).2)
          (g (pairOddTuple (removeNth k X) z)) -
        (∑ r ∈ Finset.univ.filter (fun r : Fin n ↦ k.val ≤ r.val),
          homPairActEven (snocCochain g ((L.twist ^ 2) z)) (L.twist ^ 2)
            (homPairTripleOp L (X k)) r (removeNth k X)) -
        g (pairOddTuple (pairMap (L.twist ^ 2) (removeNth k X)) (homPairTripleOp L (X k) z)))
    (fun _ _ j _ _ _ ↦ by
      rcases eq_or_ne j k with rfl | hj
      · simp only [update_self, removeNth_update, map_add, dOp_add_left, LinearMap.add_apply,
          homPairTripleOp_add_left, homPairActEven_add_op, sum_add_distrib,
          g.map_pairOddTuple_update_add_last]; abel
      · obtain ⟨r₀, rfl⟩ := exists_succAbove_eq hj
        simp only [update_of_ne (ne_succAbove k r₀), removeNth_update_succAbove, pairMap_update,
          map_add, g.map_pairOddTuple_update_add_left, homPairActEven_update_add_left,
          sum_add_distrib]; abel)
    (fun _ _ j _ _ _ ↦ by
      rcases eq_or_ne j k with rfl | hj
      · simp only [update_self, removeNth_update, map_smul, dOp_smul_left, LinearMap.smul_apply,
          homPairTripleOp_smul_left, homPairActEven_smul_op, smul_sum,
          g.map_pairOddTuple_update_smul_last, smul_sub]
      · obtain ⟨r₀, rfl⟩ := exists_succAbove_eq hj
        simp only [update_of_ne (ne_succAbove k r₀), removeNth_update_succAbove, pairMap_update,
          map_smul, g.map_pairOddTuple_update_smul_left, homPairActEven_update_smul_left,
          smul_sum, smul_sub])
    (fun _ _ j _ _ _ ↦ by
      rcases eq_or_ne j k with rfl | hj
      · simp only [update_self, removeNth_update, map_add, dOp_add_right, LinearMap.add_apply,
          homPairTripleOp_add_right, homPairActEven_add_op, sum_add_distrib,
          g.map_pairOddTuple_update_add_last]; abel
      · obtain ⟨r₀, rfl⟩ := exists_succAbove_eq hj
        simp only [update_of_ne (ne_succAbove k r₀), removeNth_update_succAbove, pairMap_update,
          map_add, g.map_pairOddTuple_update_add_right, homPairActEven_update_add_right,
          sum_add_distrib]; abel)
    (fun _ _ j _ _ _ ↦ by
      rcases eq_or_ne j k with rfl | hj
      · simp only [update_self, removeNth_update, map_smul, dOp_smul_right, LinearMap.smul_apply,
          homPairTripleOp_smul_right, homPairActEven_smul_op, smul_sum,
          g.map_pairOddTuple_update_smul_last, smul_sub]
      · obtain ⟨r₀, rfl⟩ := exists_succAbove_eq hj
        simp only [update_of_ne (ne_succAbove k r₀), removeNth_update_succAbove, pairMap_update,
          map_smul, g.map_pairOddTuple_update_smul_right, homPairActEven_update_smul_right,
          smul_sum, smul_sub])
    (fun _ _ _ ↦ by simp only [map_add, g.map_pairOddTuple_update_add_last, snocCochain_add_last,
        homPairActEven_add_cochain, sum_add_distrib]; abel)
    (fun _ _ _ ↦ by simp only [map_smul, g.map_pairOddTuple_update_smul_last, snocCochain_smul_last,
        homPairActEven_smul_cochain, smul_sum, smul_sub])
    (fun _ _ j _ ↦ by
      rcases eq_or_ne j k with rfl | hj
      · simp only [removeNth_update, update_self, dOp_self, LinearMap.zero_apply,
          homPairTripleOp_self, homPairActEven_zero_op, sum_const_zero, sub_zero, zero_sub]
        rw [g.map_coord_zero (last (2 * n)) (by simp), neg_zero]
      · obtain ⟨r₀, rfl⟩ := exists_succAbove_eq hj
        simp only [update_of_ne (ne_succAbove k r₀), removeNth_update_succAbove, pairMap_update,
          g.map_pairOddTuple_pair_zero, map_zero, homPairActEven_pair_zero, sum_const_zero,
          sub_self])
  map_add' _ _ := LieYamagutiCochain.ext fun _ ↦ by
    simp [snocCochain_add_cochain, homPairActEven_add_cochain, sum_add_distrib]; abel
  map_smul' _ _ := LieYamagutiCochain.ext fun _ ↦ by
    simp [snocCochain_smul_cochain, homPairActEven_smul_cochain, smul_sum, smul_sub]
@[simp] private lemma homPairDerivOdd_pairOddTuple {L : HomLieYamaguti R A}
    (M : HomLieYamagutiRepresentation L V) {n : ℕ} (d : ℕ) (k : Fin (n + 1))
    (g : LieYamagutiCochain R A V (2 * n + 1)) (X : Fin (n + 1) → A × A) (z : A) :
    homPairDerivOdd M d k g (pairOddTuple X z) =
      M.dOp ((L.twist ^ d) (X k).1) ((L.twist ^ d) (X k).2) (g (pairOddTuple (removeNth k X) z)) -
        (∑ r ∈ Finset.univ.filter (fun r : Fin n ↦ k.val ≤ r.val),
          homPairActEven (snocCochain g ((L.twist ^ 2) z)) (L.twist ^ 2)
            (homPairTripleOp L (X k)) r (removeNth k X)) -
        g (pairOddTuple (pairMap (L.twist ^ 2) (removeNth k X)) (homPairTripleOp L (X k) z)) := by
  rw [homPairDerivOdd, LinearMap.coe_mk, AddHom.coe_mk, LieYamagutiCochain.ofPairsOdd_pairOddTuple]
private lemma homTailBI_mem {L : HomLieYamaguti R A} [L.IsMultiplicative]
    (M : HomLieYamagutiRepresentation L V) (d : ℕ) {n : ℕ}
    (g : HomLieYamagutiCochain L M (2 * n + 1)) :
    homTailBI M d g.1 ∈ HomLieYamagutiCochain L M (2 * n + 2) := by
  rw [mem_homLieYamagutiCochain_apply_iff]; intro x
  rw [← LieYamagutiCochain.pairTuple_tuplePairs (n := n + 1) x]; set X := tuplePairs (n := n + 1) x
  have h1 := DFunLike.congr_fun (M.rho_twist ((L.twist ^ d) (X (last n)).1))
    (g.1 (pairOddTuple (init X) (X (last n)).2))
  have h2 := DFunLike.congr_fun (M.rho_twist ((L.twist ^ d) (X (last n)).2))
    (g.1 (pairOddTuple (init X) (X (last n)).1))
  have hg : ∀ u, g.1 (pairOddTuple (pairMap L.twist (init X)) (L.twist u)) =
      M.twist (g.1 (pairOddTuple (init X) u)) :=
    fun u ↦ by rw [pairOddTuple_pairMap, HomLieYamagutiCochain.map_twist]
  have hg3 : g.1 (pairOddTuple (pairMap L.twist (pairMap L.twist (init X)))
      (L.bracket (L.twist (X (last n)).1) (L.twist (X (last n)).2))) =
      M.twist (g.1 (pairOddTuple (pairMap L.twist (init X))
        (L.bracket (X (last n)).1 (X (last n)).2))) := by
    rw [← IsMultiplicative.map_bracket, pairOddTuple_pairMap, HomLieYamagutiCochain.map_twist]
  rw [← pairTuple_pairMap, homTailBI_pairTuple, homTailBI_pairTuple]
  change _ = M.twist _; simp only [pairMap, LinearMap.comp_apply] at h1 h2 ⊢
  rw [← pairMap_init, twist_pow_comm, twist_pow_comm, hg, hg, hg3, h1, h2]; simp only [map_sub]
private lemma homTailBII_mem {L : HomLieYamaguti R A}
    (M : HomLieYamagutiRepresentation L V) (d : ℕ) {n : ℕ}
    (g : HomLieYamagutiCochain L M (2 * n + 1)) :
    homTailBII M d g.1 ∈ HomLieYamagutiCochain L M (2 * n + 3) := by
  rw [mem_homLieYamagutiCochain_apply_iff]; intro x
  rw [← LieYamagutiCochain.pairOddTuple_init_last (n := n + 1) x]
  set X := tuplePairs (n := n + 1) (init x); set z := x (last (2 * (n + 1)))
  have h1 := DFunLike.congr_fun (M.theta_twist ((L.twist ^ d) (X (last n)).2) ((L.twist ^ d) z))
    (g.1 (pairOddTuple (init X) (X (last n)).1))
  have h2 := DFunLike.congr_fun (M.theta_twist ((L.twist ^ d) (X (last n)).1) ((L.twist ^ d) z))
    (g.1 (pairOddTuple (init X) (X (last n)).2))
  have hg : ∀ u, g.1 (pairOddTuple (pairMap L.twist (init X)) (L.twist u)) =
      M.twist (g.1 (pairOddTuple (init X) u)) :=
    fun u ↦ by rw [pairOddTuple_pairMap, HomLieYamagutiCochain.map_twist]
  rw [← pairOddTuple_pairMap, homTailBII_pairOddTuple, homTailBII_pairOddTuple]
  change _ = M.twist _; simp only [pairMap, LinearMap.comp_apply] at h1 h2 ⊢
  rw [← pairMap_init, twist_pow_comm, twist_pow_comm, twist_pow_comm, hg, hg, h1, h2]
  simp only [map_sub]
private lemma homPairActEven_twist {L : HomLieYamaguti R A} [L.IsMultiplicative]
    {n : ℕ} (f₁ f₂ : LieYamagutiCochain R A V (2 * n)) (β : Module.End R V)
    (hf : ∀ x, f₁ (L.twist ∘ x) = β (f₂ x)) (k : Fin (n + 1)) (r : Fin n)
    (X : Fin (n + 1) → A × A) :
    homPairActEven f₁ (L.twist ^ 2) (homPairTripleOp L (L.twist (X k).1, L.twist (X k).2)) r
        (pairMap L.twist (removeNth k X)) =
      β (homPairActEven f₂ (L.twist ^ 2) (homPairTripleOp L (X k)) r (removeNth k X)) := by
  have hter : ∀ a, homPairTripleOp L (L.twist (X k).1, L.twist (X k).2) (L.twist a) =
      L.twist (homPairTripleOp L (X k) a) :=
    fun a ↦ (IsMultiplicative.map_ternary (X k).1 (X k).2 a).symm
  have h1 : pairMap ((L.twist ^ 2) ∘ₗ L.twist) (removeNth k X) =
      pairMap L.twist (pairMap (L.twist ^ 2) (removeNth k X)) :=
    funext fun i ↦ by simp only [pairMap, LinearMap.comp_apply, twist_pow_comm]
  simp only [homPairActEven, pairMap_comp]; dsimp only [pairMap]; simp only [hter, twist_pow_comm]
  rw [h1, pairMap_update_mk, pairMap_update_mk, pairTuple_pairMap, pairTuple_pairMap,
    hf, hf, map_add]
private lemma homPairDerivEven_mem {L : HomLieYamaguti R A} [L.IsMultiplicative]
    (M : HomLieYamagutiRepresentation L V) (d : ℕ) {n : ℕ} (k : Fin (n + 1))
    (f : HomLieYamagutiCochain L M (2 * n)) :
    homPairDerivEven M d k f.1 ∈ HomLieYamagutiCochain L M (2 * n + 2) := by
  rw [mem_homLieYamagutiCochain_apply_iff]; intro x
  rw [← LieYamagutiCochain.pairTuple_tuplePairs (n := n + 1) x]; set X := tuplePairs (n := n + 1) x
  have hD := DFunLike.congr_fun (M.dOp_twist ((L.twist ^ d) (X k).1) ((L.twist ^ d) (X k).2))
    (f.1 (pairTuple (removeNth k X)))
  have hf1 : f.1 (pairTuple (pairMap L.twist (removeNth k X))) =
      M.twist (f.1 (pairTuple (removeNth k X))) := by
    rw [pairTuple_pairMap, HomLieYamagutiCochain.map_twist]
  rw [← pairTuple_pairMap, homPairDerivEven_pairTuple, homPairDerivEven_pairTuple,
    ← pairMap_removeNth]
  change _ = M.twist _; simp only [pairMap, LinearMap.comp_apply] at hD ⊢
  rw [twist_pow_comm, twist_pow_comm, hf1, hD]; simp only [map_sub, map_sum]; congr 1
  exact Finset.sum_congr rfl fun r _ ↦
    homPairActEven_twist f.1 f.1 M.twist (HomLieYamagutiCochain.map_twist f) k r X
private lemma homPairDerivOdd_mem {L : HomLieYamaguti R A} [L.IsMultiplicative]
    (M : HomLieYamagutiRepresentation L V) (d : ℕ) {n : ℕ} (k : Fin (n + 1))
    (g : HomLieYamagutiCochain L M (2 * n + 1)) :
    homPairDerivOdd M d k g.1 ∈ HomLieYamagutiCochain L M (2 * n + 3) := by
  rw [mem_homLieYamagutiCochain_apply_iff]; intro x
  rw [← LieYamagutiCochain.pairOddTuple_init_last (n := n + 1) x]
  set X := tuplePairs (n := n + 1) (init x); set z := x (last (2 * (n + 1)))
  have hD := DFunLike.congr_fun (M.dOp_twist ((L.twist ^ d) (X k).1) ((L.twist ^ d) (X k).2))
    (g.1 (pairOddTuple (removeNth k X) z))
  have hg1 : g.1 (pairOddTuple (pairMap L.twist (removeNth k X)) (L.twist z)) =
      M.twist (g.1 (pairOddTuple (removeNth k X) z)) := by
    rw [pairOddTuple_pairMap, HomLieYamagutiCochain.map_twist]
  have hcomp : pairMap (L.twist ^ 2) (pairMap L.twist (removeNth k X)) =
      pairMap L.twist (pairMap (L.twist ^ 2) (removeNth k X)) :=
    funext fun i ↦ by simp only [pairMap, twist_pow_comm]
  have hg2 : g.1 (pairOddTuple (pairMap (L.twist ^ 2) (pairMap L.twist (removeNth k X)))
      (homPairTripleOp L (L.twist (X k).1, L.twist (X k).2) (L.twist z))) =
      M.twist (g.1 (pairOddTuple (pairMap (L.twist ^ 2) (removeNth k X))
        (homPairTripleOp L (X k) z))) := by
    rw [hcomp, show homPairTripleOp L (L.twist (X k).1, L.twist (X k).2) (L.twist z) =
        L.twist (homPairTripleOp L (X k) z) from (IsMultiplicative.map_ternary _ _ _).symm,
      pairOddTuple_pairMap, HomLieYamagutiCochain.map_twist]
  have hsnoc : ∀ y : Fin (2 * n) → A, snocCochain g.1 (L.twist ((L.twist ^ 2) z)) (L.twist ∘ y) =
      M.twist (snocCochain g.1 ((L.twist ^ 2) z) y) := fun y ↦ by
    change g.1 (Fin.snoc (L.twist ∘ y) (L.twist ((L.twist ^ 2) z))) = _
    rw [show (Fin.snoc (L.twist ∘ y) (L.twist ((L.twist ^ 2) z)) : Fin (2 * n + 1) → A) =
        L.twist ∘ Fin.snoc y ((L.twist ^ 2) z) from
      funext fun j ↦ Fin.lastCases (by simp) (fun i ↦ by simp) j,
      HomLieYamagutiCochain.map_twist]; rfl
  rw [← pairOddTuple_pairMap, homPairDerivOdd_pairOddTuple, homPairDerivOdd_pairOddTuple,
    ← pairMap_removeNth]
  change _ = M.twist _; simp only [pairMap, LinearMap.comp_apply] at hD ⊢
  rw [hg2, twist_pow_comm, twist_pow_comm, hg1, hD, twist_pow_comm]
  simp only [map_sub, map_sum]; congr 1; congr 1
  exact Finset.sum_congr rfl fun r _ ↦
    homPairActEven_twist (snocCochain g.1 (L.twist ((L.twist ^ 2) z)))
      (snocCochain g.1 ((L.twist ^ 2) z)) M.twist hsnoc k r X
private def homDeltaEvenSum {L : HomLieYamaguti R A} (M : HomLieYamagutiRepresentation L V) :
    ∀ {n : ℕ}, LieYamagutiCochain R A V (2 * n) →ₗ[R] LieYamagutiCochain R A V (2 * n + 2)
  | 0 => 0
  | m + 1 =>
    ∑ k : Fin (m + 1), ((-1 : R) ^ ((m + 1) + k.val)) • homPairDerivEven M (2 * m + 1) k.castSucc
private def homDeltaOddSum {L : HomLieYamaguti R A} (M : HomLieYamagutiRepresentation L V)
    {n : ℕ} : LieYamagutiCochain R A V (2 * n + 1) →ₗ[R] LieYamagutiCochain R A V (2 * n + 3) :=
  ∑ k : Fin (n + 1), ((-1 : R) ^ (n + k.val)) • homPairDerivOdd M (2 * n) k
private lemma homDeltaEvenSum_mem {L : HomLieYamaguti R A} [L.IsMultiplicative]
    (M : HomLieYamagutiRepresentation L V) {n : ℕ} (f : HomLieYamagutiCochain L M (2 * n)) :
    homDeltaEvenSum M f.1 ∈ HomLieYamagutiCochain L M (2 * n + 2) := by
  cases n with | zero => simp [homDeltaEvenSum] | succ m =>
    simp only [homDeltaEvenSum, LinearMap.sum_apply, LinearMap.smul_apply]
    exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (homPairDerivEven_mem M _ _ f)
private lemma homDeltaOddSum_mem {L : HomLieYamaguti R A} [L.IsMultiplicative]
    (M : HomLieYamagutiRepresentation L V) {n : ℕ} (g : HomLieYamagutiCochain L M (2 * n + 1)) :
    homDeltaOddSum M g.1 ∈ HomLieYamagutiCochain L M (2 * n + 3) := by
  simp only [homDeltaOddSum, LinearMap.sum_apply, LinearMap.smul_apply]
  exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (homPairDerivOdd_mem M _ _ g)
end HomOperators

/-! ### Coboundary Operators -/

section Coboundaries
open LieYamagutiCochain (pairTuple pairOddTuple toOne pairTuple_even pairTuple_odd
  pairOddTuple_even pairOddTuple_odd pairOddTuple_last)
variable {R : Type u} {A : Type v} {V : Type w}
variable [CommRing R] [AddCommGroup A] [Module R A] [AddCommGroup V] [Module R V]
variable {L : HomLieYamaguti R A} [L.IsMultiplicative]
namespace HomLieYamagutiRepresentation

/-- Even Yamaguti coboundary `δ_I : C^{(2n, 2n+1)}_α(L, V) →ₗ[R] C^{2n+2}_α(L, V)`. -/
def deltaI (M : HomLieYamagutiRepresentation L V) {n : ℕ} :
    HomLieYamagutiPairedCochain L M n →ₗ[R] HomLieYamagutiCochain L M (2 * n + 2) where
  toFun fg := ⟨homTailBI M (2 * n) fg.2.1 + homDeltaEvenSum M fg.1.1,
    Submodule.add_mem _ (homTailBI_mem M (2 * n) fg.2) (homDeltaEvenSum_mem M fg.1)⟩
  map_add' _ _ := Subtype.ext (by simp [map_add]; abel)
  map_smul' _ _ := Subtype.ext (by simp [smul_add])

/-- Odd Yamaguti coboundary `δ_II : C^{2n+1}_α(L, V) →ₗ[R] C^{2n+3}_α(L, V)`. -/
def deltaII (M : HomLieYamagutiRepresentation L V) {n : ℕ} :
    HomLieYamagutiCochain L M (2 * n + 1) →ₗ[R] HomLieYamagutiCochain L M (2 * n + 3) where
  toFun g := ⟨homTailBII M (2 * n) g.1 + homDeltaOddSum M g.1,
    Submodule.add_mem _ (homTailBII_mem M (2 * n) g) (homDeltaOddSum_mem M g)⟩
  map_add' _ _ := Subtype.ext (by simp [map_add]; abel)
  map_smul' _ _ := Subtype.ext (by simp [smul_add])

/-- Yamaguti coboundary `δ : C^{(2n, 2n+1)}_α(L, V) →ₗ[R] C^{(2n+2, 2n+3)}_α(L, V)`. -/
def delta (M : HomLieYamagutiRepresentation L V) {n : ℕ} :
    HomLieYamagutiPairedCochain L M n →ₗ[R] HomLieYamagutiPairedCochain L M (n + 1) :=
  LinearMap.prod (deltaI M) ((deltaII M).comp (LinearMap.snd R _ _))

/-- First component of `delta`. -/
@[simp] theorem delta_fst (M : HomLieYamagutiRepresentation L V) {n : ℕ}
    (fg : HomLieYamagutiPairedCochain L M n) : (delta M fg).1 = deltaI M fg := by rfl

/-- Second component of `delta`. -/
@[simp] theorem delta_snd (M : HomLieYamagutiRepresentation L V) {n : ℕ}
    (fg : HomLieYamagutiPairedCochain L M n) : (delta M fg).2 = deltaII M fg.2 := by rfl
private lemma deltaI_succ_pairTuple (M : HomLieYamagutiRepresentation L V) {m : ℕ}
    (fg : HomLieYamagutiPairedCochain L M (m + 1)) (X : Fin (m + 2) → A × A) :
    (deltaI M fg).1 (pairTuple X) = homTailBI M (2 * (m + 1)) fg.2.1 (pairTuple X) +
      ∑ k : Fin (m + 1), ((-1 : R) ^ ((m + 1) + k.val)) •
        homPairDerivEven M (2 * m + 1) k.castSucc fg.1.1 (pairTuple X) := by
  change (homTailBI M (2 * (m + 1)) fg.2.1 + homDeltaEvenSum M fg.1.1) (pairTuple X) = _
  simp only [homDeltaEvenSum, LieYamagutiCochain.add_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, LieYamagutiCochain.sum_apply, LieYamagutiCochain.smul_apply]
private lemma deltaII_pairOddTuple (M : HomLieYamagutiRepresentation L V) {n : ℕ}
    (g : HomLieYamagutiCochain L M (2 * n + 1)) (X : Fin (n + 1) → A × A) (z : A) :
    (deltaII M g).1 (pairOddTuple X z) = homTailBII M (2 * n) g.1 (pairOddTuple X z) +
      ∑ k : Fin (n + 1), ((-1 : R) ^ (n + k.val)) •
        homPairDerivOdd M (2 * n) k g.1 (pairOddTuple X z) := by
  change (homTailBII M (2 * n) g.1 + homDeltaOddSum M g.1) (pairOddTuple X z) = _
  simp only [homDeltaOddSum, LieYamagutiCochain.add_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, LieYamagutiCochain.sum_apply, LieYamagutiCochain.smul_apply]

/-- Degree-`1` Yamaguti coboundary component `δ_I : C¹_α(L, V) →ₗ[R] C²_α(L, V)`. -/
def deltaOneI (M : HomLieYamagutiRepresentation L V) :
    HomLieYamagutiCochain L M 1 →ₗ[R] HomLieYamagutiCochain L M 2 :=
  (deltaI M (n := 0)).comp (LinearMap.inr R _ _)

/-- Degree-`1` Yamaguti coboundary component `δ_II : C¹_α(L, V) →ₗ[R] C³_α(L, V)`. -/
def deltaOneII (M : HomLieYamagutiRepresentation L V) :
    HomLieYamagutiCochain L M 1 →ₗ[R] HomLieYamagutiCochain L M 3 :=
  deltaII M (n := 0)

/-- Degree-`1` Yamaguti coboundary operator `δ : C¹_α(L, V) →ₗ[R] C^{(2,3)}_α(L, V)`. -/
def deltaOne (M : HomLieYamagutiRepresentation L V) :
    HomLieYamagutiCochain L M 1 →ₗ[R] HomLieYamagutiPairedCochain L M 1 :=
  LinearMap.prod (deltaOneI M) (deltaOneII M)

/-- First component of `deltaOne`. -/
@[simp] theorem deltaOne_fst (M : HomLieYamagutiRepresentation L V)
    (f : HomLieYamagutiCochain L M 1) : (deltaOne M f).1 = deltaOneI M f := by rfl

/-- Second component of `deltaOne`. -/
@[simp] theorem deltaOne_snd (M : HomLieYamagutiRepresentation L V)
    (f : HomLieYamagutiCochain L M 1) : (deltaOne M f).2 = deltaOneII M f := by rfl

/-- Pointwise evaluation of `deltaOneI`. -/
@[simp] theorem deltaOneI_apply (M : HomLieYamagutiRepresentation L V)
    (f : HomLieYamagutiCochain L M 1) (x : Fin 2 → A) :
    (deltaOneI M f).1 x = M.rho (x 0) (toOne f.1 (x 1)) - M.rho (x 1) (toOne f.1 (x 0)) -
      toOne f.1 (L.bracket (x 0) (x 1)) := by
  let X : Fin 1 → A × A := fun _ ↦ (x 0, x 1)
  have hx : x = pairTuple X := funext fun
    | ⟨0, _⟩ => (pairTuple_even X 0).symm | ⟨1, _⟩ => (pairTuple_odd X 0).symm
  simp only [deltaOneI, deltaI, LinearMap.comp_apply, LinearMap.inr_apply, LinearMap.coe_mk,
    AddHom.coe_mk, homDeltaEvenSum, LinearMap.zero_apply, add_zero]
  conv_lhs => rw [hx, homTailBI_pairTuple]
  have hp : ∀ (Y : Fin 0 → A × A) (a : A), pairOddTuple Y a = fun _ ↦ a := fun Y a ↦
    funext fun i ↦ by fin_cases i; exact pairOddTuple_last Y a
  simp only [hp, LieYamagutiCochain.toOne_apply]; rfl

/-- Evaluation of `deltaOneI` via `toTwo`. -/
@[simp] theorem toTwo_deltaOneI (M : HomLieYamagutiRepresentation L V)
    (f : HomLieYamagutiCochain L M 1) (a b : A) :
    LieYamagutiCochain.toTwo (deltaOneI M f).1 a b =
      M.rho a (toOne f.1 b) - M.rho b (toOne f.1 a) - toOne f.1 (L.bracket a b) := by
  simp [LieYamagutiCochain.toTwo_apply]

/-- Pointwise evaluation of `deltaOneII`. -/
@[simp] theorem deltaOneII_apply (M : HomLieYamagutiRepresentation L V)
    (f : HomLieYamagutiCochain L M 1) (x : Fin 3 → A) :
    (deltaOneII M f).1 x = M.dOp (x 0) (x 1) (toOne f.1 (x 2)) +
      M.theta (x 1) (x 2) (toOne f.1 (x 0)) - M.theta (x 0) (x 2) (toOne f.1 (x 1)) -
      toOne f.1 (L.ternary (x 0) (x 1) (x 2)) := by
  let X : Fin 1 → A × A := fun _ ↦ (x 0, x 1)
  have hx : x = pairOddTuple X (x 2) := funext fun
    | ⟨0, _⟩ => (pairOddTuple_even X (x 2) 0).symm | ⟨1, _⟩ => (pairOddTuple_odd X (x 2) 0).symm
    | ⟨2, _⟩ => (pairOddTuple_last X (x 2)).symm
  change (deltaII M (n := 0) f).1 x = _
  conv_lhs => rw [hx, deltaII_pairOddTuple, Fin.sum_univ_one]
  simp only [homTailBII_pairOddTuple, homPairDerivOdd_pairOddTuple]
  rw [Finset.sum_eq_zero (fun r _ ↦ r.elim0), sub_zero]
  have hp : ∀ (Y : Fin 0 → A × A) (a : A), pairOddTuple Y a = fun _ ↦ a := fun Y a ↦
    funext fun i ↦ by fin_cases i; exact LieYamagutiCochain.pairOddTuple_last Y a
  simp only [hp, LieYamagutiCochain.toOne_apply, homPairTripleOp_apply, Fin.last_zero, Fin.val_zero,
    mul_zero, add_zero, pow_zero, one_apply_eq_self, one_smul]; dsimp only [X]; abel

/-- Evaluation of `deltaOneII` via `toThree`. -/
@[simp] theorem toThree_deltaOneII (M : HomLieYamagutiRepresentation L V)
    (f : HomLieYamagutiCochain L M 1) (a b c : A) :
    LieYamagutiCochain.toThree (deltaOneII M f).1 a b c =
      M.dOp a b (toOne f.1 c) + M.theta b c (toOne f.1 a) -
        M.theta a c (toOne f.1 b) - toOne f.1 (L.ternary a b c) := by
  simp [LieYamagutiCochain.toThree_apply]

/-- Coordinate evaluation formula for `deltaI` at degree `n = 0`. -/
@[simp] theorem deltaI_zero_apply (M : HomLieYamagutiRepresentation L V)
    (fg : HomLieYamagutiPairedCochain L M 0) (x : Fin 2 → A) :
    (deltaI M (n := 0) fg).1 x = (deltaOneI M fg.2).1 x := by rfl

/-- Degree-`1` coboundary `deltaOneI` coincides with `deltaI (n := 0) (0, f)`. -/
theorem deltaOneI_eq_deltaI (M : HomLieYamagutiRepresentation L V)
    (f : HomLieYamagutiCochain L M 1) : deltaOneI M f = deltaI M (n := 0) (0, f) := by rfl

/-- Degree-`1` coboundary `deltaOneII` coincides with `deltaII (n := 0) f`. -/
theorem deltaOneII_eq_deltaII (M : HomLieYamagutiRepresentation L V)
    (f : HomLieYamagutiCochain L M 1) : deltaOneII M f = deltaII M (n := 0) f := by rfl

/-- Embeds `deltaOne M f` as `delta M (n := 0) (0, f)`. -/
theorem deltaOne_eq_delta (M : HomLieYamagutiRepresentation L V)
    (f : HomLieYamagutiCochain L M 1) : deltaOne M f = delta M (n := 0) (0, f) := by rfl

/-- At degree `n = 0`, `delta M (f₀, g₀)` depends only on `g₀` and equals `deltaOne M g₀`. -/
theorem delta_zero_eq_deltaOne (M : HomLieYamagutiRepresentation L V)
    (fg : HomLieYamagutiPairedCochain L M 0) : delta M (n := 0) fg = deltaOne M fg.2 :=
  Prod.ext (HomLieYamagutiCochain.ext fun x ↦ deltaI_zero_apply M fg x) rfl
end HomLieYamagutiRepresentation
end Coboundaries

/-! ### Proof that `δ² = 0` in all degrees -/

section FinInvolution
private lemma fin_le_succAbove_iff_of_le {n : ℕ} {p : Fin (n + 2)} {q : Fin (n + 1)}
    (hpq : p ≤ q.castSucc) (s : Fin n) : p.val ≤ (q.succAbove s).val ↔ p.val ≤ s.val := by
  by_cases hs : s.castSucc < q
  · rw [Fin.succAbove_of_castSucc_lt q s hs, Fin.val_castSucc]
  · have hle : q ≤ s.castSucc := Fin.not_lt.mp hs
    rw [Fin.succAbove_of_le_castSucc q s hle, Fin.val_succ]
    have h1 : p.val ≤ q.val := hpq; have h2 : q.val ≤ s.val := hle; omega
private lemma fin_predAbove_val_of_le {n : ℕ} {p : Fin (n + 2)} {q : Fin (n + 1)}
    (hpq : p ≤ q.castSucc) : (q.predAbove p).val = p.val := by
  rw [Fin.predAbove_of_le_castSucc q p hpq]; rfl
private lemma fin_succAbove_val_of_le {n : ℕ} {p : Fin (n + 2)} {q : Fin (n + 1)}
    (hpq : p ≤ q.castSucc) : (p.succAbove q).val = q.val + 1 := by
  rw [Fin.succAbove_of_le_castSucc p q hpq, Fin.val_succ]
private lemma fin_succ_le_predAbove_succAbove_iff {n : ℕ} {p : Fin (n + 2)} {q : Fin (n + 1)}
    (hpq : p ≤ q.castSucc) (s : Fin n) :
    (p.succAbove q).val ≤ ((q.predAbove p).succAbove s).val ↔ q.val ≤ s.val := by
  rw [fin_succAbove_val_of_le hpq]
  have hqp : (q.predAbove p).val = p.val := fin_predAbove_val_of_le hpq
  have h1 : p.val ≤ q.val := hpq
  by_cases hs : s.castSucc < q.predAbove p
  · rw [Fin.succAbove_of_castSucc_lt _ _ hs, Fin.val_castSucc]
    have h2 : s.val < (q.predAbove p).val := hs; omega
  · have hle : q.predAbove p ≤ s.castSucc := Fin.not_lt.mp hs
    rw [Fin.succAbove_of_le_castSucc _ _ hle, Fin.val_succ]; omega
private lemma fin_sum_filter_ge_succAbove {M : Type*} [AddCommMonoid M] {n : ℕ}
    (m : ℕ) (q : Fin (n + 1)) (F : Fin (n + 1) → M) :
    (∑ r ∈ Finset.univ.filter (fun r : Fin (n + 1) ↦ m ≤ r.val), F r) =
      (if m ≤ q.val then F q else 0) +
        ∑ s : Fin n, if m ≤ (q.succAbove s).val then F (q.succAbove s) else 0 := by
  rw [Finset.sum_filter, Fin.sum_univ_succAbove _ q]
private lemma fin_involution_sum_zero {M : Type*} [AddCommGroup M] {n : ℕ}
    (H : Fin (n + 2) → Fin (n + 1) → M) (hpair : ∀ (p : Fin (n + 2)) (q : Fin (n + 1)),
      p ≤ q.castSucc → H p q + H (p.succAbove q) (q.predAbove p) = 0) :
    (∑ p : Fin (n + 2), ∑ q : Fin (n + 1), H p q) = 0 := by
  classical
  let ι : Fin (n + 2) × Fin (n + 1) → Fin (n + 2) × Fin (n + 1) :=
    fun pq ↦ (pq.1.succAbove pq.2, pq.2.predAbove pq.1)
  have hι : ∀ pq, ι (ι pq) = pq := fun ⟨p, q⟩ ↦
    Prod.ext (Fin.succAbove_succAbove_predAbove p q) (Fin.predAbove_predAbove_succAbove p q)
  rw [← Fintype.sum_prod_type', ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun pq : Fin (n + 2) × Fin (n + 1) ↦ pq.1 ≤ pq.2.castSucc)]
  have hbij :
      ∑ pq ∈ Finset.univ.filter (fun pq : Fin (n + 2) × Fin (n + 1) ↦ ¬pq.1 ≤ pq.2.castSucc),
          H pq.1 pq.2 =
        ∑ pq ∈ Finset.univ.filter (fun pq : Fin (n + 2) × Fin (n + 1) ↦ pq.1 ≤ pq.2.castSucc),
          H (ι pq).1 (ι pq).2 := by
    refine Finset.sum_nbij' ι ι ?_ ?_ (fun pq _ ↦ hι pq) (fun pq _ ↦ hι pq) (fun pq _ ↦ by rw [hι])
    · rintro ⟨p, q⟩ hpq; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hpq ⊢
      have h1 : (p.succAbove q).val = q.val := by
        rw [Fin.succAbove_of_castSucc_lt p q hpq, Fin.val_castSucc]
      have h2 : (q.predAbove p).val = p.val - 1 := by
        rw [Fin.predAbove_of_castSucc_lt q p hpq, Fin.val_pred]
      have hlt : q.val < p.val := hpq; change (p.succAbove q).val ≤ (q.predAbove p).val; omega
    · rintro ⟨p, q⟩ hpq; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hpq ⊢
      have h1 := fin_succAbove_val_of_le hpq; have h2 := fin_predAbove_val_of_le hpq
      have hle : p.val ≤ q.val := hpq; change (q.predAbove p).val < (p.succAbove q).val; omega
  rw [hbij, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun pq hpq ↦ hpair pq.1 pq.2 (Finset.mem_filter.mp hpq).2
private lemma neg_one_pow_pair_zero {R : Type u} [CommRing R] {n : ℕ}
    {p : Fin (n + 2)} {q : Fin (n + 1)} (hpq : p ≤ q.castSucc) :
    (-1 : R) ^ ((n + 1) + p.val) * (-1 : R) ^ (n + q.val) +
      (-1 : R) ^ ((n + 1) + (p.succAbove q).val) * (-1 : R) ^ (n + (q.predAbove p).val) = 0 := by
  rw [fin_succAbove_val_of_le hpq, fin_predAbove_val_of_le hpq, ← pow_add, ← pow_add,
    show (n + 1 + p.val) + (n + q.val) = (2 * n + p.val + q.val) + 1 by omega,
    show (n + 1 + (q.val + 1)) + (n + p.val) = (2 * n + p.val + q.val) + 2 by omega,
    pow_succ, pow_succ, pow_succ]; ring
end FinInvolution

section DoubleSumSwap
open LieYamagutiCochain (pairTuple)
variable {R : Type u} {A : Type v} {V : Type w}
variable [CommRing R] [AddCommGroup A] [Module R A] [AddCommGroup V] [Module R V]
private lemma homPairActEven_double_sum_sub {n : ℕ} (f : LieYamagutiCochain R A V (2 * n))
    (S T₁ T₂ T₁' T₂' : A →ₗ[R] A) (hS₁ : ∀ a, S (T₁ a) = T₁' (S a))
    (hS₂ : ∀ a, S (T₂ a) = T₂' (S a)) {q' q : Fin (n + 1)} (hq : q'.val ≤ q.val)
    (W : Fin n → A × A) :
    (∑ r : Fin n, if q'.val ≤ r.val then ∑ s : Fin n, if q.val ≤ s.val then
          homPairActEven f S T₂' s (Function.update (pairMap S W) r (T₁ (W r).1, S (W r).2)) +
            homPairActEven f S T₂' s (Function.update (pairMap S W) r (S (W r).1, T₁ (W r).2))
        else 0 else 0) -
    (∑ s : Fin n, if q.val ≤ s.val then ∑ r : Fin n, if q'.val ≤ r.val then
          homPairActEven f S T₁' r (Function.update (pairMap S W) s (T₂ (W s).1, S (W s).2)) +
            homPairActEven f S T₁' r (Function.update (pairMap S W) s (S (W s).1, T₂ (W s).2))
        else 0 else 0) =
      ∑ s : Fin n, if q.val ≤ s.val then
        f (pairTuple (Function.update (pairMap (S ∘ₗ S) W) s
              ((T₂' ∘ₗ T₁ - T₁' ∘ₗ T₂) (W s).1, S (S (W s).2)))) +
          f (pairTuple (Function.update (pairMap (S ∘ₗ S) W) s
              (S (S (W s).1), (T₂' ∘ₗ T₁ - T₁' ∘ₗ T₂) (W s).2))) else 0 := by
  have hpush : ∀ (P : Prop) [Decidable P] (h : Fin n → V),
      (if P then ∑ x : Fin n, h x else 0) = ∑ x : Fin n, if P then h x else 0 :=
    fun P _ h ↦ by split_ifs <;> simp
  simp_rw [hpush]; rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_; rw [← Finset.sum_sub_distrib]
  by_cases hs : q.val ≤ s.val
  · simp only [hs, ↓reduceIte]; rw [Finset.sum_eq_single s]
    · simp only [le_trans hq hs, ↓reduceIte, homPairActEven, pairMap_update, pairMap_comp,
        Function.update_idem, Function.update_self, LinearMap.sub_apply, LinearMap.comp_apply,
        hS₁, hS₂, f.map_pairTuple_update_sub_left, f.map_pairTuple_update_sub_right]; abel
    · intro r _ hrs; by_cases hr : q'.val ≤ r.val
      · simp only [hr, ↓reduceIte, homPairActEven, pairMap_update, pairMap_comp,
          Function.update_of_ne hrs, Function.update_of_ne hrs.symm, pairMap, hS₁, hS₂,
          Function.update_comm hrs]; abel
      · simp only [hr, ↓reduceIte, sub_self]
    · simp
  · simp [hs]
end DoubleSumSwap

section DeltaSqZero
open LieYamagutiCochain (pairTuple pairOddTuple)
variable {R : Type u} {A : Type v} {V : Type w}
variable [CommRing R] [AddCommGroup A] [Module R A] [AddCommGroup V] [Module R V]
variable {L : HomLieYamaguti R A} [L.IsMultiplicative]
private lemma D_leibniz_twist_pow (M : HomLieYamagutiRepresentation L V) (d : ℕ)
    (P Q : A × A) (v : V) :
    M.dOp ((L.twist ^ (d + 2)) P.1) ((L.twist ^ (d + 2)) P.2)
        (M.dOp ((L.twist ^ d) Q.1) ((L.twist ^ d) Q.2) v) -
      M.dOp ((L.twist ^ (d + 2)) Q.1) ((L.twist ^ (d + 2)) Q.2)
        (M.dOp ((L.twist ^ d) P.1) ((L.twist ^ d) P.2) v) -
      (M.dOp ((L.twist ^ d) (homPairTripleOp L P Q.1)) ((L.twist ^ (d + 2)) Q.2)
          ((M.twist ∘ₗ M.twist) v) +
        M.dOp ((L.twist ^ (d + 2)) Q.1) ((L.twist ^ d) (homPairTripleOp L P Q.2))
          ((M.twist ∘ₗ M.twist) v)) = 0 := by
  have hDL := DFunLike.congr_fun (M.D_leibniz ((L.twist ^ d) P.1) ((L.twist ^ d) P.2)
    ((L.twist ^ d) Q.1) ((L.twist ^ d) Q.2)) v
  simp only [HomLieYamagutiRepresentation.dOp_def, LinearMap.comp_apply, LinearMap.add_apply,
    twist_twist_pow, homPairTripleOp_apply, ← twist_pow_ternary] at hDL ⊢
  rw [hDL]; abel
private lemma homPairTripleOp_comm_twist_zero (L : HomLieYamaguti R A) (P Q : A × A) (a : A) :
    let S := L.twist ^ 2; let T₁ := homPairTripleOp L P; let T₂ := homPairTripleOp L Q
    (homPairTripleOp L (T₁ Q.1, S Q.2) + homPairTripleOp L (S Q.1, T₁ Q.2)) (S a) +
      (homPairTripleOp L (S Q.1, S Q.2) ∘ₗ T₁ -
        homPairTripleOp L (S P.1, S P.2) ∘ₗ T₂) a = 0 := by
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, homPairTripleOp_apply]
  rw [← homPairTripleOp_comm_twist L P Q a]; abel
private lemma homPairActEven_triple_comm_sum_zero {n : ℕ} (f : LieYamagutiCochain R A V (2 * n))
    (L : HomLieYamaguti R A) (P Q : A × A) (q : Fin (n + 1)) (W : Fin n → A × A) :
    let S := L.twist ^ 2; let T₁ := homPairTripleOp L P
    let T₁' := homPairTripleOp L (S P.1, S P.2); let T₂' := homPairTripleOp L (S Q.1, S Q.2)
    let T₁₂ := homPairTripleOp L (T₁ Q.1, S Q.2) + homPairTripleOp L (S Q.1, T₁ Q.2)
    (∑ s : Fin n, if q.val ≤ s.val then homPairActEven f S T₁₂ s (pairMap S W) else 0) +
      (∑ s : Fin n, if q.val ≤ s.val then
        f (pairTuple (Function.update (pairMap (S ∘ₗ S) W) s
          ((T₂' ∘ₗ T₁ - T₁' ∘ₗ homPairTripleOp L Q) (W s).1, S (S (W s).2)))) +
        f (pairTuple (Function.update (pairMap (S ∘ₗ S) W) s
          (S (S (W s).1), (T₂' ∘ₗ T₁ - T₁' ∘ₗ homPairTripleOp L Q) (W s).2))) else 0) = 0 := by
  intro S T₁ T₁' T₂' T₁₂; rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun s _ ↦ ?_; split_ifs
  · simp only [homPairActEven, pairMap_comp, pairMap]
    have hcomm := homPairTripleOp_comm_twist_zero L P Q
    have h1 : f (pairTuple (Function.update (pairMap (S ∘ₗ S) W) s
          (T₁₂ (S (W s).1), S (S (W s).2)))) +
        f (pairTuple (Function.update (pairMap (S ∘ₗ S) W) s
          ((T₂' ∘ₗ T₁ - T₁' ∘ₗ homPairTripleOp L Q) (W s).1, S (S (W s).2)))) = 0 := by
      rw [← f.map_pairTuple_update_add_left, hcomm]
      exact f.map_coord_zero ⟨2 * s.val, by omega⟩ (by simp)
    have h2 : f (pairTuple (Function.update (pairMap (S ∘ₗ S) W) s
          (S (S (W s).1), T₁₂ (S (W s).2)))) +
        f (pairTuple (Function.update (pairMap (S ∘ₗ S) W) s
          (S (S (W s).1), (T₂' ∘ₗ T₁ - T₁' ∘ₗ homPairTripleOp L Q) (W s).2))) = 0 := by
      rw [← f.map_pairTuple_update_add_right, hcomm]
      exact f.map_coord_zero ⟨2 * s.val + 1, by omega⟩ (by simp)
    have htot (a b c d : V) : a + b + (c + d) = (a + c) + (b + d) := by abel
    change (_ + _) + (_ + _) = 0; rw [htot, h1, h2, add_zero]
  · simp
omit [L.IsMultiplicative] in
private lemma homPairActEven_homPairDerivEven_self (M : HomLieYamagutiRepresentation L V)
    {n : ℕ} (d : ℕ) (f : LieYamagutiCochain R A V (2 * n)) (T : A →ₗ[R] A)
    (k : Fin (n + 1)) (Y : Fin (n + 1) → A × A) :
    homPairActEven (homPairDerivEven M d k f) (L.twist ^ 2) T k Y =
      M.dOp ((L.twist ^ d) (T (Y k).1)) ((L.twist ^ (d + 2)) (Y k).2)
          (f (pairTuple (pairMap (L.twist ^ 2) (Fin.removeNth k Y)))) +
        M.dOp ((L.twist ^ (d + 2)) (Y k).1) ((L.twist ^ d) (T (Y k).2))
          (f (pairTuple (pairMap (L.twist ^ 2) (Fin.removeNth k Y)))) -
        ∑ s ∈ Finset.univ.filter (fun s : Fin n ↦ k.val ≤ s.val),
          homPairActEven f (L.twist ^ 2) (homPairTripleOp L (T (Y k).1, (L.twist ^ 2) (Y k).2) +
            homPairTripleOp L ((L.twist ^ 2) (Y k).1, T (Y k).2)) s
            (pairMap (L.twist ^ 2) (Fin.removeNth k Y)) := by
  rw [homPairActEven, homPairDerivEven_pairTuple, homPairDerivEven_pairTuple]
  simp only [Fin.removeNth_update, Function.update_self, pairMap_removeNth, twist_pow_add_two,
    homPairActEven_add_op, Finset.sum_add_distrib]; abel
omit [L.IsMultiplicative] in
private lemma homPairActEven_homPairDerivEven_succAbove (M : HomLieYamagutiRepresentation L V)
    {n : ℕ} (d : ℕ) (f : LieYamagutiCochain R A V (2 * n)) (T : A →ₗ[R] A)
    (k : Fin (n + 1)) (s₀ : Fin n) (Y : Fin (n + 1) → A × A) :
    homPairActEven (homPairDerivEven M d k f) (L.twist ^ 2) T (k.succAbove s₀) Y =
      M.dOp ((L.twist ^ (d + 2)) (Y k).1) ((L.twist ^ (d + 2)) (Y k).2)
          (homPairActEven f (L.twist ^ 2) T s₀ (Fin.removeNth k Y)) -
        ∑ s ∈ Finset.univ.filter (fun s : Fin n ↦ k.val ≤ s.val),
          (homPairActEven f (L.twist ^ 2)
              (homPairTripleOp L ((L.twist ^ 2) (Y k).1, (L.twist ^ 2) (Y k).2)) s
              (Function.update (pairMap (L.twist ^ 2) (Fin.removeNth k Y)) s₀
                (T ((Fin.removeNth k Y) s₀).1, (L.twist ^ 2) ((Fin.removeNth k Y) s₀).2)) +
            homPairActEven f (L.twist ^ 2)
              (homPairTripleOp L ((L.twist ^ 2) (Y k).1, (L.twist ^ 2) (Y k).2)) s
              (Function.update (pairMap (L.twist ^ 2) (Fin.removeNth k Y)) s₀
                ((L.twist ^ 2) ((Fin.removeNth k Y) s₀).1, T ((Fin.removeNth k Y) s₀).2))) := by
  rw [homPairActEven, homPairDerivEven_pairTuple, homPairDerivEven_pairTuple]
  simp only [Fin.removeNth_update_succAbove, Function.update_of_ne (Fin.ne_succAbove k s₀),
    ← pairMap_removeNth]
  simp only [homPairActEven, pairMap, twist_pow_add_two, map_add, Finset.sum_add_distrib,
    Fin.removeNth_apply]; abel
omit [L.IsMultiplicative] in
private lemma homPairActEven_snoc_homPairDerivOdd_self (M : HomLieYamagutiRepresentation L V)
    {n : ℕ} (d : ℕ) (g : LieYamagutiCochain R A V (2 * n + 1)) (T : A →ₗ[R] A)
    (k : Fin (n + 1)) (Y : Fin (n + 1) → A × A) (w : A) :
    homPairActEven (snocCochain (homPairDerivOdd M d k g) w) (L.twist ^ 2) T k Y =
      M.dOp ((L.twist ^ d) (T (Y k).1)) ((L.twist ^ (d + 2)) (Y k).2)
          (g (pairOddTuple (pairMap (L.twist ^ 2) (Fin.removeNth k Y)) w)) +
        M.dOp ((L.twist ^ (d + 2)) (Y k).1) ((L.twist ^ d) (T (Y k).2))
          (g (pairOddTuple (pairMap (L.twist ^ 2) (Fin.removeNth k Y)) w)) -
        (∑ s ∈ Finset.univ.filter (fun s : Fin n ↦ k.val ≤ s.val),
          homPairActEven (snocCochain g ((L.twist ^ 2) w)) (L.twist ^ 2)
            (homPairTripleOp L (T (Y k).1, (L.twist ^ 2) (Y k).2) +
              homPairTripleOp L ((L.twist ^ 2) (Y k).1, T (Y k).2)) s
            (pairMap (L.twist ^ 2) (Fin.removeNth k Y))) -
        g (pairOddTuple (pairMap (L.twist ^ 2) (pairMap (L.twist ^ 2) (Fin.removeNth k Y)))
          ((homPairTripleOp L (T (Y k).1, (L.twist ^ 2) (Y k).2) +
            homPairTripleOp L ((L.twist ^ 2) (Y k).1, T (Y k).2)) w)) := by
  rw [homPairActEven]; simp only [snocCochain_pairTuple, homPairDerivOdd_pairOddTuple,
    Fin.removeNth_update, Function.update_self, pairMap_removeNth, twist_pow_add_two,
    homPairActEven_add_op, Finset.sum_add_distrib, LinearMap.add_apply,
    g.map_pairOddTuple_update_add_last]; abel
private lemma homPairActEven_snoc_homPairDerivOdd_succAbove (M : HomLieYamagutiRepresentation L V)
    {n : ℕ} (d : ℕ) (g : LieYamagutiCochain R A V (2 * n + 1)) (T : A →ₗ[R] A)
    (k : Fin (n + 1)) (s₀ : Fin n) (Y : Fin (n + 1) → A × A) (z : A) :
    homPairActEven (snocCochain (homPairDerivOdd M d k g) ((L.twist ^ 2) z))
        (L.twist ^ 2) T (k.succAbove s₀) Y =
      M.dOp ((L.twist ^ (d + 2)) (Y k).1) ((L.twist ^ (d + 2)) (Y k).2)
          (homPairActEven (snocCochain g ((L.twist ^ 2) z)) (L.twist ^ 2) T s₀
            (Fin.removeNth k Y)) -
        (∑ s ∈ Finset.univ.filter (fun s : Fin n ↦ k.val ≤ s.val),
          (homPairActEven (snocCochain g ((L.twist ^ 2) ((L.twist ^ 2) z))) (L.twist ^ 2)
              (homPairTripleOp L ((L.twist ^ 2) (Y k).1, (L.twist ^ 2) (Y k).2)) s
              (Function.update (pairMap (L.twist ^ 2) (Fin.removeNth k Y)) s₀
                (T ((Fin.removeNth k Y) s₀).1, (L.twist ^ 2) ((Fin.removeNth k Y) s₀).2)) +
            homPairActEven (snocCochain g ((L.twist ^ 2) ((L.twist ^ 2) z))) (L.twist ^ 2)
              (homPairTripleOp L ((L.twist ^ 2) (Y k).1, (L.twist ^ 2) (Y k).2)) s
              (Function.update (pairMap (L.twist ^ 2) (Fin.removeNth k Y)) s₀
                ((L.twist ^ 2) ((Fin.removeNth k Y) s₀).1, T ((Fin.removeNth k Y) s₀).2)))) -
        (g (pairOddTuple (Function.update (pairMap ((L.twist ^ 2) ∘ₗ (L.twist ^ 2))
            (Fin.removeNth k Y)) s₀ ((L.twist ^ 2) (T ((Fin.removeNth k Y) s₀).1),
              (L.twist ^ 2) ((L.twist ^ 2) ((Fin.removeNth k Y) s₀).2)))
            ((L.twist ^ 2) (homPairTripleOp L (Y k) z))) +
          g (pairOddTuple (Function.update (pairMap ((L.twist ^ 2) ∘ₗ (L.twist ^ 2))
            (Fin.removeNth k Y)) s₀ ((L.twist ^ 2) ((L.twist ^ 2) ((Fin.removeNth k Y) s₀).1),
              (L.twist ^ 2) (T ((Fin.removeNth k Y) s₀).2)))
            ((L.twist ^ 2) (homPairTripleOp L (Y k) z)))) := by
  have hter : homPairTripleOp L ((L.twist ^ 2) (Y k).1, (L.twist ^ 2) (Y k).2) ((L.twist ^ 2) z) =
      (L.twist ^ 2) (homPairTripleOp L (Y k) z) := by
    simp only [homPairTripleOp_apply, twist_pow_ternary]
  rw [homPairActEven, snocCochain_pairTuple, snocCochain_pairTuple, homPairDerivOdd_pairOddTuple,
    homPairDerivOdd_pairOddTuple]
  simp only [Fin.removeNth_update_succAbove, Function.update_of_ne (Fin.ne_succAbove k s₀),
    ← pairMap_removeNth, pairMap_update, pairMap_comp]
  simp only [homPairActEven, snocCochain_pairTuple, pairMap, twist_pow_add_two, hter, map_add,
    Finset.sum_add_distrib, Fin.removeNth_apply]; abel
private lemma homPairDerivEven_comm_of_le (M : HomLieYamagutiRepresentation L V) {n : ℕ}
    (d : ℕ) (f : HomLieYamagutiCochain L M (2 * n)) {p : Fin (n + 2)} {q : Fin (n + 1)}
    (hpq : p ≤ q.castSucc) :
    homPairDerivEven M (d + 2) p (homPairDerivEven M d q f.1) =
      homPairDerivEven M (d + 2) (p.succAbove q) (homPairDerivEven M d (q.predAbove p) f.1) := by
  apply cochain_ext_pairEven (n := n + 2); intro X
  set p' := p.succAbove q; set q' := q.predAbove p; set W := Fin.removeNth q (Fin.removeNth p X)
  have hW : Fin.removeNth q' (Fin.removeNth p' X) = W :=
    (Fin.removeNth_removeNth_eq_swap X q p).symm
  have hXp' : Fin.removeNth p X q = X p' := rfl
  have hXp : Fin.removeNth p' X q' = X p := by
    change X (p'.succAbove q') = X p; rw [Fin.succAbove_succAbove_predAbove p q]
  have hpq_val : p.val ≤ q.val := hpq
  have hnot : ¬p'.val ≤ q'.val := by
    rw [fin_predAbove_val_of_le hpq, fin_succAbove_val_of_le hpq]; omega
  apply eq_of_sub_eq_zero; simp only [homPairDerivEven_pairTuple]
  rw [hW, hXp', hXp, fin_sum_filter_ge_succAbove p.val q, fin_sum_filter_ge_succAbove p'.val q']
  simp only [hpq_val, ↓reduceIte, hnot, zero_add]
  rw [homPairActEven_homPairDerivEven_self, hXp']
  simp only [homPairActEven_homPairDerivEven_succAbove, hW, hXp', hXp]
  have hfilt1 : ∀ s : Fin n, (p.val ≤ (q.succAbove s).val) ↔ (q'.val ≤ s.val) := fun s ↦ by
    rw [fin_predAbove_val_of_le hpq]; exact fin_le_succAbove_iff_of_le hpq s
  have hfilt2 : ∀ s : Fin n, (p'.val ≤ (q'.succAbove s).val) ↔ (q.val ≤ s.val) := fun s ↦ by
    dsimp only [p', q']; exact fin_succ_le_predAbove_succAbove_iff hpq s
  have hsplit : ∀ (P : Fin n → Prop) [DecidablePred P] (A B : Fin n → V),
      (∑ s : Fin n, if P s then (A s - B s) else 0) = (∑ s : Fin n, if P s then A s else 0) -
        ∑ s : Fin n, if P s then B s else 0 := fun P _ A B ↦ by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun s _ ↦ by split_ifs <;> abel
  simp_rw [hfilt1, hfilt2, Finset.sum_filter, hsplit]
  simp only [map_sub, map_sum, apply_ite, map_zero]
  set S := L.twist ^ 2; set T₁ := homPairTripleOp L (X p); set T₂ := homPairTripleOp L (X p')
  set T₁' := homPairTripleOp L (S (X p).1, S (X p).2)
  set T₂' := homPairTripleOp L (S (X p').1, S (X p').2)
  have hS₁ : ∀ a, S (T₁ a) = T₁' (S a) :=
    fun a ↦ DFunLike.congr_fun (twist_sq_comp_homPairTripleOp L (X p)) a
  have hS₂ : ∀ a, S (T₂ a) = T₂' (S a) :=
    fun a ↦ DFunLike.congr_fun (twist_sq_comp_homPairTripleOp L (X p')) a
  have hcomm_D := D_leibniz_twist_pow M d (X p) (X p') (f.1 (pairTuple W))
  rw [← cochain_pairTuple_twist_sq f W] at hcomm_D
  have hdouble := homPairActEven_double_sum_sub f.1 S T₁ T₂ T₁' T₂' hS₁ hS₂
    (by rw [fin_predAbove_val_of_le hpq]; exact hpq_val : q'.val ≤ q.val) W
  have hneg_act := homPairActEven_triple_comm_sum_zero f.1 L (X p) (X p') q W
  dsimp only [W] at *
  have hcomb := congrArg₂ (· + ·) (congrArg₂ (· + ·) hcomm_D (sub_eq_zero.mpr hdouble)) hneg_act
  rw [zero_add, zero_add] at hcomb; refine Eq.trans ?_ hcomb; abel
private lemma homPairDerivOdd_comm_of_le (M : HomLieYamagutiRepresentation L V) {n : ℕ}
    (d : ℕ) (g : HomLieYamagutiCochain L M (2 * n + 1)) {p : Fin (n + 2)} {q : Fin (n + 1)}
    (hpq : p ≤ q.castSucc) :
    homPairDerivOdd M (d + 2) p (homPairDerivOdd M d q g.1) =
      homPairDerivOdd M (d + 2) (p.succAbove q) (homPairDerivOdd M d (q.predAbove p) g.1) := by
  apply cochain_ext_pairOdd (n := n + 2); intro X z
  set p' := p.succAbove q; set q' := q.predAbove p; set W := Fin.removeNth q (Fin.removeNth p X)
  have hW : Fin.removeNth q' (Fin.removeNth p' X) = W :=
    (Fin.removeNth_removeNth_eq_swap X q p).symm
  have hXp' : Fin.removeNth p X q = X p' := rfl
  have hXp : Fin.removeNth p' X q' = X p := by
    change X (p'.succAbove q') = X p; rw [Fin.succAbove_succAbove_predAbove p q]
  have hpq_val : p.val ≤ q.val := hpq
  have hnot : ¬p'.val ≤ q'.val := by
    rw [fin_predAbove_val_of_le hpq, fin_succAbove_val_of_le hpq]; omega
  apply eq_of_sub_eq_zero; simp only [homPairDerivOdd_pairOddTuple]
  rw [fin_sum_filter_ge_succAbove p.val q, fin_sum_filter_ge_succAbove p'.val q']
  simp only [hpq_val, ↓reduceIte, hnot, zero_add]
  rw [homPairActEven_snoc_homPairDerivOdd_self, hXp']
  simp only [homPairActEven_snoc_homPairDerivOdd_succAbove, ← pairMap_removeNth, hW, hXp', hXp]
  have hfilt1 : ∀ s : Fin n, (p.val ≤ (q.succAbove s).val) ↔ (q'.val ≤ s.val) := fun s ↦ by
    rw [fin_predAbove_val_of_le hpq]; exact fin_le_succAbove_iff_of_le hpq s
  have hfilt2 : ∀ s : Fin n, (p'.val ≤ (q'.succAbove s).val) ↔ (q.val ≤ s.val) := fun s ↦ by
    dsimp only [p', q']; exact fin_succ_le_predAbove_succAbove_iff hpq s
  have hsplit3 : ∀ (P : Fin n → Prop) [DecidablePred P] (A B C : Fin n → V),
      (∑ s : Fin n, if P s then (A s - B s - C s) else 0) =
        (∑ s : Fin n, if P s then A s else 0) - (∑ s : Fin n, if P s then B s else 0) -
          ∑ s : Fin n, if P s then C s else 0 := fun P _ A B C ↦ by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun s _ ↦ by split_ifs <;> abel
  simp_rw [hfilt1, hfilt2, Finset.sum_filter, hsplit3]
  simp only [map_sub, map_sum, apply_ite, map_zero]
  set S := L.twist ^ 2; set T₁ := homPairTripleOp L (X p); set T₂ := homPairTripleOp L (X p')
  set T₁' := homPairTripleOp L (S (X p).1, S (X p).2)
  set T₂' := homPairTripleOp L (S (X p').1, S (X p').2)
  set T₁₂ := homPairTripleOp L (T₁ (X p').1, S (X p').2) +
    homPairTripleOp L (S (X p').1, T₁ (X p').2)
  have hS₁ : ∀ a, S (T₁ a) = T₁' (S a) :=
    fun a ↦ DFunLike.congr_fun (twist_sq_comp_homPairTripleOp L (X p)) a
  have hS₂ : ∀ a, S (T₂ a) = T₂' (S a) :=
    fun a ↦ DFunLike.congr_fun (twist_sq_comp_homPairTripleOp L (X p')) a
  have hcomm_D := D_leibniz_twist_pow M d (X p) (X p') (g.1 (pairOddTuple W z))
  rw [← cochain_pairOddTuple_twist_sq g W z] at hcomm_D
  have hcomm_z : g.1 (pairOddTuple (pairMap (S ∘ₗ S) W) (T₁₂ (S z))) +
      g.1 (pairOddTuple (pairMap (S ∘ₗ S) W) (T₂' (T₁ z))) -
      g.1 (pairOddTuple (pairMap (S ∘ₗ S) W) (T₁' (T₂ z))) = 0 := by
    rw [← g.1.map_pairOddTuple_update_add_last, ← g.1.map_pairOddTuple_update_sub_last]
    have h0 := homPairTripleOp_comm_twist_zero L (X p) (X p') z
    change T₁₂ (S z) + (T₂' (T₁ z) - T₁' (T₂ z)) = 0 at h0
    rw [show T₁₂ (S z) + T₂' (T₁ z) - T₁' (T₂ z) = T₁₂ (S z) + (T₂' (T₁ z) - T₁' (T₂ z)) by abel,
      h0]; exact g.1.map_coord_zero (Fin.last (2 * n)) (by simp)
  have hdouble := homPairActEven_double_sum_sub (snocCochain g.1 (S (S z))) S T₁ T₂ T₁' T₂'
    hS₁ hS₂ (by rw [fin_predAbove_val_of_le hpq]; exact hpq_val : q'.val ≤ q.val) W
  have hneg_act :=
    homPairActEven_triple_comm_sum_zero (snocCochain g.1 (S (S z))) L (X p) (X p') q W
  simp only [snocCochain_pairTuple] at hdouble hneg_act
  have hz_sum : ∀ (w : A) (q₀ : ℕ) (T T' : A →ₗ[R] A), (∀ a, S (T a) = T' (S a)) →
      (∑ x : Fin n, if q₀ ≤ x.val then
        homPairActEven (snocCochain g.1 w) S T' x (pairMap S W) else 0) =
        ∑ x : Fin n, if q₀ ≤ x.val then
          g.1 (pairOddTuple (Function.update (pairMap (S ∘ₗ S) W) x
            (S (T (W x).1), S (S (W x).2))) w) +
          g.1 (pairOddTuple (Function.update (pairMap (S ∘ₗ S) W) x
            (S (S (W x).1), S (T (W x).2))) w)
        else 0 := fun w q₀ T T' hST ↦ Finset.sum_congr rfl fun s _ ↦ by
    split_ifs <;> simp [homPairActEven, snocCochain_pairTuple, pairMap_comp, pairMap, hST]
  simp only [pairMap_comp, pairMap]; dsimp only [p', q', W] at *; rw [hXp', hXp]
  rw [hz_sum (S (T₂ z)) q'.val T₁ T₁' hS₁, hz_sum (S (T₁ z)) q.val T₂ T₂' hS₂]
  simp only [hS₁, hS₂] at hdouble hneg_act hcomm_z ⊢
  simp only [show ∀ a, (L.twist ^ d) (S a) = (L.twist ^ (d + 2)) a from
    fun a ↦ twist_pow_add_two L.twist d a]
  dsimp only [S, T₁, T₂, T₁', T₂', T₁₂] at hcomm_z hdouble hneg_act ⊢
  have hcomb := congrArg₂ (· + ·) (congrArg₂ (· + ·) hcomm_D hcomm_z)
    (congrArg₂ (· + ·) (sub_eq_zero.mpr hdouble) hneg_act)
  simp only [add_zero] at hcomb; refine Eq.trans ?_ hcomb; abel
private lemma homDeltaEvenSum_comp_homDeltaEvenSum (M : HomLieYamagutiRepresentation L V)
    {n : ℕ} (f : HomLieYamagutiCochain L M (2 * n)) :
    homDeltaEvenSum M (n := n + 1) (homDeltaEvenSum M f.1) = 0 := by
  cases n with | zero => simp [homDeltaEvenSum] | succ m =>
    simp only [homDeltaEvenSum, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
      Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
    apply fin_involution_sum_zero (n := m); intro p q hpq
    have hcomm := homPairDerivEven_comm_of_le M (2 * m + 1) f
      (show p.castSucc ≤ q.castSucc.castSucc from Fin.castSucc_le_castSucc_iff.mpr hpq)
    rw [Fin.castSucc_succAbove_castSucc, Fin.castSucc_predAbove_castSucc,
      show 2 * m + 1 + 2 = 2 * (m + 1) + 1 by omega] at hcomm
    have h1 : ∀ a b : ℕ, (-1 : R) ^ ((m + 1) + b) * (-1 : R) ^ ((m + 1 + 1) + a) =
        (-1 : R) ^ ((m + 1) + a) * (-1 : R) ^ (m + b) := fun a b ↦ by
      rw [show (m + 1 + 1) + a = ((m + 1) + a) + 1 by omega,
        show (m + 1) + b = (m + b) + 1 by omega, pow_succ, pow_succ]; ring
    rw [← hcomm, ← add_smul, h1, h1, neg_one_pow_pair_zero hpq, zero_smul]
private lemma homDeltaOddSum_comp_homDeltaOddSum (M : HomLieYamagutiRepresentation L V)
    {n : ℕ} (g : HomLieYamagutiCochain L M (2 * n + 1)) :
    homDeltaOddSum M (n := n + 1) (homDeltaOddSum M g.1) = 0 := by
  have hs : homDeltaOddSum M (n := n + 1) =
      ∑ k : Fin (n + 2), ((-1 : R) ^ ((n + 1) + k.val)) • homPairDerivOdd M (2 * n + 2) k :=
    congrArg (fun d ↦ ∑ k : Fin (n + 2), ((-1 : R) ^ ((n + 1) + k.val)) • homPairDerivOdd M d k)
      (by omega)
  rw [hs]; simp only [homDeltaOddSum, LinearMap.sum_apply, LinearMap.smul_apply, map_sum,
    map_smul, Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
  apply fin_involution_sum_zero (n := n); intro p q hpq
  rw [← homPairDerivOdd_comm_of_le M (2 * n) g hpq, ← add_smul, mul_comm ((-1 : R) ^ (n + q.val)),
    mul_comm ((-1 : R) ^ (n + (q.predAbove p).val)), neg_one_pow_pair_zero hpq, zero_smul]
private lemma homPairDerivOdd_homTailBII (M : HomLieYamagutiRepresentation L V) {n : ℕ}
    (d : ℕ) (k : Fin (n + 1)) (g : HomLieYamagutiCochain L M (2 * n + 1)) :
    homPairDerivOdd M (d + 2) k.castSucc (homTailBII M d g.1) =
      homTailBII M (d + 2) (n := n + 1) (homPairDerivOdd M d k g.1) := by
  apply cochain_ext_pairOdd (n := n + 2); intro X z
  have hXinit : (Fin.init X) k = X k.castSucc := rfl
  rw [homPairDerivOdd_pairOddTuple, homTailBII_pairOddTuple (n := n + 1)]
  simp only [homTailBII_pairOddTuple, homPairDerivOdd_pairOddTuple, fin_removeNth_castSucc_last,
    fin_init_removeNth_castSucc, hXinit]
  have hkle : k.val ≤ (Fin.last n : Fin (n + 1)).val := by
    simp only [Fin.val_last]; exact Nat.le_of_lt_succ k.isLt
  rw [Finset.sum_filter, Fin.sum_univ_castSucc, add_comm]
  simp only [Fin.val_castSucc, hkle, ↓reduceIte]
  rw [Finset.sum_congr rfl fun s _ ↦ show (if k.val ≤ s.val then
        homPairActEven (snocCochain (homTailBII M d g.1) ((L.twist ^ 2) z)) (L.twist ^ 2)
          (homPairTripleOp L (X k.castSucc)) s.castSucc (Fin.removeNth k.castSucc X) else 0) =
      if k.val ≤ s.val then
        M.theta ((L.twist ^ (d + 2)) (X (Fin.last (n + 1))).2) ((L.twist ^ (d + 2)) z)
          (homPairActEven (snocCochain g.1 ((L.twist ^ 2) (X (Fin.last (n + 1))).1))
            (L.twist ^ 2) (homPairTripleOp L (X k.castSucc)) s (Fin.removeNth k (Fin.init X))) -
        M.theta ((L.twist ^ (d + 2)) (X (Fin.last (n + 1))).1) ((L.twist ^ (d + 2)) z)
          (homPairActEven (snocCochain g.1 ((L.twist ^ 2) (X (Fin.last (n + 1))).2))
            (L.twist ^ 2) (homPairTripleOp L (X k.castSucc)) s (Fin.removeNth k (Fin.init X)))
      else 0 from by
    split_ifs
    · simp only [homPairActEven, snocCochain_pairTuple, homTailBII_pairOddTuple,
        fin_init_update_castSucc, Function.update_of_ne (Fin.castSucc_ne_last s).symm,
        fin_removeNth_castSucc_last, fin_removeNth_castSucc_castSucc, ← pairMap_init,
        fin_init_removeNth_castSucc, pairMap, twist_pow_add_two, map_add]; abel
    · rfl]
  simp only [← Finset.sum_filter, homPairActEven, snocCochain_pairTuple, homTailBII_pairOddTuple,
    fin_init_update_last, Function.update_self, fin_removeNth_castSucc_last, ← pairMap_init,
    fin_init_removeNth_castSucc, pairMap, twist_pow_add_two, show 2 + d = d + 2 by omega]
  have hDth₁ := DFunLike.congr_fun (M.D_theta ((L.twist ^ d) (X k.castSucc).1)
    ((L.twist ^ d) (X k.castSucc).2) ((L.twist ^ d) (X (Fin.last (n + 1))).2) ((L.twist ^ d) z))
    (g.1 (pairOddTuple (Fin.removeNth k (Fin.init X)) (X (Fin.last (n + 1))).1))
  have hDth₂ := DFunLike.congr_fun (M.D_theta ((L.twist ^ d) (X k.castSucc).1)
    ((L.twist ^ d) (X k.castSucc).2) ((L.twist ^ d) (X (Fin.last (n + 1))).1) ((L.twist ^ d) z))
    (g.1 (pairOddTuple (Fin.removeNth k (Fin.init X)) (X (Fin.last (n + 1))).2))
  simp only [LinearMap.comp_apply, LinearMap.add_apply, twist_twist_pow, ← twist_pow_ternary,
    ← HomLieYamagutiRepresentation.dOp_def, homPairTripleOp_apply] at hDth₁ hDth₂ ⊢
  rw [cochain_pairOddTuple_twist_sq, cochain_pairOddTuple_twist_sq]
  simp only [map_sub, map_sum, Finset.sum_sub_distrib, twist_sq_eq, LinearMap.comp_apply]
    at hDth₁ hDth₂ ⊢; rw [hDth₁, hDth₂]; abel
private lemma homTailBII_homTailBII_add_homPairDerivOdd_last
    (M : HomLieYamagutiRepresentation L V) {n : ℕ} (d : ℕ)
    (g : HomLieYamagutiCochain L M (2 * n + 1)) :
    homTailBII M (d + 2) (n := n + 1) (homTailBII M d g.1) +
      homPairDerivOdd M (d + 2) (Fin.last (n + 1)) (homTailBII M d g.1) = 0 := by
  apply cochain_ext_pairOdd (n := n + 2); intro X c
  have hfilter : Finset.univ.filter
      (fun r : Fin (n + 1) ↦ (Fin.last (n + 1) : Fin (n + 2)).val ≤ r.val) = ∅ :=
    Finset.filter_false_of_mem fun r _ ↦ by have := r.isLt; simp only [Fin.val_last]; omega
  simp only [LieYamagutiCochain.add_apply, LieYamagutiCochain.zero_apply]
  rw [homTailBII_pairOddTuple (n := n + 1), homPairDerivOdd_pairOddTuple]
  simp only [homTailBII_pairOddTuple, Fin.removeNth_last, hfilter, Finset.sum_empty, sub_zero,
    homPairTripleOp_apply, ← pairMap_init, pairMap, twist_pow_add_two]
  rw [show (Fin.init X) (Fin.last n) = X (Fin.last n).castSucc from rfl]
  have hth₁ := DFunLike.congr_fun (M.theta_ternary ((L.twist ^ d) (X (Fin.last n).castSucc).2)
    ((L.twist ^ d) (X (Fin.last (n + 1))).1) ((L.twist ^ d) (X (Fin.last (n + 1))).2)
    ((L.twist ^ d) c)) (g.1 (pairOddTuple (Fin.init (Fin.init X)) (X (Fin.last n).castSucc).1))
  have hth₂ := DFunLike.congr_fun (M.theta_ternary ((L.twist ^ d) (X (Fin.last n).castSucc).1)
    ((L.twist ^ d) (X (Fin.last (n + 1))).1) ((L.twist ^ d) (X (Fin.last (n + 1))).2)
    ((L.twist ^ d) c)) (g.1 (pairOddTuple (Fin.init (Fin.init X)) (X (Fin.last n).castSucc).2))
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply,
    twist_twist_pow, ← twist_pow_ternary, ← HomLieYamagutiRepresentation.dOp_def] at hth₁ hth₂
  rw [cochain_pairOddTuple_twist_sq, cochain_pairOddTuple_twist_sq]
  simp only [map_sub, LinearMap.comp_apply]; rw [hth₁, hth₂]; abel
private lemma deltaII_comp_deltaII (M : HomLieYamagutiRepresentation L V) {n : ℕ}
    (g : HomLieYamagutiCochain L M (2 * n + 1)) :
    HomLieYamagutiRepresentation.deltaII M (n := n + 1)
      (HomLieYamagutiRepresentation.deltaII M g) = 0 := by
  apply HomLieYamagutiCochain.ext; intro x
  change (homTailBII M (2 * (n + 1)) (n := n + 1)
      (homTailBII M (2 * n) g.1 + homDeltaOddSum M g.1) +
    homDeltaOddSum M (n := n + 1) (homTailBII M (2 * n) g.1 + homDeltaOddSum M g.1)) x = 0
  have htail_eq : homTailBII M (2 * (n + 1)) (n := n + 1) = homTailBII M (2 * n + 2) :=
    congrArg (fun d ↦ homTailBII M d (n := n + 1)) (by omega)
  rw [htail_eq, map_add, map_add]
  have h1 : homDeltaOddSum M (n := n + 1) (homTailBII M (2 * n) g.1) =
      homPairDerivOdd M (2 * n + 2) (Fin.last (n + 1)) (homTailBII M (2 * n) g.1) -
        ∑ k : Fin (n + 1), ((-1 : R) ^ (n + k.val)) •
          homPairDerivOdd M (2 * n + 2) k.castSucc (homTailBII M (2 * n) g.1) := by
    have hs : homDeltaOddSum M (n := n + 1) =
        ∑ k : Fin (n + 2), ((-1 : R) ^ ((n + 1) + k.val)) • homPairDerivOdd M (2 * n + 2) k :=
      congrArg (fun d ↦ ∑ k : Fin (n + 2), ((-1 : R) ^ ((n + 1) + k.val)) • homPairDerivOdd M d k)
        (by omega)
    rw [hs, LinearMap.sum_apply, Fin.sum_univ_castSucc]
    simp only [LinearMap.smul_apply, Fin.val_last, Fin.val_castSucc]
    have hlast : (-1 : R) ^ ((n + 1) + (n + 1)) = 1 := by
      rw [show (n + 1) + (n + 1) = 2 * (n + 1) by omega, pow_mul, neg_one_sq, one_pow]
    have hpow : ∀ k : Fin (n + 1), ((-1 : R) ^ ((n + 1) + k.val)) •
            homPairDerivOdd M (2 * n + 2) k.castSucc (homTailBII M (2 * n) g.1) =
          -((-1 : R) ^ (n + k.val) •
            homPairDerivOdd M (2 * n + 2) k.castSucc (homTailBII M (2 * n) g.1)) := fun k ↦ by
      rw [show (n + 1) + k.val = (n + k.val) + 1 by omega, pow_succ, mul_neg_one, neg_smul]
    simp only [hpow, Finset.sum_neg_distrib, hlast, one_smul]; abel
  have h2 : homTailBII M (2 * n + 2) (n := n + 1) (homDeltaOddSum M g.1) =
      ∑ k : Fin (n + 1), ((-1 : R) ^ (n + k.val)) •
        homPairDerivOdd M (2 * n + 2) k.castSucc (homTailBII M (2 * n) g.1) := by
    rw [homDeltaOddSum, LinearMap.sum_apply, map_sum]; simp only [LinearMap.smul_apply, map_smul]
    exact Finset.sum_congr rfl fun k _ ↦ congrArg _ (homPairDerivOdd_homTailBII M (2 * n) k g).symm
  rw [h1, h2, homDeltaOddSum_comp_homDeltaOddSum]
  have hz := DFunLike.congr_fun (homTailBII_homTailBII_add_homPairDerivOdd_last M (2 * n) g) x
  simp only [LieYamagutiCochain.add_apply, LieYamagutiCochain.sub_apply,
    LieYamagutiCochain.zero_apply] at hz ⊢
  have hsum : ∀ a b c : V, a + c + (b - c + 0) = a + b := fun _ _ _ ↦ by abel
  rw [hsum]; exact hz
private lemma homPairDerivEven_homTailBI (M : HomLieYamagutiRepresentation L V) {n : ℕ}
    (d : ℕ) (k : Fin (n + 1)) (g : HomLieYamagutiCochain L M (2 * n + 1)) :
    homPairDerivEven M (d + 1) k.castSucc (homTailBI M d g.1) =
      homTailBI M (d + 2) (n := n + 1) (homPairDerivOdd M d k g.1) := by
  apply cochain_ext_pairEven (n := n + 2); intro X
  have hXinit : (Fin.init X) k = X k.castSucc := rfl
  rw [homPairDerivEven_pairTuple, homTailBI_pairTuple (n := n + 1)]
  simp only [homTailBI_pairTuple, homPairDerivOdd_pairOddTuple, fin_removeNth_castSucc_last,
    fin_init_removeNth_castSucc, pairMap_init, hXinit]
  have hter_tw : ∀ a, L.twist (homPairTripleOp L (X k.castSucc) a) =
      homPairTripleOp L (L.twist (X k.castSucc).1, L.twist (X k.castSucc).2) (L.twist a) :=
    fun a ↦ by simp only [homPairTripleOp_apply, HomLieYamaguti.IsMultiplicative.map_ternary]
  have hkle : k.val ≤ (Fin.last n : Fin (n + 1)).val := by
    simp only [Fin.val_last]; exact Nat.le_of_lt_succ k.isLt
  rw [Finset.sum_filter, Fin.sum_univ_castSucc, add_comm]
  simp only [Fin.val_castSucc, hkle, ↓reduceIte]
  rw [Finset.sum_congr rfl fun s _ ↦ show (if k.val ≤ s.val then
        homPairActEven (homTailBI M d g.1) (L.twist ^ 2)
          (homPairTripleOp L (X k.castSucc)) s.castSucc (Fin.removeNth k.castSucc X) else 0) =
      if k.val ≤ s.val then
        M.rho ((L.twist ^ (d + 2)) (X (Fin.last (n + 1))).1)
          (homPairActEven (snocCochain g.1 ((L.twist ^ 2) (X (Fin.last (n + 1))).2))
            (L.twist ^ 2) (homPairTripleOp L (X k.castSucc)) s (Fin.removeNth k (Fin.init X))) -
        M.rho ((L.twist ^ (d + 2)) (X (Fin.last (n + 1))).2)
          (homPairActEven (snocCochain g.1 ((L.twist ^ 2) (X (Fin.last (n + 1))).1))
            (L.twist ^ 2) (homPairTripleOp L (X k.castSucc)) s (Fin.removeNth k (Fin.init X))) -
        homPairActEven (snocCochain g.1 ((L.twist ^ 2)
            (L.bracket (X (Fin.last (n + 1))).1 (X (Fin.last (n + 1))).2)))
          (L.twist ^ 2) (homPairTripleOp L (L.twist (X k.castSucc).1, L.twist (X k.castSucc).2))
          s (pairMap L.twist (Fin.removeNth k (Fin.init X)))
      else 0 from by
    split_ifs
    · have hcp : pairMap L.twist (pairMap (L.twist ^ 2) (Fin.removeNth k (Fin.init X))) =
          pairMap (L.twist ^ 2) (pairMap L.twist (Fin.removeNth k (Fin.init X))) :=
        funext fun i ↦ by simp only [pairMap, twist_pow_comm]
      simp only [homPairActEven, snocCochain_pairTuple, homTailBI_pairTuple, pairMap_update,
        fin_init_update_castSucc, Function.update_of_ne (Fin.castSucc_ne_last s).symm,
        fin_removeNth_castSucc_last, fin_removeNth_castSucc_castSucc, ← pairMap_init,
        fin_init_removeNth_castSucc, pairMap, twist_pow_add_two, map_add, ← twist_pow_comm,
        ← twist_pow_bracket, hter_tw, hcp]; abel
    · rfl]
  simp only [← Finset.sum_filter, homPairActEven, homTailBI_pairTuple, fin_init_update_last,
    Function.update_self, fin_removeNth_castSucc_last, ← pairMap_init,
    fin_init_removeNth_castSucc, pairMap, twist_pow_add_two]
  have hDr₁ := DFunLike.congr_fun (M.D_rho ((L.twist ^ d) (X k.castSucc).1)
    ((L.twist ^ d) (X k.castSucc).2) ((L.twist ^ d) (X (Fin.last (n + 1))).1))
    (g.1 (pairOddTuple (Fin.removeNth k (Fin.init X)) (X (Fin.last (n + 1))).2))
  have hDr₂ := DFunLike.congr_fun (M.D_rho ((L.twist ^ d) (X k.castSucc).1)
    ((L.twist ^ d) (X k.castSucc).2) ((L.twist ^ d) (X (Fin.last (n + 1))).2))
    (g.1 (pairOddTuple (Fin.removeNth k (Fin.init X)) (X (Fin.last (n + 1))).1))
  have hMtw : ∀ v : V, M.twist (M.twist v) = (M.twist ∘ₗ M.twist) v := fun _ ↦ rfl
  simp only [LinearMap.comp_apply, LinearMap.add_apply, ← twist_pow_ternary,
    ← HomLieYamagutiRepresentation.dOp_def, ← twist_pow_succ_apply,
    show d + 1 + 1 = d + 2 by omega] at hDr₁ hDr₂; rw [hMtw] at hDr₁ hDr₂
  have htb : homPairTripleOp L (L.twist (X k.castSucc).1, L.twist (X k.castSucc).2)
        (L.bracket (X (Fin.last (n + 1))).1 (X (Fin.last (n + 1))).2) =
      L.bracket (homPairTripleOp L (X k.castSucc) (X (Fin.last (n + 1))).1)
          ((L.twist ^ 2) (X (Fin.last (n + 1))).2) +
        L.bracket ((L.twist ^ 2) (X (Fin.last (n + 1))).1)
          (homPairTripleOp L (X k.castSucc) (X (Fin.last (n + 1))).2) := by
    simpa only [homPairTripleOp_apply, twist_sq_eq] using
      L.ternary_twist_bracket (X k.castSucc).1 (X k.castSucc).2
        (X (Fin.last (n + 1))).1 (X (Fin.last (n + 1))).2
  have hcomm_p : pairMap (L.twist ^ 2) (pairMap L.twist (Fin.removeNth k (Fin.init X))) =
      pairMap L.twist (pairMap (L.twist ^ 2) (Fin.removeNth k (Fin.init X))) :=
    funext fun i ↦ by simp only [pairMap, twist_pow_comm]
  simp only [homPairTripleOp_apply, hXinit, show 1 + d = d + 1 by omega, ← pairMap_removeNth,
    twist_pow_comm, ← twist_pow_succ_apply] at hDr₁ hDr₂ htb ⊢
  rw [cochain_pairOddTuple_twist_sq, cochain_pairOddTuple_twist_sq, hcomm_p]
  simp only [pairMap, twist_pow_comm, ← twist_pow_succ_apply, map_sub, map_add, map_sum,
    Finset.sum_sub_distrib, Finset.sum_add_distrib] at hDr₁ hDr₂ ⊢
  rw [hDr₁, hDr₂, htb, g.1.map_pairOddTuple_update_add_last]; abel
private lemma homTailBI_homTailBII (M : HomLieYamagutiRepresentation L V) {n : ℕ}
    (d : ℕ) (g : HomLieYamagutiCochain L M (2 * n + 1)) :
    homTailBI M (d + 2) (n := n + 1) (homTailBII M d g.1) = 0 := by
  apply cochain_ext_pairEven (n := n + 2); intro X
  rw [LieYamagutiCochain.zero_apply, homTailBI_pairTuple (n := n + 1)]
  simp only [homTailBII_pairOddTuple]
  have h1 : (Fin.init X) (Fin.last n) = X (Fin.last n).castSucc := rfl
  have hlast_tw : (pairMap L.twist (Fin.init X)) (Fin.last n) =
      (L.twist (X (Fin.last n).castSucc).1, L.twist (X (Fin.last n).castSucc).2) := rfl
  rw [h1, hlast_tw]; dsimp only; rw [← pairMap_init]
  have htw_g : ∀ u, g.1 (pairOddTuple (pairMap L.twist (Fin.init (Fin.init X))) (L.twist u)) =
      M.twist (g.1 (pairOddTuple (Fin.init (Fin.init X)) u)) := fun u ↦ by
    simpa only [pow_one] using cochain_pairOddTuple_twist_pow g 1 (Fin.init (Fin.init X)) u
  have hth₁ := DFunLike.congr_fun
    (M.theta_bracket_right ((L.twist ^ d) (X (Fin.last n).castSucc).2)
      ((L.twist ^ d) (X (Fin.last (n + 1))).1) ((L.twist ^ d) (X (Fin.last (n + 1))).2))
    (g.1 (pairOddTuple (Fin.init (Fin.init X)) (X (Fin.last n).castSucc).1))
  have hth₂ := DFunLike.congr_fun
    (M.theta_bracket_right ((L.twist ^ d) (X (Fin.last n).castSucc).1)
      ((L.twist ^ d) (X (Fin.last (n + 1))).1) ((L.twist ^ d) (X (Fin.last (n + 1))).2))
    (g.1 (pairOddTuple (Fin.init (Fin.init X)) (X (Fin.last n).castSucc).2))
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, ← twist_pow_bracket,
    ← twist_pow_succ_apply] at hth₁ hth₂
  rw [htw_g, htw_g, twist_pow_comm, twist_pow_comm]
  simp only [map_sub, ← twist_pow_succ_apply]; rw [hth₁, hth₂]; abel
private lemma deltaI_comp_delta (M : HomLieYamagutiRepresentation L V) {n : ℕ}
    (fg : HomLieYamagutiPairedCochain L M n) :
    HomLieYamagutiRepresentation.deltaI M (n := n + 1)
      (HomLieYamagutiRepresentation.delta M fg) = 0 := by
  apply HomLieYamagutiCochain.ext; intro x
  change (homTailBI M (2 * (n + 1)) (n := n + 1)
      (homTailBII M (2 * n) fg.2.1 + homDeltaOddSum M fg.2.1) +
    homDeltaEvenSum M (n := n + 1) (homTailBI M (2 * n) fg.2.1 + homDeltaEvenSum M fg.1.1)) x = 0
  have htail_eq : homTailBI M (2 * (n + 1)) (n := n + 1) = homTailBI M (2 * n + 2) :=
    congrArg (fun d ↦ homTailBI M d (n := n + 1)) (by omega)
  rw [htail_eq, map_add, map_add]
  have h1 : homDeltaEvenSum M (n := n + 1) (homTailBI M (2 * n) fg.2.1) =
      -∑ k : Fin (n + 1), ((-1 : R) ^ (n + k.val)) •
        homPairDerivEven M (2 * n + 1) k.castSucc (homTailBI M (2 * n) fg.2.1) := by
    rw [homDeltaEvenSum, LinearMap.sum_apply, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [LinearMap.smul_apply, show (-1 : R) ^ ((n + 1) + k.val) = -((-1 : R) ^ (n + k.val)) by
      rw [show (n + 1) + k.val = (n + k.val) + 1 by omega, pow_succ]; ring, neg_smul]
  have h2 : homTailBI M (2 * n + 2) (n := n + 1) (homDeltaOddSum M fg.2.1) =
      ∑ k : Fin (n + 1), ((-1 : R) ^ (n + k.val)) •
        homPairDerivEven M (2 * n + 1) k.castSucc (homTailBI M (2 * n) fg.2.1) := by
    rw [homDeltaOddSum, LinearMap.sum_apply, map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [LinearMap.smul_apply, map_smul, homPairDerivEven_homTailBI]
  rw [homDeltaEvenSum_comp_homDeltaEvenSum, h1, homTailBI_homTailBII, h2]
  simp only [LieYamagutiCochain.add_apply, LieYamagutiCochain.neg_apply,
    LieYamagutiCochain.zero_apply]; abel
end DeltaSqZero

/-! ### Main Theorems: `δ² = 0`, Cohomology, and `(2,3)`-Cocycles -/

namespace HomLieYamagutiRepresentation
open LieYamagutiCochain (pairTuple pairOddTuple tuplePairs toOne pairTuple_even pairTuple_odd
  pairOddTuple_even pairOddTuple_odd pairOddTuple_last)
variable {R : Type u} {A : Type v} {V : Type w}
variable [CommRing R] [AddCommGroup A] [Module R A] [AddCommGroup V] [Module R V]
variable {L : HomLieYamaguti R A} [L.IsMultiplicative]

/-- Fundamental cochain complex identity `δ(δ(f, g)) = (0, 0)` in all degrees `(2n, 2n+1)`. -/
theorem delta_comp_delta (M : HomLieYamagutiRepresentation L V) {n : ℕ}
    (fg : HomLieYamagutiPairedCochain L M n) : delta M (n := n + 1) (delta M fg) = 0 :=
  Prod.ext (deltaI_comp_delta M fg) (deltaII_comp_deltaII M fg.2)
/-- Degree-`1 → (2, 3) → (4, 5)` coboundary square-zero identity `δ(δ₁ f) = (0, 0)`. -/
theorem delta_comp_deltaOne (M : HomLieYamagutiRepresentation L V)
    (f : HomLieYamagutiCochain L M 1) : delta M (n := 1) (deltaOne M f) = 0 := by
  rw [deltaOne_eq_delta]; exact delta_comp_delta M (n := 0) (0, f)
private lemma pairTuple1 {α : Type*} (a b : α) : pairTuple (fun _ : Fin 1 ↦ (a, b)) = ![a, b] :=
  funext fun | ⟨0, _⟩ => pairTuple_even _ 0 | ⟨1, _⟩ => pairTuple_odd _ 0
private lemma pairOddTuple1 {α : Type*} (a b c : α) :
    pairOddTuple (fun _ : Fin 1 ↦ (a, b)) c = ![a, b, c] := funext fun
  | ⟨0, _⟩ => pairOddTuple_even _ c 0 | ⟨1, _⟩ => pairOddTuple_odd _ c 0
  | ⟨2, _⟩ => pairOddTuple_last _ c
private lemma fin1_update {α : Type*} (Y : Fin 1 → α) (p : α) :
    Function.update Y 0 p = fun _ ↦ p := funext fun i ↦ by fin_cases i; simp
private lemma pairMap_const (S : A →ₗ[R] A) (a b : A) :
    pairMap S (fun _ : Fin 1 ↦ (a, b)) = fun _ ↦ (S a, S b) := rfl
/-- Pointwise evaluation of `deltaI` at degree `n = 1` on `4`-tuples. -/
theorem deltaI_one_apply (M : HomLieYamagutiRepresentation L V)
    (fg : HomLieYamagutiPairedCochain L M 1) (x₁ x₂ x₃ x₄ : A) :
    (deltaI M (n := 1) fg).1 ![x₁, x₂, x₃, x₄] =
      M.rho ((L.twist ^ 2) x₃) (fg.2.1 ![x₁, x₂, x₄]) -
      M.rho ((L.twist ^ 2) x₄) (fg.2.1 ![x₁, x₂, x₃]) -
      fg.2.1 ![L.twist x₁, L.twist x₂, L.bracket x₃ x₄] -
      M.dOp (L.twist x₁) (L.twist x₂) (fg.1.1 ![x₃, x₄]) +
      fg.1.1 ![L.ternary x₁ x₂ x₃, (L.twist ^ 2) x₄] +
      fg.1.1 ![(L.twist ^ 2) x₃, L.ternary x₁ x₂ x₄] := by
  let X : Fin 2 → A × A := fun i ↦ if i.val = 0 then (x₁, x₂) else (x₃, x₄)
  have hx : (![x₁, x₂, x₃, x₄] : Fin 4 → A) = pairTuple X := funext fun
    | ⟨0, _⟩ => (pairTuple_even X 0).symm | ⟨1, _⟩ => (pairTuple_odd X 0).symm
    | ⟨2, _⟩ => (pairTuple_even X 1).symm | ⟨3, _⟩ => (pairTuple_odd X 1).symm
  rw [hx, deltaI_succ_pairTuple, Fin.sum_univ_one]
  have hfilt : Finset.univ.filter (fun r : Fin 1 ↦ (0 : Fin 2).1 ≤ r.1) = Finset.univ := by decide
  have hinit0 : Fin.init X = fun _ ↦ (x₁, x₂) := funext fun i ↦ by fin_cases i; rfl
  have hrem0 : Fin.removeNth 0 X = fun _ ↦ (x₃, x₄) := funext fun i ↦ by fin_cases i; rfl
  rw [homTailBI_pairTuple, homPairDerivEven_pairTuple, Fin.castSucc_zero, hfilt, Fin.sum_univ_one]
  simp only [show X (Fin.last 1) = (x₃, x₄) from rfl, show X 0 = (x₁, x₂) from rfl,
    homPairActEven, hrem0, hinit0, pairMap_const, homPairTripleOp_apply, Fin.val_zero, mul_zero,
    add_zero, zero_add, pow_one, neg_one_smul, pairTuple1, pairOddTuple1]
  rw [fin1_update, fin1_update, pairTuple1, pairTuple1]; abel
/-- Pointwise evaluation of `deltaII` at degree `n = 1` on `5`-tuples. -/
theorem deltaII_one_apply (M : HomLieYamagutiRepresentation L V)
    (g : HomLieYamagutiCochain L M 3) (x₁ x₂ x₃ x₄ z : A) :
    (deltaII M (n := 1) g).1 ![x₁, x₂, x₃, x₄, z] =
      M.theta ((L.twist ^ 2) x₄) ((L.twist ^ 2) z) (g.1 ![x₁, x₂, x₃]) -
      M.theta ((L.twist ^ 2) x₃) ((L.twist ^ 2) z) (g.1 ![x₁, x₂, x₄]) -
      M.dOp ((L.twist ^ 2) x₁) ((L.twist ^ 2) x₂) (g.1 ![x₃, x₄, z]) +
      g.1 ![L.ternary x₁ x₂ x₃, (L.twist ^ 2) x₄, (L.twist ^ 2) z] +
      g.1 ![(L.twist ^ 2) x₃, L.ternary x₁ x₂ x₄, (L.twist ^ 2) z] +
      g.1 ![(L.twist ^ 2) x₃, (L.twist ^ 2) x₄, L.ternary x₁ x₂ z] +
      M.dOp ((L.twist ^ 2) x₃) ((L.twist ^ 2) x₄) (g.1 ![x₁, x₂, z]) -
      g.1 ![(L.twist ^ 2) x₁, (L.twist ^ 2) x₂, L.ternary x₃ x₄ z] := by
  let X : Fin 2 → A × A := fun i ↦ if i.val = 0 then (x₁, x₂) else (x₃, x₄)
  have hx : (![x₁, x₂, x₃, x₄, z] : Fin 5 → A) = pairOddTuple X z := funext fun
    | ⟨0, _⟩ => (pairOddTuple_even X z 0).symm | ⟨1, _⟩ => (pairOddTuple_odd X z 0).symm
    | ⟨2, _⟩ => (pairOddTuple_even X z 1).symm | ⟨3, _⟩ => (pairOddTuple_odd X z 1).symm
    | ⟨4, _⟩ => (pairOddTuple_last X z).symm
  rw [hx, deltaII_pairOddTuple (n := 1), Fin.sum_univ_two]
  have hfilt0 : Finset.univ.filter (fun r : Fin 1 ↦ 0 ≤ r.val) = Finset.univ := by decide
  have hfilt1 : Finset.univ.filter (fun r : Fin 1 ↦ 1 ≤ r.val) = ∅ := by decide
  have hinit0 : Fin.init X = fun _ ↦ (x₁, x₂) := funext fun i ↦ by fin_cases i; rfl
  have hrem0 : Fin.removeNth 0 X = fun _ ↦ (x₃, x₄) := funext fun i ↦ by fin_cases i; rfl
  have hrem1 : Fin.removeNth 1 X = fun _ ↦ (x₁, x₂) := funext fun i ↦ by fin_cases i; rfl
  simp only [homTailBII_pairOddTuple, homPairDerivOdd_pairOddTuple, Fin.val_zero, Fin.val_one,
    hfilt0, hfilt1, Fin.sum_univ_one, Finset.sum_empty, show X (Fin.last 1) = (x₃, x₄) from rfl,
    show X 0 = (x₁, x₂) from rfl, show X 1 = (x₃, x₄) from rfl, homPairActEven,
    snocCochain_pairTuple, hrem0, hrem1, hinit0, pairMap_const, fin1_update, homPairTripleOp_apply,
    sub_zero, show (-1 : R) ^ (1 + 0) = -1 by simp, show (-1 : R) ^ (1 + 1) = 1 by simp,
    neg_one_smul, one_smul, pairOddTuple1]; abel
end HomLieYamagutiRepresentation
end PaperLib.Algebra.Lie
