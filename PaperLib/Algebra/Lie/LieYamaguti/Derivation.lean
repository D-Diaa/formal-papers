module

public import PaperLib.Algebra.Lie.LieYamaguti.Cochain

/-!
# Pair-Contraction Derivations and Tail Operators for Lie–Yamaguti Cohomology

This module defines the tail operators `tailBI` and `tailBII` and the pair-contraction derivations
`pairDerivEven` and `pairDerivOdd` (via `pairActEven`, `pairActOdd`, and `pairTripleOp`) that
decompose the Yamaguti coboundary operator across all degrees, together with their algebraic
identities and compatibility with cochain postcomposition and pullback.

## Main declarations

- `LieYamagutiRep.pairActEven`, `LieYamagutiRep.pairActOdd`: pair-contraction action of a linear
  endomorphism on even and odd cochains.
- `LieYamagutiRep.pairTripleOp`: inner ternary multiplication operator `z ↦ {a, b, z}` associated
  with a pair `(a, b)`.
- `LieYamagutiRep.tailBI`, `LieYamagutiRep.tailBII`: tail operators `B_I` and `B_II` acting on the
  trailing arguments of odd cochains.
- `LieYamagutiRep.pairDerivEven`, `LieYamagutiRep.pairDerivOdd`: pair-contraction derivations `D_k`
  on even and odd cochains.
- `LieYamagutiRep.pairTripleOp_comm`, `LieYamagutiRep.pairActEven_comm`,
  `LieYamagutiRep.pairActOdd_comm`: commutator identities underlying `δ² = 0`.
- `LieYamagutiRep.tailBI_postcomp`, `LieYamagutiRep.tailBII_postcomp`,
  `LieYamagutiRep.pairDerivEven_postcomp`, `LieYamagutiRep.pairDerivOdd_postcomp`,
  `LieYamagutiRep.tailBI_pullback`, `LieYamagutiRep.tailBII_pullback`,
  `LieYamagutiRep.pairDerivEven_pullback`, `LieYamagutiRep.pairDerivOdd_pullback`: naturality of
  the tail and pair-derivation operators.
-/

public section

namespace PaperLib

universe u v w v₁ v₂ w₁ w₂

namespace LieYamagutiRep

section FinHelpers

private lemma fin_init_update_last {α : Type*} {m : ℕ} (X : Fin (m + 1) → α) (u : α) :
    Fin.init (Function.update X (Fin.last m) u) = Fin.init X := by
  funext k; exact Function.update_of_ne (Fin.castSucc_ne_last k) u X

private lemma fin_init_update_castSucc {α : Type*} {m : ℕ} (X : Fin (m + 1) → α) (i : Fin m)
    (u : α) : Fin.init (Function.update X i.castSucc u) = Function.update (Fin.init X) i u := by
  funext k; by_cases hk : k = i <;> simp [Fin.init_def, hk]

private lemma fin_init_removeNth_castSucc {α : Type*} {m : ℕ} (X : Fin (m + 2) → α)
    (k : Fin (m + 1)) : Fin.init (Fin.removeNth k.castSucc X) = Fin.removeNth k (Fin.init X) := by
  funext i
  simp only [Fin.init_def, Fin.removeNth_apply]
  congr 1
  ext
  simp only [Fin.succAbove, Fin.val_castSucc, Fin.lt_def]
  split_ifs <;> simp

private lemma fin_removeNth_castSucc_last {α : Type*} {m : ℕ} (X : Fin (m + 2) → α)
    (k : Fin (m + 1)) : Fin.removeNth k.castSucc X (Fin.last m) = X (Fin.last (m + 1)) := by
  simp only [Fin.removeNth_apply]
  congr 1
  ext
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_last]
  split_ifs with h
  · exfalso; have := Fin.isLt k; omega
  · simp

private lemma fin_pairMap_init {L₁ L₂ : Type*} (φ : L₁ → L₂) {m : ℕ}
    (X : Fin (m + 1) → L₁ × L₁) :
    (fun k ↦ (φ (Fin.init X k).1, φ (Fin.init X k).2)) =
      Fin.init (fun k ↦ (φ (X k).1, φ (X k).2)) := rfl

private lemma fin_pairMap_removeNth {L₁ L₂ : Type*} (φ : L₁ → L₂) {m : ℕ} (k : Fin (m + 1))
    (X : Fin (m + 1) → L₁ × L₁) :
    (fun i ↦ (φ (Fin.removeNth k X i).1, φ (Fin.removeNth k X i).2)) =
      Fin.removeNth k (fun i ↦ (φ (X i).1, φ (X i).2)) := rfl

private lemma fin_pairMap_update {L₁ L₂ : Type*} (φ : L₁ → L₂) {m : ℕ}
    (Y : Fin m → L₁ × L₁) (r : Fin m) (u : L₁ × L₁) :
    (fun k ↦ (φ (Function.update Y r u k).1, φ (Function.update Y r u k).2)) =
      Function.update (fun k ↦ (φ (Y k).1, φ (Y k).2)) r (φ u.1, φ u.2) := by
  funext k; by_cases hk : k = r <;> simp [hk]

end FinHelpers

/-! ### Pair-contraction and tail operators -/

section PairAct

variable {R : Type u} {L : Type v} {V : Type w} [CommRing R]
variable [AddCommGroup L] [Module R L] [AddCommGroup V] [Module R V]

/-- Action of a linear endomorphism `T : L →ₗ[R] L` on the `r`-th pair of an even cochain `f`. -/
@[expose] def pairActEven {n : ℕ} (f : LieYamagutiCochain R L V (2 * n)) (T : L →ₗ[R] L)
    (r : Fin n) (Y : Fin n → L × L) : V :=
  f (LieYamagutiCochain.pairTuple (Function.update Y r (T (Y r).1, (Y r).2))) +
    f (LieYamagutiCochain.pairTuple (Function.update Y r ((Y r).1, T (Y r).2)))

/-- Action of a linear endomorphism `T : L →ₗ[R] L` on the `r`-th pair of an odd cochain `g`. -/
@[expose] def pairActOdd {n : ℕ} (g : LieYamagutiCochain R L V (2 * n + 1)) (T : L →ₗ[R] L)
    (r : Fin n) (Y : Fin n → L × L) (z : L) : V :=
  g (LieYamagutiCochain.pairOddTuple (Function.update Y r (T (Y r).1, (Y r).2)) z) +
    g (LieYamagutiCochain.pairOddTuple (Function.update Y r ((Y r).1, T (Y r).2)) z)

/-- Definitional expansion of `LieYamagutiRep.pairActEven`. -/
theorem pairActEven_def {n : ℕ} (f : LieYamagutiCochain R L V (2 * n)) (T : L →ₗ[R] L)
    (r : Fin n) (Y : Fin n → L × L) :
    pairActEven f T r Y =
      f (LieYamagutiCochain.pairTuple (Function.update Y r (T (Y r).1, (Y r).2))) +
        f (LieYamagutiCochain.pairTuple (Function.update Y r ((Y r).1, T (Y r).2))) := rfl

/-- Definitional expansion of `LieYamagutiRep.pairActOdd`. -/
theorem pairActOdd_def {n : ℕ} (g : LieYamagutiCochain R L V (2 * n + 1)) (T : L →ₗ[R] L)
    (r : Fin n) (Y : Fin n → L × L) (z : L) :
    pairActOdd g T r Y z =
      g (LieYamagutiCochain.pairOddTuple (Function.update Y r (T (Y r).1, (Y r).2)) z) +
        g (LieYamagutiCochain.pairOddTuple (Function.update Y r ((Y r).1, T (Y r).2)) z) := rfl

/-- Applying `pairActEven` with the zero endomorphism vanishes. -/
@[simp] theorem pairActEven_zero_op {n : ℕ} (f : LieYamagutiCochain R L V (2 * n))
    (r : Fin n) (Y : Fin n → L × L) : pairActEven f 0 r Y = 0 := by
  simp only [pairActEven, LinearMap.zero_apply]
  have h1 : f (LieYamagutiCochain.pairTuple (Function.update Y r (0, (Y r).2))) = 0 :=
    f.map_coord_zero ⟨2 * r.val, by omega⟩ (by simp)
  have h2 : f (LieYamagutiCochain.pairTuple (Function.update Y r ((Y r).1, 0))) = 0 :=
    f.map_coord_zero ⟨2 * r.val + 1, by omega⟩ (by simp)
  rw [h1, h2, add_zero]

/-- Applying `pairActOdd` with the zero endomorphism vanishes. -/
@[simp] theorem pairActOdd_zero_op {n : ℕ} (g : LieYamagutiCochain R L V (2 * n + 1))
    (r : Fin n) (Y : Fin n → L × L) (z : L) : pairActOdd g 0 r Y z = 0 := by
  simp only [pairActOdd, LinearMap.zero_apply]
  have h1 : g (LieYamagutiCochain.pairOddTuple (Function.update Y r (0, (Y r).2)) z) = 0 :=
    g.map_coord_zero ⟨2 * r.val, by omega⟩ (by simp)
  have h2 : g (LieYamagutiCochain.pairOddTuple (Function.update Y r ((Y r).1, 0)) z) = 0 :=
    g.map_coord_zero ⟨2 * r.val + 1, by omega⟩ (by simp)
  rw [h1, h2, add_zero]

/-- `pairActEven` is additive in the endomorphism argument. -/
theorem pairActEven_add_op {n : ℕ} (f : LieYamagutiCochain R L V (2 * n))
    (T₁ T₂ : L →ₗ[R] L) (r : Fin n) (Y : Fin n → L × L) :
    pairActEven f (T₁ + T₂) r Y = pairActEven f T₁ r Y + pairActEven f T₂ r Y := by
  simp only [pairActEven, LinearMap.add_apply]
  rw [f.map_pairTuple_update_add_left, f.map_pairTuple_update_add_right]
  abel

/-- `pairActEven` is `R`-homogeneous in the endomorphism argument. -/
theorem pairActEven_smul_op {n : ℕ} (f : LieYamagutiCochain R L V (2 * n))
    (c : R) (T : L →ₗ[R] L) (r : Fin n) (Y : Fin n → L × L) :
    pairActEven f (c • T) r Y = c • pairActEven f T r Y := by
  simp only [pairActEven, LinearMap.smul_apply]
  rw [f.map_pairTuple_update_smul_left, f.map_pairTuple_update_smul_right, smul_add]

/-- `pairActOdd` is additive in the endomorphism argument. -/
theorem pairActOdd_add_op {n : ℕ} (g : LieYamagutiCochain R L V (2 * n + 1))
    (T₁ T₂ : L →ₗ[R] L) (r : Fin n) (Y : Fin n → L × L) (z : L) :
    pairActOdd g (T₁ + T₂) r Y z = pairActOdd g T₁ r Y z + pairActOdd g T₂ r Y z := by
  simp only [pairActOdd, LinearMap.add_apply]
  rw [g.map_pairOddTuple_update_add_left, g.map_pairOddTuple_update_add_right]
  abel

/-- `pairActOdd` is `R`-homogeneous in the endomorphism argument. -/
theorem pairActOdd_smul_op {n : ℕ} (g : LieYamagutiCochain R L V (2 * n + 1))
    (c : R) (T : L →ₗ[R] L) (r : Fin n) (Y : Fin n → L × L) (z : L) :
    pairActOdd g (c • T) r Y z = c • pairActOdd g T r Y z := by
  simp only [pairActOdd, LinearMap.smul_apply]
  rw [g.map_pairOddTuple_update_smul_left, g.map_pairOddTuple_update_smul_right, smul_add]

private lemma pairActEven_update_add_left {n : ℕ} (f : LieYamagutiCochain R L V (2 * n))
    (T : L →ₗ[R] L) (r Yk : Fin n) (Y : Fin n → L × L) (a₁ a₂ b : L) :
    pairActEven f T r (Function.update Y Yk (a₁ + a₂, b)) =
      pairActEven f T r (Function.update Y Yk (a₁, b)) +
      pairActEven f T r (Function.update Y Yk (a₂, b)) := by
  simp only [pairActEven]
  by_cases h : r = Yk
  · subst h; simp only [Function.update_idem, Function.update_self, map_add]
    rw [f.map_pairTuple_update_add_left, f.map_pairTuple_update_add_left]; abel
  · have hcomm : ∀ u v : L × L,
        Function.update (Function.update Y Yk u) r v =
          Function.update (Function.update Y r v) Yk u :=
      fun u v ↦ Function.update_comm (Ne.symm h) u v Y
    simp only [Function.update_of_ne h, hcomm]
    rw [f.map_pairTuple_update_add_left, f.map_pairTuple_update_add_left]; abel

private lemma pairActEven_update_smul_left {n : ℕ} (f : LieYamagutiCochain R L V (2 * n))
    (T : L →ₗ[R] L) (r Yk : Fin n) (Y : Fin n → L × L) (c : R) (a b : L) :
    pairActEven f T r (Function.update Y Yk (c • a, b)) =
      c • pairActEven f T r (Function.update Y Yk (a, b)) := by
  simp only [pairActEven]
  by_cases h : r = Yk
  · subst h; simp only [Function.update_idem, Function.update_self, map_smul]
    rw [f.map_pairTuple_update_smul_left, f.map_pairTuple_update_smul_left, smul_add]
  · have hcomm : ∀ u v : L × L,
        Function.update (Function.update Y Yk u) r v =
          Function.update (Function.update Y r v) Yk u :=
      fun u v ↦ Function.update_comm (Ne.symm h) u v Y
    simp only [Function.update_of_ne h, hcomm]
    rw [f.map_pairTuple_update_smul_left, f.map_pairTuple_update_smul_left, smul_add]

private lemma pairActEven_update_add_right {n : ℕ} (f : LieYamagutiCochain R L V (2 * n))
    (T : L →ₗ[R] L) (r Yk : Fin n) (Y : Fin n → L × L) (a b₁ b₂ : L) :
    pairActEven f T r (Function.update Y Yk (a, b₁ + b₂)) =
      pairActEven f T r (Function.update Y Yk (a, b₁)) +
      pairActEven f T r (Function.update Y Yk (a, b₂)) := by
  simp only [pairActEven]
  by_cases h : r = Yk
  · subst h; simp only [Function.update_idem, Function.update_self, map_add]
    rw [f.map_pairTuple_update_add_right, f.map_pairTuple_update_add_right]; abel
  · have hcomm : ∀ u v : L × L,
        Function.update (Function.update Y Yk u) r v =
          Function.update (Function.update Y r v) Yk u :=
      fun u v ↦ Function.update_comm (Ne.symm h) u v Y
    simp only [Function.update_of_ne h, hcomm]
    rw [f.map_pairTuple_update_add_right, f.map_pairTuple_update_add_right]; abel

private lemma pairActEven_update_smul_right {n : ℕ} (f : LieYamagutiCochain R L V (2 * n))
    (T : L →ₗ[R] L) (r Yk : Fin n) (Y : Fin n → L × L) (c : R) (a b : L) :
    pairActEven f T r (Function.update Y Yk (a, c • b)) =
      c • pairActEven f T r (Function.update Y Yk (a, b)) := by
  simp only [pairActEven]
  by_cases h : r = Yk
  · subst h; simp only [Function.update_idem, Function.update_self, map_smul]
    rw [f.map_pairTuple_update_smul_right, f.map_pairTuple_update_smul_right, smul_add]
  · have hcomm : ∀ u v : L × L,
        Function.update (Function.update Y Yk u) r v =
          Function.update (Function.update Y r v) Yk u :=
      fun u v ↦ Function.update_comm (Ne.symm h) u v Y
    simp only [Function.update_of_ne h, hcomm]
    rw [f.map_pairTuple_update_smul_right, f.map_pairTuple_update_smul_right, smul_add]

private lemma pairActEven_pair_zero {n : ℕ} (f : LieYamagutiCochain R L V (2 * n))
    (T : L →ₗ[R] L) (r Yk : Fin n) (Y : Fin n → L × L) (a : L) :
    pairActEven f T r (Function.update Y Yk (a, a)) = 0 := by
  simp only [pairActEven]
  by_cases h : r = Yk
  · subst h; simp only [Function.update_idem, Function.update_self]
    rw [f.map_pairTuple_pair_antisymm Y r (T a) a, add_neg_cancel]
  · have hcomm : ∀ u v : L × L,
        Function.update (Function.update Y Yk u) r v =
          Function.update (Function.update Y r v) Yk u :=
      fun u v ↦ Function.update_comm (Ne.symm h) u v Y
    simp only [Function.update_of_ne h, hcomm, f.map_pairTuple_pair_zero, add_zero]

private lemma pairActOdd_update_add_left {n : ℕ} (g : LieYamagutiCochain R L V (2 * n + 1))
    (T : L →ₗ[R] L) (r Yk : Fin n) (Y : Fin n → L × L) (z : L) (a₁ a₂ b : L) :
    pairActOdd g T r (Function.update Y Yk (a₁ + a₂, b)) z =
      pairActOdd g T r (Function.update Y Yk (a₁, b)) z +
      pairActOdd g T r (Function.update Y Yk (a₂, b)) z := by
  simp only [pairActOdd]
  by_cases h : r = Yk
  · subst h; simp only [Function.update_idem, Function.update_self, map_add]
    rw [g.map_pairOddTuple_update_add_left, g.map_pairOddTuple_update_add_left]; abel
  · have hcomm : ∀ u v : L × L,
        Function.update (Function.update Y Yk u) r v =
          Function.update (Function.update Y r v) Yk u :=
      fun u v ↦ Function.update_comm (Ne.symm h) u v Y
    simp only [Function.update_of_ne h, hcomm]
    rw [g.map_pairOddTuple_update_add_left, g.map_pairOddTuple_update_add_left]; abel

private lemma pairActOdd_update_smul_left {n : ℕ} (g : LieYamagutiCochain R L V (2 * n + 1))
    (T : L →ₗ[R] L) (r Yk : Fin n) (Y : Fin n → L × L) (z : L) (c : R) (a b : L) :
    pairActOdd g T r (Function.update Y Yk (c • a, b)) z =
      c • pairActOdd g T r (Function.update Y Yk (a, b)) z := by
  simp only [pairActOdd]
  by_cases h : r = Yk
  · subst h; simp only [Function.update_idem, Function.update_self, map_smul]
    rw [g.map_pairOddTuple_update_smul_left, g.map_pairOddTuple_update_smul_left, smul_add]
  · have hcomm : ∀ u v : L × L,
        Function.update (Function.update Y Yk u) r v =
          Function.update (Function.update Y r v) Yk u :=
      fun u v ↦ Function.update_comm (Ne.symm h) u v Y
    simp only [Function.update_of_ne h, hcomm]
    rw [g.map_pairOddTuple_update_smul_left, g.map_pairOddTuple_update_smul_left, smul_add]

private lemma pairActOdd_update_add_right {n : ℕ} (g : LieYamagutiCochain R L V (2 * n + 1))
    (T : L →ₗ[R] L) (r Yk : Fin n) (Y : Fin n → L × L) (z : L) (a b₁ b₂ : L) :
    pairActOdd g T r (Function.update Y Yk (a, b₁ + b₂)) z =
      pairActOdd g T r (Function.update Y Yk (a, b₁)) z +
      pairActOdd g T r (Function.update Y Yk (a, b₂)) z := by
  simp only [pairActOdd]
  by_cases h : r = Yk
  · subst h; simp only [Function.update_idem, Function.update_self, map_add]
    rw [g.map_pairOddTuple_update_add_right, g.map_pairOddTuple_update_add_right]; abel
  · have hcomm : ∀ u v : L × L,
        Function.update (Function.update Y Yk u) r v =
          Function.update (Function.update Y r v) Yk u :=
      fun u v ↦ Function.update_comm (Ne.symm h) u v Y
    simp only [Function.update_of_ne h, hcomm]
    rw [g.map_pairOddTuple_update_add_right, g.map_pairOddTuple_update_add_right]; abel

private lemma pairActOdd_update_smul_right {n : ℕ} (g : LieYamagutiCochain R L V (2 * n + 1))
    (T : L →ₗ[R] L) (r Yk : Fin n) (Y : Fin n → L × L) (z : L) (c : R) (a b : L) :
    pairActOdd g T r (Function.update Y Yk (a, c • b)) z =
      c • pairActOdd g T r (Function.update Y Yk (a, b)) z := by
  simp only [pairActOdd]
  by_cases h : r = Yk
  · subst h; simp only [Function.update_idem, Function.update_self, map_smul]
    rw [g.map_pairOddTuple_update_smul_right, g.map_pairOddTuple_update_smul_right, smul_add]
  · have hcomm : ∀ u v : L × L,
        Function.update (Function.update Y Yk u) r v =
          Function.update (Function.update Y r v) Yk u :=
      fun u v ↦ Function.update_comm (Ne.symm h) u v Y
    simp only [Function.update_of_ne h, hcomm]
    rw [g.map_pairOddTuple_update_smul_right, g.map_pairOddTuple_update_smul_right, smul_add]

private lemma pairActOdd_update_add_last {n : ℕ} (g : LieYamagutiCochain R L V (2 * n + 1))
    (T : L →ₗ[R] L) (r : Fin n) (Y : Fin n → L × L) (z₁ z₂ : L) :
    pairActOdd g T r Y (z₁ + z₂) = pairActOdd g T r Y z₁ + pairActOdd g T r Y z₂ := by
  simp only [pairActOdd, g.map_pairOddTuple_update_add_last]; abel

private lemma pairActOdd_update_smul_last {n : ℕ} (g : LieYamagutiCochain R L V (2 * n + 1))
    (T : L →ₗ[R] L) (r : Fin n) (Y : Fin n → L × L) (c : R) (z : L) :
    pairActOdd g T r Y (c • z) = c • pairActOdd g T r Y z := by
  simp only [pairActOdd, g.map_pairOddTuple_update_smul_last, smul_add]

private lemma pairActOdd_pair_zero {n : ℕ} (g : LieYamagutiCochain R L V (2 * n + 1))
    (T : L →ₗ[R] L) (r Yk : Fin n) (Y : Fin n → L × L) (z : L) (a : L) :
    pairActOdd g T r (Function.update Y Yk (a, a)) z = 0 := by
  simp only [pairActOdd]
  by_cases h : r = Yk
  · subst h; simp only [Function.update_idem, Function.update_self]
    rw [g.map_pairOddTuple_pair_antisymm Y z r (T a) a, add_neg_cancel]
  · have hcomm : ∀ u v : L × L,
        Function.update (Function.update Y Yk u) r v =
          Function.update (Function.update Y r v) Yk u :=
      fun u v ↦ Function.update_comm (Ne.symm h) u v Y
    simp only [Function.update_of_ne h, hcomm, g.map_pairOddTuple_pair_zero, add_zero]

/-- Commutator identity for repeated `pairActEven` insertions at the same pair index `r`. -/
theorem pairActEven_comm {n : ℕ} (f : LieYamagutiCochain R L V (2 * n))
    (T₁ T₂ : L →ₗ[R] L) (r : Fin n) (Y : Fin n → L × L) :
    (pairActEven f T₁ r (Function.update Y r (T₂ (Y r).1, (Y r).2)) +
      pairActEven f T₁ r (Function.update Y r ((Y r).1, T₂ (Y r).2))) -
    (pairActEven f T₂ r (Function.update Y r (T₁ (Y r).1, (Y r).2)) +
      pairActEven f T₂ r (Function.update Y r ((Y r).1, T₁ (Y r).2))) =
      pairActEven f (T₁ ∘ₗ T₂ - T₂ ∘ₗ T₁) r Y := by
  simp only [pairActEven, Function.update_idem, Function.update_self, LinearMap.sub_apply,
    LinearMap.comp_apply]
  rw [f.map_pairTuple_update_sub_left, f.map_pairTuple_update_sub_right]
  abel

/-- Commutator identity for repeated `pairActOdd` insertions at the same pair index `r`. -/
theorem pairActOdd_comm {n : ℕ} (g : LieYamagutiCochain R L V (2 * n + 1))
    (T₁ T₂ : L →ₗ[R] L) (r : Fin n) (Y : Fin n → L × L) (z : L) :
    (pairActOdd g T₁ r (Function.update Y r (T₂ (Y r).1, (Y r).2)) z +
      pairActOdd g T₁ r (Function.update Y r ((Y r).1, T₂ (Y r).2)) z) -
    (pairActOdd g T₂ r (Function.update Y r (T₁ (Y r).1, (Y r).2)) z +
      pairActOdd g T₂ r (Function.update Y r ((Y r).1, T₁ (Y r).2)) z) =
      pairActOdd g (T₁ ∘ₗ T₂ - T₂ ∘ₗ T₁) r Y z := by
  simp only [pairActOdd, Function.update_idem, Function.update_self, LinearMap.sub_apply,
    LinearMap.comp_apply]
  rw [g.map_pairOddTuple_update_sub_left, g.map_pairOddTuple_update_sub_right]
  abel

/-- Postcomposition commutes with `pairActEven`. -/
theorem pairActEven_postcomp {W : Type w₁} [AddCommGroup W] [Module R W]
    (ψ : V →ₗ[R] W) {n : ℕ} (f : LieYamagutiCochain R L V (2 * n)) (T : L →ₗ[R] L)
    (r : Fin n) (Y : Fin n → L × L) :
    pairActEven (LieYamagutiCochain.postcomp ψ f) T r Y = ψ (pairActEven f T r Y) := by
  simp only [pairActEven, LieYamagutiCochain.postcomp_apply, map_add]

/-- Postcomposition commutes with `pairActOdd`. -/
theorem pairActOdd_postcomp {W : Type w₁} [AddCommGroup W] [Module R W]
    (ψ : V →ₗ[R] W) {n : ℕ} (g : LieYamagutiCochain R L V (2 * n + 1)) (T : L →ₗ[R] L)
    (r : Fin n) (Y : Fin n → L × L) (z : L) :
    pairActOdd (LieYamagutiCochain.postcomp ψ g) T r Y z = ψ (pairActOdd g T r Y z) := by
  simp only [pairActOdd, LieYamagutiCochain.postcomp_apply, map_add]

/-- Pullback along `φ : L₁ →ₗ[R] L₂` intertwines `pairActEven` for commuting endomorphisms. -/
theorem pairActEven_pullback {L₁ : Type v₁} {L₂ : Type v₂} [AddCommGroup L₁] [Module R L₁]
    [AddCommGroup L₂] [Module R L₂] (φ : L₁ →ₗ[R] L₂) {n : ℕ}
    (f : LieYamagutiCochain R L₂ V (2 * n)) (T₁ : L₁ →ₗ[R] L₁) (T₂ : L₂ →ₗ[R] L₂)
    (hT : φ.comp T₁ = T₂.comp φ) (r : Fin n) (Y : Fin n → L₁ × L₁) :
    pairActEven (LieYamagutiCochain.pullback φ f) T₁ r Y =
      pairActEven f T₂ r (fun k ↦ (φ (Y k).1, φ (Y k).2)) := by
  have hphi : ∀ x : L₁, φ (T₁ x) = T₂ (φ x) := fun x ↦ DFunLike.congr_fun hT x
  simp only [pairActEven, LieYamagutiCochain.pullback_pairTuple, fin_pairMap_update, hphi]

/-- Pullback along `φ : L₁ →ₗ[R] L₂` intertwines `pairActOdd` for commuting endomorphisms. -/
theorem pairActOdd_pullback {L₁ : Type v₁} {L₂ : Type v₂} [AddCommGroup L₁] [Module R L₁]
    [AddCommGroup L₂] [Module R L₂] (φ : L₁ →ₗ[R] L₂) {n : ℕ}
    (g : LieYamagutiCochain R L₂ V (2 * n + 1)) (T₁ : L₁ →ₗ[R] L₁) (T₂ : L₂ →ₗ[R] L₂)
    (hT : φ.comp T₁ = T₂.comp φ) (r : Fin n) (Y : Fin n → L₁ × L₁) (z : L₁) :
    pairActOdd (LieYamagutiCochain.pullback φ g) T₁ r Y z =
      pairActOdd g T₂ r (fun k ↦ (φ (Y k).1, φ (Y k).2)) (φ z) := by
  have hphi : ∀ x : L₁, φ (T₁ x) = T₂ (φ x) := fun x ↦ DFunLike.congr_fun hT x
  simp only [pairActOdd, LieYamagutiCochain.pullback_pairOddTuple, fin_pairMap_update, hphi]

end PairAct

section PairContraction

/-- Inner ternary multiplication operator `z ↦ {a, b, z}` associated with a pair `X = (a, b)`. -/
@[expose] def pairTripleOp (R : Type u) {L : Type v} [CommRing R] [AddCommGroup L] [Module R L]
    [LieYamagutiAlgebra R L] (X : L × L) : L →ₗ[R] L :=
  LieYamagutiAlgebra.triple (R := R) X.1 X.2

variable {R : Type u} {L : Type v} {V : Type w} [CommRing R]
variable [AddCommGroup L] [Module R L] [LieYamagutiAlgebra R L]
variable [AddCommGroup V] [Module R V]

@[simp] theorem pairTripleOp_apply (X : L × L) (z : L) :
    pairTripleOp R X z = LieYamagutiAlgebra.triple (R := R) X.1 X.2 z := rfl

@[simp] theorem pairTripleOp_self (a : L) : pairTripleOp R (a, a) = 0 := by
  ext z; simp

theorem pairTripleOp_add_left (a₁ a₂ b : L) :
    pairTripleOp R (a₁ + a₂, b) = pairTripleOp R (a₁, b) + pairTripleOp R (a₂, b) := by
  ext z; simp

theorem pairTripleOp_smul_left (r : R) (a b : L) :
    pairTripleOp R (r • a, b) = r • pairTripleOp R (a, b) := by
  ext z; simp

theorem pairTripleOp_add_right (a b₁ b₂ : L) :
    pairTripleOp R (a, b₁ + b₂) = pairTripleOp R (a, b₁) + pairTripleOp R (a, b₂) := by
  ext z; simp

theorem pairTripleOp_smul_right (r : R) (a b : L) :
    pairTripleOp R (a, r • b) = r • pairTripleOp R (a, b) := by
  ext z; simp

/-- Commutator of inner ternary operators `[d_X, d_Y] = d_{(d_X Y.1, Y.2)} + d_{(Y.1, d_X Y.2)}`. -/
theorem pairTripleOp_comm (X Y : L × L) :
    pairTripleOp R X ∘ₗ pairTripleOp R Y - pairTripleOp R Y ∘ₗ pairTripleOp R X =
      pairTripleOp R (pairTripleOp R X Y.1, Y.2) +
        pairTripleOp R (Y.1, pairTripleOp R X Y.2) := by
  ext z
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.add_apply, pairTripleOp_apply]
  rw [LieYamagutiAlgebra.triple_triple (R := R) X.1 X.2 Y.1 Y.2 z]
  abel

/-- Tail operator `B_I : C^{2n+1}(L, V) →ₗ[R] C^{2n+2}(L, V)` acting on the last pair
`(x_{2n+1}, x_{2n+2})`. -/
def tailBI (rep : LieYamagutiRep R L V) {n : ℕ} :
    LieYamagutiCochain R L V (2 * n + 1) →ₗ[R] LieYamagutiCochain R L V (2 * n + 2) where
  toFun g := LieYamagutiCochain.ofPairsEven
    (fun X ↦
      rep.rho (X (Fin.last n)).1
          (g (LieYamagutiCochain.pairOddTuple (Fin.init X) (X (Fin.last n)).2)) -
        rep.rho (X (Fin.last n)).2
          (g (LieYamagutiCochain.pairOddTuple (Fin.init X) (X (Fin.last n)).1)) -
        g (LieYamagutiCochain.pairOddTuple (Fin.init X)
          (LieYamagutiAlgebra.bracket (R := R) (X (Fin.last n)).1 (X (Fin.last n)).2)))
    (fun X k a₁ a₂ b ↦ by
      refine Fin.lastCases ?_ ?_ k
      · simp only [fin_init_update_last, Function.update_self, map_add, LinearMap.add_apply,
          g.map_pairOddTuple_update_add_last]; abel
      · intro i
        simp only [fin_init_update_castSucc, Function.update_of_ne (Fin.castSucc_ne_last i).symm,
          g.map_pairOddTuple_update_add_left, map_add]; abel)
    (fun X k r a b ↦ by
      refine Fin.lastCases ?_ ?_ k
      · simp only [fin_init_update_last, Function.update_self, map_smul, LinearMap.smul_apply,
          g.map_pairOddTuple_update_smul_last]; module
      · intro i
        simp only [fin_init_update_castSucc, Function.update_of_ne (Fin.castSucc_ne_last i).symm,
          g.map_pairOddTuple_update_smul_left, map_smul]; module)
    (fun X k a b₁ b₂ ↦ by
      refine Fin.lastCases ?_ ?_ k
      · simp only [fin_init_update_last, Function.update_self, map_add, LinearMap.add_apply,
          g.map_pairOddTuple_update_add_last]; abel
      · intro i
        simp only [fin_init_update_castSucc, Function.update_of_ne (Fin.castSucc_ne_last i).symm,
          g.map_pairOddTuple_update_add_right, map_add]; abel)
    (fun X k r a b ↦ by
      refine Fin.lastCases ?_ ?_ k
      · simp only [fin_init_update_last, Function.update_self, map_smul, LinearMap.smul_apply,
          g.map_pairOddTuple_update_smul_last]; module
      · intro i
        simp only [fin_init_update_castSucc, Function.update_of_ne (Fin.castSucc_ne_last i).symm,
          g.map_pairOddTuple_update_smul_right, map_smul]; module)
    (fun X k a ↦ by
      refine Fin.lastCases ?_ ?_ k
      · simp only [fin_init_update_last, Function.update_self, sub_self,
          LieYamagutiAlgebra.bracket_self, zero_sub]
        have h0 : g (LieYamagutiCochain.pairOddTuple (Fin.init X) 0) = 0 :=
          g.map_coord_zero (Fin.last (2 * n)) (by simp)
        rw [h0, neg_zero]
      · intro i
        simp only [fin_init_update_castSucc, Function.update_of_ne (Fin.castSucc_ne_last i).symm,
          g.map_pairOddTuple_pair_zero, map_zero, sub_zero])
  map_add' g₁ g₂ := LieYamagutiCochain.ext fun x ↦ by
    simp only [LieYamagutiCochain.ofPairsEven_apply, LieYamagutiCochain.add_apply, map_add]
    abel
  map_smul' c g := LieYamagutiCochain.ext fun x ↦ by
    simp only [LieYamagutiCochain.ofPairsEven_apply, LieYamagutiCochain.smul_apply,
      RingHom.id_apply, map_smul]
    module

@[simp] theorem tailBI_pairTuple (rep : LieYamagutiRep R L V) {n : ℕ}
    (g : LieYamagutiCochain R L V (2 * n + 1)) (X : Fin (n + 1) → L × L) :
    tailBI rep g (LieYamagutiCochain.pairTuple X) =
      rep.rho (X (Fin.last n)).1
          (g (LieYamagutiCochain.pairOddTuple (Fin.init X) (X (Fin.last n)).2)) -
        rep.rho (X (Fin.last n)).2
          (g (LieYamagutiCochain.pairOddTuple (Fin.init X) (X (Fin.last n)).1)) -
        g (LieYamagutiCochain.pairOddTuple (Fin.init X)
          (LieYamagutiAlgebra.bracket (R := R) (X (Fin.last n)).1 (X (Fin.last n)).2)) := by
  rw [tailBI, LinearMap.coe_mk, AddHom.coe_mk, LieYamagutiCochain.ofPairsEven_pairTuple]

/-- Tail operator `B_II : C^{2n+1}(L, V) →ₗ[R] C^{2n+3}(L, V)` acting on
`(x_{2n+1}, x_{2n+2}, x_{2n+3})`. -/
def tailBII (rep : LieYamagutiRep R L V) {n : ℕ} :
    LieYamagutiCochain R L V (2 * n + 1) →ₗ[R] LieYamagutiCochain R L V (2 * n + 3) where
  toFun g := LieYamagutiCochain.ofPairsOdd
    (fun X z ↦
      rep.theta (X (Fin.last n)).2 z
          (g (LieYamagutiCochain.pairOddTuple (Fin.init X) (X (Fin.last n)).1)) -
        rep.theta (X (Fin.last n)).1 z
          (g (LieYamagutiCochain.pairOddTuple (Fin.init X) (X (Fin.last n)).2)))
    (fun X z k a₁ a₂ b ↦ by
      refine Fin.lastCases ?_ ?_ k
      · simp only [fin_init_update_last, Function.update_self, map_add, LinearMap.add_apply,
          g.map_pairOddTuple_update_add_last]; abel
      · intro i
        simp only [fin_init_update_castSucc, Function.update_of_ne (Fin.castSucc_ne_last i).symm,
          g.map_pairOddTuple_update_add_left, map_add]; abel)
    (fun X z k r a b ↦ by
      refine Fin.lastCases ?_ ?_ k
      · simp only [fin_init_update_last, Function.update_self, map_smul, LinearMap.smul_apply,
          g.map_pairOddTuple_update_smul_last]; module
      · intro i
        simp only [fin_init_update_castSucc, Function.update_of_ne (Fin.castSucc_ne_last i).symm,
          g.map_pairOddTuple_update_smul_left, map_smul]; module)
    (fun X z k a b₁ b₂ ↦ by
      refine Fin.lastCases ?_ ?_ k
      · simp only [fin_init_update_last, Function.update_self, map_add, LinearMap.add_apply,
          g.map_pairOddTuple_update_add_last]; abel
      · intro i
        simp only [fin_init_update_castSucc, Function.update_of_ne (Fin.castSucc_ne_last i).symm,
          g.map_pairOddTuple_update_add_right, map_add]; abel)
    (fun X z k r a b ↦ by
      refine Fin.lastCases ?_ ?_ k
      · simp only [fin_init_update_last, Function.update_self, map_smul, LinearMap.smul_apply,
          g.map_pairOddTuple_update_smul_last]; module
      · intro i
        simp only [fin_init_update_castSucc, Function.update_of_ne (Fin.castSucc_ne_last i).symm,
          g.map_pairOddTuple_update_smul_right, map_smul]; module)
    (fun X z₁ z₂ ↦ by simp only [map_add, LinearMap.add_apply]; abel)
    (fun X r z ↦ by simp only [map_smul, LinearMap.smul_apply]; module)
    (fun X z k a ↦ by
      refine Fin.lastCases ?_ ?_ k
      · simp only [fin_init_update_last, Function.update_self, sub_self]
      · intro i
        simp only [fin_init_update_castSucc, Function.update_of_ne (Fin.castSucc_ne_last i).symm,
          g.map_pairOddTuple_pair_zero, map_zero, sub_zero])
  map_add' g₁ g₂ := LieYamagutiCochain.ext fun x ↦ by
    simp only [LieYamagutiCochain.ofPairsOdd_apply, LieYamagutiCochain.add_apply, map_add]; abel
  map_smul' c g := LieYamagutiCochain.ext fun x ↦ by
    simp only [LieYamagutiCochain.ofPairsOdd_apply, LieYamagutiCochain.smul_apply,
      RingHom.id_apply, map_smul]; module

@[simp] theorem tailBII_pairOddTuple (rep : LieYamagutiRep R L V) {n : ℕ}
    (g : LieYamagutiCochain R L V (2 * n + 1)) (X : Fin (n + 1) → L × L) (z : L) :
    tailBII rep g (LieYamagutiCochain.pairOddTuple X z) =
      rep.theta (X (Fin.last n)).2 z
          (g (LieYamagutiCochain.pairOddTuple (Fin.init X) (X (Fin.last n)).1)) -
        rep.theta (X (Fin.last n)).1 z
          (g (LieYamagutiCochain.pairOddTuple (Fin.init X) (X (Fin.last n)).2)) := by
  rw [tailBII, LinearMap.coe_mk, AddHom.coe_mk, LieYamagutiCochain.ofPairsOdd_pairOddTuple]

/-- Pair-contraction derivation `D_k : C^{2n}(L, V) →ₗ[R] C^{2n+2}(L, V)` for `k : Fin (n + 1)`. -/
def pairDerivEven (rep : LieYamagutiRep R L V) {n : ℕ} (k : Fin (n + 1)) :
    LieYamagutiCochain R L V (2 * n) →ₗ[R] LieYamagutiCochain R L V (2 * n + 2) where
  toFun f := LieYamagutiCochain.ofPairsEven
    (fun X ↦
      rep.D (X k).1 (X k).2 (f (LieYamagutiCochain.pairTuple (Fin.removeNth k X))) -
        ∑ r ∈ Finset.univ.filter (fun r : Fin n ↦ k.val ≤ r.val),
          pairActEven f (pairTripleOp R (X k)) r (Fin.removeNth k X))
    (fun X j a₁ a₂ b ↦ by
      rcases eq_or_ne j k with rfl | hj
      · simp only [Fin.removeNth_update, Function.update_self, map_add, LinearMap.add_apply,
          pairTripleOp_add_left, pairActEven_add_op, Finset.sum_add_distrib]; abel
      · obtain ⟨r₀, rfl⟩ := Fin.exists_succAbove_eq hj
        have hne : k ≠ k.succAbove r₀ := Fin.ne_succAbove k r₀
        simp only [Fin.removeNth_update_succAbove, Function.update_of_ne hne,
          f.map_pairTuple_update_add_left, map_add, pairActEven_update_add_left,
          Finset.sum_add_distrib]; abel)
    (fun X j c a b ↦ by
      rcases eq_or_ne j k with rfl | hj
      · simp only [Fin.removeNth_update, Function.update_self, map_smul, LinearMap.smul_apply,
          pairTripleOp_smul_left, pairActEven_smul_op, Finset.smul_sum, smul_sub]
      · obtain ⟨r₀, rfl⟩ := Fin.exists_succAbove_eq hj
        have hne : k ≠ k.succAbove r₀ := Fin.ne_succAbove k r₀
        simp only [Fin.removeNth_update_succAbove, Function.update_of_ne hne,
          f.map_pairTuple_update_smul_left, map_smul, pairActEven_update_smul_left,
          Finset.smul_sum, smul_sub])
    (fun X j a b₁ b₂ ↦ by
      rcases eq_or_ne j k with rfl | hj
      · simp only [Fin.removeNth_update, Function.update_self, map_add, LinearMap.add_apply,
          pairTripleOp_add_right, pairActEven_add_op, Finset.sum_add_distrib]; abel
      · obtain ⟨r₀, rfl⟩ := Fin.exists_succAbove_eq hj
        have hne : k ≠ k.succAbove r₀ := Fin.ne_succAbove k r₀
        simp only [Fin.removeNth_update_succAbove, Function.update_of_ne hne,
          f.map_pairTuple_update_add_right, map_add, pairActEven_update_add_right,
          Finset.sum_add_distrib]; abel)
    (fun X j c a b ↦ by
      rcases eq_or_ne j k with rfl | hj
      · simp only [Fin.removeNth_update, Function.update_self, map_smul, LinearMap.smul_apply,
          pairTripleOp_smul_right, pairActEven_smul_op, Finset.smul_sum, smul_sub]
      · obtain ⟨r₀, rfl⟩ := Fin.exists_succAbove_eq hj
        have hne : k ≠ k.succAbove r₀ := Fin.ne_succAbove k r₀
        simp only [Fin.removeNth_update_succAbove, Function.update_of_ne hne,
          f.map_pairTuple_update_smul_right, map_smul, pairActEven_update_smul_right,
          Finset.smul_sum, smul_sub])
    (fun X j a ↦ by
      rcases eq_or_ne j k with rfl | hj
      · simp only [Fin.removeNth_update, Function.update_self, D_self, LinearMap.zero_apply,
          pairTripleOp_self, pairActEven_zero_op, Finset.sum_const_zero, sub_self]
      · obtain ⟨r₀, rfl⟩ := Fin.exists_succAbove_eq hj
        have hne : k ≠ k.succAbove r₀ := Fin.ne_succAbove k r₀
        simp only [Fin.removeNth_update_succAbove, Function.update_of_ne hne,
          f.map_pairTuple_pair_zero, map_zero, pairActEven_pair_zero, Finset.sum_const_zero,
          sub_self])
  map_add' f₁ f₂ := LieYamagutiCochain.ext fun x ↦ by
    simp only [LieYamagutiCochain.ofPairsEven_apply, LieYamagutiCochain.add_apply, pairActEven,
      map_add, Finset.sum_add_distrib]; abel
  map_smul' c f := LieYamagutiCochain.ext fun x ↦ by
    simp only [LieYamagutiCochain.ofPairsEven_apply, LieYamagutiCochain.smul_apply, pairActEven,
      map_smul, smul_add, Finset.smul_sum, smul_sub, RingHom.id_apply]

@[simp] theorem pairDerivEven_pairTuple (rep : LieYamagutiRep R L V) {n : ℕ} (k : Fin (n + 1))
    (f : LieYamagutiCochain R L V (2 * n)) (X : Fin (n + 1) → L × L) :
    pairDerivEven rep k f (LieYamagutiCochain.pairTuple X) =
      rep.D (X k).1 (X k).2 (f (LieYamagutiCochain.pairTuple (Fin.removeNth k X))) -
        ∑ r ∈ Finset.univ.filter (fun r : Fin n ↦ k.val ≤ r.val),
          pairActEven f (pairTripleOp R (X k)) r (Fin.removeNth k X) := by
  rw [pairDerivEven, LinearMap.coe_mk, AddHom.coe_mk, LieYamagutiCochain.ofPairsEven_pairTuple]

/-- Pair-contraction derivation `D_k : C^{2n+1}(L, V) →ₗ[R] C^{2n+3}(L, V)` for
`k : Fin (n + 1)`. -/
def pairDerivOdd (rep : LieYamagutiRep R L V) {n : ℕ} (k : Fin (n + 1)) :
    LieYamagutiCochain R L V (2 * n + 1) →ₗ[R] LieYamagutiCochain R L V (2 * n + 3) where
  toFun g := LieYamagutiCochain.ofPairsOdd
    (fun X z ↦
      rep.D (X k).1 (X k).2 (g (LieYamagutiCochain.pairOddTuple (Fin.removeNth k X) z)) -
        (∑ r ∈ Finset.univ.filter (fun r : Fin n ↦ k.val ≤ r.val),
          pairActOdd g (pairTripleOp R (X k)) r (Fin.removeNth k X) z) -
        g (LieYamagutiCochain.pairOddTuple (Fin.removeNth k X) (pairTripleOp R (X k) z)))
    (fun X z j a₁ a₂ b ↦ by
      rcases eq_or_ne j k with rfl | hj
      · simp only [Fin.removeNth_update, Function.update_self, map_add, LinearMap.add_apply,
          pairTripleOp_add_left, pairActOdd_add_op, Finset.sum_add_distrib,
          g.map_pairOddTuple_update_add_last]; abel
      · obtain ⟨r₀, rfl⟩ := Fin.exists_succAbove_eq hj
        have hne : k ≠ k.succAbove r₀ := Fin.ne_succAbove k r₀
        simp only [Fin.removeNth_update_succAbove, Function.update_of_ne hne,
          g.map_pairOddTuple_update_add_left, map_add, pairActOdd_update_add_left,
          Finset.sum_add_distrib]; abel)
    (fun X z j c a b ↦ by
      rcases eq_or_ne j k with rfl | hj
      · simp only [Fin.removeNth_update, Function.update_self, map_smul, LinearMap.smul_apply,
          pairTripleOp_smul_left, pairActOdd_smul_op, Finset.smul_sum,
          g.map_pairOddTuple_update_smul_last, smul_sub]
      · obtain ⟨r₀, rfl⟩ := Fin.exists_succAbove_eq hj
        have hne : k ≠ k.succAbove r₀ := Fin.ne_succAbove k r₀
        simp only [Fin.removeNth_update_succAbove, Function.update_of_ne hne,
          g.map_pairOddTuple_update_smul_left, map_smul, pairActOdd_update_smul_left,
          Finset.smul_sum, smul_sub])
    (fun X z j a b₁ b₂ ↦ by
      rcases eq_or_ne j k with rfl | hj
      · simp only [Fin.removeNth_update, Function.update_self, map_add, LinearMap.add_apply,
          pairTripleOp_add_right, pairActOdd_add_op, Finset.sum_add_distrib,
          g.map_pairOddTuple_update_add_last]; abel
      · obtain ⟨r₀, rfl⟩ := Fin.exists_succAbove_eq hj
        have hne : k ≠ k.succAbove r₀ := Fin.ne_succAbove k r₀
        simp only [Fin.removeNth_update_succAbove, Function.update_of_ne hne,
          g.map_pairOddTuple_update_add_right, map_add, pairActOdd_update_add_right,
          Finset.sum_add_distrib]; abel)
    (fun X z j c a b ↦ by
      rcases eq_or_ne j k with rfl | hj
      · simp only [Fin.removeNth_update, Function.update_self, map_smul, LinearMap.smul_apply,
          pairTripleOp_smul_right, pairActOdd_smul_op, Finset.smul_sum,
          g.map_pairOddTuple_update_smul_last, smul_sub]
      · obtain ⟨r₀, rfl⟩ := Fin.exists_succAbove_eq hj
        have hne : k ≠ k.succAbove r₀ := Fin.ne_succAbove k r₀
        simp only [Fin.removeNth_update_succAbove, Function.update_of_ne hne,
          g.map_pairOddTuple_update_smul_right, map_smul, pairActOdd_update_smul_right,
          Finset.smul_sum, smul_sub])
    (fun X z₁ z₂ ↦ by
      simp only [g.map_pairOddTuple_update_add_last, map_add, pairActOdd_update_add_last,
        Finset.sum_add_distrib]; abel)
    (fun X c z ↦ by
      simp only [g.map_pairOddTuple_update_smul_last, map_smul, pairActOdd_update_smul_last,
        Finset.smul_sum, smul_sub])
    (fun X z j a ↦ by
      rcases eq_or_ne j k with rfl | hj
      · simp only [Fin.removeNth_update, Function.update_self, D_self, LinearMap.zero_apply,
          pairTripleOp_self, pairActOdd_zero_op, Finset.sum_const_zero, sub_zero, zero_sub]
        have h0 : g (LieYamagutiCochain.pairOddTuple (Fin.removeNth j X) 0) = 0 :=
          g.map_coord_zero (Fin.last (2 * n)) (by simp)
        rw [h0, neg_zero]
      · obtain ⟨r₀, rfl⟩ := Fin.exists_succAbove_eq hj
        have hne : k ≠ k.succAbove r₀ := Fin.ne_succAbove k r₀
        simp only [Fin.removeNth_update_succAbove, Function.update_of_ne hne,
          g.map_pairOddTuple_pair_zero, map_zero, pairActOdd_pair_zero, Finset.sum_const_zero,
          sub_self])
  map_add' g₁ g₂ := LieYamagutiCochain.ext fun x ↦ by
    simp only [LieYamagutiCochain.ofPairsOdd_apply, LieYamagutiCochain.add_apply, pairActOdd,
      map_add, Finset.sum_add_distrib]; abel
  map_smul' c g := LieYamagutiCochain.ext fun x ↦ by
    simp only [LieYamagutiCochain.ofPairsOdd_apply, LieYamagutiCochain.smul_apply, pairActOdd,
      map_smul, smul_add, Finset.smul_sum, smul_sub, RingHom.id_apply]

@[simp] theorem pairDerivOdd_pairOddTuple (rep : LieYamagutiRep R L V) {n : ℕ} (k : Fin (n + 1))
    (g : LieYamagutiCochain R L V (2 * n + 1)) (X : Fin (n + 1) → L × L) (z : L) :
    pairDerivOdd rep k g (LieYamagutiCochain.pairOddTuple X z) =
      rep.D (X k).1 (X k).2 (g (LieYamagutiCochain.pairOddTuple (Fin.removeNth k X) z)) -
        (∑ r ∈ Finset.univ.filter (fun r : Fin n ↦ k.val ≤ r.val),
          pairActOdd g (pairTripleOp R (X k)) r (Fin.removeNth k X) z) -
        g (LieYamagutiCochain.pairOddTuple (Fin.removeNth k X) (pairTripleOp R (X k) z)) := by
  rw [pairDerivOdd, LinearMap.coe_mk, AddHom.coe_mk, LieYamagutiCochain.ofPairsOdd_pairOddTuple]

end PairContraction

/-! ### Naturality under postcomposition and pullback -/

section Naturality

private lemma cochain_ext_pairEven {R : Type u} {L : Type v} {V : Type w} [CommRing R]
    [AddCommGroup L] [Module R L] [AddCommGroup V] [Module R V] {n : ℕ}
    {f₁ f₂ : LieYamagutiCochain R L V (2 * n)}
    (h : ∀ X : Fin n → L × L,
      f₁ (LieYamagutiCochain.pairTuple X) = f₂ (LieYamagutiCochain.pairTuple X)) :
    f₁ = f₂ :=
  LieYamagutiCochain.ext fun x ↦ by
    rw [← LieYamagutiCochain.pairTuple_tuplePairs (n := n) x]; exact h _

private lemma cochain_ext_pairOdd {R : Type u} {L : Type v} {V : Type w} [CommRing R]
    [AddCommGroup L] [Module R L] [AddCommGroup V] [Module R V] {n : ℕ}
    {g₁ g₂ : LieYamagutiCochain R L V (2 * n + 1)}
    (h : ∀ (X : Fin n → L × L) (z : L),
      g₁ (LieYamagutiCochain.pairOddTuple X z) = g₂ (LieYamagutiCochain.pairOddTuple X z)) :
    g₁ = g₂ :=
  LieYamagutiCochain.ext fun x ↦ by
    rw [← LieYamagutiCochain.pairOddTuple_init_last (n := n) x]; exact h _ _

variable {R : Type u} {L : Type v} {L₁ : Type v₁} {L₂ : Type v₂} {V : Type w} {W : Type w₁}
variable [CommRing R]
variable [AddCommGroup L] [Module R L] [LieYamagutiAlgebra R L]
variable [AddCommGroup L₁] [Module R L₁] [LieYamagutiAlgebra R L₁]
variable [AddCommGroup L₂] [Module R L₂] [LieYamagutiAlgebra R L₂]
variable [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

/-- Postcomposition along a morphism representation intertwines `tailBI`. -/
theorem tailBI_postcomp {φ : LieYamagutiHom R L₁ L₂} {Vrep : LieYamagutiRep R L₁ V}
    {Wrep : LieYamagutiRep R L₂ W} (h : LieYamagutiMorphRep φ Vrep Wrep) {n : ℕ}
    (g : LieYamagutiCochain R L₁ V (2 * n + 1)) :
    tailBI (Wrep.comap φ) (LieYamagutiCochain.postcomp h.map g) =
      LieYamagutiCochain.postcomp h.map (tailBI Vrep g) :=
  cochain_ext_pairEven (n := n + 1) fun _ ↦ by
    simp only [tailBI_pairTuple, LieYamagutiCochain.postcomp_apply, LieYamagutiRep.comap_rho,
      map_sub, ← h.map_rho]

/-- Postcomposition along a morphism representation intertwines `tailBII`. -/
theorem tailBII_postcomp {φ : LieYamagutiHom R L₁ L₂} {Vrep : LieYamagutiRep R L₁ V}
    {Wrep : LieYamagutiRep R L₂ W} (h : LieYamagutiMorphRep φ Vrep Wrep) {n : ℕ}
    (g : LieYamagutiCochain R L₁ V (2 * n + 1)) :
    tailBII (Wrep.comap φ) (LieYamagutiCochain.postcomp h.map g) =
      LieYamagutiCochain.postcomp h.map (tailBII Vrep g) :=
  cochain_ext_pairOdd (n := n + 1) fun _ _ ↦ by
    simp only [tailBII_pairOddTuple, LieYamagutiCochain.postcomp_apply, LieYamagutiRep.comap_theta,
      map_sub, ← h.map_theta]

/-- Postcomposition along a morphism representation intertwines `pairDerivEven`. -/
theorem pairDerivEven_postcomp {φ : LieYamagutiHom R L₁ L₂} {Vrep : LieYamagutiRep R L₁ V}
    {Wrep : LieYamagutiRep R L₂ W} (h : LieYamagutiMorphRep φ Vrep Wrep) {n : ℕ}
    (k : Fin (n + 1)) (f : LieYamagutiCochain R L₁ V (2 * n)) :
    pairDerivEven (Wrep.comap φ) k (LieYamagutiCochain.postcomp h.map f) =
      LieYamagutiCochain.postcomp h.map (pairDerivEven Vrep k f) :=
  cochain_ext_pairEven (n := n + 1) fun _ ↦ by
    simp only [pairDerivEven_pairTuple, LieYamagutiCochain.postcomp_apply, LieYamagutiRep.comap_D,
      pairActEven_postcomp, map_sub, map_sum, ← h.map_D]

/-- Postcomposition along a morphism representation intertwines `pairDerivOdd`. -/
theorem pairDerivOdd_postcomp {φ : LieYamagutiHom R L₁ L₂} {Vrep : LieYamagutiRep R L₁ V}
    {Wrep : LieYamagutiRep R L₂ W} (h : LieYamagutiMorphRep φ Vrep Wrep) {n : ℕ}
    (k : Fin (n + 1)) (g : LieYamagutiCochain R L₁ V (2 * n + 1)) :
    pairDerivOdd (Wrep.comap φ) k (LieYamagutiCochain.postcomp h.map g) =
      LieYamagutiCochain.postcomp h.map (pairDerivOdd Vrep k g) :=
  cochain_ext_pairOdd (n := n + 1) fun _ _ ↦ by
    simp only [pairDerivOdd_pairOddTuple, LieYamagutiCochain.postcomp_apply, LieYamagutiRep.comap_D,
      pairActOdd_postcomp, map_sub, map_sum, ← h.map_D]

/-- Pullback along a Lie–Yamaguti algebra morphism `φ : L₁ → L₂` intertwines `tailBI`. -/
theorem tailBI_pullback (φ : LieYamagutiHom R L₁ L₂) (Wrep : LieYamagutiRep R L₂ W) {n : ℕ}
    (g : LieYamagutiCochain R L₂ W (2 * n + 1)) :
    tailBI (Wrep.comap φ) (LieYamagutiCochain.pullback φ.toLinearMap g) =
      LieYamagutiCochain.pullback φ.toLinearMap (tailBI Wrep g) :=
  cochain_ext_pairEven (n := n + 1) fun X ↦ by
    rw [LieYamagutiCochain.pullback_pairTuple (n := n + 1)]
    simp only [tailBI_pairTuple, LieYamagutiCochain.pullback_pairOddTuple,
      LieYamagutiRep.comap_rho, fin_pairMap_init, LieYamagutiHom.toLinearMap_apply,
      LieYamagutiHom.map_bracket]

/-- Pullback along a Lie–Yamaguti algebra morphism `φ : L₁ → L₂` intertwines `tailBII`. -/
theorem tailBII_pullback (φ : LieYamagutiHom R L₁ L₂) (Wrep : LieYamagutiRep R L₂ W) {n : ℕ}
    (g : LieYamagutiCochain R L₂ W (2 * n + 1)) :
    tailBII (Wrep.comap φ) (LieYamagutiCochain.pullback φ.toLinearMap g) =
      LieYamagutiCochain.pullback φ.toLinearMap (tailBII Wrep g) :=
  cochain_ext_pairOdd (n := n + 1) fun X z ↦ by
    rw [LieYamagutiCochain.pullback_pairOddTuple (n := n + 1)]
    simp only [tailBII_pairOddTuple, LieYamagutiCochain.pullback_pairOddTuple,
      LieYamagutiRep.comap_theta, fin_pairMap_init, LieYamagutiHom.toLinearMap_apply]

/-- Pullback along a Lie–Yamaguti algebra morphism `φ : L₁ → L₂` intertwines `pairDerivEven`. -/
theorem pairDerivEven_pullback (φ : LieYamagutiHom R L₁ L₂) (Wrep : LieYamagutiRep R L₂ W)
    {n : ℕ} (k : Fin (n + 1)) (f : LieYamagutiCochain R L₂ W (2 * n)) :
    pairDerivEven (Wrep.comap φ) k (LieYamagutiCochain.pullback φ.toLinearMap f) =
      LieYamagutiCochain.pullback φ.toLinearMap (pairDerivEven Wrep k f) :=
  cochain_ext_pairEven (n := n + 1) fun X ↦ by
    rw [LieYamagutiCochain.pullback_pairTuple (n := n + 1)]
    have hT : φ.toLinearMap.comp (pairTripleOp R (X k)) =
        (pairTripleOp R (φ (X k).1, φ (X k).2)).comp φ.toLinearMap := by
      ext z; simp
    simp only [pairDerivEven_pairTuple, LieYamagutiCochain.pullback_pairTuple,
      LieYamagutiRep.comap_D, pairActEven_pullback φ.toLinearMap f _ _ hT,
      fin_pairMap_removeNth, LieYamagutiHom.toLinearMap_apply]

/-- Pullback along a Lie–Yamaguti algebra morphism `φ : L₁ → L₂` intertwines `pairDerivOdd`. -/
theorem pairDerivOdd_pullback (φ : LieYamagutiHom R L₁ L₂) (Wrep : LieYamagutiRep R L₂ W)
    {n : ℕ} (k : Fin (n + 1)) (g : LieYamagutiCochain R L₂ W (2 * n + 1)) :
    pairDerivOdd (Wrep.comap φ) k (LieYamagutiCochain.pullback φ.toLinearMap g) =
      LieYamagutiCochain.pullback φ.toLinearMap (pairDerivOdd Wrep k g) :=
  cochain_ext_pairOdd (n := n + 1) fun X z ↦ by
    rw [LieYamagutiCochain.pullback_pairOddTuple (n := n + 1)]
    have hT : φ.toLinearMap.comp (pairTripleOp R (X k)) =
        (pairTripleOp R (φ (X k).1, φ (X k).2)).comp φ.toLinearMap := by
      ext z; simp
    simp only [pairDerivOdd_pairOddTuple, LieYamagutiCochain.pullback_pairOddTuple,
      LieYamagutiRep.comap_D, pairActOdd_pullback φ.toLinearMap g _ _ hT,
      fin_pairMap_removeNth, LieYamagutiHom.toLinearMap_apply,
      pairTripleOp_apply, LieYamagutiHom.map_triple]

end Naturality

end LieYamagutiRep

end PaperLib
