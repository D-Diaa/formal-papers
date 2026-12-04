/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.LinearAlgebra.Trace

import Mathlib.Algebra.Field.Rat
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Trace.Idempotent

/-!
# Kuga–Sato Wreath Groups and Lieberman Idempotent Projectors

Algebraic and representation-theoretic foundations of Lieberman's trick and Scholl's parabolic
motive projector on compactified Kuga–Sato varieties over modular curves of neat level, following
A. J. Scholl (1990), *Motives for modular forms*, Invent. Math. 100, 419–430, Section 1.1 and
Theorem 1.2.1, and P. Deligne (1971), *Formes modulaires et représentations l-adiques*, Sém.
Bourbaki exp. 355, Lecture Notes in Math. 179, 139–172.

* **Sections 1–2**: guarded weight fold `kugaSatoFiberFold`, degree `kugaSatoCohomDeg`, neat level
  `kugaSatoIsNeatLevel`, wreath group `LiebermanWreathElem`, and character `liebermanWreathChar`.
* **Sections 3–4**: characteristic-zero projector `liebermanCharProjector`, Künneth parity
  `liebermanKunnethProjector`, torsion `liebermanTorsionProjector`, Koszul symmetric-power
  `liebermanKoszulSymProjector`, `liebermanWreathSymProjector_eq_koszul`, and boundary excision
  `KugaSatoCompactifiedCohomology` / `liebermanParabolicEquiv`.
* **Section 5**: closed `ℚ`-ground realizations and sharpness counterexamples at `N = 2`, `p = 2`,
  and nontrivial cuspidal boundary cohomology.
-/

@[expose] public section

namespace NumberTheory.EulerSystems.KugaSatoProject

/-! ### 1. Guarded Weight, Motivic Cohomology Degree, and Neat Level Infrastructure -/

/-- Guarded fiber product fold $m = k - 2$ of $\bar{E}^{k-2} \to X(N)$ for weight $k \ge 2$. -/
def kugaSatoFiberFold (k : ℕ) (hk : 2 ≤ k) : ℕ :=
  (⟨k - 2, Nat.sub_add_cancel hk⟩ : {m : ℕ // m + 2 = k}).val

/-- Guarded motivic cohomology degree $k - 1$ of $H^{k-1}(\bar{E}^{k-2})$ for weight $k \ge 2$. -/
def kugaSatoCohomDeg (k : ℕ) (hk : 2 ≤ k) : ℕ :=
  (⟨k - 1, Nat.sub_add_cancel (Nat.le_trans (by decide : 1 ≤ 2) hk)⟩ : {d : ℕ // d + 1 = k}).val

/-- Explicit subtraction formula for `kugaSatoFiberFold`. -/
@[scoped simp]
theorem kugaSatoFiberFold_eq_sub (k : ℕ) (hk : 2 ≤ k) : kugaSatoFiberFold k hk = k - 2 := rfl

/-- Explicit subtraction formula for `kugaSatoCohomDeg`. -/
@[scoped simp]
theorem kugaSatoCohomDeg_eq_sub (k : ℕ) (hk : 2 ≤ k) : kugaSatoCohomDeg k hk = k - 1 := rfl

/-- Reconstruction and Leray shift identities for `kugaSatoFiberFold` and `kugaSatoCohomDeg`. -/
theorem kugaSatoWeight_shift_identities (k : ℕ) (hk : 2 ≤ k) :
    kugaSatoFiberFold k hk + 2 = k ∧ kugaSatoCohomDeg k hk + 1 = k ∧
    kugaSatoFiberFold k hk + 1 = kugaSatoCohomDeg k hk ∧ 1 ≤ kugaSatoCohomDeg k hk := by
  simp only [kugaSatoFiberFold_eq_sub, kugaSatoCohomDeg_eq_sub]
  omega

/-- Concrete evaluations of `kugaSatoFiberFold` and `kugaSatoCohomDeg` at weights $k = 2, 4, 5$. -/
theorem kugaSatoWeight_ground_identities :
    kugaSatoFiberFold 2 (by decide) = 0 ∧ kugaSatoFiberFold 4 (by decide) = 2 ∧
    kugaSatoCohomDeg 4 (by decide) = 3 ∧ kugaSatoCohomDeg 5 (by decide) = 4 := by decide

/-- Neat modular level predicate: $N \ge 3$ and $1 \neq -1$ in $\mathbb{Z}/N\mathbb{Z}$. -/
def kugaSatoIsNeatLevel (N : ℕ) : Prop := 3 ≤ N ∧ (1 : ZMod N) ≠ -1

/-- Every integer level $N \ge 3$ satisfies `kugaSatoIsNeatLevel N`. -/
theorem kugaSatoIsNeatLevel_of_three_le {N : ℕ} (hN : 3 ≤ N) : kugaSatoIsNeatLevel N := by
  refine ⟨hN, fun heq ↦ ?_⟩
  have htwo : ((2 : ℕ) : ZMod N) = 0 := by
    have hsum : (1 : ZMod N) + 1 = 0 := by
      nth_rw 1 [heq]
      exact neg_add_cancel 1
    simpa [one_add_one_eq_two] using hsum
  have hle := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff 2 N).mp htwo)
  omega

/-- Level $N = 3$ is a neat modular level. -/
theorem kugaSatoIsNeatLevel_three : kugaSatoIsNeatLevel 3 :=
  kugaSatoIsNeatLevel_of_three_le (by decide)

/-- Level $N = 5$ is a neat modular level. -/
theorem kugaSatoIsNeatLevel_five : kugaSatoIsNeatLevel 5 :=
  kugaSatoIsNeatLevel_of_three_le (by decide)

/-- First standard $N$-torsion generator $(1, 0) \in (\mathbb{Z}/N\mathbb{Z})^2$. -/
def kugaSatoFirstTorsionGen (N : ℕ) : ZMod N × ZMod N := (1, 0)

/-- Second standard $N$-torsion generator $(0, 1) \in (\mathbb{Z}/N\mathbb{Z})^2$. -/
def kugaSatoSecondTorsionGen (N : ℕ) : ZMod N × ZMod N := (0, 1)

/-- Coordinate projections of `kugaSatoFirstTorsionGen` and `kugaSatoSecondTorsionGen`. -/
@[scoped simp]
theorem kugaSatoTorsionGen_coords (N : ℕ) :
    (kugaSatoFirstTorsionGen N).1 = 1 ∧ (kugaSatoFirstTorsionGen N).2 = 0 ∧
    (kugaSatoSecondTorsionGen N).1 = 0 ∧ (kugaSatoSecondTorsionGen N).2 = 1 := ⟨rfl, rfl, rfl, rfl⟩

/-- At neat level $N \ge 3$, $(1, 0)$ and $(0, 1)$ differ from their negatives, eliminating $-I$. -/
theorem kugaSatoTorsionGen_ne_neg {N : ℕ} (hN : kugaSatoIsNeatLevel N) :
    kugaSatoFirstTorsionGen N ≠ -kugaSatoFirstTorsionGen N ∧
    kugaSatoSecondTorsionGen N ≠ -kugaSatoSecondTorsionGen N :=
  ⟨fun h ↦ hN.2 (congrArg Prod.fst h), fun h ↦ hN.2 (congrArg Prod.snd h)⟩

/-! ### 2. Finite Lieberman–Scholl Wreath Group $\Gamma_m(N)$ and Character $\varepsilon$ -/

/-- Element of the finite Lieberman–Scholl wreath group
$\Gamma_m(N) = ((\mathbb{Z}/N\mathbb{Z})^2 \rtimes \mu_2)^m \rtimes S_m$ (Scholl 1990, §1.1). -/
structure LiebermanWreathElem (m N : ℕ) where
  /-- Fiberwise $N$-torsion translation in $(\mathbb{Z}/N\mathbb{Z})^2$. -/
  trans : Fin m → ZMod N × ZMod N
  /-- Fiberwise elliptic inversion in $\mu_2 = \mathbb{Z}^\times = \{\pm 1\}$. -/
  refl : Fin m → ℤˣ
  /-- Permutation of the $m$ elliptic curve factors. -/
  perm : Equiv.Perm (Fin m)

/-- Extensionality for `LiebermanWreathElem`. -/
@[scoped ext]
theorem liebermanWreathElem_ext {m N : ℕ} {g₁ g₂ : LiebermanWreathElem m N}
    (htrans : g₁.trans = g₂.trans) (hrefl : g₁.refl = g₂.refl)
    (hperm : g₁.perm = g₂.perm) : g₁ = g₂ := by
  rcases g₁ with ⟨t₁, r₁, p₁⟩
  rcases g₂ with ⟨t₂, r₂, p₂⟩
  subst htrans hrefl hperm
  rfl

/-- Identity element of the Lieberman–Scholl wreath group $\Gamma_m(N)$. -/
def liebermanWreathOne (m N : ℕ) : LiebermanWreathElem m N := ⟨0, fun _ ↦ 1, 1⟩

/-- Semidirect wreath product multiplication on $\Gamma_m(N)$. -/
def liebermanWreathMul {m N : ℕ}
    (g₁ g₂ : LiebermanWreathElem m N) : LiebermanWreathElem m N where
  trans := fun i ↦ g₁.trans i + (g₁.refl i : ℤ) • g₂.trans (g₁.perm.symm i)
  refl := fun i ↦ g₁.refl i * g₂.refl (g₁.perm.symm i)
  perm := g₁.perm * g₂.perm

/-- Explicit group inverse in $\Gamma_m(N)$ using $r^2 = 1$ in $\mathbb{Z}^\times$. -/
def liebermanWreathInv {m N : ℕ} (g : LiebermanWreathElem m N) : LiebermanWreathElem m N where
  trans := fun i ↦ -((g.refl (g.perm i) : ℤ) • g.trans (g.perm i))
  refl := fun i ↦ g.refl (g.perm i)
  perm := g.perm.symm

/-- Components of the identity element `liebermanWreathOne`. -/
@[scoped simp]
theorem liebermanWreathOne_fields (m N : ℕ) :
    (liebermanWreathOne m N).trans = 0 ∧ (liebermanWreathOne m N).refl = (fun _ ↦ 1) ∧
    (liebermanWreathOne m N).perm = 1 := ⟨rfl, rfl, rfl⟩

/-- Associativity of the wreath product multiplication `liebermanWreathMul`. -/
theorem liebermanWreathMul_assoc {m N : ℕ} (g₁ g₂ g₃ : LiebermanWreathElem m N) :
    liebermanWreathMul (liebermanWreathMul g₁ g₂) g₃ =
      liebermanWreathMul g₁ (liebermanWreathMul g₂ g₃) := by
  refine liebermanWreathElem_ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
    (mul_assoc g₁.perm g₂.perm g₃.perm)
  · simp only [liebermanWreathMul, Equiv.Perm.mul_def, Equiv.symm_trans_apply,
      Units.val_mul, smul_add, mul_smul, add_assoc]
  · simp only [liebermanWreathMul, Equiv.Perm.mul_def, Equiv.symm_trans_apply, mul_assoc]

/-- Right identity law for `liebermanWreathMul`. -/
@[scoped simp]
theorem liebermanWreathMul_one {m N : ℕ} (g : LiebermanWreathElem m N) :
    liebermanWreathMul g (liebermanWreathOne m N) = g := by
  refine liebermanWreathElem_ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) (mul_one g.perm)
  · simp [liebermanWreathMul, liebermanWreathOne]
  · simp [liebermanWreathMul, liebermanWreathOne]

/-- Left identity law for `liebermanWreathMul`. -/
@[scoped simp]
theorem liebermanWreathOne_mul {m N : ℕ} (g : LiebermanWreathElem m N) :
    liebermanWreathMul (liebermanWreathOne m N) g = g := by
  refine liebermanWreathElem_ext (funext fun i ↦ ?_) (funext fun i ↦ one_mul (g.refl i))
    (one_mul g.perm)
  change 0 + (1 : ℤ) • g.trans i = g.trans i
  simp

/-- Left inverse law for `liebermanWreathInv` and `liebermanWreathMul`. -/
@[scoped simp]
theorem liebermanWreathInv_mul_cancel {m N : ℕ} (g : LiebermanWreathElem m N) :
    liebermanWreathMul (liebermanWreathInv g) g = liebermanWreathOne m N := by
  refine liebermanWreathElem_ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) (inv_mul_cancel g.perm)
  · simp [liebermanWreathMul, liebermanWreathInv, liebermanWreathOne]
  · simp only [liebermanWreathMul, liebermanWreathInv, liebermanWreathOne, Equiv.symm_symm]
    exact Int.units_mul_self (g.refl (g.perm i))

/-- Right inverse law for `liebermanWreathInv` and `liebermanWreathMul`. -/
@[scoped simp]
theorem liebermanWreathMul_inv_cancel {m N : ℕ} (g : LiebermanWreathElem m N) :
    liebermanWreathMul g (liebermanWreathInv g) = liebermanWreathOne m N := by
  refine liebermanWreathElem_ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) (mul_inv_cancel g.perm)
  · simp only [liebermanWreathMul, liebermanWreathInv, liebermanWreathOne,
      Equiv.apply_symm_apply, smul_neg, ← mul_smul]
    have hsq : (g.refl i : ℤ) * (g.refl i : ℤ) = 1 := by
      rw [← Units.val_mul, Int.units_mul_self (g.refl i), Units.val_one]
    rw [hsq, one_smul, add_neg_cancel, Pi.zero_apply]
  · simp only [liebermanWreathMul, liebermanWreathInv, liebermanWreathOne, Equiv.apply_symm_apply]
    exact Int.units_mul_self (g.refl i)

/-- Group structure on `LiebermanWreathElem m N`. -/
scoped instance instLiebermanWreathGroup (m N : ℕ) : Group (LiebermanWreathElem m N) where
  mul := liebermanWreathMul
  mul_assoc := liebermanWreathMul_assoc
  one := liebermanWreathOne m N
  one_mul := liebermanWreathOne_mul
  mul_one := liebermanWreathMul_one
  inv := liebermanWreathInv
  inv_mul_cancel := liebermanWreathInv_mul_cancel

/-- Canonical `Nonempty` instance on `LiebermanWreathElem m N`. -/
scoped instance instLiebermanWreathNonempty (m N : ℕ) : Nonempty (LiebermanWreathElem m N) :=
  ⟨liebermanWreathOne m N⟩

/-- Equivalence of `LiebermanWreathElem m N` with its product of component types. -/
def liebermanWreathTupleEquiv (m N : ℕ) :
    LiebermanWreathElem m N ≃
      (Fin m → ZMod N × ZMod N) × (Fin m → ℤˣ) × Equiv.Perm (Fin m) where
  toFun g := (g.trans, g.refl, g.perm)
  invFun t := ⟨t.1, t.2.1, t.2.2⟩
  left_inv := fun ⟨_, _, _⟩ ↦ rfl
  right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl

/-- Evaluation of `liebermanWreathTupleEquiv` on a wreath group element. -/
@[scoped simp]
theorem liebermanWreathTupleEquiv_apply {m N : ℕ} (g : LiebermanWreathElem m N) :
    liebermanWreathTupleEquiv m N g = (g.trans, g.refl, g.perm) := rfl

/-- Finiteness of `LiebermanWreathElem m N` for every nonzero level $N$. -/
scoped instance instLiebermanWreathFintype (m N : ℕ) [NeZero N] :
    Fintype (LiebermanWreathElem m N) :=
  Fintype.ofEquiv _ (liebermanWreathTupleEquiv m N).symm

/-- Exact cardinality factorization $|\Gamma_m(N)| = N^{2m} \cdot 2^m \cdot m!$. -/
theorem liebermanWreathElem_card (m N : ℕ) [NeZero N] :
    Fintype.card (LiebermanWreathElem m N) =
      Fintype.card (Fin m → ZMod N × ZMod N) *
        (Fintype.card (Fin m → ℤˣ) * Fintype.card (Equiv.Perm (Fin m))) := by
  rw [Fintype.card_congr (liebermanWreathTupleEquiv m N), Fintype.card_prod, Fintype.card_prod]

/-- Geometric left action of `LiebermanWreathElem m N` on $N$-torsion fiber tuples. -/
def liebermanWreathAct {m N : ℕ} (g : LiebermanWreathElem m N)
    (v : Fin m → ZMod N × ZMod N) : Fin m → ZMod N × ZMod N :=
  fun i ↦ g.trans i + (g.refl i : ℤ) • v (g.perm.symm i)

/-- Identity action law for `liebermanWreathAct`. -/
@[scoped simp]
theorem liebermanWreathAct_one {m N : ℕ} (v : Fin m → ZMod N × ZMod N) :
    liebermanWreathAct (liebermanWreathOne m N) v = v := by
  funext i
  change 0 + (1 : ℤ) • v i = v i
  simp

/-- Multiplicative left-action and inverse cancellation laws for `liebermanWreathAct`. -/
theorem liebermanWreathAct_mul_and_inv {m N : ℕ}
    (g₁ g₂ : LiebermanWreathElem m N) (v : Fin m → ZMod N × ZMod N) :
    liebermanWreathAct (liebermanWreathMul g₁ g₂) v =
      liebermanWreathAct g₁ (liebermanWreathAct g₂ v) ∧
    liebermanWreathAct (liebermanWreathInv g₁) (liebermanWreathAct g₁ v) = v := by
  have hmul : ∀ a b : LiebermanWreathElem m N,
      liebermanWreathAct (liebermanWreathMul a b) v =
        liebermanWreathAct a (liebermanWreathAct b v) := fun a b ↦ funext fun i ↦ by
    simp only [liebermanWreathAct, liebermanWreathMul, Equiv.Perm.mul_def,
      Equiv.symm_trans_apply, Units.val_mul, smul_add, mul_smul, add_assoc]
  refine ⟨hmul g₁ g₂, ?_⟩
  rw [← hmul, liebermanWreathInv_mul_cancel, liebermanWreathAct_one]

/-- Lieberman's sign-inversion character $\varepsilon(t, r, \sigma) = \mathrm{sgn}(\sigma)
\prod_i r_i$ (Scholl 1990, §1.1.2). -/
def liebermanWreathChar {m N : ℕ} (g : LiebermanWreathElem m N) : ℤˣ :=
  Equiv.Perm.sign g.perm * ∏ i : Fin m, g.refl i

/-- Lieberman's character evaluates to $1$ at the identity element. -/
@[scoped simp]
theorem liebermanWreathChar_one (m N : ℕ) :
    liebermanWreathChar (liebermanWreathOne m N) = 1 := by
  simp [liebermanWreathChar, liebermanWreathOne]

/-- Multiplicativity $\varepsilon(g_1 g_2) = \varepsilon(g_1)\varepsilon(g_2)$. -/
theorem liebermanWreathChar_mul {m N : ℕ} (g₁ g₂ : LiebermanWreathElem m N) :
    liebermanWreathChar (liebermanWreathMul g₁ g₂) =
      liebermanWreathChar g₁ * liebermanWreathChar g₂ := by
  simp only [liebermanWreathChar, liebermanWreathMul, map_mul, Finset.prod_mul_distrib]
  rw [Equiv.prod_comp g₁.perm.symm g₂.refl]
  ac_rfl

/-- Quadratic involutivity $\varepsilon(g)^2 = 1$ and inversion invariance of $\varepsilon$. -/
theorem liebermanWreathChar_sq_and_inv {m N : ℕ} (g : LiebermanWreathElem m N) :
    liebermanWreathChar g ^ 2 = 1 ∧
    liebermanWreathChar (liebermanWreathInv g) = liebermanWreathChar g := by
  have hself := Int.units_mul_self (liebermanWreathChar g)
  refine ⟨by rw [sq, hself], ?_⟩
  have hmul : liebermanWreathChar (liebermanWreathInv g) * liebermanWreathChar g = 1 := by
    rw [← liebermanWreathChar_mul, liebermanWreathInv_mul_cancel, liebermanWreathChar_one]
  exact mul_right_cancel (hmul.trans hself.symm)

/-- Bundled monoid homomorphism $\varepsilon : \Gamma_m(N) \to \mathbb{Z}^\times$. -/
def liebermanWreathCharHom (m N : ℕ) : LiebermanWreathElem m N →* ℤˣ where
  toFun := liebermanWreathChar
  map_one' := liebermanWreathChar_one m N
  map_mul' := liebermanWreathChar_mul

/-- Evaluation of `liebermanWreathCharHom` agrees with `liebermanWreathChar`. -/
@[scoped simp]
theorem liebermanWreathCharHom_apply {m N : ℕ} (g : LiebermanWreathElem m N) :
    liebermanWreathCharHom m N g = liebermanWreathChar g := rfl

/-- Canonical embedding of the normal $N$-torsion translation subgroup into $\Gamma_m(N)$. -/
def liebermanTransEmbed {m N : ℕ} (t : Fin m → ZMod N × ZMod N) : LiebermanWreathElem m N :=
  ⟨t, fun _ ↦ 1, 1⟩

/-- Triviality and left-translation invariance of `liebermanWreathChar` on `liebermanTransEmbed`. -/
@[scoped simp]
theorem liebermanWreathChar_transEmbed {m N : ℕ}
    (t : Fin m → ZMod N × ZMod N) (g : LiebermanWreathElem m N) :
    liebermanWreathChar (liebermanTransEmbed t) = 1 ∧
    liebermanWreathChar (liebermanWreathMul (liebermanTransEmbed t) g) =
      liebermanWreathChar g := by
  have ht : liebermanWreathChar (liebermanTransEmbed t) = 1 := by
    simp [liebermanWreathChar, liebermanTransEmbed]
  refine ⟨ht, ?_⟩
  rw [liebermanWreathChar_mul, ht, one_mul]

/-- Closed ground element of `LiebermanWreathElem 2 3` at $(k, N) = (4, 3)$. -/
def liebermanWreathSwap43 : LiebermanWreathElem 2 3 where
  trans := ![(1, 0), (0, 2)]
  refl := ![-1, -1]
  perm := Equiv.swap 0 1

/-- Ground verification of all fields and $\varepsilon = -1$ for `liebermanWreathSwap43`. -/
theorem liebermanWreathSwap43_eval :
    liebermanWreathSwap43.trans 0 = (1, 0) ∧ liebermanWreathSwap43.refl 0 = -1 ∧
    liebermanWreathSwap43.perm 0 = 1 ∧ liebermanWreathChar liebermanWreathSwap43 = -1 :=
  ⟨rfl, rfl, rfl, by decide⟩

/-- Closed ground element of `LiebermanWreathElem 3 5` at $(k, N) = (5, 5)$. -/
def liebermanWreathFlip55 : LiebermanWreathElem 3 5 where
  trans := ![(2, 1), (0, 3), (4, 0)]
  refl := ![-1, 1, 1]
  perm := Equiv.swap 0 2

/-- Ground verification of all fields and $\varepsilon = 1$ for `liebermanWreathFlip55`. -/
theorem liebermanWreathFlip55_eval :
    liebermanWreathFlip55.trans 0 = (2, 1) ∧ liebermanWreathFlip55.refl 0 = -1 ∧
    liebermanWreathFlip55.perm 0 = 2 ∧ liebermanWreathChar liebermanWreathFlip55 = 1 :=
  ⟨rfl, rfl, rfl, by decide⟩

/-! ### 3. Lieberman Algebraic Group-Ring Idempotent Projector $\Pi_\chi$ in Characteristic Zero -/

/-- Invertible cardinality unit $|G| \in K^\times$ of a finite nonempty type in char. zero. -/
noncomputable def liebermanCardUnit (K G : Type*) [Field K] [CharZero K]
    [Fintype G] [Nonempty G] : Kˣ :=
  Units.mk0 (Fintype.card G : K) (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

/-- Coercion and multiplicative inverse identities for `liebermanCardUnit`. -/
@[scoped simp]
theorem liebermanCardUnit_val_and_inv (K G : Type*) [Field K] [CharZero K]
    [Fintype G] [Nonempty G] :
    ((liebermanCardUnit K G : Kˣ) : K) = (Fintype.card G : K) ∧
    (liebermanCardUnit K G).inv * (Fintype.card G : K) = 1 :=
  ⟨rfl, Units.inv_mul (liebermanCardUnit K G)⟩

private theorem units_int_cast_mul_self (K : Type*) [Ring K] (u : ℤˣ) :
    ((u : ℤ) : K) * ((u : ℤ) : K) = 1 := by
  have hu : (u : ℤ) * (u : ℤ) = 1 := by
    rw [← Units.val_mul, Int.units_mul_self u, Units.val_one]
  rw [← Int.cast_mul, hu, Int.cast_one]

private theorem isCompl_range_ker_of_idem {K M : Type*} [Field K]
    [AddCommGroup M] [Module K M] {P : M →ₗ[K] M} (hP : IsIdempotentElem P) :
    IsCompl (LinearMap.range P) (LinearMap.ker P) := by
  refine ⟨Submodule.disjoint_def.mpr ?_, codisjoint_iff_le_sup.mpr ?_⟩
  · rintro x ⟨y, rfl⟩ hxk
    rw [LinearMap.mem_ker] at hxk
    have hpy : P (P y) = P y := LinearMap.congr_fun hP.eq y
    rw [← hpy, hxk]
  · intro x _
    have hpx : P (P x) = P x := LinearMap.congr_fun hP.eq x
    have hker : x - P x ∈ LinearMap.ker P := by
      rw [LinearMap.mem_ker, map_sub, hpx, sub_self]
    rw [← add_sub_cancel (P x) x]
    exact Submodule.add_mem_sup ⟨x, rfl⟩ hker

section CharProjector

variable (K : Type*) {G M : Type*} [Field K] [CharZero K]
  [Group G] [Fintype G] [AddCommGroup M] [Module K M]

/-- General Lieberman character-isotypic projector
$\Pi_\chi = |G|^{-1} \sum_{g \in G} \chi(g)\,\rho(g) \in \mathrm{End}_K(M)$. -/
noncomputable def liebermanCharProjector
    (χ : G →* ℤˣ) (ρ : G →* (M →ₗ[K] M)) : M →ₗ[K] M :=
  (liebermanCardUnit K G).inv • ∑ g : G, ((χ g : ℤ) : K) • ρ g

/-- Pointwise evaluation formula for `liebermanCharProjector`. -/
theorem liebermanCharProjector_apply (χ : G →* ℤˣ) (ρ : G →* (M →ₗ[K] M)) (x : M) :
    liebermanCharProjector K χ ρ x =
      (liebermanCardUnit K G).inv • ∑ g : G, ((χ g : ℤ) : K) • ρ g x := by
  simp [liebermanCharProjector, LinearMap.sum_apply]

/-- Left $G$-equivariance $\rho(h) \circ \Pi_\chi = \chi(h)\,\Pi_\chi$. -/
theorem liebermanCharProjector_left_equivariant
    (χ : G →* ℤˣ) (ρ : G →* (M →ₗ[K] M)) (h : G) :
    (ρ h).comp (liebermanCharProjector K χ ρ) =
      ((χ h : ℤ) : K) • liebermanCharProjector K χ ρ := by
  refine LinearMap.ext fun x ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, liebermanCharProjector_apply]
  rw [map_smul, map_sum, smul_comm ((χ h : ℤ) : K)]
  congr 1
  rw [Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft h)
    (fun g ↦ (ρ h) (((χ g : ℤ) : K) • ρ g x))
    (fun u ↦ ((χ h : ℤ) : K) • (((χ u : ℤ) : K) • ρ u x)) fun g ↦ ?_
  change (ρ h) (((χ g : ℤ) : K) • ρ g x) =
    ((χ h : ℤ) : K) • (((χ (h * g) : ℤ) : K) • ρ (h * g) x)
  have hρ : ρ h (ρ g x) = ρ (h * g) x := by
    rw [map_mul, Module.End.mul_eq_comp, LinearMap.comp_apply]
  have hχ : ((χ (h * g) : ℤ) : K) = ((χ h : ℤ) : K) * ((χ g : ℤ) : K) := by
    rw [map_mul, Units.val_mul, Int.cast_mul]
  rw [map_smul, hρ, hχ, smul_smul, ← mul_assoc, units_int_cast_mul_self K (χ h), one_mul]

/-- Right $G$-equivariance $\Pi_\chi \circ \rho(h) = \chi(h)\,\Pi_\chi$. -/
theorem liebermanCharProjector_right_equivariant
    (χ : G →* ℤˣ) (ρ : G →* (M →ₗ[K] M)) (h : G) :
    (liebermanCharProjector K χ ρ).comp (ρ h) =
      ((χ h : ℤ) : K) • liebermanCharProjector K χ ρ := by
  refine LinearMap.ext fun x ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, liebermanCharProjector_apply]
  rw [smul_comm ((χ h : ℤ) : K)]
  congr 1
  rw [Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.mulRight h)
    (fun g ↦ ((χ g : ℤ) : K) • ρ g (ρ h x))
    (fun u ↦ ((χ h : ℤ) : K) • (((χ u : ℤ) : K) • ρ u x)) fun g ↦ ?_
  change ((χ g : ℤ) : K) • ρ g (ρ h x) =
    ((χ h : ℤ) : K) • (((χ (g * h) : ℤ) : K) • ρ (g * h) x)
  have hρ : ρ g (ρ h x) = ρ (g * h) x := by
    rw [map_mul, Module.End.mul_eq_comp, LinearMap.comp_apply]
  have hχ : ((χ (g * h) : ℤ) : K) = ((χ g : ℤ) : K) * ((χ h : ℤ) : K) := by
    rw [map_mul, Units.val_mul, Int.cast_mul]
  rw [hρ, hχ, smul_smul, mul_comm ((χ g : ℤ) : K) ((χ h : ℤ) : K), ← mul_assoc,
    units_int_cast_mul_self K (χ h), one_mul]

/-- Every $\chi$-isotypic vector $x \in M$ is fixed pointwise by `liebermanCharProjector`. -/
theorem liebermanCharProjector_eq_self (χ : G →* ℤˣ) (ρ : G →* (M →ₗ[K] M)) {x : M}
    (hx : ∀ g : G, ρ g x = ((χ g : ℤ) : K) • x) : liebermanCharProjector K χ ρ x = x := by
  rw [liebermanCharProjector_apply]
  have hterm : ∀ g : G, ((χ g : ℤ) : K) • ρ g x = x := fun g ↦ by
    rw [hx g, smul_smul, units_int_cast_mul_self K (χ g), one_smul]
  simp only [hterm, Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul K, smul_smul, (liebermanCardUnit_val_and_inv K G).2, one_smul]

/-- Idempotence under composition: $\Pi_\chi \circ \Pi_\chi = \Pi_\chi$. -/
@[scoped simp]
theorem liebermanCharProjector_comp_self (χ : G →* ℤˣ) (ρ : G →* (M →ₗ[K] M)) :
    (liebermanCharProjector K χ ρ).comp (liebermanCharProjector K χ ρ) =
      liebermanCharProjector K χ ρ := by
  refine LinearMap.ext fun x ↦ liebermanCharProjector_eq_self K χ ρ fun g ↦ ?_
  simpa [LinearMap.comp_apply, LinearMap.smul_apply] using
    LinearMap.congr_fun (liebermanCharProjector_left_equivariant K χ ρ g) x

/-- Ring-theoretic idempotence `IsIdempotentElem` of `liebermanCharProjector`. -/
theorem liebermanCharProjector_isIdempotentElem (χ : G →* ℤˣ) (ρ : G →* (M →ₗ[K] M)) :
    IsIdempotentElem (liebermanCharProjector K χ ρ) := by
  rw [IsIdempotentElem, Module.End.mul_eq_comp]
  exact liebermanCharProjector_comp_self K χ ρ

/-- Complementary direct-sum decomposition $M = \mathrm{im}(\Pi_\chi) \oplus \ker(\Pi_\chi)$. -/
theorem liebermanCharProjector_isCompl_range_ker (χ : G →* ℤˣ) (ρ : G →* (M →ₗ[K] M)) :
    IsCompl (LinearMap.range (liebermanCharProjector K χ ρ))
      (LinearMap.ker (liebermanCharProjector K χ ρ)) :=
  isCompl_range_ker_of_idem (liebermanCharProjector_isIdempotentElem K χ ρ)

/-- Exact $\chi$-eigenspace characterization of `LinearMap.range (liebermanCharProjector K χ ρ)`. -/
theorem liebermanCharProjector_mem_range_iff (χ : G →* ℤˣ) (ρ : G →* (M →ₗ[K] M)) {x : M} :
    x ∈ LinearMap.range (liebermanCharProjector K χ ρ) ↔
      ∀ g : G, ρ g x = ((χ g : ℤ) : K) • x := by
  refine ⟨?_, fun hx ↦ ⟨x, liebermanCharProjector_eq_self K χ ρ hx⟩⟩
  rintro ⟨y, rfl⟩ g
  simpa [LinearMap.comp_apply, LinearMap.smul_apply] using
    LinearMap.congr_fun (liebermanCharProjector_left_equivariant K χ ρ g) y

/-- Orthogonality $\Pi_{\chi_1} \circ \Pi_{\chi_2} = 0$ for distinct $\chi_1 \neq \chi_2$. -/
theorem liebermanCharProjector_comp_eq_zero_of_ne
    {χ₁ χ₂ : G →* ℤˣ} (hχ : χ₁ ≠ χ₂) (ρ : G →* (M →ₗ[K] M)) :
    (liebermanCharProjector K χ₁ ρ).comp (liebermanCharProjector K χ₂ ρ) = 0 := by
  obtain ⟨h, hh⟩ := DFunLike.ne_iff.mp hχ
  let P₁ := liebermanCharProjector K χ₁ ρ
  let P₂ := liebermanCharProjector K χ₂ ρ
  have hleft : (P₁.comp (ρ h)).comp P₂ = ((χ₁ h : ℤ) : K) • (P₁.comp P₂) := by
    rw [liebermanCharProjector_right_equivariant K χ₁ ρ h, LinearMap.smul_comp]
  have hright : P₁.comp ((ρ h).comp P₂) = ((χ₂ h : ℤ) : K) • (P₁.comp P₂) := by
    rw [liebermanCharProjector_left_equivariant K χ₂ ρ h, LinearMap.comp_smul]
  have heq := hleft.symm.trans ((LinearMap.comp_assoc P₂ (ρ h) P₁).trans hright)
  have hsub : (((χ₁ h : ℤ) : K) - ((χ₂ h : ℤ) : K)) • (P₁.comp P₂) = 0 := by
    rw [sub_smul, heq, sub_self]
  exact (smul_eq_zero.mp hsub).resolve_left
    (sub_ne_zero.mpr (Int.cast_injective.ne fun hv ↦ hh (Units.ext hv)))

/-- Trace-dimension multiplicity identity $\mathrm{tr}(\Pi_\chi) = \dim_K \mathrm{im}(\Pi_\chi)$. -/
theorem liebermanCharProjector_trace_eq_finrank [FiniteDimensional K M]
    (χ : G →* ℤˣ) (ρ : G →* (M →ₗ[K] M)) :
    LinearMap.trace K M (liebermanCharProjector K χ ρ) =
      (Module.finrank K (LinearMap.range (liebermanCharProjector K χ ρ)) : K) := by
  have hsq : liebermanCharProjector K χ ρ * liebermanCharProjector K χ ρ =
      (1 : K) • liebermanCharProjector K χ ρ := by
    rw [one_smul]
    exact (liebermanCharProjector_isIdempotentElem K χ ρ).eq
  simpa [one_mul] using TauCeti.LinearMap.trace_eq_mul_finrank_range hsq

end CharProjector

/-! ### 4. Scholl Theorem 1.2.1 Three-Stage Künneth, Torsion, Koszul, and Boundary Excision -/

/-! #### Stage 4A: $\mu_2^m$-Inversion Parity on Künneth Multi-Degrees $\{0, 1, 2\}^m$ -/

/-- Single-fiber elliptic inversion eigenvalue on $H^q(E)$ for $q \in \{0, 1, 2\}$. -/
def kugaSatoFiberInversionFactor (u : ℤˣ) (q : Fin 3) : ℤˣ := if q = 1 then u else 1

/-- Degree-by-degree evaluation of `kugaSatoFiberInversionFactor` on $q = 0, 1, 2$. -/
@[scoped simp]
theorem kugaSatoFiberInversionFactor_degs (u : ℤˣ) :
    kugaSatoFiberInversionFactor u 0 = 1 ∧ kugaSatoFiberInversionFactor u 1 = u ∧
    kugaSatoFiberInversionFactor u 2 = 1 := ⟨rfl, rfl, rfl⟩

private theorem kugaSatoFiberInversionFactor_mul (u₁ u₂ : ℤˣ) (q : Fin 3) :
    kugaSatoFiberInversionFactor (u₁ * u₂) q =
      kugaSatoFiberInversionFactor u₁ q * kugaSatoFiberInversionFactor u₂ q := by
  by_cases hq : q = 1
  · simp [kugaSatoFiberInversionFactor, hq]
  · simp [kugaSatoFiberInversionFactor, hq]

/-- Total fiber cohomology degree $\sum_{i=0}^{m-1} d_i$ of $d : \mathrm{Fin}\,m \to
\mathrm{Fin}\,3$. -/
def kugaSatoKunnethTotalDeg {m : ℕ} (d : Fin m → Fin 3) : ℕ := ∑ i : Fin m, (d i).val

/-- The pure $(H^1)^{\otimes m}$ multi-degree $(1, \dots, 1)$ has total fiber degree $m$. -/
@[scoped simp]
theorem kugaSatoKunnethTotalDeg_pureOne (m : ℕ) :
    kugaSatoKunnethTotalDeg (fun _ : Fin m ↦ (1 : Fin 3)) = m := by
  simp [kugaSatoKunnethTotalDeg]

/-- Product sign character $\eta \mapsto \prod_i \eta_i$ on $\mu_2^m$. -/
def liebermanFiberProdChar (m : ℕ) : (Fin m → ℤˣ) →* ℤˣ where
  toFun η := ∏ i : Fin m, η i
  map_one' := by simp
  map_mul' η₁ η₂ := by simp [Finset.prod_mul_distrib]

/-- Evaluation of `liebermanFiberProdChar`. -/
@[scoped simp]
theorem liebermanFiberProdChar_apply {m : ℕ} (η : Fin m → ℤˣ) :
    liebermanFiberProdChar m η = ∏ i : Fin m, η i := rfl

/-- Diagonal $\mu_2^m$-inversion parity representation on Künneth multi-degrees. -/
def kugaSatoKunnethParityRep (K : Type*) [Field K] (m : ℕ) :
    (Fin m → ℤˣ) →* (((Fin m → Fin 3) → K) →ₗ[K] ((Fin m → Fin 3) → K)) where
  toFun η :=
    { toFun := fun f d ↦
        (((∏ i : Fin m, kugaSatoFiberInversionFactor (η i) (d i) : ℤˣ) : ℤ) : K) * f d
      map_add' := fun f g ↦ funext fun d ↦ mul_add _ (f d) (g d)
      map_smul' := fun c f ↦ funext fun d ↦ mul_left_comm _ c (f d) }
  map_one' := LinearMap.ext fun f ↦ funext fun d ↦ by
    change (((∏ i : Fin m, kugaSatoFiberInversionFactor 1 (d i) : ℤˣ) : ℤ) : K) * f d = f d
    simp [kugaSatoFiberInversionFactor]
  map_mul' η₁ η₂ := by
    rw [Module.End.mul_eq_comp]
    refine LinearMap.ext fun f ↦ funext fun d ↦ ?_
    change (((∏ i, kugaSatoFiberInversionFactor ((η₁ * η₂) i) (d i) : ℤˣ) : ℤ) : K) * f d =
      (((∏ i, kugaSatoFiberInversionFactor (η₁ i) (d i) : ℤˣ) : ℤ) : K) *
        ((((∏ i, kugaSatoFiberInversionFactor (η₂ i) (d i) : ℤˣ) : ℤ) : K) * f d)
    simp only [Pi.mul_apply, kugaSatoFiberInversionFactor_mul, Finset.prod_mul_distrib,
      Units.val_mul, Int.cast_mul, mul_assoc]

/-- Pointwise evaluation of `kugaSatoKunnethParityRep`. -/
@[scoped simp]
theorem kugaSatoKunnethParityRep_apply (K : Type*) [Field K] (m : ℕ)
    (η : Fin m → ℤˣ) (f : (Fin m → Fin 3) → K) (d : Fin m → Fin 3) :
    kugaSatoKunnethParityRep K m η f d =
      (((∏ i : Fin m, kugaSatoFiberInversionFactor (η i) (d i) : ℤˣ) : ℤ) : K) * f d := rfl

/-- Stage-1 Lieberman Künneth parity projector on $(\mathrm{Fin}\,m \to \mathrm{Fin}\,3) \to K$. -/
noncomputable def liebermanKunnethProjector (K : Type*) [Field K] [CharZero K] (m : ℕ) :
    ((Fin m → Fin 3) → K) →ₗ[K] ((Fin m → Fin 3) → K) :=
  liebermanCharProjector K (liebermanFiberProdChar m) (kugaSatoKunnethParityRep K m)

/-- Multi-degrees $d$ with $d(i) \neq 1$ are annihilated by `liebermanKunnethProjector`. -/
theorem liebermanKunnethProjector_eq_zero (K : Type*) [Field K] [CharZero K]
    {m : ℕ} (f : (Fin m → Fin 3) → K) {d : Fin m → Fin 3} {i : Fin m} (hd : d i ≠ 1) :
    liebermanKunnethProjector K m f d = 0 := by
  classical
  let η₀ : Fin m → ℤˣ := Function.update 1 i (-1)
  have hchar : liebermanFiberProdChar m η₀ = -1 := by
    rw [liebermanFiberProdChar_apply, Fintype.prod_eq_single i]
    · simp [η₀]
    · intro j hj
      simp [η₀, hj]
  have hfac : ∀ j : Fin m, kugaSatoFiberInversionFactor (η₀ j) (d j) = 1 := fun j ↦ by
    by_cases hji : j = i
    · subst hji
      simp [kugaSatoFiberInversionFactor, hd]
    · simp [η₀, hji, kugaSatoFiberInversionFactor]
  have hequiv := congrFun (LinearMap.congr_fun
    (liebermanCharProjector_left_equivariant K
      (liebermanFiberProdChar m) (kugaSatoKunnethParityRep K m) η₀) f) d
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, Pi.smul_apply,
    kugaSatoKunnethParityRep_apply, hfac, Finset.prod_const_one, Units.val_one,
    Int.cast_one, one_mul, hchar, Units.val_neg, Int.cast_neg, smul_eq_mul, neg_mul] at hequiv
  change liebermanKunnethProjector K m f d = -liebermanKunnethProjector K m f d at hequiv
  have hadd : liebermanKunnethProjector K m f d + liebermanKunnethProjector K m f d = 0 := by
    nth_rw 1 [hequiv]
    exact neg_add_cancel (liebermanKunnethProjector K m f d)
  exact (mul_eq_zero.mp (by rwa [← two_mul] at hadd)).resolve_left two_ne_zero

/-- Closed indicator formula for `liebermanKunnethProjector` isolating $(1, \dots, 1)$. -/
@[scoped simp]
theorem liebermanKunnethProjector_apply_ite (K : Type*) [Field K] [CharZero K]
    {m : ℕ} (f : (Fin m → Fin 3) → K) (d : Fin m → Fin 3) :
    liebermanKunnethProjector K m f d = if d = (fun _ ↦ 1) then f d else 0 := by
  by_cases hd : d = fun _ ↦ 1
  · subst hd
    simp only [↓reduceIte, liebermanKunnethProjector, liebermanCharProjector_apply,
      Finset.sum_apply, Pi.smul_apply, kugaSatoKunnethParityRep_apply, liebermanFiberProdChar_apply,
      kugaSatoFiberInversionFactor, smul_eq_mul, ← mul_assoc, units_int_cast_mul_self K, one_mul,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [(liebermanCardUnit_val_and_inv K (Fin m → ℤˣ)).2, one_mul]
  · simp only [hd, ↓reduceIte]
    have hex : ∃ i : Fin m, d i ≠ 1 := by
      by_contra hall
      push Not at hall
      exact hd (funext hall)
    rcases hex with ⟨i, hi⟩
    exact liebermanKunnethProjector_eq_zero K f hi

/-- Range characterization and pure fiber degree $k - 2$ for `liebermanKunnethProjector`. -/
theorem liebermanKunnethProjector_range_and_deg (K : Type*) [Field K] [CharZero K]
    {k : ℕ} (hk : 2 ≤ k) {f : (Fin (kugaSatoFiberFold k hk) → Fin 3) → K} :
    (f ∈ LinearMap.range (liebermanKunnethProjector K (kugaSatoFiberFold k hk)) ↔
      ∀ d, d ≠ (fun _ ↦ 1) → f d = 0) ∧
    (f ∈ LinearMap.range (liebermanKunnethProjector K (kugaSatoFiberFold k hk)) →
      ∀ d, f d ≠ 0 → kugaSatoKunnethTotalDeg d + 1 = kugaSatoCohomDeg k hk) := by
  have hiff : f ∈ LinearMap.range (liebermanKunnethProjector K (kugaSatoFiberFold k hk)) ↔
      ∀ d, d ≠ (fun _ ↦ 1) → f d = 0 := by
    refine ⟨?_, fun hf ↦ ⟨f, funext fun d ↦ ?_⟩⟩
    · rintro ⟨g, rfl⟩ d hd
      rw [liebermanKunnethProjector_apply_ite]
      simp only [hd, ↓reduceIte]
    · rw [liebermanKunnethProjector_apply_ite]
      by_cases hd : d = fun _ ↦ 1
      · simp only [hd, ↓reduceIte]
      · rw [hf d hd]
        simp only [hd, ↓reduceIte]
  refine ⟨hiff, fun hf d hfd ↦ ?_⟩
  have hd_eq : d = fun _ ↦ 1 := by
    by_contra hne
    exact hfd (hiff.mp hf d hne)
  rw [hd_eq, kugaSatoKunnethTotalDeg_pureOne]
  exact (kugaSatoWeight_shift_identities k hk).2.2.1

/-! #### Stage 4B: $(\mathbb{Z}/N\mathbb{Z})^{2m}$-Torsion Translation Projector -/

/-- Left shift representation of the finite $N$-torsion translation group on fiber functions. -/
def kugaSatoTorsionShiftRep (K : Type*) [Field K] (m N : ℕ) :
    Multiplicative (Fin m → ZMod N × ZMod N) →*
      (((Fin m → ZMod N × ZMod N) → K) →ₗ[K] ((Fin m → ZMod N × ZMod N) → K)) where
  toFun a :=
    { toFun := fun φ z ↦ φ (z - Multiplicative.toAdd a)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  map_one' := LinearMap.ext fun φ ↦ funext fun z ↦ by
    change φ (z - Multiplicative.toAdd (1 : Multiplicative (Fin m → ZMod N × ZMod N))) = φ z
    simp
  map_mul' a b := by
    rw [Module.End.mul_eq_comp]
    refine LinearMap.ext fun φ ↦ funext fun z ↦ ?_
    change φ (z - Multiplicative.toAdd (a * b)) =
      φ (z - Multiplicative.toAdd a - Multiplicative.toAdd b)
    rw [toAdd_mul, sub_sub]

/-- Pointwise evaluation of `kugaSatoTorsionShiftRep`. -/
@[scoped simp]
theorem kugaSatoTorsionShiftRep_apply (K : Type*) [Field K] (m N : ℕ)
    (a z : Fin m → ZMod N × ZMod N) (φ : (Fin m → ZMod N × ZMod N) → K) :
    kugaSatoTorsionShiftRep K m N (Multiplicative.ofAdd a) φ z = φ (z - a) := rfl

/-- Stage-2 Lieberman torsion-translation projector over $(\mathbb{Z}/N\mathbb{Z})^{2m}$. -/
noncomputable def liebermanTorsionProjector (K : Type*) [Field K] [CharZero K]
    (m N : ℕ) [NeZero N] :
    ((Fin m → ZMod N × ZMod N) → K) →ₗ[K] ((Fin m → ZMod N × ZMod N) → K) :=
  liebermanCharProjector K 1 (kugaSatoTorsionShiftRep K m N)

/-- Constant section invariance and range characterization for `liebermanTorsionProjector`. -/
theorem liebermanTorsionProjector_const_and_range (K : Type*) [Field K] [CharZero K]
    (m N : ℕ) [NeZero N] (c : K) (φ : (Fin m → ZMod N × ZMod N) → K) :
    liebermanTorsionProjector K m N (fun _ ↦ c) = (fun _ ↦ c) ∧
    (φ ∈ LinearMap.range (liebermanTorsionProjector K m N) ↔
      ∀ z : Fin m → ZMod N × ZMod N, φ z = φ 0) := by
  refine ⟨liebermanCharProjector_eq_self K 1 (kugaSatoTorsionShiftRep K m N) fun g ↦ ?_, ?_⟩
  · funext z
    simp [kugaSatoTorsionShiftRep]
  · rw [liebermanTorsionProjector, liebermanCharProjector_mem_range_iff]
    refine ⟨fun h z ↦ ?_, fun h g ↦ funext fun z ↦ ?_⟩
    · simpa [kugaSatoTorsionShiftRep_apply] using (congrFun (h (Multiplicative.ofAdd z)) z).symm
    · simp only [MonoidHom.one_apply, Units.val_one, Int.cast_one, one_smul]
      change φ (z - Multiplicative.toAdd g) = φ z
      rw [h (z - Multiplicative.toAdd g), h z]

/-! #### Stage 4C: Koszul-Signed $S_m$-Action, Full Wreath Unification, and $\mathrm{Sym}^{k-2}$ -/

/-- Koszul-signed left action $(\sigma \cdot T)(u) = \mathrm{sgn}(\sigma)\,T(u \circ \sigma)$ of
$S_m$ on $(H^1(E))^{\otimes m} \cong ((\mathrm{Fin}\,m \to \mathrm{Fin}\,2) \to K)$. -/
def kugaSatoKoszulPermRep (K : Type*) [Field K] (m : ℕ) :
    Equiv.Perm (Fin m) →* (((Fin m → Fin 2) → K) →ₗ[K] ((Fin m → Fin 2) → K)) where
  toFun σ :=
    { toFun := fun T u ↦ ((Equiv.Perm.sign σ : ℤ) : K) * T (u ∘ σ)
      map_add' := fun T S ↦ funext fun u ↦ mul_add _ (T (u ∘ σ)) (S (u ∘ σ))
      map_smul' := fun c T ↦ funext fun u ↦ mul_left_comm _ c (T (u ∘ σ)) }
  map_one' := LinearMap.ext fun T ↦ funext fun u ↦ by
    change ((Equiv.Perm.sign (1 : Equiv.Perm (Fin m)) : ℤ) : K) * T u = T u
    simp
  map_mul' σ₁ σ₂ := by
    rw [Module.End.mul_eq_comp]
    refine LinearMap.ext fun T ↦ funext fun u ↦ ?_
    change ((Equiv.Perm.sign (σ₁ * σ₂) : ℤ) : K) * T (u ∘ ⇑(σ₁ * σ₂)) =
      ((Equiv.Perm.sign σ₁ : ℤ) : K) * (((Equiv.Perm.sign σ₂ : ℤ) : K) * T ((u ∘ σ₁) ∘ σ₂))
    rw [map_mul, Units.val_mul, Int.cast_mul, Equiv.Perm.coe_mul, Function.comp_assoc, mul_assoc]

/-- Pointwise evaluation of `kugaSatoKoszulPermRep`. -/
@[scoped simp]
theorem kugaSatoKoszulPermRep_apply (K : Type*) [Field K] (m : ℕ)
    (σ : Equiv.Perm (Fin m)) (T : (Fin m → Fin 2) → K) (u : Fin m → Fin 2) :
    kugaSatoKoszulPermRep K m σ T u = ((Equiv.Perm.sign σ : ℤ) : K) * T (u ∘ σ) := rfl

/-- Stage-3 Lieberman Koszul projector $\Pi_{\mathrm{Koszul}}$ cutting out $\mathrm{Sym}^m(K^2)$. -/
noncomputable def liebermanKoszulSymProjector (K : Type*) [Field K] [CharZero K] (m : ℕ) :
    ((Fin m → Fin 2) → K) →ₗ[K] ((Fin m → Fin 2) → K) :=
  liebermanCharProjector K Equiv.Perm.sign (kugaSatoKoszulPermRep K m)

/-- Unsigned $S_m$-symmetrizer formula for `liebermanKoszulSymProjector` via sign cancellation. -/
theorem liebermanKoszulSymProjector_apply (K : Type*) [Field K] [CharZero K]
    (m : ℕ) (T : (Fin m → Fin 2) → K) (u : Fin m → Fin 2) :
    liebermanKoszulSymProjector K m T u =
      (liebermanCardUnit K (Equiv.Perm (Fin m))).inv * ∑ σ : Equiv.Perm (Fin m), T (u ∘ σ) := by
  rw [liebermanKoszulSymProjector, liebermanCharProjector_apply]
  simp only [Finset.sum_apply, Pi.smul_apply, kugaSatoKoszulPermRep_apply, smul_eq_mul,
    ← mul_assoc, units_int_cast_mul_self K, one_mul]

/-- Full geometric representation of $\Gamma_m(N)$ on $(H^1)^{\otimes m}$ (Scholl 1990, §1.1.2). -/
def kugaSatoWreathH1Rep (K : Type*) [Field K] (m N : ℕ) :
    LiebermanWreathElem m N →* (((Fin m → Fin 2) → K) →ₗ[K] ((Fin m → Fin 2) → K)) where
  toFun g :=
    { toFun := fun T u ↦ ((liebermanWreathChar g : ℤ) : K) * T (u ∘ g.perm)
      map_add' := fun T S ↦ funext fun u ↦ mul_add _ (T (u ∘ g.perm)) (S (u ∘ g.perm))
      map_smul' := fun c T ↦ funext fun u ↦ mul_left_comm _ c (T (u ∘ g.perm)) }
  map_one' := LinearMap.ext fun T ↦ funext fun u ↦ by
    change ((liebermanWreathChar (liebermanWreathOne m N) : ℤ) : K) * T u = T u
    rw [liebermanWreathChar_one, Units.val_one, Int.cast_one, one_mul]
  map_mul' g₁ g₂ := by
    rw [Module.End.mul_eq_comp]
    refine LinearMap.ext fun T ↦ funext fun u ↦ ?_
    change ((liebermanWreathChar (liebermanWreathMul g₁ g₂) : ℤ) : K) *
        T (u ∘ ⇑(g₁.perm * g₂.perm)) =
      ((liebermanWreathChar g₁ : ℤ) : K) *
        (((liebermanWreathChar g₂ : ℤ) : K) * T ((u ∘ g₁.perm) ∘ g₂.perm))
    rw [liebermanWreathChar_mul, Units.val_mul, Int.cast_mul, Equiv.Perm.coe_mul,
      Function.comp_assoc, mul_assoc]

/-- Pointwise evaluation of `kugaSatoWreathH1Rep`. -/
@[scoped simp]
theorem kugaSatoWreathH1Rep_apply (K : Type*) [Field K] (m N : ℕ)
    (g : LiebermanWreathElem m N) (T : (Fin m → Fin 2) → K) (u : Fin m → Fin 2) :
    kugaSatoWreathH1Rep K m N g T u = ((liebermanWreathChar g : ℤ) : K) * T (u ∘ g.perm) := rfl

/-- Full $\Gamma_m(N)$-projector $\Pi_\varepsilon$ on $(H^1)^{\otimes m}$. -/
noncomputable def liebermanWreathSymProjector (K : Type*) [Field K] [CharZero K]
    (m N : ℕ) [NeZero N] : ((Fin m → Fin 2) → K) →ₗ[K] ((Fin m → Fin 2) → K) :=
  liebermanCharProjector K (liebermanWreathCharHom m N) (kugaSatoWreathH1Rep K m N)

/-- Averaging `kugaSatoWreathH1Rep` against `liebermanWreathCharHom` over all of $\Gamma_m(N)$
coincides identically with `liebermanKoszulSymProjector K m`. -/
theorem liebermanWreathSymProjector_eq_koszul (K : Type*) [Field K] [CharZero K]
    (m N : ℕ) [NeZero N] :
    liebermanWreathSymProjector K m N = liebermanKoszulSymProjector K m := by
  refine LinearMap.ext fun T ↦ funext fun u ↦ ?_
  rw [liebermanWreathSymProjector, liebermanCharProjector_apply, liebermanKoszulSymProjector_apply]
  simp only [Finset.sum_apply, Pi.smul_apply, liebermanWreathCharHom_apply,
    kugaSatoWreathH1Rep_apply, smul_eq_mul, ← mul_assoc, units_int_cast_mul_self K, one_mul]
  let A : K :=
    (Fintype.card (Fin m → ZMod N × ZMod N) : K) * (Fintype.card (Fin m → ℤˣ) : K)
  let B : K := (Fintype.card (Equiv.Perm (Fin m)) : K)
  have hsum : (∑ g : LiebermanWreathElem m N, T (u ∘ g.perm)) =
      A * ∑ σ : Equiv.Perm (Fin m), T (u ∘ σ) := by
    rw [Fintype.sum_equiv (liebermanWreathTupleEquiv m N)
      (fun g : LiebermanWreathElem m N ↦ T (u ∘ g.perm))
      (fun p : (Fin m → ZMod N × ZMod N) × (Fin m → ℤˣ) × Equiv.Perm (Fin m) ↦ T (u ∘ p.2.2))
      (fun _ ↦ rfl), Fintype.sum_prod_type]
    dsimp only
    rw [Fintype.sum_prod_type]
    dsimp only
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  have hunit_G := (liebermanCardUnit_val_and_inv K (LiebermanWreathElem m N)).2
  have hcard : (Fintype.card (LiebermanWreathElem m N) : K) = A * B := by
    rw [liebermanWreathElem_card m N]
    push_cast
    ring
  rw [hcard] at hunit_G
  have hinv : (liebermanCardUnit K (LiebermanWreathElem m N)).inv * A =
      (liebermanCardUnit K (Equiv.Perm (Fin m))).inv := by
    apply mul_right_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero : B ≠ 0)
    rw [mul_assoc, hunit_G, ← (liebermanCardUnit_val_and_inv K (Equiv.Perm (Fin m))).2]
  rw [hsum, ← mul_assoc, hinv]

/-- Symmetric-tensor characterization of `LinearMap.range (liebermanKoszulSymProjector K m)`. -/
theorem liebermanKoszulSymProjector_mem_range_iff (K : Type*) [Field K] [CharZero K]
    {m : ℕ} {T : (Fin m → Fin 2) → K} :
    T ∈ LinearMap.range (liebermanKoszulSymProjector K m) ↔
      ∀ σ : Equiv.Perm (Fin m), T ∘ (· ∘ σ) = T := by
  rw [liebermanKoszulSymProjector, liebermanCharProjector_mem_range_iff]
  refine ⟨fun h σ ↦ funext fun u ↦ ?_, fun h σ ↦ funext fun u ↦ ?_⟩
  · have hu := congrFun (h σ) u
    simp only [kugaSatoKoszulPermRep_apply, Pi.smul_apply, smul_eq_mul] at hu
    simpa [← mul_assoc, units_int_cast_mul_self K] using
      congrArg (((Equiv.Perm.sign σ : ℤ) : K) * ·) hu
  · have hu : T (u ∘ σ) = T u := congrFun (h σ) u
    simp [kugaSatoKoszulPermRep_apply, hu]

/-- Hamming weight $\sum_{i=0}^{m-1} u(i) \in \{0, \dots, m\}$ of a binary multi-index. -/
def kugaSatoTensorWeight {m : ℕ} (u : Fin m → Fin 2) : ℕ := ∑ i : Fin m, (u i).val

/-- Permutation invariance of `kugaSatoTensorWeight`. -/
@[scoped simp]
theorem kugaSatoTensorWeight_comp_perm {m : ℕ} (u : Fin m → Fin 2) (σ : Equiv.Perm (Fin m)) :
    kugaSatoTensorWeight (u ∘ σ) = kugaSatoTensorWeight u :=
  Equiv.sum_comp σ (fun j ↦ (u j).val)

/-- Every symmetric weight-basis indicator tensor is fixed by `liebermanKoszulSymProjector`. -/
theorem liebermanKoszulSymProjector_fixes_weight (K : Type*) [Field K] [CharZero K] (m w : ℕ) :
    liebermanKoszulSymProjector K m
        (fun u ↦ if kugaSatoTensorWeight u = w then (1 : K) else 0) =
      fun u ↦ if kugaSatoTensorWeight u = w then (1 : K) else 0 := by
  refine liebermanCharProjector_eq_self K Equiv.Perm.sign (kugaSatoKoszulPermRep K m)
    fun σ ↦ funext fun u ↦ ?_
  simp [kugaSatoKoszulPermRep_apply, kugaSatoTensorWeight_comp_perm]

private theorem koszul_projector_trace_burnside (K : Type*) [Field K] [CharZero K] (m : ℕ) :
    LinearMap.trace K ((Fin m → Fin 2) → K) (liebermanKoszulSymProjector K m) =
      (liebermanCardUnit K (Equiv.Perm (Fin m))).inv *
        ((∑ σ : Equiv.Perm (Fin m), ∑ u : Fin m → Fin 2,
          if u ∘ (σ : Fin m → Fin m) = u then (1 : ℕ) else 0 : ℕ) : K) := by
  classical
  let b := Pi.basisFun K (Fin m → Fin 2)
  rw [LinearMap.trace_eq_matrix_trace K b, Matrix.trace]
  have hdiag : ∀ u : Fin m → Fin 2,
      (LinearMap.toMatrix b b (liebermanKoszulSymProjector K m)).diag u =
        (liebermanCardUnit K (Equiv.Perm (Fin m))).inv *
          ∑ σ : Equiv.Perm (Fin m),
            if u ∘ (σ : Fin m → Fin m) = u then (1 : K) else 0 := fun u ↦ by
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr,
      liebermanKoszulSymProjector_apply]
    congr 1
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    by_cases hfix : u ∘ (σ : Fin m → Fin m) = u
    · simp [hfix]
    · simp [hfix]
  simp only [hdiag, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  push_cast
  rfl

private theorem koszul_trace_of_counts (K : Type*) [Field K] [CharZero K]
    {m c d : ℕ} (hcard : Fintype.card (Equiv.Perm (Fin m)) = c)
    (hburn : (∑ σ : Equiv.Perm (Fin m), ∑ u : Fin m → Fin 2,
      if u ∘ (σ : Fin m → Fin m) = u then (1 : ℕ) else 0) = c * d) :
    LinearMap.trace K ((Fin m → Fin 2) → K) (liebermanKoszulSymProjector K m) = (d : K) := by
  rw [koszul_projector_trace_burnside, hburn]
  have hinv := (liebermanCardUnit_val_and_inv K (Equiv.Perm (Fin m))).2
  rw [hcard] at hinv
  push_cast
  rw [← mul_assoc, hinv, one_mul]

/-- Explicit traces $\mathrm{tr}(\Pi_{\mathrm{Koszul}, 2}) = 3$ ($k = 4$) and
$\mathrm{tr}(\Pi_{\mathrm{Koszul}, 3}) = 4$ ($k = 5$) over any characteristic-zero field $K$. -/
theorem liebermanKoszulSymProjector_traces (K : Type*) [Field K] [CharZero K] :
    LinearMap.trace K ((Fin 2 → Fin 2) → K) (liebermanKoszulSymProjector K 2) = 3 ∧
    LinearMap.trace K ((Fin 3 → Fin 2) → K) (liebermanKoszulSymProjector K 3) = 4 := by
  refine ⟨?_, ?_⟩
  · simpa using koszul_trace_of_counts K (m := 2) (c := 2) (d := 3) (by decide) (by decide)
  · simpa using koszul_trace_of_counts K (m := 3) (c := 6) (d := 4) (by decide) (by decide)

private theorem sym_apply_eq_of_exists_perm {α : Type*} {m : ℕ}
    {T : (Fin m → Fin 2) → α} (hsym : ∀ σ : Equiv.Perm (Fin m), T ∘ (· ∘ σ) = T)
    {u v : Fin m → Fin 2} (huv : ∃ σ : Equiv.Perm (Fin m), u ∘ σ = v) : T u = T v := by
  rcases huv with ⟨σ, rfl⟩
  exact (congrFun (hsym σ) u).symm

private theorem fin2_perm_of_weight {u v : Fin 2 → Fin 2}
    (hw : kugaSatoTensorWeight u = kugaSatoTensorWeight v) :
    ∃ σ : Equiv.Perm (Fin 2), u ∘ σ = v := by
  revert u v hw
  decide

private theorem fin3_perm_of_weight {u v : Fin 3 → Fin 2}
    (hw : kugaSatoTensorWeight u = kugaSatoTensorWeight v) :
    ∃ σ : Equiv.Perm (Fin 3), u ∘ σ = v := by
  revert u v hw
  decide

/-- Explicit symmetric-weight coordinate equivalence $\mathrm{im}(\Pi_{\mathrm{Koszul}, 2})
\simeq_K K^3$. -/
noncomputable def liebermanKoszulSymTwoEquiv (K : Type*) [Field K] [CharZero K] :
    LinearMap.range (liebermanKoszulSymProjector K 2) ≃ₗ[K] (Fin 3 → K) where
  toFun T := ![T.val ![0, 0], T.val ![1, 0], T.val ![1, 1]]
  map_add' _ _ := funext fun j ↦ by
    fin_cases j
    · rfl
    · rfl
    · rfl
  map_smul' _ _ := funext fun j ↦ by
    fin_cases j
    · rfl
    · rfl
    · rfl
  invFun c := ⟨fun u ↦
    if kugaSatoTensorWeight u = 0 then c 0
    else if kugaSatoTensorWeight u = 1 then c 1 else c 2, by
    rw [liebermanKoszulSymProjector_mem_range_iff]
    intro σ
    funext u
    simp [Function.comp_apply, kugaSatoTensorWeight_comp_perm]⟩
  left_inv T := by
    rcases T with ⟨T, hT⟩
    have hsym := (liebermanKoszulSymProjector_mem_range_iff K).mp hT
    refine Subtype.ext (funext fun u ↦ ?_)
    have hcases :
        (kugaSatoTensorWeight u = 0 ∧ kugaSatoTensorWeight u = kugaSatoTensorWeight ![0, 0]) ∨
        (kugaSatoTensorWeight u = 1 ∧ kugaSatoTensorWeight u = kugaSatoTensorWeight ![1, 0]) ∨
        (kugaSatoTensorWeight u = 2 ∧ kugaSatoTensorWeight u = kugaSatoTensorWeight ![1, 1]) := by
      revert u
      decide
    rcases hcases with ⟨hw, heq⟩ | ⟨hw, heq⟩ | ⟨hw, heq⟩
    · simp [hw, sym_apply_eq_of_exists_perm hsym (fin2_perm_of_weight heq)]
    · simp [hw, sym_apply_eq_of_exists_perm hsym (fin2_perm_of_weight heq)]
    · simp [hw, sym_apply_eq_of_exists_perm hsym (fin2_perm_of_weight heq)]
  right_inv c := funext fun j ↦ by
    have hw : kugaSatoTensorWeight (![0, 0] : Fin 2 → Fin 2) = 0 ∧
        kugaSatoTensorWeight (![1, 0] : Fin 2 → Fin 2) = 1 ∧
        kugaSatoTensorWeight (![1, 1] : Fin 2 → Fin 2) = 2 := by decide
    fin_cases j
    · simp [hw.1]
    · simp [hw.2.1]
    · simp [hw.2.2]

/-- Weight-coordinate evaluation of `liebermanKoszulSymTwoEquiv`. -/
@[scoped simp]
theorem liebermanKoszulSymTwoEquiv_apply (K : Type*) [Field K] [CharZero K]
    (T : LinearMap.range (liebermanKoszulSymProjector K 2)) :
    liebermanKoszulSymTwoEquiv K T = ![T.val ![0, 0], T.val ![1, 0], T.val ![1, 1]] := rfl

/-- Explicit symmetric-weight coordinate equivalence $\mathrm{im}(\Pi_{\mathrm{Koszul}, 3})
\simeq_K K^4$. -/
noncomputable def liebermanKoszulSymThreeEquiv (K : Type*) [Field K] [CharZero K] :
    LinearMap.range (liebermanKoszulSymProjector K 3) ≃ₗ[K] (Fin 4 → K) where
  toFun T := ![T.val ![0, 0, 0], T.val ![1, 0, 0], T.val ![1, 1, 0], T.val ![1, 1, 1]]
  map_add' _ _ := funext fun j ↦ by
    fin_cases j
    · rfl
    · rfl
    · rfl
    · rfl
  map_smul' _ _ := funext fun j ↦ by
    fin_cases j
    · rfl
    · rfl
    · rfl
    · rfl
  invFun c := ⟨fun u ↦
    if kugaSatoTensorWeight u = 0 then c 0
    else if kugaSatoTensorWeight u = 1 then c 1
    else if kugaSatoTensorWeight u = 2 then c 2 else c 3, by
    rw [liebermanKoszulSymProjector_mem_range_iff]
    intro σ
    funext u
    simp [Function.comp_apply, kugaSatoTensorWeight_comp_perm]⟩
  left_inv T := by
    rcases T with ⟨T, hT⟩
    have hsym := (liebermanKoszulSymProjector_mem_range_iff K).mp hT
    refine Subtype.ext (funext fun u ↦ ?_)
    let w := kugaSatoTensorWeight u
    have hcases :
        (w = 0 ∧ w = kugaSatoTensorWeight ![0, 0, 0]) ∨
        (w = 1 ∧ w = kugaSatoTensorWeight ![1, 0, 0]) ∨
        (w = 2 ∧ w = kugaSatoTensorWeight ![1, 1, 0]) ∨
        (w = 3 ∧ w = kugaSatoTensorWeight ![1, 1, 1]) := by
      revert u
      decide
    rcases hcases with ⟨hw, heq⟩ | ⟨hw, heq⟩ | ⟨hw, heq⟩ | ⟨hw, heq⟩
    · simp [w, hw, sym_apply_eq_of_exists_perm hsym (fin3_perm_of_weight heq)]
    · simp [w, hw, sym_apply_eq_of_exists_perm hsym (fin3_perm_of_weight heq)]
    · simp [w, hw, sym_apply_eq_of_exists_perm hsym (fin3_perm_of_weight heq)]
    · simp [w, hw, sym_apply_eq_of_exists_perm hsym (fin3_perm_of_weight heq)]
  right_inv c := funext fun j ↦ by
    have hw : kugaSatoTensorWeight (![0, 0, 0] : Fin 3 → Fin 2) = 0 ∧
        kugaSatoTensorWeight (![1, 0, 0] : Fin 3 → Fin 2) = 1 ∧
        kugaSatoTensorWeight (![1, 1, 0] : Fin 3 → Fin 2) = 2 ∧
        kugaSatoTensorWeight (![1, 1, 1] : Fin 3 → Fin 2) = 3 := by decide
    fin_cases j
    · simp [hw.1]
    · simp [hw.2.1]
    · simp [hw.2.2.1]
    · simp [hw.2.2.2]

/-- Weight-coordinate evaluation of `liebermanKoszulSymThreeEquiv`. -/
@[scoped simp]
theorem liebermanKoszulSymThreeEquiv_apply (K : Type*) [Field K] [CharZero K]
    (T : LinearMap.range (liebermanKoszulSymProjector K 3)) :
    liebermanKoszulSymThreeEquiv K T =
      ![T.val ![0, 0, 0], T.val ![1, 0, 0], T.val ![1, 1, 0], T.val ![1, 1, 1]] := rfl

/-! #### Stage 4D: Compactified Néron $N$-gon Boundary Excision and `liebermanParabolicEquiv` -/

/-- Algebraic excision decomposition of compactified Kuga–Sato cohomology
$M = H^{k-1}(\bar{E}^{k-2})$ into interior parabolic cohomology $P$ and boundary $B$ (Scholl
1990, Theorem 1.2.1). -/
structure KugaSatoCompactifiedCohomology (K M P B : Type*) [Field K]
    [AddCommGroup M] [Module K M] [AddCommGroup P] [Module K P]
    [AddCommGroup B] [Module K B] where
  /-- Inclusion of interior parabolic $\mathrm{Sym}^{k-2}$ cohomology into $M$. -/
  parabolicIncl : P →ₗ[K] M
  /-- Retraction from ambient compactified cohomology $M$ onto $P$. -/
  parabolicRetr : M →ₗ[K] P
  /-- Inclusion of cuspidal Néron $N$-gon desingularization and non-isotypic classes. -/
  boundaryIncl : B →ₗ[K] M
  /-- Boundary projection / cuspidal restriction onto $B$. -/
  boundaryProj : M →ₗ[K] B
  /-- Lieberman's $\varepsilon$-isotypic projector $\Pi_\varepsilon$ on $M$. -/
  liebermanProj : M →ₗ[K] M

section Excision

variable {K M P B : Type*} [Field K]
  [AddCommGroup M] [Module K M] [AddCommGroup P] [Module K P] [AddCommGroup B] [Module K B]

/-- Interior parabolic symmetric-power submodule inside ambient compactified cohomology $M$. -/
def kugaSatoParabolicSubmodule (C : KugaSatoCompactifiedCohomology K M P B) : Submodule K M :=
  LinearMap.range C.parabolicIncl

/-- Cuspidal boundary and non-isotypic complement submodule inside $M$. -/
def kugaSatoBoundarySubmodule (C : KugaSatoCompactifiedCohomology K M P B) : Submodule K M :=
  LinearMap.range C.boundaryIncl

/-- Definitional range formulas for `kugaSatoParabolicSubmodule` and `kugaSatoBoundarySubmodule`. -/
@[scoped simp]
theorem kugaSatoSubmodules_def (C : KugaSatoCompactifiedCohomology K M P B) :
    kugaSatoParabolicSubmodule C = LinearMap.range C.parabolicIncl ∧
    kugaSatoBoundarySubmodule C = LinearMap.range C.boundaryIncl := ⟨rfl, rfl⟩

/-- Split excision predicate for `KugaSatoCompactifiedCohomology` (Scholl 1990, Theorem 1.2.1). -/
def kugaSatoIsExcisionSplitting (C : KugaSatoCompactifiedCohomology K M P B) : Prop :=
  C.parabolicRetr.comp C.parabolicIncl = LinearMap.id ∧
  C.boundaryProj.comp C.boundaryIncl = LinearMap.id ∧
  C.parabolicIncl.comp C.parabolicRetr + C.boundaryIncl.comp C.boundaryProj = LinearMap.id ∧
  C.liebermanProj = C.parabolicIncl.comp C.parabolicRetr

/-- Parabolic invariance, cuspidal vanishing, and boundary annihilation under $\Pi_\varepsilon$. -/
theorem kugaSatoExcision_orthogonality
    {C : KugaSatoCompactifiedCohomology K M P B} (hC : kugaSatoIsExcisionSplitting C) :
    C.liebermanProj.comp C.parabolicIncl = C.parabolicIncl ∧
    C.boundaryProj.comp C.parabolicIncl = 0 ∧ C.parabolicRetr.comp C.boundaryIncl = 0 ∧
    C.liebermanProj.comp C.boundaryIncl = 0 := by
  rcases hC with ⟨hretr, hbdry, hsum, hproj⟩
  have hbp : C.boundaryProj.comp C.parabolicIncl = 0 := by
    have hcomp : (C.parabolicIncl.comp C.parabolicRetr + C.boundaryIncl.comp C.boundaryProj).comp
        C.parabolicIncl = C.parabolicIncl := by rw [hsum, LinearMap.id_comp]
    rw [LinearMap.add_comp, LinearMap.comp_assoc, hretr, LinearMap.comp_id,
      LinearMap.comp_assoc] at hcomp
    have hzero : C.boundaryIncl.comp (C.boundaryProj.comp C.parabolicIncl) = 0 := by
      simpa [add_sub_cancel_left] using congrArg (fun L ↦ L - C.parabolicIncl) hcomp
    rw [← LinearMap.id_comp (C.boundaryProj.comp C.parabolicIncl), ← hbdry,
      LinearMap.comp_assoc, hzero, LinearMap.comp_zero]
  have hrb : C.parabolicRetr.comp C.boundaryIncl = 0 := by
    have hcomp : (C.parabolicIncl.comp C.parabolicRetr + C.boundaryIncl.comp C.boundaryProj).comp
        C.boundaryIncl = C.boundaryIncl := by rw [hsum, LinearMap.id_comp]
    rw [LinearMap.add_comp, LinearMap.comp_assoc, LinearMap.comp_assoc, hbdry,
      LinearMap.comp_id] at hcomp
    have hzero : C.parabolicIncl.comp (C.parabolicRetr.comp C.boundaryIncl) = 0 := by
      simpa [add_sub_cancel_right] using congrArg (fun L ↦ L - C.boundaryIncl) hcomp
    rw [← LinearMap.id_comp (C.parabolicRetr.comp C.boundaryIncl), ← hretr,
      LinearMap.comp_assoc, hzero, LinearMap.comp_zero]
  refine ⟨?_, hbp, hrb, ?_⟩
  · rw [hproj, LinearMap.comp_assoc, hretr, LinearMap.comp_id]
  · rw [hproj, LinearMap.comp_assoc, hrb, LinearMap.comp_zero]

/-- Idempotence, parabolic range, boundary kernel, and `IsCompl` for `C.liebermanProj`. -/
theorem kugaSatoExcision_decomp
    {C : KugaSatoCompactifiedCohomology K M P B} (hC : kugaSatoIsExcisionSplitting C) :
    IsIdempotentElem C.liebermanProj ∧
    LinearMap.range C.liebermanProj = kugaSatoParabolicSubmodule C ∧
    LinearMap.ker C.liebermanProj = kugaSatoBoundarySubmodule C ∧
    IsCompl (kugaSatoParabolicSubmodule C) (kugaSatoBoundarySubmodule C) := by
  have hbdry_zero := (kugaSatoExcision_orthogonality hC).2.2.2
  rcases hC with ⟨hretr, _, hsum, hproj⟩
  have hidem : IsIdempotentElem C.liebermanProj := by
    rw [IsIdempotentElem, Module.End.mul_eq_comp, hproj, LinearMap.comp_assoc,
      ← LinearMap.comp_assoc C.parabolicRetr, hretr, LinearMap.id_comp]
  have hrange : LinearMap.range C.liebermanProj = kugaSatoParabolicSubmodule C := by
    ext x
    simp only [LinearMap.mem_range, kugaSatoParabolicSubmodule]
    refine ⟨?_, ?_⟩
    · rintro ⟨y, rfl⟩
      rw [hproj]
      exact ⟨C.parabolicRetr y, rfl⟩
    · rintro ⟨p, rfl⟩
      have hp : C.parabolicRetr (C.parabolicIncl p) = p := LinearMap.congr_fun hretr p
      exact ⟨C.parabolicIncl p, by rw [hproj, LinearMap.comp_apply, hp]⟩
  have hker : LinearMap.ker C.liebermanProj = kugaSatoBoundarySubmodule C := by
    ext x
    simp only [LinearMap.mem_ker, kugaSatoBoundarySubmodule, LinearMap.mem_range]
    refine ⟨fun hx ↦ ⟨C.boundaryProj x, ?_⟩, fun ⟨b, hb⟩ ↦ hb ▸ LinearMap.congr_fun hbdry_zero b⟩
    have hsum_x := LinearMap.congr_fun hsum x
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at hsum_x
    have hproj_x : C.parabolicIncl (C.parabolicRetr x) = 0 := by
      simpa [LinearMap.comp_apply, hx] using (LinearMap.congr_fun hproj x).symm
    rwa [hproj_x, zero_add] at hsum_x
  refine ⟨hidem, hrange, hker, ?_⟩
  rw [← hrange, ← hker]
  exact isCompl_range_ker_of_idem hidem

/-- Scholl's Theorem 1.2.1 linear equivalence identifying `LinearMap.range C.liebermanProj` with
`kugaSatoParabolicSubmodule C`. -/
def liebermanParabolicEquiv
    (C : KugaSatoCompactifiedCohomology K M P B) (hC : kugaSatoIsExcisionSplitting C) :
    LinearMap.range C.liebermanProj ≃ₗ[K] kugaSatoParabolicSubmodule C :=
  LinearEquiv.ofEq (LinearMap.range C.liebermanProj) (kugaSatoParabolicSubmodule C)
    (kugaSatoExcision_decomp hC).2.1

/-- Coercion of `liebermanParabolicEquiv` to $M$ is the identity. -/
@[scoped simp]
theorem liebermanParabolicEquiv_coe
    (C : KugaSatoCompactifiedCohomology K M P B) (hC : kugaSatoIsExcisionSplitting C)
    (x : LinearMap.range C.liebermanProj) :
    (liebermanParabolicEquiv C hC x : M) = (x : M) := rfl

/-- Explicit linear equivalence `LinearMap.range C.liebermanProj ≃ₗ[K] P`. -/
def liebermanParabolicTargetEquiv
    (C : KugaSatoCompactifiedCohomology K M P B) (hC : kugaSatoIsExcisionSplitting C) :
    LinearMap.range C.liebermanProj ≃ₗ[K] P where
  toFun x := C.parabolicRetr x.val
  map_add' x y := map_add C.parabolicRetr x.val y.val
  map_smul' c x := map_smul C.parabolicRetr c x.val
  invFun p := ⟨C.parabolicIncl p, by
    rw [(kugaSatoExcision_decomp hC).2.1]
    exact ⟨p, rfl⟩⟩
  left_inv x := by
    rcases x with ⟨x, hx⟩
    rw [(kugaSatoExcision_decomp hC).2.1] at hx
    rcases hx with ⟨p, rfl⟩
    have hp : C.parabolicRetr (C.parabolicIncl p) = p := LinearMap.congr_fun hC.1 p
    exact Subtype.ext (congrArg C.parabolicIncl hp)
  right_inv p := LinearMap.congr_fun hC.1 p

/-- Inverse coercion of `liebermanParabolicTargetEquiv` embeds $p \in P$ via `C.parabolicIncl`. -/
@[scoped simp]
theorem liebermanParabolicTargetEquiv_symm_coe
    (C : KugaSatoCompactifiedCohomology K M P B) (hC : kugaSatoIsExcisionSplitting C) (p : P) :
    ((liebermanParabolicTargetEquiv C hC).symm p : M) = C.parabolicIncl p := rfl

end Excision

/-- Canonical compactified Kuga–Sato excision structure combining $(K^2)^{\otimes m}$ with $c$
cuspidal Néron $N$-gon boundary classes via `liebermanKoszulSymProjector K m`. -/
noncomputable def kugaSatoKoszulBoundaryCohomology (K : Type*) [Field K] [CharZero K] (m c : ℕ) :
    KugaSatoCompactifiedCohomology K (((Fin m → Fin 2) → K) × (Fin c → K))
      (LinearMap.range (liebermanKoszulSymProjector K m))
      (LinearMap.ker (liebermanKoszulSymProjector K m) × (Fin c → K)) where
  parabolicIncl := (LinearMap.inl K _ _).comp (Submodule.subtype _)
  parabolicRetr := (liebermanKoszulSymProjector K m).rangeRestrict.comp (LinearMap.fst K _ _)
  boundaryIncl := LinearMap.prodMap (Submodule.subtype _) LinearMap.id
  boundaryProj := LinearMap.prodMap
    ((LinearMap.id - liebermanKoszulSymProjector K m).codRestrict
      (LinearMap.ker (liebermanKoszulSymProjector K m)) fun x ↦ by
        rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, map_sub]
        have hidem : liebermanKoszulSymProjector K m (liebermanKoszulSymProjector K m x) =
            liebermanKoszulSymProjector K m x :=
          LinearMap.congr_fun
            (liebermanCharProjector_comp_self K Equiv.Perm.sign (kugaSatoKoszulPermRep K m)) x
        rw [hidem, sub_self])
    LinearMap.id
  liebermanProj := LinearMap.prodMap (liebermanKoszulSymProjector K m) 0

/-- `kugaSatoKoszulBoundaryCohomology K m c` satisfies `kugaSatoIsExcisionSplitting`. -/
theorem kugaSatoIsExcisionSplitting_koszulBoundary (K : Type*) [Field K] [CharZero K] (m c : ℕ) :
    kugaSatoIsExcisionSplitting (kugaSatoKoszulBoundaryCohomology K m c) := by
  refine ⟨?_, ?_, ?_, LinearMap.ext fun _ ↦ rfl⟩
  · refine LinearMap.ext fun p ↦ Subtype.ext ?_
    rcases p with ⟨T, ⟨S, rfl⟩⟩
    exact LinearMap.congr_fun
      (liebermanCharProjector_comp_self K Equiv.Perm.sign (kugaSatoKoszulPermRep K m)) S
  · refine LinearMap.ext fun b ↦ ?_
    rcases b with ⟨⟨T₀, hT₀⟩, v⟩
    refine Prod.ext (Subtype.ext ?_) rfl
    rw [LinearMap.mem_ker] at hT₀
    change T₀ - liebermanKoszulSymProjector K m T₀ = T₀
    rw [hT₀, sub_zero]
  · exact LinearMap.ext fun x ↦ Prod.ext
      (add_sub_cancel (liebermanKoszulSymProjector K m x.1) x.1) (zero_add x.2)

end NumberTheory.EulerSystems.KugaSatoProject

end
