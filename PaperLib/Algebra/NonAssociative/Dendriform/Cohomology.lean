module

public import PaperLib.RingTheory.RotaBaxter.Dendriform
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.LinearAlgebra.Multilinear.Basic
public import TauCeti.Algebra.Homology.ModuleCat.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import TauCeti.Algebra.BigOperators.AlternatingSum
import TauCeti.Data.Fin.Tuple.Basic

/-!
# Dendriform Bimodules and Das's Dendriform Cohomology

This module defines Loday's dendriform bimodules over a dendriform `R`-algebra `B` and constructs
Das's dendriform cochain complex and cohomology `R`-modules `H^n_{\mathrm{Dend}}(B, N)` with
coefficients in a dendriform bimodule `N`:

1. **Dendriform bimodules (`DendriformBimodule`)**:
   an `R`-module `N` equipped with four `R`-bilinear operations `lPrec`, `lSucc`, `rPrec`, `rSucc`
   satisfying the nine Loday dendriform bimodule axioms, together with the regular bimodule
   `DendriformBimodule.self R B` and the zero bimodule `DendriformBimodule.zero R B N`.
2. **Simplicial cofaces and cosimplicial identities**:
   cochains `DendriformCochain R B N n`, Das's coface operators `dendriformCoface R B N i`, and
   the cosimplicial identities `dendriformCoface_dendriformCoface`.
3. **Dendriform coboundary, cochain complex, and cohomology**:
   the alternating coboundary `dendriformCoboundary R B N n`, the square-zero theorem
   `dendriformCoboundary_comp_dendriformCoboundary`, explicit low-degree formulas
   (`dendriformCoboundary_zero`, `dendriformCoboundary_one_apply`,
   `dendriformCoboundary_two_apply`), the categorical complex `dendriformCochainComplex R B N`,
   and cohomology `dendriformCohomology R B N n` with `dendriformCohomology.mk`,
   `dendriformCohomology.mk_surjective`, and `dendriformCohomology.mk_eq_zero_iff`.
4. **Concrete example**:
   a two-dimensional non-abelian dendriform algebra over `R × R` with nontrivial first cohomology.

## Main declarations

- `DendriformModule.precLM`, `DendriformModule.succLM`: bilinear multiplication maps of a
  dendriform `R`-algebra.
- `DendriformBimodule`, `DendriformBimodule.self`, `DendriformBimodule.zero`: Loday dendriform
  bimodules, the regular bimodule, and the zero bimodule.
- `DendriformCochain`, `dendriformCoface`, `dendriformCoface_dendriformCoface`: dendriform
  cochains, simplicial cofaces, and cosimplicial identities.
- `dendriformCoboundary`, `dendriformCoboundary_comp_dendriformCoboundary`,
  `dendriformCoboundary_zero`, `dendriformCoboundary_one_apply`, `dendriformCoboundary_two_apply`,
  `dendriformCoboundary_succ_apply`: coboundary operator, square-zero law, and low-degree formulas.
- `dendriformCochainComplex`, `dendriformCocycles`, `dendriformCoboundaries`,
  `dendriformCohomology`, `dendriformCohomology.mk`, `dendriformCohomology.mk_surjective`,
  `dendriformCohomology.mk_eq_zero_iff`: dendriform cochain complex and cohomology API.
-/

public section

open CategoryTheory

universe u v w

/-! ### Bilinear dendriform multiplications and Loday dendriform bimodules -/

namespace DendriformModule

variable (R : Type u) (B : Type v) [CommRing R] [DendriformRing B] [DendriformModule R B]

/-- Left dendriform multiplication `x ≺ y` as an `R`-bilinear map. -/
@[expose]
def precLM : B →ₗ[R] B →ₗ[R] B :=
  LinearMap.mk₂ R DendriformRing.prec
    DendriformRing.add_prec DendriformModule.smul_prec
    DendriformRing.prec_add DendriformModule.prec_smul

/-- Evaluation of `DendriformModule.precLM` is `DendriformRing.prec`. -/
@[simp, grind =]
theorem precLM_apply (x y : B) : precLM R B x y = DendriformRing.prec x y := rfl

/-- Right dendriform multiplication `x ≻ y` as an `R`-bilinear map. -/
@[expose]
def succLM : B →ₗ[R] B →ₗ[R] B :=
  LinearMap.mk₂ R DendriformRing.succ
    DendriformRing.add_succ DendriformModule.smul_succ
    DendriformRing.succ_add DendriformModule.succ_smul

/-- Evaluation of `DendriformModule.succLM` is `DendriformRing.succ`. -/
@[simp, grind =]
theorem succLM_apply (x y : B) : succLM R B x y = DendriformRing.succ x y := rfl

end DendriformModule

/-- A dendriform bimodule over a dendriform `R`-algebra `B` is an `R`-module `N` equipped with
four `R`-bilinear operations `lPrec`, `lSucc`, `rPrec`, and `rSucc` satisfying the nine Loday
dendriform bimodule identities obtained by placing one module element in each slot of the three
dendriform axioms. -/
@[ext]
class DendriformBimodule (R : Type u) (B : Type v) (N : Type w)
    [CommRing R] [DendriformRing B] [DendriformModule R B]
    [AddCommGroup N] [Module R N] where
  /-- Left-preceding `R`-bilinear action `x ≺ n` of `B` on `N`. -/
  lPrec : B →ₗ[R] N →ₗ[R] N
  /-- Left-succeeding `R`-bilinear action `x ≻ n` of `B` on `N`. -/
  lSucc : B →ₗ[R] N →ₗ[R] N
  /-- Right-preceding `R`-bilinear action `n ≺ x` of `B` on `N`. -/
  rPrec : N →ₗ[R] B →ₗ[R] N
  /-- Right-succeeding `R`-bilinear action `n ≻ x` of `B` on `N`. -/
  rSucc : N →ₗ[R] B →ₗ[R] N
  /-- First dendriform axiom (slot 1): `(n ≺ x) ≺ y = n ≺ (x ≺ y + x ≻ y)`. -/
  rPrec_rPrec (x y : B) (n : N) :
    rPrec (rPrec n x) y = rPrec n (DendriformRing.prec x y + DendriformRing.succ x y)
  /-- First dendriform axiom (slot 2): `(x ≺ n) ≺ y = x ≺ (n ≺ y + n ≻ y)`. -/
  rPrec_lPrec (x y : B) (n : N) :
    rPrec (lPrec x n) y = lPrec x (rPrec n y + rSucc n y)
  /-- First dendriform axiom (slot 3): `(x ≺ y) ≺ n = x ≺ (y ≺ n + y ≻ n)`. -/
  lPrec_prec (x y : B) (n : N) :
    lPrec (DendriformRing.prec x y) n = lPrec x (lPrec y n + lSucc y n)
  /-- Second dendriform axiom (slot 1): `(n ≻ x) ≺ y = n ≻ (x ≺ y)`. -/
  rPrec_rSucc (x y : B) (n : N) : rPrec (rSucc n x) y = rSucc n (DendriformRing.prec x y)
  /-- Second dendriform axiom (slot 2): `(x ≻ n) ≺ y = x ≻ (n ≺ y)`. -/
  rPrec_lSucc (x y : B) (n : N) : rPrec (lSucc x n) y = lSucc x (rPrec n y)
  /-- Second dendriform axiom (slot 3): `(x ≻ y) ≺ n = x ≻ (y ≺ n)`. -/
  lPrec_succ (x y : B) (n : N) : lPrec (DendriformRing.succ x y) n = lSucc x (lPrec y n)
  /-- Third dendriform axiom (slot 1): `(n ≺ x + n ≻ x) ≻ y = n ≻ (x ≻ y)`. -/
  rSucc_add_rPrec (x y : B) (n : N) :
    rSucc (rPrec n x + rSucc n x) y = rSucc n (DendriformRing.succ x y)
  /-- Third dendriform axiom (slot 2): `(x ≺ n + x ≻ n) ≻ y = x ≻ (n ≻ y)`. -/
  rSucc_add_lPrec (x y : B) (n : N) :
    rSucc (lPrec x n + lSucc x n) y = lSucc x (rSucc n y)
  /-- Third dendriform axiom (slot 3): `(x ≺ y + x ≻ y) ≻ n = x ≻ (y ≻ n)`. -/
  lSucc_add_prec (x y : B) (n : N) :
    lSucc (DendriformRing.prec x y + DendriformRing.succ x y) n = lSucc x (lSucc y n)

namespace DendriformBimodule

section Basic

variable (R : Type u) (B : Type v) (N : Type w)
variable [CommRing R] [DendriformRing B] [DendriformModule R B] [AddCommGroup N] [Module R N]

/-- Every dendriform `R`-algebra `B` is a dendriform bimodule over itself via its regular
operations `prec` and `succ`. -/
instance self : DendriformBimodule R B B where
  lPrec := DendriformModule.precLM R B
  lSucc := DendriformModule.succLM R B
  rPrec := DendriformModule.precLM R B
  rSucc := DendriformModule.succLM R B
  rPrec_rPrec x y n := DendriformRing.prec_prec n x y
  rPrec_lPrec x y n := DendriformRing.prec_prec x n y
  lPrec_prec x y n := DendriformRing.prec_prec x y n
  rPrec_rSucc x y n := DendriformRing.succ_prec n x y
  rPrec_lSucc x y n := DendriformRing.succ_prec x n y
  lPrec_succ x y n := DendriformRing.succ_prec x y n
  rSucc_add_rPrec x y n := DendriformRing.add_succ_eq_succ_succ n x y
  rSucc_add_lPrec x y n := DendriformRing.add_succ_eq_succ_succ x n y
  lSucc_add_prec x y n := DendriformRing.add_succ_eq_succ_succ x y n

/-- Left-preceding action of `DendriformBimodule.self R B` is `DendriformRing.prec`. -/
@[simp, grind =]
theorem self_lPrec (x y : B) : (self R B).lPrec x y = DendriformRing.prec x y := rfl

/-- Left-succeeding action of `DendriformBimodule.self R B` is `DendriformRing.succ`. -/
@[simp, grind =]
theorem self_lSucc (x y : B) : (self R B).lSucc x y = DendriformRing.succ x y := rfl

/-- Right-preceding action of `DendriformBimodule.self R B` is `DendriformRing.prec`. -/
@[simp, grind =]
theorem self_rPrec (x y : B) : (self R B).rPrec x y = DendriformRing.prec x y := rfl

/-- Right-succeeding action of `DendriformBimodule.self R B` is `DendriformRing.succ`. -/
@[simp, grind =]
theorem self_rSucc (x y : B) : (self R B).rSucc x y = DendriformRing.succ x y := rfl

/-- The trivial dendriform bimodule structure on `N` with all four actions equal to `0`. -/
@[expose, instance_reducible]
def zero : DendriformBimodule R B N :=
  { lPrec := 0, lSucc := 0, rPrec := 0, rSucc := 0, rPrec_rPrec := fun _ _ _ ↦ by simp,
    rPrec_lPrec := fun _ _ _ ↦ by simp, lPrec_prec := fun _ _ _ ↦ by simp,
    rPrec_rSucc := fun _ _ _ ↦ by simp, rPrec_lSucc := fun _ _ _ ↦ by simp,
    lPrec_succ := fun _ _ _ ↦ by simp, rSucc_add_rPrec := fun _ _ _ ↦ by simp,
    rSucc_add_lPrec := fun _ _ _ ↦ by simp, lSucc_add_prec := fun _ _ _ ↦ by simp }

/-- Left-preceding action of `DendriformBimodule.zero R B N` is `0`. -/
@[simp] theorem zero_lPrec : (zero R B N).lPrec = 0 := rfl

/-- Left-succeeding action of `DendriformBimodule.zero R B N` is `0`. -/
@[simp] theorem zero_lSucc : (zero R B N).lSucc = 0 := rfl

/-- Right-preceding action of `DendriformBimodule.zero R B N` is `0`. -/
@[simp] theorem zero_rPrec : (zero R B N).rPrec = 0 := rfl

/-- Right-succeeding action of `DendriformBimodule.zero R B N` is `0`. -/
@[simp] theorem zero_rSucc : (zero R B N).rSucc = 0 := rfl

/-- `DendriformBimodule R B N` is inhabited by `DendriformBimodule.zero R B N`. -/
instance instInhabited : Inhabited (DendriformBimodule R B N) := ⟨zero R B N⟩
end Basic

end DendriformBimodule

/-! ### Dendriform cochains and simplicial coface operators -/

/-- Degree-`n` dendriform cochains of `B` with coefficients in `N`: maps from `Fin n` (modeling
the `n`-element index set `C_n`, empty in degree `0`) to `n`-multilinear maps `B^n → N`. -/
abbrev DendriformCochain (R : Type u) (B : Type v) (N : Type w)
    [CommRing R] [AddCommMonoid B] [Module R B] [AddCommMonoid N] [Module R N] (n : ℕ) :
    Type (max v w) :=
  Fin n → MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ B) N

section MultilinearHelpers

private lemma contractNth_update_lt {B : Type v} {n : ℕ} (j : Fin (n + 1)) (op : B → B → B)
    (a : Fin (n + 2) → B) (p : Fin (n + 2)) (hp : p.val < j.val) (x : B) :
    Fin.contractNth j.castSucc op (Function.update a p x) =
      Function.update (Fin.contractNth j.castSucc op a) ⟨p.val, by omega⟩ x := by
  funext k; have _hk := k.isLt; have _hj := j.isLt; have _hp' := p.isLt
  simp only [Fin.contractNth, Function.update_apply, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> first | rfl | omega

private lemma contractNth_update_eq {B : Type v} {n : ℕ} (j : Fin (n + 1)) (op : B → B → B)
    (a : Fin (n + 2) → B) (x : B) :
    Fin.contractNth j.castSucc op (Function.update a j.castSucc x) =
      Function.update (Fin.contractNth j.castSucc op a) j (op x (a j.succ)) := by
  funext k; rw [Function.update_apply]
  rcases lt_trichotomy k.val j.val with hk | hk | hk
  · rw [ite_eq_right (Fin.ne_of_lt hk), Fin.contractNth_apply_of_lt _ _ _ k hk,
      Fin.contractNth_apply_of_lt _ _ _ k hk, Function.update_of_ne (by simp [Fin.ext_iff]; omega)]
  · obtain rfl : k = j := Fin.ext hk
    rw [ite_eq_left rfl, Fin.contractNth_apply_of_eq _ _ _ k rfl, Function.update_self,
      Function.update_of_ne (by simp [Fin.ext_iff])]
  · rw [ite_eq_right (Fin.ne_of_gt hk), Fin.contractNth_apply_of_gt _ _ _ k hk,
      Fin.contractNth_apply_of_gt _ _ _ k hk,
      Function.update_of_ne (by simp [Fin.ext_iff, Fin.val_succ]; omega)]

private lemma contractNth_update_succ {B : Type v} {n : ℕ} (j : Fin (n + 1)) (op : B → B → B)
    (a : Fin (n + 2) → B) (x : B) :
    Fin.contractNth j.castSucc op (Function.update a j.succ x) =
      Function.update (Fin.contractNth j.castSucc op a) j (op (a j.castSucc) x) := by
  funext k; rw [Function.update_apply]
  rcases lt_trichotomy k.val j.val with hk | hk | hk
  · rw [ite_eq_right (Fin.ne_of_lt hk), Fin.contractNth_apply_of_lt _ _ _ k hk,
      Fin.contractNth_apply_of_lt _ _ _ k hk,
      Function.update_of_ne (by simp [Fin.ext_iff, Fin.val_castSucc]; omega)]
  · obtain rfl : k = j := Fin.ext hk
    rw [ite_eq_left rfl, Fin.contractNth_apply_of_eq _ _ _ k rfl,
      Function.update_of_ne (by simp [Fin.ext_iff]), Function.update_self]
  · rw [ite_eq_right (Fin.ne_of_gt hk), Fin.contractNth_apply_of_gt _ _ _ k hk,
      Fin.contractNth_apply_of_gt _ _ _ k hk, Function.update_of_ne (by simp [Fin.ext_iff]; omega)]

private lemma contractNth_update_gt {B : Type v} {n : ℕ} (j : Fin (n + 1)) (op : B → B → B)
    (a : Fin (n + 2) → B) (p : Fin (n + 2)) (hp : j.val + 1 < p.val) (x : B) :
    Fin.contractNth j.castSucc op (Function.update a p x) =
      Function.update (Fin.contractNth j.castSucc op a) ⟨p.val - 1, by omega⟩ x := by
  funext k; have _hk := k.isLt; have _hj := j.isLt; have _hp' := p.isLt
  simp only [Fin.contractNth, Function.update_apply, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> first | rfl | omega

variable {R : Type u} {B : Type v} {N : Type w}
variable [CommRing R] [AddCommGroup B] [Module R B] [AddCommGroup N] [Module R N]

private def leftActMultilinear {n : ℕ} (act : B →ₗ[R] N →ₗ[R] N)
    (φ : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ B) N) :
    MultilinearMap (RingHom.id R) (fun _ : Fin (n + 2) ↦ B) N where
  toFun a := act (a 0) (φ (Fin.tail a))
  map_update_add' a p x y := by
    obtain rfl : ‹DecidableEq (Fin (n + 2))› = instDecidableEqFin _ := Subsingleton.elim _ _
    cases p using Fin.cases with
    | zero => simp [Fin.tail_update_zero, map_add]
    | succ q =>
      simp only [Fin.tail_update_succ, Function.update_of_ne (Fin.succ_ne_zero q).symm,
        φ.map_update_add, map_add]
  map_update_smul' a p c x := by
    obtain rfl : ‹DecidableEq (Fin (n + 2))› = instDecidableEqFin _ := Subsingleton.elim _ _
    cases p using Fin.cases with
    | zero => simp [Fin.tail_update_zero, map_smul]
    | succ q =>
      simp only [Fin.tail_update_succ, Function.update_of_ne (Fin.succ_ne_zero q).symm,
        φ.map_update_smul, map_smul]

private def rightActMultilinear {n : ℕ} (act : N →ₗ[R] B →ₗ[R] N)
    (φ : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ B) N) :
    MultilinearMap (RingHom.id R) (fun _ : Fin (n + 2) ↦ B) N where
  toFun a := act (φ (Fin.init a)) (a (Fin.last (n + 1)))
  map_update_add' a p x y := by
    obtain rfl : ‹DecidableEq (Fin (n + 2))› = instDecidableEqFin _ := Subsingleton.elim _ _
    cases p using Fin.lastCases with
    | last => simp [Fin.init_update_last, map_add]
    | cast q =>
      simp only [Fin.init_update_castSucc,
        Function.update_of_ne (Fin.ne_of_gt (Fin.castSucc_lt_last q)),
        φ.map_update_add, map_add, LinearMap.add_apply]
  map_update_smul' a p c x := by
    obtain rfl : ‹DecidableEq (Fin (n + 2))› = instDecidableEqFin _ := Subsingleton.elim _ _
    cases p using Fin.lastCases with
    | last => simp [Fin.init_update_last, map_smul]
    | cast q =>
      simp only [Fin.init_update_castSucc,
        Function.update_of_ne (Fin.ne_of_gt (Fin.castSucc_lt_last q)),
        φ.map_update_smul, map_smul, LinearMap.smul_apply]

private def contractMultilinear {n : ℕ} (op : B →ₗ[R] B →ₗ[R] B) (j : Fin (n + 1))
    (φ : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ B) N) :
    MultilinearMap (RingHom.id R) (fun _ : Fin (n + 2) ↦ B) N where
  toFun a := φ (Fin.contractNth j.castSucc (fun x y ↦ op x y) a)
  map_update_add' a p x y := by
    obtain rfl : ‹DecidableEq (Fin (n + 2))› = instDecidableEqFin _ := Subsingleton.elim _ _
    rcases lt_trichotomy p.val j.val with hpj | hpj | hpj
    · simp only [contractNth_update_lt j _ a p hpj, φ.map_update_add]
    · obtain rfl : p = j.castSucc := Fin.ext hpj
      simp only [contractNth_update_eq, map_add, LinearMap.add_apply, φ.map_update_add]
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hpj) with hpj' | hpj'
      · obtain rfl : p = j.succ := Fin.ext hpj'.symm
        simp only [contractNth_update_succ, map_add, φ.map_update_add]
      · simp only [contractNth_update_gt j _ a p hpj', φ.map_update_add]
  map_update_smul' a p c x := by
    obtain rfl : ‹DecidableEq (Fin (n + 2))› = instDecidableEqFin _ := Subsingleton.elim _ _
    rcases lt_trichotomy p.val j.val with hpj | hpj | hpj
    · simp only [contractNth_update_lt j _ a p hpj, φ.map_update_smul]
    · obtain rfl : p = j.castSucc := Fin.ext hpj
      simp only [contractNth_update_eq, map_smul, LinearMap.smul_apply, φ.map_update_smul]
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hpj) with hpj' | hpj'
      · obtain rfl : p = j.succ := Fin.ext hpj'.symm
        simp only [contractNth_update_succ, map_smul, φ.map_update_smul]
      · simp only [contractNth_update_gt j _ a p hpj', φ.map_update_smul]

end MultilinearHelpers

section Coface

private def cofaceZero (R : Type u) (B : Type v) (N : Type w) [CommRing R] [DendriformRing B]
    [DendriformModule R B] [AddCommGroup N] [Module R N] [DendriformBimodule R B N] (m : ℕ) :
    DendriformCochain R B N (m + 1) →ₗ[R] DendriformCochain R B N (m + 2) where
  toFun f r := Fin.cases
    (∑ k : Fin (m + 1), leftActMultilinear DendriformBimodule.lPrec (f k))
    (fun k ↦ leftActMultilinear DendriformBimodule.lSucc (f k)) r
  map_add' f g := by
    ext r a; cases r using Fin.cases <;> simp [leftActMultilinear, map_add, Finset.sum_add_distrib]
  map_smul' c f := by
    ext r a; cases r using Fin.cases <;> simp [leftActMultilinear, map_smul, Finset.smul_sum]

private def cofaceLast (R : Type u) (B : Type v) (N : Type w) [CommRing R] [DendriformRing B]
    [DendriformModule R B] [AddCommGroup N] [Module R N] [DendriformBimodule R B N] (m : ℕ) :
    DendriformCochain R B N (m + 1) →ₗ[R] DendriformCochain R B N (m + 2) where
  toFun f r := Fin.lastCases
    (∑ k : Fin (m + 1), rightActMultilinear DendriformBimodule.rSucc (f k))
    (fun k ↦ rightActMultilinear DendriformBimodule.rPrec (f k)) r
  map_add' f g := by
    ext r a; cases r using Fin.lastCases <;>
      simp [rightActMultilinear, map_add, Finset.sum_add_distrib]
  map_smul' c f := by
    ext r a; cases r using Fin.lastCases <;> simp [rightActMultilinear, map_smul, Finset.smul_sum]

private def cofaceInner (R : Type u) (B : Type v) (N : Type w) [CommRing R] [DendriformRing B]
    [DendriformModule R B] [AddCommGroup N] [Module R N] (m : ℕ) (j : Fin (m + 1)) :
    DendriformCochain R B N (m + 1) →ₗ[R] DendriformCochain R B N (m + 2) where
  toFun f r :=
    if _ : r.val < j.val then
      contractMultilinear (DendriformModule.precLM R B + DendriformModule.succLM R B) j
        (f ⟨r.val, by omega⟩)
    else if _ : r.val = j.val then
      contractMultilinear (DendriformModule.precLM R B) j (f j)
    else if _ : r.val = j.val + 1 then
      contractMultilinear (DendriformModule.succLM R B) j (f j)
    else
      contractMultilinear (DendriformModule.precLM R B + DendriformModule.succLM R B) j
        (f ⟨r.val - 1, by omega⟩)
  map_add' f g := by
    ext r a; dsimp only [Pi.add_apply]
    split_ifs <;> simp only [contractMultilinear, MultilinearMap.coe_mk, add_apply]
  map_smul' c f := by
    ext r a; dsimp only [Pi.smul_apply, RingHom.id_apply]
    split_ifs <;> simp only [contractMultilinear, MultilinearMap.coe_mk, smul_apply]

private def dendriformCofaceSucc (R : Type u) (B : Type v) (N : Type w) [CommRing R]
    [DendriformRing B] [DendriformModule R B] [AddCommGroup N] [Module R N]
    [DendriformBimodule R B N] (m : ℕ) (i : Fin (m + 3)) :
    DendriformCochain R B N (m + 1) →ₗ[R] DendriformCochain R B N (m + 2) :=
  Fin.cases (cofaceZero R B N m) (Fin.lastCases (cofaceLast R B N m) (cofaceInner R B N m)) i

/-- Das's simplicial coface operator `δ^n_i : DendriformCochain R B N n →ₗ[R]
DendriformCochain R B N (n + 1)` for `i : Fin (n + 2)`. In degree `0` it is `0`; in positive
degree `n = m + 1`, `i = 0` and `i = Fin.last (n + 1)` act via the left and right dendriform
bimodule operations, while interior indices `i = j.castSucc.succ` contract adjacent algebra
entries using `prec`, `succ`, or `prec + succ` according to the position of `r` relative to `j`. -/
def dendriformCoface (R : Type u) (B : Type v) (N : Type w)
    [CommRing R] [DendriformRing B] [DendriformModule R B]
    [AddCommGroup N] [Module R N] [DendriformBimodule R B N] :
    {n : ℕ} → Fin (n + 2) → DendriformCochain R B N n →ₗ[R] DendriformCochain R B N (n + 1)
  | 0, _ => 0
  | m + 1, i => dendriformCofaceSucc R B N m i

section CofaceEval

variable {R : Type u} {B : Type v} {N : Type w}
variable [CommRing R] [DendriformRing B] [DendriformModule R B]
variable [AddCommGroup N] [Module R N] [DendriformBimodule R B N]

/-- In degree `0`, every dendriform coface map is `0`. -/
@[simp]
theorem dendriformCoface_zero (i : Fin 2) :
    dendriformCoface R B N (n := 0) i = 0 := by simp [dendriformCoface]

/-- Evaluation of `dendriformCoface R B N 0` at `r = 0` in positive degree. -/
theorem dendriformCoface_succ_zero_zero {m : ℕ}
    (f : DendriformCochain R B N (m + 1)) (a : Fin (m + 2) → B) :
    dendriformCoface R B N 0 f 0 a =
      ∑ k : Fin (m + 1), DendriformBimodule.lPrec (R := R) (a 0) (f k (Fin.tail a)) := by
  simp [dendriformCoface, dendriformCofaceSucc, cofaceZero, leftActMultilinear]

/-- Evaluation of `dendriformCoface R B N 0` at `r = k.succ` in positive degree. -/
theorem dendriformCoface_succ_zero_succ {m : ℕ}
    (f : DendriformCochain R B N (m + 1)) (k : Fin (m + 1)) (a : Fin (m + 2) → B) :
    dendriformCoface R B N 0 f k.succ a =
      DendriformBimodule.lSucc (R := R) (a 0) (f k (Fin.tail a)) := by
  simp [dendriformCoface, dendriformCofaceSucc, cofaceZero, leftActMultilinear]

/-- Evaluation of `dendriformCoface R B N (Fin.last (m + 2))` at `r = k.castSucc` in positive
degree. -/
theorem dendriformCoface_succ_last_castSucc {m : ℕ}
    (f : DendriformCochain R B N (m + 1)) (k : Fin (m + 1)) (a : Fin (m + 2) → B) :
    dendriformCoface R B N (Fin.last (m + 2)) f k.castSucc a =
      DendriformBimodule.rPrec (R := R) (f k (Fin.init a)) (a (Fin.last (m + 1))) := by
  change dendriformCofaceSucc R B N m (Fin.last (m + 2)) f k.castSucc a = _
  rw [dendriformCofaceSucc, ← Fin.succ_last, Fin.cases_succ, Fin.lastCases_last]
  simp [cofaceLast, rightActMultilinear]

/-- Evaluation of `dendriformCoface R B N (Fin.last (m + 2))` at `r = Fin.last (m + 1)` in
positive degree. -/
theorem dendriformCoface_succ_last_last {m : ℕ}
    (f : DendriformCochain R B N (m + 1)) (a : Fin (m + 2) → B) :
    dendriformCoface R B N (Fin.last (m + 2)) f (Fin.last (m + 1)) a =
      ∑ k : Fin (m + 1),
        DendriformBimodule.rSucc (R := R) (f k (Fin.init a)) (a (Fin.last (m + 1))) := by
  change dendriformCofaceSucc R B N m (Fin.last (m + 2)) f (Fin.last (m + 1)) a = _
  rw [dendriformCofaceSucc, ← Fin.succ_last, Fin.cases_succ, Fin.lastCases_last]
  simp [cofaceLast, rightActMultilinear]

/-- Evaluation of `dendriformCoface R B N j.castSucc.succ` when `r.val < j.val`. -/
theorem dendriformCoface_succ_inner_of_lt {m : ℕ}
    (f : DendriformCochain R B N (m + 1)) (j : Fin (m + 1)) (r : Fin (m + 2))
    (hr : r.val < j.val) (a : Fin (m + 2) → B) :
    dendriformCoface R B N j.castSucc.succ f r a = f ⟨r.val, by omega⟩ (Fin.contractNth j.castSucc
      (fun x y ↦ DendriformRing.prec x y + DendriformRing.succ x y) a) := by
  change dendriformCofaceSucc R B N m j.castSucc.succ f r a = _
  rw [dendriformCofaceSucc, Fin.cases_succ, Fin.lastCases_castSucc]
  simp only [cofaceInner, LinearMap.coe_mk, AddHom.coe_mk, dite_eq_left hr,
    contractMultilinear, MultilinearMap.coe_mk, LinearMap.add_apply,
    DendriformModule.precLM_apply, DendriformModule.succLM_apply]

/-- Evaluation of `dendriformCoface R B N j.castSucc.succ` at `r = j.castSucc`. -/
theorem dendriformCoface_succ_inner_castSucc {m : ℕ}
    (f : DendriformCochain R B N (m + 1)) (j : Fin (m + 1)) (a : Fin (m + 2) → B) :
    dendriformCoface R B N j.castSucc.succ f j.castSucc a =
      f j (Fin.contractNth j.castSucc DendriformRing.prec a) := by
  change dendriformCofaceSucc R B N m j.castSucc.succ f j.castSucc a = _
  rw [dendriformCofaceSucc, Fin.cases_succ, Fin.lastCases_castSucc]
  simp only [cofaceInner, LinearMap.coe_mk, AddHom.coe_mk,
    dite_eq_right (by simp : ¬ (j.castSucc : Fin (m + 2)).val < j.val),
    dite_eq_left (Fin.val_castSucc j), contractMultilinear, MultilinearMap.coe_mk,
    DendriformModule.precLM_apply]

/-- Evaluation of `dendriformCoface R B N j.castSucc.succ` at `r = j.succ`. -/
theorem dendriformCoface_succ_inner_succ {m : ℕ}
    (f : DendriformCochain R B N (m + 1)) (j : Fin (m + 1)) (a : Fin (m + 2) → B) :
    dendriformCoface R B N j.castSucc.succ f j.succ a =
      f j (Fin.contractNth j.castSucc DendriformRing.succ a) := by
  change dendriformCofaceSucc R B N m j.castSucc.succ f j.succ a = _
  rw [dendriformCofaceSucc, Fin.cases_succ, Fin.lastCases_castSucc]
  simp only [cofaceInner, LinearMap.coe_mk, AddHom.coe_mk,
    dite_eq_right (by simp : ¬ (j.succ : Fin (m + 2)).val < j.val),
    dite_eq_right (by simp : (j.succ : Fin (m + 2)).val ≠ j.val),
    dite_eq_left (Fin.val_succ j), contractMultilinear, MultilinearMap.coe_mk,
    DendriformModule.succLM_apply]

/-- Evaluation of `dendriformCoface R B N j.castSucc.succ` when `j.val + 1 < r.val`. -/
theorem dendriformCoface_succ_inner_of_gt {m : ℕ}
    (f : DendriformCochain R B N (m + 1)) (j : Fin (m + 1)) (r : Fin (m + 2))
    (hr : j.val + 1 < r.val) (a : Fin (m + 2) → B) :
    dendriformCoface R B N j.castSucc.succ f r a = f ⟨r.val - 1, by omega⟩ (Fin.contractNth
      j.castSucc (fun x y ↦ DendriformRing.prec x y + DendriformRing.succ x y) a) := by
  change dendriformCofaceSucc R B N m j.castSucc.succ f r a = _
  rw [dendriformCofaceSucc, Fin.cases_succ, Fin.lastCases_castSucc]
  simp only [cofaceInner, LinearMap.coe_mk, AddHom.coe_mk,
    dite_eq_right (by omega : ¬ r.val < j.val), dite_eq_right (by omega : r.val ≠ j.val),
    dite_eq_right (by omega : r.val ≠ j.val + 1), contractMultilinear, MultilinearMap.coe_mk,
    LinearMap.add_apply, DendriformModule.precLM_apply, DendriformModule.succLM_apply]

end CofaceEval

end Coface

/-! ### Cosimplicial identities for dendriform cofaces -/

section Cosimplicial

private lemma cochain_linearMap_ext {R : Type u} {B : Type v} {N : Type w}
    [CommRing R] [AddCommMonoid B] [Module R B] [AddCommMonoid N] [Module R N]
    {p q : ℕ} {F G : DendriformCochain R B N p →ₗ[R] DendriformCochain R B N q}
    (h : ∀ f r a, F f r a = G f r a) : F = G :=
  LinearMap.ext fun f ↦ funext fun r ↦ MultilinearMap.ext (h f r)

private def cofaceIdx {p : ℕ} (j : Fin p) (r : Fin (p + 1)) : Fin p :=
  if _ : r.val < j.val then ⟨r.val, by omega⟩
  else if _ : r.val = j.val then j
  else if _ : r.val = j.val + 1 then j
  else ⟨r.val - 1, by omega⟩

private def cofaceOp (B : Type v) [DendriformRing B] {p : ℕ} (j : Fin p) (r : Fin (p + 1)) :
    B → B → B :=
  if r.val < j.val then fun x y ↦ DendriformRing.prec x y + DendriformRing.succ x y
  else if r.val = j.val then DendriformRing.prec
  else if r.val = j.val + 1 then DendriformRing.succ
  else fun x y ↦ DendriformRing.prec x y + DendriformRing.succ x y

private lemma cofaceIdx_of_lt {p : ℕ} (j : Fin p) (r : Fin (p + 1)) (hr : r.val < j.val) :
    cofaceIdx j r = ⟨r.val, by omega⟩ := dite_eq_left hr

private lemma cofaceIdx_of_eq {p : ℕ} (j : Fin p) (r : Fin (p + 1)) (hr : r.val = j.val) :
    cofaceIdx j r = j := by rw [cofaceIdx, dite_eq_right (by omega), dite_eq_left hr]

private lemma cofaceIdx_of_succ_eq {p : ℕ} (j : Fin p) (r : Fin (p + 1)) (hr : r.val = j.val + 1) :
    cofaceIdx j r = j := by
  rw [cofaceIdx, dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left hr]

private lemma cofaceIdx_of_gt {p : ℕ} (j : Fin p) (r : Fin (p + 1)) (hr : j.val + 1 < r.val) :
    cofaceIdx j r = ⟨r.val - 1, by omega⟩ := by
  rw [cofaceIdx, dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]

private lemma val_cofaceIdx {p : ℕ} (j : Fin p) (r : Fin (p + 1)) :
    (cofaceIdx j r).val =
      if r.val < j.val then r.val else if r.val ≤ j.val + 1 then j.val else r.val - 1 := by
  rcases lt_trichotomy r.val j.val with hr | hr | hr
  · rw [cofaceIdx_of_lt j r hr, ite_eq_left hr]
  · rw [cofaceIdx_of_eq j r hr, ite_eq_right (by omega), ite_eq_left (by omega)]
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hr) with hr1 | hr1
    · rw [cofaceIdx_of_succ_eq j r hr1.symm, ite_eq_right (by omega), ite_eq_left (by omega)]
    · rw [cofaceIdx_of_gt j r hr1, ite_eq_right (by omega), ite_eq_right (by omega)]

private lemma cofaceOp_of_lt (B : Type v) [DendriformRing B] {p : ℕ}
    (j : Fin p) (r : Fin (p + 1)) (hr : r.val < j.val) :
    cofaceOp B j r = fun x y ↦ DendriformRing.prec x y + DendriformRing.succ x y :=
  ite_eq_left hr

private lemma cofaceOp_of_eq (B : Type v) [DendriformRing B] {p : ℕ}
    (j : Fin p) (r : Fin (p + 1)) (hr : r.val = j.val) :
    cofaceOp B j r = DendriformRing.prec := by
  rw [cofaceOp, ite_eq_right (by omega), ite_eq_left hr]

private lemma cofaceOp_of_succ_eq (B : Type v) [DendriformRing B] {p : ℕ}
    (j : Fin p) (r : Fin (p + 1)) (hr : r.val = j.val + 1) :
    cofaceOp B j r = DendriformRing.succ := by
  rw [cofaceOp, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hr]

private lemma cofaceOp_of_gt (B : Type v) [DendriformRing B] {p : ℕ}
    (j : Fin p) (r : Fin (p + 1)) (hr : j.val + 1 < r.val) :
    cofaceOp B j r = fun x y ↦ DendriformRing.prec x y + DendriformRing.succ x y := by
  rw [cofaceOp, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

private lemma dendriformCoface_succ_inner_eq {R : Type u} {B : Type v} {N : Type w}
    [CommRing R] [DendriformRing B] [DendriformModule R B]
    [AddCommGroup N] [Module R N] [DendriformBimodule R B N]
    {m : ℕ} (f : DendriformCochain R B N (m + 1)) (j : Fin (m + 1)) (r : Fin (m + 2))
    (a : Fin (m + 2) → B) :
    dendriformCoface R B N j.castSucc.succ f r a =
      f (cofaceIdx j r) (Fin.contractNth j.castSucc (cofaceOp B j r) a) := by
  rcases lt_trichotomy r.val j.val with hr | hr | hr
  · rw [dendriformCoface_succ_inner_of_lt f j r hr a, cofaceIdx_of_lt j r hr,
      cofaceOp_of_lt B j r hr]
  · obtain rfl : r = j.castSucc := Fin.ext hr
    rw [dendriformCoface_succ_inner_castSucc f j a, cofaceIdx_of_eq j j.castSucc (by simp),
      cofaceOp_of_eq B j j.castSucc (by simp)]
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hr) with hr' | hr'
    · obtain rfl : r = j.succ := Fin.ext hr'.symm
      rw [dendriformCoface_succ_inner_succ f j a, cofaceIdx_of_succ_eq j j.succ (by simp),
        cofaceOp_of_succ_eq B j j.succ (by simp)]
    · rw [dendriformCoface_succ_inner_of_gt f j r hr' a, cofaceIdx_of_gt j r hr',
        cofaceOp_of_gt B j r hr']

private lemma cofaceIdx_succ_succ {p : ℕ} (j : Fin p) (u : Fin (p + 1)) :
    cofaceIdx j.succ u.succ = (cofaceIdx j u).succ := by
  ext; simp only [val_cofaceIdx, Fin.val_succ]; split_ifs <;> omega

private lemma cofaceOp_succ_succ (B : Type v) [DendriformRing B] {p : ℕ}
    (j : Fin p) (u : Fin (p + 1)) : cofaceOp B j.succ u.succ = cofaceOp B j u := by
  simp only [cofaceOp, Fin.val_succ, Nat.add_lt_add_iff_right, Nat.add_right_cancel_iff]

private lemma cofaceIdx_castSucc_castSucc {p : ℕ} (j : Fin p) (u : Fin (p + 1)) :
    cofaceIdx j.castSucc u.castSucc = (cofaceIdx j u).castSucc := by
  ext; simp only [val_cofaceIdx, Fin.val_castSucc]

private lemma cofaceOp_castSucc_castSucc (B : Type v) [DendriformRing B] {p : ℕ}
    (j : Fin p) (u : Fin (p + 1)) : cofaceOp B j.castSucc u.castSucc = cofaceOp B j u := by
  simp only [cofaceOp, Fin.val_castSucc]

private lemma sum_cofaceInner {R : Type u} {B : Type v} {N : Type w}
    [CommRing R] [DendriformRing B] [DendriformModule R B] [AddCommGroup N] [Module R N]
    {p : ℕ} (g : DendriformCochain R B N (p + 1)) (q : Fin (p + 1)) (b : Fin (p + 2) → B) :
    ∑ s : Fin (p + 2), g (cofaceIdx q s) (Fin.contractNth q.castSucc (cofaceOp B q s) b) =
      ∑ k : Fin (p + 1),
        g k (Fin.contractNth q.castSucc
          (fun x y ↦ DendriformRing.prec x y + DendriformRing.succ x y) b) := by
  let h : Fin (p + 2) → N := fun s ↦
    g (cofaceIdx q s) (Fin.contractNth q.castSucc (cofaceOp B q s) b)
  change ∑ s : Fin (p + 2), h s = _
  rw [Fin.sum_univ_succAbove h q.castSucc,
    ← Finset.add_sum_erase Finset.univ (fun k ↦ h (q.castSucc.succAbove k)) (Finset.mem_univ q)]
  have h_pair : h q.castSucc + h (q.castSucc.succAbove q) =
      g q (Fin.contractNth q.castSucc
        (fun x y ↦ DendriformRing.prec x y + DendriformRing.succ x y) b) := by
    dsimp only [h]
    rw [show q.castSucc.succAbove q = q.succ from Fin.ext (by simp),
      cofaceIdx_of_eq q q.castSucc (by simp), cofaceOp_of_eq B q q.castSucc (by simp),
      cofaceIdx_of_succ_eq q q.succ (by simp), cofaceOp_of_succ_eq B q q.succ (by simp),
      Fin.contractNth_castSucc_eq_update_removeNth_succ DendriformRing.prec q b,
      Fin.contractNth_castSucc_eq_update_removeNth_succ DendriformRing.succ q b,
      Fin.contractNth_castSucc_eq_update_removeNth_succ
        (fun x y ↦ DendriformRing.prec x y + DendriformRing.succ x y) q b,
      ← (g q).map_update_add]
  have h_rest : ∑ k ∈ Finset.univ.erase q, h (q.castSucc.succAbove k) =
      ∑ k ∈ Finset.univ.erase q, g k (Fin.contractNth q.castSucc
        (fun x y ↦ DendriformRing.prec x y + DendriformRing.succ x y) b) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne (Finset.ne_of_mem_erase hk)) with hlt | hgt
    · dsimp only [h]
      rw [Fin.succAbove_of_castSucc_lt q.castSucc k hlt,
        cofaceIdx_of_lt q k.castSucc (by simp; omega),
        cofaceOp_of_lt B q k.castSucc (by simp; omega)]; rfl
    · dsimp only [h]
      rw [Fin.succAbove_of_le_castSucc q.castSucc k (Nat.le_of_lt hgt),
        cofaceIdx_of_gt q k.succ (by simp; omega), cofaceOp_of_gt B q k.succ (by simp; omega),
        show (⟨(k.succ : Fin (p + 2)).val - 1, by omega⟩ : Fin (p + 1)) = k from Fin.ext (by simp)]
  rw [← add_assoc, h_pair, h_rest, Finset.add_sum_erase Finset.univ
    (fun k ↦ g k (Fin.contractNth q.castSucc
      (fun x y ↦ DendriformRing.prec x y + DendriformRing.succ x y) b)) (Finset.mem_univ q)]

private lemma contractNth_zero_apply_zero {B : Type v} {m : ℕ}
    (op : B → B → B) (a : Fin (m + 2) → B) :
    Fin.contractNth (0 : Fin (m + 1)).castSucc op a 0 = op (a 0) (a 1) := by
  rw [Fin.contractNth_apply_of_eq _ _ _ _ rfl]; rfl

private lemma coface_comp_coface_zero_zero {R : Type u} {B : Type v} {N : Type w}
    [CommRing R] [DendriformRing B] [DendriformModule R B]
    [AddCommGroup N] [Module R N] [DendriformBimodule R B N] (m : ℕ) :
    (dendriformCoface R B N (n := m + 2) (0 : Fin (m + 3)).succ).comp
        (dendriformCoface R B N (n := m + 1) 0) =
      (dendriformCoface R B N (n := m + 2) (0 : Fin (m + 3)).castSucc).comp
        (dendriformCoface R B N (n := m + 1) 0) := by
  refine cochain_linearMap_ext fun f r a ↦ ?_
  simp only [LinearMap.comp_apply]; rw [Fin.castSucc_zero]
  let a'' : Fin (m + 1) → B := fun k ↦ a k.succ.succ
  have ha0 : (Fin.tail a) 0 = a 1 := rfl
  have htail_a : Fin.tail (Fin.tail a) = a'' := rfl
  have h0s : (Fin.succ (0 : Fin (m + 3))) = (0 : Fin (m + 2)).castSucc.succ := rfl
  have h0c : (0 : Fin (m + 3)) = (0 : Fin (m + 2)).castSucc := rfl
  have hcoface0 : dendriformCoface R B N (n := m + 1) (0 : Fin (m + 2)).castSucc =
      dendriformCoface R B N (n := m + 1) 0 := rfl
  have htail_c (op : B → B → B) :
      Fin.tail (Fin.contractNth (0 : Fin (m + 2)).castSucc op a) = a'' := by
    funext k; exact Fin.contractNth_apply_of_gt _ _ _ _ (Fin.succ_pos k)
  cases r using Fin.cases with
  | zero =>
    rw [h0s, h0c, dendriformCoface_succ_inner_castSucc _ (0 : Fin (m + 2)) a, hcoface0,
      dendriformCoface_succ_zero_zero f, contractNth_zero_apply_zero, htail_c, ← h0c,
      dendriformCoface_succ_zero_zero _ a]
    conv_rhs => rw [Fin.sum_univ_succ]
    rw [dendriformCoface_succ_zero_zero f (Fin.tail a)]
    simp only [dendriformCoface_succ_zero_succ f _ (Fin.tail a), ha0, htail_a, map_sum]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [← map_add]; exact DendriformBimodule.lPrec_prec (R := R) (a 0) (a 1) (f k a'')
  | succ r' =>
    cases r' using Fin.cases with
    | zero =>
      rw [h0s, dendriformCoface_succ_inner_succ _ (0 : Fin (m + 2)) a,
        dendriformCoface_succ_zero_zero f, contractNth_zero_apply_zero, htail_c,
        dendriformCoface_succ_zero_succ _ (0 : Fin (m + 2)) a,
        dendriformCoface_succ_zero_zero f (Fin.tail a), ha0, htail_a, map_sum]
      exact Finset.sum_congr rfl fun k _ ↦ DendriformBimodule.lPrec_succ (a 0) (a 1) (f k a'')
    | succ k =>
      have hk_eq : (⟨k.succ.succ.val - 1, by omega⟩ : Fin (m + 2)) = k.succ := rfl
      rw [h0s, dendriformCoface_succ_inner_of_gt _ (0 : Fin (m + 2)) k.succ.succ (by simp) a,
        hk_eq, dendriformCoface_succ_zero_succ f k, contractNth_zero_apply_zero, htail_c,
        dendriformCoface_succ_zero_succ _ k.succ a,
        dendriformCoface_succ_zero_succ f k (Fin.tail a), ha0, htail_a]
      exact DendriformBimodule.lSucc_add_prec (a 0) (a 1) (f k a'')

private lemma coface_comp_coface_zero_inner {R : Type u} {B : Type v} {N : Type w}
    [CommRing R] [DendriformRing B] [DendriformModule R B]
    [AddCommGroup N] [Module R N] [DendriformBimodule R B N]
    (m : ℕ) (q : Fin (m + 1)) :
    (dendriformCoface R B N (n := m + 2) q.castSucc.succ.succ).comp
        (dendriformCoface R B N (n := m + 1) 0) =
      (dendriformCoface R B N (n := m + 2) (0 : Fin (m + 3)).castSucc).comp
        (dendriformCoface R B N (n := m + 1) q.castSucc.succ) := by
  refine cochain_linearMap_ext fun f r a ↦ ?_
  simp only [LinearMap.comp_apply]; rw [Fin.castSucc_zero, Fin.succ_castSucc q]
  have h0_apply (op : B → B → B) : Fin.contractNth q.succ.castSucc op a 0 = a 0 := by
    rw [Fin.contractNth_apply_of_lt _ _ _ _ (by simp)]; rfl
  have htail_apply (op : B → B → B) : Fin.tail (Fin.contractNth q.succ.castSucc op a) =
      Fin.contractNth q.castSucc op (Fin.tail a) := by
    rw [← Fin.succ_castSucc, Fin.tail_contractNth_succ]
  cases r using Fin.cases with
  | zero =>
    have h0q : (0 : Fin (m + 3)).val < q.succ.val := Fin.succ_pos q
    rw [dendriformCoface_succ_inner_eq _ q.succ 0 a,
      cofaceIdx_of_lt q.succ 0 h0q, cofaceOp_of_lt B q.succ 0 h0q,
      show (⟨(0 : Fin (m + 3)).val, by omega⟩ : Fin (m + 2)) = 0 from Fin.ext rfl,
      dendriformCoface_succ_zero_zero f, h0_apply, htail_apply, dendriformCoface_succ_zero_zero _ a]
    simp_rw [← Fin.succ_castSucc q, dendriformCoface_succ_inner_eq f q _ (Fin.tail a)]
    rw [← map_sum, ← map_sum]
    exact congrArg (DendriformBimodule.lPrec (R := R) (a 0)) (sum_cofaceInner f q (Fin.tail a)).symm
  | succ u =>
    rw [dendriformCoface_succ_inner_eq _ q.succ u.succ a,
      cofaceIdx_succ_succ q u, cofaceOp_succ_succ B q u,
      dendriformCoface_succ_zero_succ f (cofaceIdx q u), h0_apply, htail_apply,
      dendriformCoface_succ_zero_succ _ u a, ← Fin.succ_castSucc q,
      dendriformCoface_succ_inner_eq f q u (Fin.tail a)]

private lemma coface_comp_coface_zero_last {R : Type u} {B : Type v} {N : Type w}
    [CommRing R] [DendriformRing B] [DendriformModule R B]
    [AddCommGroup N] [Module R N] [DendriformBimodule R B N] (m : ℕ) :
    (dendriformCoface R B N (n := m + 2) (Fin.last (m + 2)).succ).comp
        (dendriformCoface R B N (n := m + 1) 0) =
      (dendriformCoface R B N (n := m + 2) (0 : Fin (m + 3)).castSucc).comp
        (dendriformCoface R B N (n := m + 1) (Fin.last (m + 2))) := by
  refine cochain_linearMap_ext fun f r a ↦ ?_
  simp only [LinearMap.comp_apply]; rw [Fin.succ_last, Fin.castSucc_zero]
  have ha0 : (Fin.init a) 0 = a 0 := rfl
  have halast : (Fin.tail a) (Fin.last (m + 1)) = a (Fin.last (m + 2)) :=
    congrArg a (Fin.succ_last (m + 1))
  have hmid : Fin.tail (Fin.init a) = Fin.init (Fin.tail a) := (Fin.tail_init_eq_init_tail a).symm
  cases r using Fin.lastCases with
  | last =>
    rw [dendriformCoface_succ_last_last _ a, Fin.sum_univ_succ,
      dendriformCoface_succ_zero_zero f (Fin.init a)]
    simp only [dendriformCoface_succ_zero_succ f _ (Fin.init a), ha0, map_sum, LinearMap.sum_apply]
    rw [← Fin.succ_last, dendriformCoface_succ_zero_succ _ (Fin.last (m + 1)) a, Fin.succ_last,
      dendriformCoface_succ_last_last f (Fin.tail a), halast, hmid, map_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [← LinearMap.add_apply, ← map_add]
      exact DendriformBimodule.rSucc_add_lPrec (a 0) (a (Fin.last (m + 2)))
        (f k (Fin.init (Fin.tail a)))
  | cast u =>
    cases u using Fin.cases with
    | zero =>
      have h0c : (0 : Fin (m + 3)) = (0 : Fin (m + 2)).castSucc := rfl
      rw [h0c, dendriformCoface_succ_last_castSucc _ (0 : Fin (m + 2)) a, ← h0c,
        dendriformCoface_succ_zero_zero _ a, Fin.sum_univ_castSucc,
        dendriformCoface_succ_last_last f (Fin.tail a)]
      simp only [dendriformCoface_succ_last_castSucc f _ (Fin.tail a), halast, map_sum]
      rw [dendriformCoface_succ_zero_zero f (Fin.init a), ha0, hmid, map_sum,
        LinearMap.sum_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [← map_add]
        exact DendriformBimodule.rPrec_lPrec (a 0) (a (Fin.last (m + 2)))
          (f k (Fin.init (Fin.tail a)))
    | succ k =>
      rw [dendriformCoface_succ_last_castSucc _ k.succ a,
        dendriformCoface_succ_zero_succ f k (Fin.init a), ha0, ← Fin.succ_castSucc k,
        dendriformCoface_succ_zero_succ _ k.castSucc a,
        dendriformCoface_succ_last_castSucc f k (Fin.tail a), halast, hmid]
      exact DendriformBimodule.rPrec_lSucc (a 0) (a (Fin.last (m + 2)))
        (f k (Fin.init (Fin.tail a)))

private lemma coface_comp_coface_last_last {R : Type u} {B : Type v} {N : Type w}
    [CommRing R] [DendriformRing B] [DendriformModule R B]
    [AddCommGroup N] [Module R N] [DendriformBimodule R B N] (m : ℕ) :
    (dendriformCoface R B N (n := m + 2) (Fin.last (m + 2)).succ).comp
        (dendriformCoface R B N (n := m + 1) (Fin.last (m + 2))) =
      (dendriformCoface R B N (n := m + 2) (Fin.last (m + 2)).castSucc).comp
        (dendriformCoface R B N (n := m + 1) (Fin.last (m + 2))) := by
  refine cochain_linearMap_ext fun f r a ↦ ?_
  simp only [LinearMap.comp_apply]
  rw [Fin.succ_last, show (Fin.last (m + 2) : Fin (m + 3)).castSucc =
    (Fin.last (m + 1)).castSucc.succ from Fin.ext (by simp)]
  let a'' : Fin (m + 1) → B := fun k ↦ a k.castSucc.castSucc
  have halast : (Fin.init a) (Fin.last (m + 1)) = a (Fin.last (m + 1)).castSucc := rfl
  have hinit_a : Fin.init (Fin.init a) = a'' := rfl
  have hinit_c (op : B → B → B) : Fin.init (Fin.contractNth (Fin.last (m + 1)).castSucc op a) =
      a'' := Fin.init_contractNth_castSucc_last op a
  have hlast_c (op : B → B → B) :
      Fin.contractNth (Fin.last (m + 1)).castSucc op a (Fin.last (m + 1)) =
        op (a (Fin.last (m + 1)).castSucc) (a (Fin.last (m + 2))) :=
    Fin.contractNth_castSucc_last_apply_last op a
  cases r using Fin.lastCases with
  | last =>
    rw [dendriformCoface_succ_last_last _ a, Fin.sum_univ_castSucc,
      dendriformCoface_succ_last_last f (Fin.init a)]
    simp only [dendriformCoface_succ_last_castSucc f _ (Fin.init a), halast, hinit_a,
      map_sum, LinearMap.sum_apply]
    rw [← Fin.succ_last (m + 1), dendriformCoface_succ_inner_succ _ (Fin.last (m + 1)) a,
      Fin.succ_last (m + 1), dendriformCoface_succ_last_last f, hinit_c, hlast_c,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [← LinearMap.add_apply, ← map_add]
      exact DendriformBimodule.rSucc_add_rPrec
        (a (Fin.last (m + 1)).castSucc) (a (Fin.last (m + 2))) (f k a'')
  | cast u =>
    cases u using Fin.lastCases with
    | last =>
      rw [dendriformCoface_succ_last_castSucc _ (Fin.last (m + 1)) a,
        dendriformCoface_succ_last_last f (Fin.init a), halast, hinit_a, map_sum,
        LinearMap.sum_apply, dendriformCoface_succ_inner_castSucc _ (Fin.last (m + 1)) a,
        dendriformCoface_succ_last_last f, hinit_c, hlast_c]
      exact Finset.sum_congr rfl fun k _ ↦ DendriformBimodule.rPrec_rSucc
        (a (Fin.last (m + 1)).castSucc) (a (Fin.last (m + 2))) (f k a'')
    | cast k =>
      have hk := k.isLt
      have hlt : (k.castSucc.castSucc : Fin (m + 3)).val <
          (Fin.last (m + 1) : Fin (m + 2)).val := by simp [hk]
      rw [dendriformCoface_succ_last_castSucc _ k.castSucc a,
        dendriformCoface_succ_last_castSucc f k (Fin.init a), halast, hinit_a,
        dendriformCoface_succ_inner_of_lt _ (Fin.last (m + 1)) k.castSucc.castSucc hlt a,
        show (⟨(k.castSucc.castSucc : Fin (m + 3)).val, by omega⟩ : Fin (m + 2)) =
          k.castSucc from Fin.ext rfl,
        dendriformCoface_succ_last_castSucc f k, hinit_c, hlast_c]
      exact DendriformBimodule.rPrec_rPrec
        (a (Fin.last (m + 1)).castSucc) (a (Fin.last (m + 2))) (f k a'')

private lemma coface_comp_coface_inner_last {R : Type u} {B : Type v} {N : Type w}
    [CommRing R] [DendriformRing B] [DendriformModule R B]
    [AddCommGroup N] [Module R N] [DendriformBimodule R B N] (m : ℕ) (p : Fin (m + 1)) :
    (dendriformCoface R B N (n := m + 2) (Fin.last (m + 2)).succ).comp
        (dendriformCoface R B N (n := m + 1) p.castSucc.succ) =
      (dendriformCoface R B N (n := m + 2) p.castSucc.succ.castSucc).comp
        (dendriformCoface R B N (n := m + 1) (Fin.last (m + 2))) := by
  refine cochain_linearMap_ext fun f r a ↦ ?_
  simp only [LinearMap.comp_apply]
  rw [Fin.succ_last,
    show (p.castSucc.succ.castSucc : Fin (m + 4)) = p.castSucc.castSucc.succ from rfl]
  have hlast_apply (op : B → B → B) :
      Fin.contractNth p.castSucc.castSucc op a (Fin.last (m + 1)) = a (Fin.last (m + 2)) :=
    Fin.contractNth_castSucc_castSucc_apply_last op p a
  have hinit_apply (op : B → B → B) : Fin.init (Fin.contractNth p.castSucc.castSucc op a) =
      Fin.contractNth p.castSucc op (Fin.init a) := Fin.init_contractNth_castSucc op p.castSucc a
  cases r using Fin.lastCases with
  | last =>
    rw [dendriformCoface_succ_last_last _ a]
    simp_rw [dendriformCoface_succ_inner_eq f p _ (Fin.init a)]
    rw [← LinearMap.sum_apply, ← map_sum, sum_cofaceInner f p (Fin.init a), map_sum,
      LinearMap.sum_apply, dendriformCoface_succ_inner_eq _ p.castSucc (Fin.last (m + 2)) a,
      cofaceIdx_of_gt p.castSucc (Fin.last (m + 2)) (by simp; omega),
      cofaceOp_of_gt B p.castSucc (Fin.last (m + 2)) (by simp; omega),
      show (⟨(Fin.last (m + 2) : Fin (m + 3)).val - 1, by omega⟩ : Fin (m + 2)) =
        Fin.last (m + 1) from Fin.ext (by simp),
      dendriformCoface_succ_last_last f, hinit_apply, hlast_apply]
  | cast u =>
    rw [dendriformCoface_succ_last_castSucc _ u a,
      dendriformCoface_succ_inner_eq f p u (Fin.init a),
      dendriformCoface_succ_inner_eq _ p.castSucc u.castSucc a, cofaceIdx_castSucc_castSucc p u,
      cofaceOp_castSucc_castSucc B p u, dendriformCoface_succ_last_castSucc f (cofaceIdx p u),
      hinit_apply, hlast_apply]

private lemma contractNth_contractNth_of_lt {α : Type*} {n : ℕ} {p q : Fin (n + 1)}
    (hpq : p < q) (op₁ op₂ : α → α → α) (a : Fin (n + 3) → α) :
    Fin.contractNth p.castSucc op₁ (Fin.contractNth q.succ.castSucc op₂ a) =
      Fin.contractNth q.castSucc op₂ (Fin.contractNth p.castSucc.castSucc op₁ a) := by
  funext k
  rcases lt_trichotomy k.val p.val with hkp | hkp | hkp
  · rw [Fin.contractNth_apply_of_lt _ _ _ k hkp,
      Fin.contractNth_apply_of_lt _ _ _ k (by simp; omega),
      Fin.contractNth_apply_of_lt _ _ _ k.castSucc (by simp; omega),
      Fin.contractNth_apply_of_lt _ _ _ k.castSucc (by simp; omega)]
  · obtain rfl : k = p := Fin.ext hkp
    rw [Fin.contractNth_apply_of_eq _ _ _ k rfl,
      Fin.contractNth_apply_of_lt _ _ _ k.castSucc (by simp; omega),
      Fin.contractNth_apply_of_lt _ _ _ k.succ (by simp; omega),
      Fin.contractNth_apply_of_lt _ _ _ k (by simp; omega),
      Fin.contractNth_apply_of_eq _ _ _ k.castSucc rfl]; rfl
  · rcases lt_trichotomy k.val q.val with hkq | hkq | hkq
    · rw [Fin.contractNth_apply_of_gt _ _ _ k hkp, Fin.contractNth_apply_of_lt _ _ _ k hkq,
        Fin.contractNth_apply_of_lt _ _ _ k.succ (by simp; omega),
        Fin.contractNth_apply_of_gt _ _ _ k.castSucc (by simp; omega)]; rfl
    · obtain rfl : k = q := Fin.ext hkq
      rw [Fin.contractNth_apply_of_gt _ _ _ k hkp, Fin.contractNth_apply_of_eq _ _ _ k.succ rfl,
        Fin.contractNth_apply_of_eq _ _ _ k rfl,
        Fin.contractNth_apply_of_gt _ _ _ k.castSucc (by simp; omega),
        Fin.contractNth_apply_of_gt _ _ _ k.succ (by simp; omega)]; rfl
    · rw [Fin.contractNth_apply_of_gt _ _ _ k hkp, Fin.contractNth_apply_of_gt _ _ _ k hkq,
        Fin.contractNth_apply_of_gt _ _ _ k.succ (by simp; omega),
        Fin.contractNth_apply_of_gt _ _ _ k.succ (by simp; omega)]

private lemma cofaceIdx_comm_of_lt {n : ℕ} {p q : Fin (n + 1)} (hpq : p < q) (r : Fin (n + 3)) :
    cofaceIdx p (cofaceIdx q.succ r) = cofaceIdx q (cofaceIdx p.castSucc r) := by
  ext; simp only [val_cofaceIdx, Fin.val_castSucc, Fin.val_succ]; split_ifs <;> omega

private lemma cofaceOp_left_of_lt (B : Type v) [DendriformRing B] {n : ℕ}
    {p q : Fin (n + 1)} (hpq : p < q) (r : Fin (n + 3)) :
    cofaceOp B p (cofaceIdx q.succ r) = cofaceOp B p.castSucc r := by
  simp only [cofaceOp, val_cofaceIdx, Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> first | rfl | omega

private lemma cofaceOp_right_of_lt (B : Type v) [DendriformRing B] {n : ℕ}
    {p q : Fin (n + 1)} (hpq : p < q) (r : Fin (n + 3)) :
    cofaceOp B q (cofaceIdx p.castSucc r) = cofaceOp B q.succ r := by
  simp only [cofaceOp, val_cofaceIdx, Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> first | rfl | omega

private lemma cofaceIdx_self_eq {n : ℕ} (p : Fin (n + 1)) (r : Fin (n + 3)) :
    cofaceIdx p (cofaceIdx p.succ r) = cofaceIdx p (cofaceIdx p.castSucc r) := by
  ext; simp only [val_cofaceIdx, Fin.val_castSucc, Fin.val_succ]; split_ifs <;> omega

private lemma dendriform_total_assoc {B : Type v} [DendriformRing B] (x y z : B) :
    DendriformRing.prec x (DendriformRing.prec y z + DendriformRing.succ y z) +
        DendriformRing.succ x (DendriformRing.prec y z + DendriformRing.succ y z) =
      DendriformRing.prec (DendriformRing.prec x y + DendriformRing.succ x y) z +
        DendriformRing.succ (DendriformRing.prec x y + DendriformRing.succ x y) z := by
  rw [DendriformRing.add_prec, DendriformRing.prec_prec, DendriformRing.succ_prec,
    DendriformRing.add_succ_eq_succ_succ, DendriformRing.succ_add]
  abel

private lemma contractNth_self_eq (B : Type v) [DendriformRing B] {n : ℕ}
    (p : Fin (n + 1)) (r : Fin (n + 3)) (a : Fin (n + 3) → B) :
    Fin.contractNth p.castSucc (cofaceOp B p (cofaceIdx p.succ r))
        (Fin.contractNth p.succ.castSucc (cofaceOp B p.succ r) a) =
      Fin.contractNth p.castSucc (cofaceOp B p (cofaceIdx p.castSucc r))
        (Fin.contractNth p.castSucc.castSucc (cofaceOp B p.castSucc r) a) := by
  funext k
  rcases lt_trichotomy k.val p.val with hkp | hkp | hkp
  · rw [Fin.contractNth_apply_of_lt _ _ _ k hkp,
      Fin.contractNth_apply_of_lt _ _ _ k.castSucc (by simp; omega),
      Fin.contractNth_apply_of_lt _ _ _ k hkp,
      Fin.contractNth_apply_of_lt _ _ _ k.castSucc (by simp; omega)]
  · obtain rfl : k = p := Fin.ext hkp
    rw [Fin.contractNth_apply_of_eq _ _ _ k rfl, Fin.contractNth_apply_of_eq _ _ _ k rfl,
      Fin.contractNth_apply_of_lt _ _ _ k.castSucc (by simp),
      Fin.contractNth_apply_of_eq _ _ _ k.succ rfl,
      Fin.contractNth_apply_of_eq _ _ _ k.castSucc rfl,
      Fin.contractNth_apply_of_gt _ _ _ k.succ (by simp)]
    set x := a k.castSucc.castSucc; set y := a k.castSucc.succ; set z := a k.succ.succ
    have hy : a k.succ.castSucc = y := congrArg a (Fin.succ_castSucc k)
    set idxL := cofaceIdx k.succ r; set idxR := cofaceIdx k.castSucc r
    rcases lt_trichotomy r.val k.val with hr | hr | hr
    · let rLt : Fin (n + 2) := ⟨r.val, by omega⟩
      rw [show idxL = rLt from cofaceIdx_of_lt k.succ r (by simp; omega),
        show idxR = rLt from cofaceIdx_of_lt k.castSucc r hr,
        cofaceOp_of_lt B k.succ r (by simp; omega), cofaceOp_of_lt B k rLt hr,
        cofaceOp_of_lt B k.castSucc r hr, hy]; exact dendriform_total_assoc x y z
    · let rLt : Fin (n + 2) := ⟨r.val, by omega⟩
      rw [show idxL = rLt from cofaceIdx_of_lt k.succ r (by simp; omega),
        show idxR = k.castSucc from cofaceIdx_of_eq k.castSucc r hr,
        cofaceOp_of_lt B k.succ r (by simp; omega), cofaceOp_of_eq B k rLt hr,
        cofaceOp_of_eq B k.castSucc r hr, cofaceOp_of_eq B k k.castSucc (Fin.val_castSucc k), hy]
      exact (DendriformRing.prec_prec x y z).symm
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hr) with hr1 | hr1
      · rw [show idxL = k.succ from cofaceIdx_of_eq k.succ r (by simp; omega),
          show idxR = k.castSucc from cofaceIdx_of_succ_eq k.castSucc r (by simp; omega),
          cofaceOp_of_eq B k.succ r (by simp; omega), cofaceOp_of_succ_eq B k k.succ (by simp),
          cofaceOp_of_succ_eq B k.castSucc r (by simp; omega),
          cofaceOp_of_eq B k k.castSucc (Fin.val_castSucc k), hy]
        exact (DendriformRing.succ_prec x y z).symm
      · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hr1) with hr2 | hr2
        · let rGt : Fin (n + 2) := ⟨r.val - 1, by omega⟩
          rw [show idxL = k.succ from cofaceIdx_of_succ_eq k.succ r (by simp; omega),
            show idxR = rGt from cofaceIdx_of_gt k.castSucc r (by simp; omega),
            cofaceOp_of_succ_eq B k.succ r (by simp; omega),
            cofaceOp_of_succ_eq B k k.succ (by simp),
            cofaceOp_of_gt B k.castSucc r (by simp; omega),
            cofaceOp_of_succ_eq B k rGt (by simp [rGt]; omega), hy]
          exact (DendriformRing.add_succ_eq_succ_succ x y z).symm
        · let rGt : Fin (n + 2) := ⟨r.val - 1, by omega⟩
          rw [show idxL = rGt from cofaceIdx_of_gt k.succ r (by simp; omega),
            show idxR = rGt from cofaceIdx_of_gt k.castSucc r (by simp; omega),
            cofaceOp_of_gt B k.succ r (by simp; omega),
            cofaceOp_of_gt B k rGt (by simp [rGt]; omega),
            cofaceOp_of_gt B k.castSucc r (by simp; omega), hy]; exact dendriform_total_assoc x y z
  · rw [Fin.contractNth_apply_of_gt _ _ _ k hkp,
      Fin.contractNth_apply_of_gt _ _ _ k.succ (by simp; omega),
      Fin.contractNth_apply_of_gt _ _ _ k hkp,
      Fin.contractNth_apply_of_gt _ _ _ k.succ (by simp; omega)]

private lemma coface_comp_coface_inner_inner {R : Type u} {B : Type v} {N : Type w}
    [CommRing R] [DendriformRing B] [DendriformModule R B]
    [AddCommGroup N] [Module R N] [DendriformBimodule R B N]
    (m : ℕ) {p q : Fin (m + 1)} (hpq : p ≤ q) :
    (dendriformCoface R B N (n := m + 2) q.castSucc.succ.succ).comp
        (dendriformCoface R B N (n := m + 1) p.castSucc.succ) =
      (dendriformCoface R B N (n := m + 2) p.castSucc.succ.castSucc).comp
        (dendriformCoface R B N (n := m + 1) q.castSucc.succ) := by
  refine cochain_linearMap_ext fun f r a ↦ ?_
  simp only [LinearMap.comp_apply]
  rw [show (q.castSucc.succ.succ : Fin (m + 4)) = q.succ.castSucc.succ from rfl,
    show (p.castSucc.succ.castSucc : Fin (m + 4)) = p.castSucc.castSucc.succ from rfl,
    dendriformCoface_succ_inner_eq _ q.succ r a,
    dendriformCoface_succ_inner_eq f p (cofaceIdx q.succ r),
    dendriformCoface_succ_inner_eq _ p.castSucc r a,
    dendriformCoface_succ_inner_eq f q (cofaceIdx p.castSucc r)]
  rcases eq_or_lt_of_le hpq with rfl | hlt
  · rw [cofaceIdx_self_eq p r, contractNth_self_eq B p r a]
  · rw [cofaceIdx_comm_of_lt hlt r, cofaceOp_left_of_lt B hlt r, cofaceOp_right_of_lt B hlt r,
      contractNth_contractNth_of_lt hlt]

/-- Cosimplicial identities for Das's dendriform cofaces: for all `i ≤ j` in `Fin (n + 2)`,
`δ^{n+1}_{j+1} ∘ δ^n_i = δ^{n+1}_i ∘ δ^n_j`. -/
theorem dendriformCoface_dendriformCoface {R : Type u} {B : Type v} {N : Type w}
    [CommRing R] [DendriformRing B] [DendriformModule R B]
    [AddCommGroup N] [Module R N] [DendriformBimodule R B N]
    {n : ℕ} {i j : Fin (n + 2)} (hij : i ≤ j) :
    (dendriformCoface R B N j.succ).comp (dendriformCoface R B N i) =
      (dendriformCoface R B N i.castSucc).comp (dendriformCoface R B N j) := by
  cases n with
  | zero => refine LinearMap.ext fun f ↦ ?_; simp
  | succ m =>
    cases j using Fin.cases with
    | zero => obtain rfl : i = 0 := le_zero_iff.mp hij; exact coface_comp_coface_zero_zero m
    | succ j' =>
      cases j' using Fin.lastCases with
      | last =>
        rw [Fin.succ_last]
        cases i using Fin.cases with
        | zero => exact coface_comp_coface_zero_last m
        | succ i' =>
          cases i' using Fin.lastCases with
          | last => rw [Fin.succ_last]; exact coface_comp_coface_last_last m
          | cast p => exact coface_comp_coface_inner_last m p
      | cast q =>
        cases i using Fin.cases with
        | zero => exact coface_comp_coface_zero_inner m q
        | succ i' =>
          cases i' using Fin.lastCases with
          | last =>
            exfalso
            have hle : (Fin.last (m + 1)).succ.val ≤ q.castSucc.succ.val := hij
            simp only [Fin.val_succ, Fin.val_last, Fin.val_castSucc] at hle; omega
          | cast p =>
            exact coface_comp_coface_inner_inner m
              (by rw [Fin.le_def] at hij ⊢; simpa [Fin.val_succ, Fin.val_castSucc] using hij)

end Cosimplicial

/-! ### Dendriform coboundary, cochain complex, and cohomology -/

section Coboundary

private lemma tail_fin2 {B : Type v} (a : Fin 2 → B) :
    Fin.tail a = fun _ : Fin 1 ↦ a 1 := by funext k; fin_cases k; rfl

private lemma init_fin2 {B : Type v} (a : Fin 2 → B) :
    Fin.init a = fun _ : Fin 1 ↦ a 0 := by funext k; fin_cases k; rfl

private lemma contractNth_fin2 {B : Type v} (op : B → B → B) (a : Fin 2 → B) :
    Fin.contractNth (0 : Fin 1).castSucc op a = fun _ : Fin 1 ↦ op (a 0) (a 1) := by
  funext k; fin_cases k; rfl

private lemma tail_fin3 {B : Type v} (a : Fin 3 → B) :
    Fin.tail a = ![a 1, a 2] := by funext k; fin_cases k <;> rfl

private lemma init_fin3 {B : Type v} (a : Fin 3 → B) :
    Fin.init a = ![a 0, a 1] := by funext k; fin_cases k <;> rfl

private lemma contractNth_zero_fin3 {B : Type v} (op : B → B → B) (a : Fin 3 → B) :
    Fin.contractNth (0 : Fin 2).castSucc op a = ![op (a 0) (a 1), a 2] := by
  funext k; fin_cases k <;> rfl

private lemma contractNth_one_fin3 {B : Type v} (op : B → B → B) (a : Fin 3 → B) :
    Fin.contractNth (1 : Fin 2).castSucc op a = ![a 0, op (a 1) (a 2)] := by
  funext k; fin_cases k <;> rfl

/-- Das's dendriform coboundary operator
`δ^n : DendriformCochain R B N n →ₗ[R] DendriformCochain R B N (n + 1)`, defined as the
alternating sum `∑ i : Fin (n + 2), (-1)^i • dendriformCoface R B N i`. -/
def dendriformCoboundary (R : Type u) (B : Type v) (N : Type w)
    [CommRing R] [DendriformRing B] [DendriformModule R B]
    [AddCommGroup N] [Module R N] [DendriformBimodule R B N] (n : ℕ) :
    DendriformCochain R B N n →ₗ[R] DendriformCochain R B N (n + 1) :=
  ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • dendriformCoface R B N i

variable {R : Type u} {B : Type v} {N : Type w}
variable [CommRing R] [DendriformRing B] [DendriformModule R B]
variable [AddCommGroup N] [Module R N]

/-- Pointwise evaluation of `dendriformCoboundary` as an alternating sum of cofaces. -/
@[simp]
theorem dendriformCoboundary_apply [DendriformBimodule R B N] {n : ℕ}
    (f : DendriformCochain R B N n) (r : Fin (n + 1)) (a : Fin (n + 1) → B) :
    dendriformCoboundary R B N n f r a =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • dendriformCoface R B N i f r a := by
  simp [dendriformCoboundary]

/-- In degree `0`, the dendriform coboundary vanishes identically. -/
@[simp] theorem dendriformCoboundary_zero [DendriformBimodule R B N] :
    dendriformCoboundary R B N 0 = 0 := by simp [dendriformCoboundary]

/-- Pointwise vanishing of the degree-`0` dendriform coboundary. -/
theorem dendriformCoboundary_zero_apply [DendriformBimodule R B N]
    (f : DendriformCochain R B N 0) : dendriformCoboundary R B N 0 f = 0 := by simp

/-- The dendriform coboundary satisfies `δ^{n+1} (δ^n f) = 0` in all degrees `n : ℕ`. -/
@[simp]
theorem dendriformCoboundary_dendriformCoboundary [DendriformBimodule R B N]
    (n : ℕ) (f : DendriformCochain R B N n) :
    dendriformCoboundary R B N (n + 1) (dendriformCoboundary R B N n f) = 0 := by
  have hsum : dendriformCoboundary R B N (n + 1) (dendriformCoboundary R B N n f) =
      ∑ i : Fin (n + 3), (-1 : ℤ) ^ i.val • ∑ j : Fin (n + 2), (-1 : ℤ) ^ j.val •
        dendriformCoface R B N i (dendriformCoface R B N j f) := by
    simp only [dendriformCoboundary, LinearMap.sum_apply, LinearMap.smul_apply, map_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [map_zsmul, smul_comm]
  rw [hsum]
  exact TauCeti.sum_neg_one_pow_smul_sum_neg_one_pow_smul_eq_zero
    (fun i j ↦ dendriformCoface R B N i (dendriformCoface R B N j f))
    fun i j hij ↦ DFunLike.congr_fun (dendriformCoface_dendriformCoface hij) f

/-- Operator form of the square-zero identity
`(dendriformCoboundary R B N (n + 1)).comp (dendriformCoboundary R B N n) = 0`. -/
@[simp]
theorem dendriformCoboundary_comp_dendriformCoboundary [DendriformBimodule R B N] (n : ℕ) :
    (dendriformCoboundary R B N (n + 1)).comp (dendriformCoboundary R B N n) = 0 :=
  LinearMap.ext (dendriformCoboundary_dendriformCoboundary n)

/-- General evaluation formula for `dendriformCoboundary` in positive degree `n + 1`, separating
the outer cofaces `i = 0` and `i = Fin.last (n + 2)` from the interior contraction cofaces. -/
theorem dendriformCoboundary_succ_apply [DendriformBimodule R B N] (n : ℕ)
    (f : DendriformCochain R B N (n + 1)) (r : Fin (n + 2)) (a : Fin (n + 2) → B) :
    dendriformCoboundary R B N (n + 1) f r a =
      dendriformCoface R B N 0 f r a +
        (∑ j : Fin (n + 1), (-1 : ℤ) ^ (j.val + 1) •
          dendriformCoface R B N j.castSucc.succ f r a) +
        (-1 : ℤ) ^ (n + 2) • dendriformCoface R B N (Fin.last (n + 2)) f r a := by
  rw [dendriformCoboundary_apply, Fin.sum_univ_castSucc, Fin.sum_univ_succ]
  simp only [Fin.castSucc_zero, Fin.val_zero, pow_zero, one_smul, Fin.succ_castSucc,
    Fin.val_castSucc, Fin.val_succ, Fin.val_last]

private lemma coface_zero_succ_at [DendriformBimodule R B N] {m : ℕ}
    (f : DendriformCochain R B N (m + 1)) (k : Fin (m + 1)) (r : Fin (m + 2))
    (hr : r.val = k.val + 1) (a : Fin (m + 2) → B) :
    dendriformCoface R B N 0 f r a =
      DendriformBimodule.lSucc (R := R) (a 0) (f k (Fin.tail a)) := by
  obtain rfl : r = k.succ := Fin.ext hr; exact dendriformCoface_succ_zero_succ f k a

private lemma coface_last_castSucc_at [DendriformBimodule R B N] {m : ℕ}
    (f : DendriformCochain R B N (m + 1)) (k : Fin (m + 1)) (r : Fin (m + 2))
    (hr : r.val = k.val) (a : Fin (m + 2) → B) :
    dendriformCoface R B N (Fin.last (m + 2)) f r a =
      DendriformBimodule.rPrec (R := R) (f k (Fin.init a)) (a (Fin.last (m + 1))) := by
  obtain rfl : r = k.castSucc := Fin.ext hr; exact dendriformCoface_succ_last_castSucc f k a

private lemma coface_last_last_at [DendriformBimodule R B N] {m : ℕ}
    (f : DendriformCochain R B N (m + 1)) (r : Fin (m + 2)) (hr : r.val = m + 1)
    (a : Fin (m + 2) → B) :
    dendriformCoface R B N (Fin.last (m + 2)) f r a =
      ∑ k : Fin (m + 1),
        DendriformBimodule.rSucc (R := R) (f k (Fin.init a)) (a (Fin.last (m + 1))) := by
  obtain rfl : r = Fin.last (m + 1) := Fin.ext hr; exact dendriformCoface_succ_last_last f a

private lemma coface_inner_castSucc_at [DendriformBimodule R B N] {m : ℕ}
    (f : DendriformCochain R B N (m + 1)) (j : Fin (m + 1)) (r : Fin (m + 2))
    (hr : r.val = j.val) (a : Fin (m + 2) → B) :
    dendriformCoface R B N j.castSucc.succ f r a =
      f j (Fin.contractNth j.castSucc DendriformRing.prec a) := by
  obtain rfl : r = j.castSucc := Fin.ext hr; exact dendriformCoface_succ_inner_castSucc f j a

private lemma coface_inner_succ_at [DendriformBimodule R B N] {m : ℕ}
    (f : DendriformCochain R B N (m + 1)) (j : Fin (m + 1)) (r : Fin (m + 2))
    (hr : r.val = j.val + 1) (a : Fin (m + 2) → B) :
    dendriformCoface R B N j.castSucc.succ f r a =
      f j (Fin.contractNth j.castSucc DendriformRing.succ a) := by
  obtain rfl : r = j.succ := Fin.ext hr; exact dendriformCoface_succ_inner_succ f j a

/-- Explicit degree-`1` dendriform coboundary formula at `r = 0`:
`(δ¹ f)_0(a₀, a₁) = a₀ ≺ f₀(a₁) - f₀(a₀ ≺ a₁) + f₀(a₀) ≺ a₁`. -/
theorem dendriformCoboundary_one_zero_apply [DendriformBimodule R B N]
    (f : DendriformCochain R B N 1) (a : Fin 2 → B) :
    dendriformCoboundary R B N 1 f 0 a =
      DendriformBimodule.lPrec (R := R) (a 0) (f 0 (fun _ ↦ a 1)) -
        f 0 (fun _ ↦ DendriformRing.prec (a 0) (a 1)) +
        DendriformBimodule.rPrec (R := R) (f 0 (fun _ ↦ a 0)) (a 1) := by
  rw [dendriformCoboundary_succ_apply, Fin.sum_univ_one, dendriformCoface_succ_zero_zero f a,
    Fin.sum_univ_one, tail_fin2, coface_inner_castSucc_at f 0 0 rfl a, contractNth_fin2,
    coface_last_castSucc_at f 0 0 rfl a, init_fin2]
  simp [sub_eq_add_neg]

/-- Explicit degree-`1` dendriform coboundary formula at `r = 1`:
`(δ¹ f)_1(a₀, a₁) = a₀ ≻ f₀(a₁) - f₀(a₀ ≻ a₁) + f₀(a₀) ≻ a₁`. -/
theorem dendriformCoboundary_one_one_apply [DendriformBimodule R B N]
    (f : DendriformCochain R B N 1) (a : Fin 2 → B) :
    dendriformCoboundary R B N 1 f 1 a =
      DendriformBimodule.lSucc (R := R) (a 0) (f 0 (fun _ ↦ a 1)) -
        f 0 (fun _ ↦ DendriformRing.succ (a 0) (a 1)) +
        DendriformBimodule.rSucc (R := R) (f 0 (fun _ ↦ a 0)) (a 1) := by
  rw [dendriformCoboundary_succ_apply, Fin.sum_univ_one, coface_zero_succ_at f 0 1 rfl a,
    tail_fin2, coface_inner_succ_at f 0 1 rfl a, contractNth_fin2,
    coface_last_last_at f 1 rfl a, Fin.sum_univ_one, init_fin2]
  simp [sub_eq_add_neg]

/-- Explicit degree-`1` dendriform coboundary formula for both components `r : Fin 2`. -/
theorem dendriformCoboundary_one_apply [DendriformBimodule R B N]
    (f : DendriformCochain R B N 1) (r : Fin 2) (a : Fin 2 → B) :
    dendriformCoboundary R B N 1 f r a =
      ![DendriformBimodule.lPrec (R := R) (a 0) (f 0 (fun _ ↦ a 1)) -
          f 0 (fun _ ↦ DendriformRing.prec (a 0) (a 1)) +
          DendriformBimodule.rPrec (R := R) (f 0 (fun _ ↦ a 0)) (a 1),
        DendriformBimodule.lSucc (R := R) (a 0) (f 0 (fun _ ↦ a 1)) -
          f 0 (fun _ ↦ DendriformRing.succ (a 0) (a 1)) +
          DendriformBimodule.rSucc (R := R) (f 0 (fun _ ↦ a 0)) (a 1)] r := by
  fin_cases r
  · exact dendriformCoboundary_one_zero_apply f a
  · exact dendriformCoboundary_one_one_apply f a

/-- Explicit degree-`2` dendriform coboundary formula at `r = 0`. -/
theorem dendriformCoboundary_two_zero_apply [DendriformBimodule R B N]
    (f : DendriformCochain R B N 2) (a : Fin 3 → B) :
    dendriformCoboundary R B N 2 f 0 a =
      DendriformBimodule.lPrec (R := R) (a 0) (f 0 ![a 1, a 2] + f 1 ![a 1, a 2]) -
        f 0 ![DendriformRing.prec (a 0) (a 1), a 2] +
        f 0 ![a 0, DendriformRing.prec (a 1) (a 2) + DendriformRing.succ (a 1) (a 2)] -
        DendriformBimodule.rPrec (R := R) (f 0 ![a 0, a 1]) (a 2) := by
  rw [dendriformCoboundary_succ_apply, Fin.sum_univ_two, dendriformCoface_succ_zero_zero f a,
    Fin.sum_univ_two, tail_fin3, map_add, coface_inner_castSucc_at f 0 0 rfl a,
    contractNth_zero_fin3, dendriformCoface_succ_inner_of_lt f 1 0 (by simp) a,
    contractNth_one_fin3, coface_last_castSucc_at f 0 0 rfl a, init_fin3]
  simp only [Fin.val_zero, Fin.val_one, zero_add, pow_one, Nat.reduceAdd, even_two,
    Even.neg_one_pow, neg_one_zsmul, one_smul]
  rw [show (Fin.last 2 : Fin 3) = 2 from rfl, show (⟨0, by omega⟩ : Fin 2) = 0 from rfl,
    show (-1 : ℤ) ^ 3 = -1 from rfl, neg_one_zsmul]
  abel

/-- Explicit degree-`2` dendriform coboundary formula at `r = 1`. -/
theorem dendriformCoboundary_two_one_apply [DendriformBimodule R B N]
    (f : DendriformCochain R B N 2) (a : Fin 3 → B) :
    dendriformCoboundary R B N 2 f 1 a =
      DendriformBimodule.lSucc (R := R) (a 0) (f 0 ![a 1, a 2]) -
        f 0 ![DendriformRing.succ (a 0) (a 1), a 2] +
        f 1 ![a 0, DendriformRing.prec (a 1) (a 2)] -
        DendriformBimodule.rPrec (R := R) (f 1 ![a 0, a 1]) (a 2) := by
  rw [dendriformCoboundary_succ_apply, Fin.sum_univ_two, coface_zero_succ_at f 0 1 rfl a,
    tail_fin3, coface_inner_succ_at f 0 1 rfl a, contractNth_zero_fin3,
    coface_inner_castSucc_at f 1 1 rfl a, contractNth_one_fin3,
    coface_last_castSucc_at f 1 1 rfl a, init_fin3]
  simp only [Fin.val_zero, Fin.val_one, zero_add, pow_one, Nat.reduceAdd, even_two,
    Even.neg_one_pow, neg_one_zsmul, one_smul]
  rw [show (Fin.last 2 : Fin 3) = 2 from rfl]
  abel

/-- Explicit degree-`2` dendriform coboundary formula at `r = 2`. -/
theorem dendriformCoboundary_two_two_apply [DendriformBimodule R B N]
    (f : DendriformCochain R B N 2) (a : Fin 3 → B) :
    dendriformCoboundary R B N 2 f 2 a =
      DendriformBimodule.lSucc (R := R) (a 0) (f 1 ![a 1, a 2]) -
        f 1 ![DendriformRing.prec (a 0) (a 1) + DendriformRing.succ (a 0) (a 1), a 2] +
        f 1 ![a 0, DendriformRing.succ (a 1) (a 2)] -
        DendriformBimodule.rSucc (R := R) (f 0 ![a 0, a 1] + f 1 ![a 0, a 1]) (a 2) := by
  rw [dendriformCoboundary_succ_apply, Fin.sum_univ_two, coface_zero_succ_at f 1 2 rfl a,
    tail_fin3, dendriformCoface_succ_inner_of_gt f 0 2 (by simp) a, contractNth_zero_fin3,
    coface_inner_succ_at f 1 2 rfl a, contractNth_one_fin3, coface_last_last_at f 2 rfl a,
    Fin.sum_univ_two, init_fin3, map_add, LinearMap.add_apply]
  simp only [Fin.val_zero, Fin.val_one, zero_add, pow_one, Nat.reduceAdd, even_two,
    Even.neg_one_pow, neg_one_zsmul, one_smul]
  rw [show (Fin.last 2 : Fin 3) = 2 from rfl,
    show (⟨(2 : Fin 3).val - 1, by omega⟩ : Fin 2) = 1 from rfl]
  abel

/-- Explicit degree-`2` dendriform coboundary formula across all three components `r : Fin 3`. -/
theorem dendriformCoboundary_two_apply [DendriformBimodule R B N]
    (f : DendriformCochain R B N 2) (r : Fin 3) (a : Fin 3 → B) :
    dendriformCoboundary R B N 2 f r a =
      ![DendriformBimodule.lPrec (R := R) (a 0) (f 0 ![a 1, a 2] + f 1 ![a 1, a 2]) -
          f 0 ![DendriformRing.prec (a 0) (a 1), a 2] +
          f 0 ![a 0, DendriformRing.prec (a 1) (a 2) + DendriformRing.succ (a 1) (a 2)] -
          DendriformBimodule.rPrec (R := R) (f 0 ![a 0, a 1]) (a 2),
        DendriformBimodule.lSucc (R := R) (a 0) (f 0 ![a 1, a 2]) -
          f 0 ![DendriformRing.succ (a 0) (a 1), a 2] +
          f 1 ![a 0, DendriformRing.prec (a 1) (a 2)] -
          DendriformBimodule.rPrec (R := R) (f 1 ![a 0, a 1]) (a 2),
        DendriformBimodule.lSucc (R := R) (a 0) (f 1 ![a 1, a 2]) -
          f 1 ![DendriformRing.prec (a 0) (a 1) + DendriformRing.succ (a 0) (a 1), a 2] +
          f 1 ![a 0, DendriformRing.succ (a 1) (a 2)] -
          DendriformBimodule.rSucc (R := R) (f 0 ![a 0, a 1] + f 1 ![a 0, a 1]) (a 2)] r := by
  fin_cases r
  exacts [dendriformCoboundary_two_zero_apply f a, dendriformCoboundary_two_one_apply f a,
    dendriformCoboundary_two_two_apply f a]

end Coboundary

/-! ### Dendriform cochain complex, cocycles, coboundaries, and cohomology -/

noncomputable section Cohomology

/-- The dendriform `n`-cocycles: the `n`-cochains killed by `dendriformCoboundary R B N n`. -/
def dendriformCocycles (R : Type u) (B : Type v) (N : Type w) [CommRing R] [DendriformRing B]
    [DendriformModule R B] [AddCommGroup N] [Module R N] [DendriformBimodule R B N] (n : ℕ) :
    Submodule R (DendriformCochain R B N n) :=
  LinearMap.ker (dendriformCoboundary R B N n)

/-- A dendriform cochain is a cocycle if and only if its dendriform coboundary vanishes. -/
@[simp, grind =]
theorem mem_dendriformCocycles_iff {R : Type u} {B : Type v} {N : Type w} [CommRing R]
    [DendriformRing B] [DendriformModule R B] [AddCommGroup N] [Module R N]
    [DendriformBimodule R B N] {n : ℕ} {f : DendriformCochain R B N n} :
    f ∈ dendriformCocycles R B N n ↔ dendriformCoboundary R B N n f = 0 := LinearMap.mem_ker

/-- Every degree-`0` dendriform cochain is a cocycle. -/
@[simp]
theorem dendriformCocycles_zero (R : Type u) (B : Type v) (N : Type w) [CommRing R]
    [DendriformRing B] [DendriformModule R B] [AddCommGroup N] [Module R N]
    [DendriformBimodule R B N] : dendriformCocycles R B N 0 = ⊤ := by simp [dendriformCocycles]

/-- The dendriform `n`-coboundaries: `⊥` in degree `0`, and the range of
`dendriformCoboundary R B N n` in degree `n + 1`. -/
@[expose]
def dendriformCoboundaries (R : Type u) (B : Type v) (N : Type w) [CommRing R] [DendriformRing B]
    [DendriformModule R B] [AddCommGroup N] [Module R N] [DendriformBimodule R B N] :
    (n : ℕ) → Submodule R (DendriformCochain R B N n)
  | 0 => ⊥
  | n + 1 => LinearMap.range (dendriformCoboundary R B N n)

/-- There are no nonzero dendriform coboundaries in degree `0`. -/
@[simp]
theorem dendriformCoboundaries_zero (R : Type u) (B : Type v) (N : Type w) [CommRing R]
    [DendriformRing B] [DendriformModule R B] [AddCommGroup N] [Module R N]
    [DendriformBimodule R B N] : dendriformCoboundaries R B N 0 = ⊥ := rfl

/-- In degree `n + 1`, the dendriform coboundaries are the range of
`dendriformCoboundary R B N n`. -/
theorem dendriformCoboundaries_succ (R : Type u) (B : Type v) (N : Type w) [CommRing R]
    [DendriformRing B] [DendriformModule R B] [AddCommGroup N] [Module R N]
    [DendriformBimodule R B N] (n : ℕ) :
    dendriformCoboundaries R B N (n + 1) = LinearMap.range (dendriformCoboundary R B N n) := rfl

/-- There are no nonzero dendriform coboundaries in degree `1`. -/
@[simp]
theorem dendriformCoboundaries_one (R : Type u) (B : Type v) (N : Type w) [CommRing R]
    [DendriformRing B] [DendriformModule R B] [AddCommGroup N] [Module R N]
    [DendriformBimodule R B N] : dendriformCoboundaries R B N 1 = ⊥ := by
  simp [dendriformCoboundaries_succ]

/-- An `(n + 1)`-cochain is a dendriform coboundary if and only if it is the coboundary of an
`n`-cochain. -/
@[simp, grind =]
theorem mem_dendriformCoboundaries_succ_iff {R : Type u} {B : Type v} {N : Type w} [CommRing R]
    [DendriformRing B] [DendriformModule R B] [AddCommGroup N] [Module R N]
    [DendriformBimodule R B N] {n : ℕ} {f : DendriformCochain R B N (n + 1)} :
    f ∈ dendriformCoboundaries R B N (n + 1) ↔
      ∃ g : DendriformCochain R B N n, dendriformCoboundary R B N n g = f := LinearMap.mem_range

/-- Every dendriform coboundary is a dendriform cocycle. -/
theorem dendriformCoboundaries_le_dendriformCocycles (R : Type u) (B : Type v) (N : Type w)
    [CommRing R] [DendriformRing B] [DendriformModule R B] [AddCommGroup N] [Module R N]
    [DendriformBimodule R B N] (n : ℕ) :
    dendriformCoboundaries R B N n ≤ dendriformCocycles R B N n := by
  cases n with
  | zero => simp
  | succ n => exact LinearMap.range_le_ker_iff.2 (dendriformCoboundary_comp_dendriformCoboundary n)

/-- Das's dendriform cochain complex `C^0 → C^1 → ⋯` in `ModuleCat R`. -/
def dendriformCochainComplex (R : Type u) (B : Type v) (N : Type w) [CommRing R] [DendriformRing B]
    [DendriformModule R B] [AddCommGroup N] [Module R N] [DendriformBimodule R B N] :
    CochainComplex (ModuleCat.{max v w, u} R) ℕ :=
  CochainComplex.of (fun n ↦ ModuleCat.of R (DendriformCochain R B N n))
    (fun n ↦ ModuleCat.ofHom (dendriformCoboundary R B N n))
    fun n ↦ ModuleCat.hom_ext (dendriformCoboundary_comp_dendriformCoboundary n)

/-- Canonical identification of the degree-`n` term of `dendriformCochainComplex R B N` with
`DendriformCochain R B N n`. -/
def dendriformCochainComplexXIso (R : Type u) (B : Type v) (N : Type w) [CommRing R]
    [DendriformRing B] [DendriformModule R B] [AddCommGroup N] [Module R N]
    [DendriformBimodule R B N] (n : ℕ) :
    (dendriformCochainComplex R B N).X n ≅ ModuleCat.of R (DendriformCochain R B N n) := Iso.refl _

/-- Under `dendriformCochainComplexXIso`, the differential of `dendriformCochainComplex R B N` is
`dendriformCoboundary R B N n`. -/
@[reassoc, elementwise]
theorem dendriformCochainComplex_d (R : Type u) (B : Type v) (N : Type w) [CommRing R]
    [DendriformRing B] [DendriformModule R B] [AddCommGroup N] [Module R N]
    [DendriformBimodule R B N] (n : ℕ) :
    (dendriformCochainComplex R B N).d n (n + 1) ≫
        (dendriformCochainComplexXIso R B N (n + 1)).hom =
      (dendriformCochainComplexXIso R B N n).hom ≫
        ModuleCat.ofHom (dendriformCoboundary R B N n) := by
  simp [dendriformCochainComplex, dendriformCochainComplexXIso]

/-- Degree-`n` dendriform cohomology `H^n_{\mathrm{Dend}}(B, N)` of `B` with coefficients in `N`. -/
abbrev dendriformCohomology (R : Type u) (B : Type v) (N : Type w) [CommRing R] [DendriformRing B]
    [DendriformModule R B] [AddCommGroup N] [Module R N] [DendriformBimodule R B N] (n : ℕ) :
    ModuleCat.{max v w, u} R := (dendriformCochainComplex R B N).homology n

namespace dendriformCohomology

variable (R : Type u) (B : Type v) (N : Type w) [CommRing R] [DendriformRing B]
variable [DendriformModule R B] [AddCommGroup N] [Module R N] [DendriformBimodule R B N]

private theorem mem_cocycles_iff_complex (n : ℕ) (f : DendriformCochain R B N n) :
    f ∈ dendriformCocycles R B N n ↔ (dendriformCochainComplex R B N).d n (n + 1)
      ((dendriformCochainComplexXIso R B N n).inv f) = 0 := by
  rw [mem_dendriformCocycles_iff, (dendriformCochainComplex R B N).moduleCat_d_inv_eq_zero_iff
    (dendriformCoboundary R B N) (dendriformCochainComplex_d R B N)]

private theorem mem_coboundaries_iff_complex (n : ℕ) (f : DendriformCochain R B N n) :
    f ∈ dendriformCoboundaries R B N n ↔
      ∃ y : (dendriformCochainComplex R B N).X ((ComplexShape.up ℕ).prev n),
        (dendriformCochainComplex R B N).d ((ComplexShape.up ℕ).prev n) n y =
          (dendriformCochainComplexXIso R B N n).inv f :=
  (dendriformCochainComplex R B N).moduleCat_mem_iff_exists_d_eq_inv
    (dendriformCoboundaries R B N) (dendriformCoboundary R B N) (dendriformCochainComplex_d R B N)
    (dendriformCoboundaries_zero R B N) (dendriformCoboundaries_succ R B N) n f

/-- The dendriform cohomology class of a dendriform cocycle. -/
def mk (n : ℕ) : dendriformCocycles R B N n →ₗ[R] dendriformCohomology R B N n :=
  (dendriformCochainComplex R B N).moduleCatCohomologyClassOfIso (DendriformCochain R B N)
    (dendriformCocycles R B N) (dendriformCochainComplexXIso R B N)
    (mem_cocycles_iff_complex R B N) n

/-- The class of a dendriform cocycle `f` is the homology class of any cycle of
`dendriformCochainComplex R B N` whose underlying cochain is `f`. -/
theorem mk_eq_homologyπ {n : ℕ} (f : dendriformCocycles R B N n)
    (z : (dendriformCochainComplex R B N).cycles n)
    (hz : (dendriformCochainComplexXIso R B N n).hom
      ((dendriformCochainComplex R B N).iCycles n z) = f) :
    mk R B N n f = (dendriformCochainComplex R B N).homologyπ n z :=
  (dendriformCochainComplex R B N).moduleCatCohomologyClassOfIso_eq_homologyπ
    (DendriformCochain R B N) (dendriformCocycles R B N)
    (dendriformCochainComplexXIso R B N) (mem_cocycles_iff_complex R B N) f z hz

/-- Every dendriform cohomology class is represented by a dendriform cocycle. -/
theorem mk_surjective (n : ℕ) : Function.Surjective (mk R B N n) :=
  (dendriformCochainComplex R B N).moduleCatCohomologyClassOfIso_surjective
    (DendriformCochain R B N) (dendriformCocycles R B N)
    (dendriformCochainComplexXIso R B N) (mem_cocycles_iff_complex R B N) n

/-- A dendriform cocycle has zero cohomology class if and only if it is a dendriform coboundary. -/
@[simp, grind =]
theorem mk_eq_zero_iff (n : ℕ) (f : dendriformCocycles R B N n) :
    mk R B N n f = 0 ↔ (f : DendriformCochain R B N n) ∈ dendriformCoboundaries R B N n :=
  (dendriformCochainComplex R B N).moduleCatCohomologyClassOfIso_eq_zero_iff
    (DendriformCochain R B N) (dendriformCocycles R B N) (dendriformCoboundaries R B N)
    (dendriformCochainComplexXIso R B N) (mem_cocycles_iff_complex R B N)
    (mem_coboundaries_iff_complex R B N) n f

/-- Two dendriform cocycles represent the same cohomology class if and only if their difference is a
dendriform coboundary. -/
theorem mk_eq_mk_iff (n : ℕ) (f g : dendriformCocycles R B N n) :
    mk R B N n f = mk R B N n g ↔
      (f : DendriformCochain R B N n) - g ∈ dendriformCoboundaries R B N n :=
  (dendriformCochainComplex R B N).moduleCatCohomologyClassOfIso_eq_iff
    (DendriformCochain R B N) (dendriformCocycles R B N) (dendriformCoboundaries R B N)
    (dendriformCochainComplexXIso R B N) (mem_cocycles_iff_complex R B N)
    (mem_coboundaries_iff_complex R B N) n f g

end dendriformCohomology

end Cohomology

/-! ### Nontriviality witness -/

section Witness

private abbrev pairDendriform (R : Type u) : Type u := R × R

private instance instDendriformRingPairDendriform (R : Type u) [CommRing R] :
    DendriformRing (pairDendriform R) :=
  { prec := fun x y ↦ (x.1 * y.1, x.2 * y.1), succ := fun x y ↦ (0, x.1 * y.2),
    add_prec := fun x y z ↦ by apply Prod.ext <;> simp [add_mul],
    prec_add := fun x y z ↦ by apply Prod.ext <;> simp [mul_add],
    add_succ := fun x y z ↦ by apply Prod.ext <;> simp [add_mul],
    succ_add := fun x y z ↦ by apply Prod.ext <;> simp [mul_add],
    prec_prec := fun x y z ↦ by apply Prod.ext <;> simp [mul_assoc],
    succ_prec := fun x y z ↦ by apply Prod.ext <;> simp [mul_assoc],
    add_succ_eq_succ_succ := fun x y z ↦ by apply Prod.ext <;> simp [mul_assoc] }

private instance instDendriformModulePairDendriform (R : Type u) [CommRing R] :
    DendriformModule R (pairDendriform R) :=
  { smul_prec := fun r x y ↦ by apply Prod.ext <;> simp [DendriformRing.prec, mul_assoc],
    prec_smul := fun r x y ↦ by apply Prod.ext <;> simp [DendriformRing.prec, mul_left_comm],
    smul_succ := fun r x y ↦ by apply Prod.ext <;> simp [DendriformRing.succ, mul_assoc],
    succ_smul := fun r x y ↦ by apply Prod.ext <;> simp [DendriformRing.succ, mul_left_comm] }

private def pairDerivCochain (R : Type u) [CommRing R] :
    DendriformCochain R (pairDendriform R) (pairDendriform R) 1 := fun _ ↦
  { toFun := fun a ↦ (0, (a 0).2)
    map_update_add' := fun a p x y ↦ by fin_cases p; apply Prod.ext <;> simp
    map_update_smul' := fun a p c x ↦ by fin_cases p; apply Prod.ext <;> simp }

/-- Over any nontrivial commutative ring `R`, there exist a non-abelian dendriform `R`-algebra `B`
and a dendriform `B`-bimodule `N` whose first dendriform cohomology `dendriformCohomology R B N 1`
is nontrivial. -/
theorem exists_nontrivial_dendriformCohomology_one (R : Type u) [CommRing R] [Nontrivial R] :
    ∃ (B : Type u) (N : Type u) (_ : DendriformRing B) (_ : DendriformModule R B)
      (_ : AddCommGroup N) (_ : Module R N) (_ : DendriformBimodule R B N),
      Nontrivial (dendriformCohomology R B N 1) := by
  refine ⟨pairDendriform R, pairDendriform R, inferInstance, inferInstance, inferInstance,
    inferInstance, DendriformBimodule.self R (pairDendriform R), ?_⟩
  have hcoc :
      pairDerivCochain R ∈ dendriformCocycles R (pairDendriform R) (pairDendriform R) 1 := by
    rw [mem_dendriformCocycles_iff]
    ext r a <;> rw [dendriformCoboundary_one_apply] <;>
      fin_cases r <;> simp [pairDerivCochain, DendriformRing.prec, DendriformRing.succ]
  refine ⟨⟨dendriformCohomology.mk R (pairDendriform R) (pairDendriform R) 1
    ⟨pairDerivCochain R, hcoc⟩, 0, fun h0 ↦ ?_⟩⟩
  rw [dendriformCohomology.mk_eq_zero_iff, dendriformCoboundaries_one, Submodule.mem_bot] at h0
  have hval := congrArg (fun f ↦ (f 0 (fun _ ↦ ((0 : R), (1 : R)))).2) h0
  simp only [pairDerivCochain, Pi.zero_apply, zero_apply, Prod.snd_zero] at hval
  exact one_ne_zero hval

end Witness
