/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.Tactic.Ring

import Mathlib.Algebra.BigOperators.Module
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Explicit `p`-Fold Simplex Tensor Chains and Koszul Cyclic Action

Constructs the combinatorial chain-complex foundation for the Nakaoka--Steenrod--Quillen extended
diagonal `W_• ⊗ N_•(Δ^a) → N_•(Δ^a)^{⊗ p}` over exact `ℤ`:

1. **Simplex Tensor Chains (`NEFinset`, `CubeBasis`, `CubeChains`)**:
   the graded free abelian group `(Fin p → NEFinset a) →₀ ℤ` with Koszul tensor differential
   `dTensor` (`dTensor² = 0`), Koszul cyclic shift `cyclicShift` (`cyclicShift^p = id`),
   cyclic norm `cyclicNorm` (`(σ - 1) ∘ N = N ∘ (σ - 1) = 0`), simplicial coface maps
   `faceMap` (`∑_i (-1)^i δ_i ∘ ∑_j (-1)^j δ_j = 0`), and augmentation `cubeAug`.
2. **Commutation Laws**:
   exact commutation of `dTensor`, `cyclicShift`, `cyclicNorm`, and `faceMap` over `ℤ`.
   (The contracting homotopy `cubeHomotopy`, closed-form `p`-cube chains `cubeChainA`/`cubeChainB`,
   and inductive acyclic diagonal `cubeDiag` are constructed in `WreathCubeChains`.)

## References

* N. E. Steenrod and D. B. A. Epstein, *Cohomology Operations*, Annals of Mathematics Studies
  **50**, Princeton University Press, 1962, Chapter VII.
* M. Nakaoka, *Homology of the infinite symmetric group*, Ann. of Math. (2) **73** (1961),
  229–257.
-/

public noncomputable section

open Finset

namespace PaperLib.NumberTheory.Iwasawa.SouleChernTower.WreathCubeDiagonal

/-! ### Section 1: Nonempty Simplex Faces and `p`-Fold Tensor Chains -/

section TensorChains

/-- Nonempty subsets of `Fin (a + 1)`, indexing the basis of normalized chains `N_*(Δ^a)`
(`\label{def:sct-wcd-chains}`). -/
abbrev NEFinset (a : ℕ) : Type := {s : Finset (Fin (a + 1)) // s.Nonempty}

/-- Basis of `p`-fold tensor chains `N_*(Δ^a)^{⊗ p}` (`\label{def:sct-wcd-chains}`). -/
abbrev CubeBasis (a p : ℕ) : Type := Fin p → NEFinset a

/-- Free abelian group `N_*(Δ^a)^{⊗ p}` (`\label{def:sct-wcd-chains}`). -/
abbrev CubeChains (a p : ℕ) : Type := CubeBasis a p →₀ ℤ

/-- Homological degree `|s| - 1` of a nonempty face `s` of `Δ^a`. -/
def neDeg {a : ℕ} (s : NEFinset a) : ℕ := s.1.card - 1

theorem neDeg_eq {a : ℕ} (s : NEFinset a) : neDeg s = s.1.card - 1 := by rfl

/-- Total degree `∑ i, neDeg (w i)` of a tensor basis element `w`. -/
def totDeg {a p : ℕ} (w : CubeBasis a p) : ℕ := ∑ i : Fin p, neDeg (w i)

theorem totDeg_eq {a p : ℕ} (w : CubeBasis a p) : totDeg w = ∑ i : Fin p, neDeg (w i) := by rfl

/-- Prefix degree `∑_{j < i} neDeg (w j)` governing Koszul signs. -/
def prefixDeg {a p : ℕ} (w : CubeBasis a p) (i : Fin p) : ℕ :=
  ∑ j ∈ Finset.univ.filter (· < i), neDeg (w j)

theorem prefixDeg_eq {a p : ℕ} (w : CubeBasis a p) (i : Fin p) :
    prefixDeg w i = ∑ j ∈ Finset.univ.filter (· < i), neDeg (w j) := by rfl

/-- Vertex `{v}` as a nonempty face of `Δ^a`. -/
def neSingleton {a : ℕ} (v : Fin (a + 1)) : NEFinset a :=
  ⟨{v}, Finset.singleton_nonempty v⟩

@[simp] theorem neSingleton_val {a : ℕ} (v : Fin (a + 1)) : (neSingleton v).1 = {v} := by rfl

@[simp] theorem neDeg_neSingleton {a : ℕ} (v : Fin (a + 1)) : neDeg (neSingleton v) = 0 := by
  simp [neDeg, neSingleton]

/-- Top simplex `Finset.univ` of `Δ^a`. -/
def neUniv (a : ℕ) : NEFinset a :=
  ⟨Finset.univ, Finset.univ_nonempty⟩

@[simp] theorem neUniv_val (a : ℕ) : (neUniv a).1 = Finset.univ := by rfl

/-- Sign `(-1 : ℤ) ^ n`. -/
def zSign (n : ℕ) : ℤ := (-1 : ℤ) ^ n

@[simp] theorem zSign_zero : zSign 0 = 1 := by simp [zSign]

@[simp] theorem zSign_add (m n : ℕ) : zSign (m + n) = zSign m * zSign n := pow_add (-1 : ℤ) m n

@[simp] theorem zSign_mul_self (n : ℕ) : zSign n * zSign n = 1 := by
  rw [← zSign_add, ← two_mul, zSign, pow_mul]; norm_num

@[simp] theorem zSign_succ (n : ℕ) : zSign (n + 1) = -zSign n := by
  rw [zSign, pow_succ, mul_neg_one]; rfl

theorem zSign_even {n : ℕ} (h : Even n) : zSign n = 1 := by
  rcases h with ⟨k, rfl⟩; rw [zSign, ← two_mul, pow_mul]; norm_num

theorem zSign_odd {n : ℕ} (h : Odd n) : zSign n = -1 := by
  rcases h with ⟨k, rfl⟩; rw [zSign, pow_succ, pow_mul]; norm_num

/-- Erasing `x ∈ s` when `s.card ≥ 2` yields a nonempty face. -/
def neErase {a : ℕ} (s : NEFinset a) (x : Fin (a + 1)) (h : 2 ≤ s.1.card) : NEFinset a :=
  ⟨s.1.erase x, by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hc := congrArg Finset.card hemp
    have hle : s.1.card - 1 ≤ (s.1.erase x).card := Finset.pred_card_le_card_erase
    rw [hc, Finset.card_empty] at hle
    omega⟩

@[simp] theorem neErase_val {a : ℕ} (s : NEFinset a) (x : Fin (a + 1)) (h : 2 ≤ s.1.card) :
    (neErase s x h).1 = s.1.erase x := by rfl

/-- Rank of `x` in `s`, i.e., number of elements of `s` strictly smaller than `x`. -/
def rankIn {a : ℕ} (s : Finset (Fin (a + 1))) (x : Fin (a + 1)) : ℕ :=
  (s.filter (· < x)).card

theorem rankIn_eq {a : ℕ} (s : Finset (Fin (a + 1))) (x : Fin (a + 1)) :
    rankIn s x = (s.filter (· < x)).card := by rfl

/-- Single-factor differential on `NEFinset a →₀ ℤ`:
`d(s) = ∑_{x ∈ s} (-1)^{rankIn s x} • (s \ {x})` when `|s| ≥ 2`, and `0` on vertices. -/
def dSimplexBasis {a : ℕ} (s : NEFinset a) : NEFinset a →₀ ℤ :=
  if h : 2 ≤ s.1.card then
    ∑ x ∈ s.1, Finsupp.single (neErase s x h) (zSign (rankIn s.1 x))
  else 0

/-- `ℤ`-linear map `c ↦ c • v` into any abelian group `M`. -/
def zScale {M : Type*} [AddCommGroup M] (v : M) : ℤ →ₗ[ℤ] M where
  toFun c := c • v
  map_add' a b := add_zsmul v a b
  map_smul' r x := by simp [mul_zsmul]

@[simp] theorem zScale_apply {M : Type*} [AddCommGroup M] (v : M) (c : ℤ) :
    zScale v c = c • v := by
  rfl

/-- Tensor differential `dTensor : CubeChains a p →ₗ[ℤ] CubeChains a p`
(`\label{def:sct-wcd-chains}`). -/
def dTensor {a p : ℕ} : CubeChains a p →ₗ[ℤ] CubeChains a p :=
  Finsupp.lsum ℤ fun w ↦
    zScale <|
      ∑ i : Fin p,
        if h : 2 ≤ (w i).1.card then
          ∑ x ∈ (w i).1,
            Finsupp.single (Function.update w i (neErase (w i) x h))
              (zSign (prefixDeg w i + rankIn (w i).1 x))
        else 0

theorem dTensor_single {a p : ℕ} (w : CubeBasis a p) (c : ℤ) :
    dTensor (Finsupp.single w c) =
      c • ∑ i : Fin p,
        if h : 2 ≤ (w i).1.card then
          ∑ x ∈ (w i).1,
            Finsupp.single (Function.update w i (neErase (w i) x h))
              (zSign (prefixDeg w i + rankIn (w i).1 x))
        else 0 := by
  simp [dTensor]

private lemma rankIn_erase_of_lt {a : ℕ} (s : Finset (Fin (a + 1))) {x y : Fin (a + 1)}
    (hx : x ∈ s) (hxy : x < y) :
    rankIn (s.erase x) y + 1 = rankIn s y := by
  unfold rankIn
  have hmem : x ∈ s.filter (· < y) := Finset.mem_filter.2 ⟨hx, hxy⟩
  have hfilt : (s.erase x).filter (· < y) = (s.filter (· < y)).erase x := by
    ext z; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
  rw [hfilt, Finset.card_erase_add_one hmem]

private lemma rankIn_erase_of_gt {a : ℕ} (s : Finset (Fin (a + 1))) {x y : Fin (a + 1)}
    (hxy : y < x) :
    rankIn (s.erase x) y = rankIn s y := by
  unfold rankIn
  congr 1
  ext z
  simp only [Finset.mem_filter, Finset.mem_erase]
  exact ⟨fun ⟨⟨_, hzs⟩, hzy⟩ ↦ ⟨hzs, hzy⟩, fun ⟨hzs, hzy⟩ ↦ ⟨⟨(lt_trans hzy hxy).ne, hzs⟩, hzy⟩⟩

private lemma neDeg_neErase {a : ℕ} (s : NEFinset a) {x : Fin (a + 1)} (hx : x ∈ s.1)
    (h : 2 ≤ s.1.card) :
    neDeg (neErase s x h) + 1 = neDeg s := by
  unfold neDeg neErase
  dsimp only
  rw [Finset.card_erase_of_mem hx]
  omega

private lemma prefixDeg_update_of_lt {a p : ℕ} (w : CubeBasis a p) {i j : Fin p}
    (hij : i < j) {x : Fin (a + 1)} (hx : x ∈ (w i).1) (h : 2 ≤ (w i).1.card) :
    prefixDeg (Function.update w i (neErase (w i) x h)) j + 1 = prefixDeg w j := by
  unfold prefixDeg
  have him : i ∈ Finset.univ.filter (· < j) := Finset.mem_filter.2 ⟨Finset.mem_univ _, hij⟩
  rw [← Finset.add_sum_erase _ _ him, ← Finset.add_sum_erase _ (fun k ↦ neDeg (w k)) him]
  have hsum :
      ∑ k ∈ (Finset.univ.filter (· < j)).erase i,
          neDeg (Function.update w i (neErase (w i) x h) k) =
        ∑ k ∈ (Finset.univ.filter (· < j)).erase i, neDeg (w k) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [hsum, Function.update_self, add_right_comm, neDeg_neErase (w i) hx h]

private lemma prefixDeg_update_of_le {a p : ℕ} (w : CubeBasis a p) {i j : Fin p}
    (hji : j ≤ i) (t : NEFinset a) :
    prefixDeg (Function.update w i t) j = prefixDeg w j := by
  unfold prefixDeg
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hki : k ≠ i := (lt_of_lt_of_le (Finset.mem_filter.1 hk).2 hji).ne
  rw [Function.update_of_ne hki]

/-- `dTensor ∘ dTensor = 0` on `CubeChains a p` (`\label{lem:sct-wcd-d2}`). -/
theorem dTensor_dTensor {a p : ℕ} (v : CubeChains a p) : dTensor (dTensor v) = 0 := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | single w c =>
    rw [dTensor_single, map_smul, map_sum]
    suffices h0 : ∑ i : Fin p,
        dTensor (if h : 2 ≤ (w i).1.card then
          ∑ x ∈ (w i).1,
            Finsupp.single (Function.update w i (neErase (w i) x h))
              (zSign (prefixDeg w i + rankIn (w i).1 x))
        else 0) = 0 by rw [h0, smul_zero]
    -- Expand double sum into same-coordinate (i = j) and cross-coordinate (i ≠ j) pieces
    have hterm (i : Fin p) :
        dTensor (if h : 2 ≤ (w i).1.card then
          ∑ x ∈ (w i).1,
            Finsupp.single (Function.update w i (neErase (w i) x h))
              (zSign (prefixDeg w i + rankIn (w i).1 x))
        else 0) =
        ∑ j : Fin p,
          if hi : 2 ≤ (w i).1.card then
            ∑ x ∈ (w i).1,
              let w' := Function.update w i (neErase (w i) x hi)
              if hj : 2 ≤ (w' j).1.card then
                ∑ y ∈ (w' j).1,
                  Finsupp.single (Function.update w' j (neErase (w' j) y hj))
                    (zSign (prefixDeg w i + rankIn (w i).1 x) *
                      zSign (prefixDeg w' j + rankIn (w' j).1 y))
              else 0
          else 0 := by
      split_ifs with hi
      · rw [map_sum]
        conv_lhs =>
          arg 2; ext x
          rw [dTensor_single, Finset.smul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
        dsimp only
        split_ifs with hj
        · rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [Finsupp.smul_single, smul_eq_mul]
        · simp
      · simp
    simp_rw [hterm]
    -- Split ∑ i ∑ j into diagonal (i = j) + off-diagonal (i < j paired with j < i)
    have hdiag (i : Fin p) :
        (if hi : 2 ≤ (w i).1.card then
          ∑ x ∈ (w i).1,
            let w' := Function.update w i (neErase (w i) x hi)
            if hj : 2 ≤ (w' i).1.card then
              ∑ y ∈ (w' i).1,
                Finsupp.single (Function.update w' i (neErase (w' i) y hj))
                  (zSign (prefixDeg w i + rankIn (w i).1 x) *
                    zSign (prefixDeg w' i + rankIn (w' i).1 y))
            else 0
        else 0) = 0 := by
      split_ifs with hi
      · by_cases h3 : 3 ≤ (w i).1.card
        · have hpair : ∀ x ∈ (w i).1,
              (if hj : 2 ≤ ((Function.update w i (neErase (w i) x hi)) i).1.card then
                ∑ y ∈ ((Function.update w i (neErase (w i) x hi)) i).1,
                  Finsupp.single (Function.update (Function.update w i (neErase (w i) x hi)) i
                      (neErase ((Function.update w i (neErase (w i) x hi)) i) y hj))
                    (zSign (prefixDeg w i + rankIn (w i).1 x) *
                      zSign (prefixDeg (Function.update w i (neErase (w i) x hi)) i +
                        rankIn ((Function.update w i (neErase (w i) x hi)) i).1 y))
              else 0) =
              ∑ y ∈ (w i).1.erase x,
                Finsupp.single (Function.update w i ⟨((w i).1.erase x).erase y, by
                  rw [Finset.nonempty_iff_ne_empty]; intro he
                  have hc := congrArg Finset.card he
                  have h1 : (w i).1.card - 1 ≤ ((w i).1.erase x).card :=
                    Finset.pred_card_le_card_erase
                  have h2 : ((w i).1.erase x).card - 1 ≤ (((w i).1.erase x).erase y).card :=
                    Finset.pred_card_le_card_erase
                  rw [hc, Finset.card_empty] at h2; omega⟩)
                  (zSign (rankIn (w i).1 x + rankIn ((w i).1.erase x) y)) := by
            intro x hx
            have hc' : 2 ≤ ((Function.update w i (neErase (w i) x hi)) i).1.card := by
              rw [Function.update_self]; change 2 ≤ ((w i).1.erase x).card
              rw [Finset.card_erase_of_mem hx]; omega
            simp only [hc', ↓reduceDIte]
            have hset : ((Function.update w i (neErase (w i) x hi)) i).1 = (w i).1.erase x := by
              rw [Function.update_self]; rfl
            refine Finset.sum_congr hset fun y hy ↦ ?_
            have hpd : prefixDeg (Function.update w i (neErase (w i) x hi)) i = prefixDeg w i :=
              prefixDeg_update_of_le w le_rfl _
            have hupd : Function.update (Function.update w i (neErase (w i) x hi)) i
                (neErase (Function.update w i (neErase (w i) x hi) i) y hc') =
                Function.update w i ⟨((w i).1.erase x).erase y, by
                  rw [Finset.nonempty_iff_ne_empty]; intro he
                  have hc := congrArg Finset.card he
                  have h1 : (w i).1.card - 1 ≤ ((w i).1.erase x).card :=
                    Finset.pred_card_le_card_erase
                  have h2 : ((w i).1.erase x).card - 1 ≤ (((w i).1.erase x).erase y).card :=
                    Finset.pred_card_le_card_erase
                  rw [hc, Finset.card_empty] at h2; omega⟩ := by
              funext k
              by_cases hk : k = i
              · subst hk
                simp only [Function.update_self, neErase]
              · simp [Function.update_of_ne hk]
            rw [hupd, hpd, hset]
            congr 1
            rw [zSign_add, zSign_add, zSign_add]
            have hsq := zSign_mul_self (prefixDeg w i)
            linear_combination
              (zSign (rankIn (w i).1 x) * zSign (rankIn ((w i).1.erase x) y)) * hsq
          rw [Finset.sum_congr rfl hpair]
          -- Pair (x, y) with (y, x): opposite signs!
          let F : Fin (a + 1) → Fin (a + 1) → CubeChains a p := fun x y ↦
            if hxy : x ∈ (w i).1 ∧ y ∈ (w i).1 ∧ x ≠ y then
              Finsupp.single (Function.update w i ⟨((w i).1.erase x).erase y, by
                rw [Finset.nonempty_iff_ne_empty]; intro he
                have hc := congrArg Finset.card he
                have h1 := Finset.pred_card_le_card_erase (s := (w i).1) (a := x)
                have h2 := Finset.pred_card_le_card_erase (s := (w i).1.erase x) (a := y)
                rw [hc, Finset.card_empty] at h2; omega⟩)
                (zSign (rankIn (w i).1 x + rankIn ((w i).1.erase x) y))
            else 0
          have hrew :
              (∑ x ∈ (w i).1, ∑ y ∈ (w i).1.erase x,
                Finsupp.single (Function.update w i ⟨((w i).1.erase x).erase y, by
                  rw [Finset.nonempty_iff_ne_empty]; intro he
                  have hc := congrArg Finset.card he
                  have h1 := Finset.pred_card_le_card_erase (s := (w i).1) (a := x)
                  have h2 := Finset.pred_card_le_card_erase (s := (w i).1.erase x) (a := y)
                  rw [hc, Finset.card_empty] at h2; omega⟩)
                  (zSign (rankIn (w i).1 x + rankIn ((w i).1.erase x) y))) =
              ∑ x ∈ (w i).1, ∑ y ∈ (w i).1, F x y := by
            refine Finset.sum_congr rfl fun x hx ↦ ?_
            rw [← Finset.sum_erase_add (w i).1 (F x) hx]
            have hxx : F x x = 0 := by simp [F]
            rw [hxx, add_zero]
            refine Finset.sum_congr rfl fun y hy ↦ ?_
            have hne : x ≠ y := (Finset.ne_of_mem_erase hy).symm
            have hyw : y ∈ (w i).1 := Finset.mem_of_mem_erase hy
            dsimp only [F]
            rw [dite_eq_left_of_eq_true (eq_true ⟨hx, hyw, hne⟩)]
          rw [hrew]
          have hskew : ∀ x ∈ (w i).1, ∀ y ∈ (w i).1, F x y + F y x = 0 := by
            intro x hx y hy
            by_cases hxy : x = y
            · subst hxy; simp [F]
            · dsimp only [F]
              rw [dite_eq_left_of_eq_true (eq_true ⟨hx, hy, hxy⟩),
                dite_eq_left_of_eq_true (eq_true ⟨hy, hx, Ne.symm hxy⟩)]
              have herase : ((w i).1.erase x).erase y = ((w i).1.erase y).erase x :=
                Finset.erase_right_comm
              have hne2 (u v : Fin (a + 1)) : (((w i).1.erase u).erase v).Nonempty := by
                rw [Finset.nonempty_iff_ne_empty]; intro he
                have hc := congrArg Finset.card he
                have h1 := Finset.pred_card_le_card_erase (s := (w i).1) (a := u)
                have h2 := Finset.pred_card_le_card_erase (s := (w i).1.erase u) (a := v)
                rw [hc, Finset.card_empty] at h2; omega
              have hsub : (⟨((w i).1.erase x).erase y, hne2 x y⟩ : NEFinset a) =
                  ⟨((w i).1.erase y).erase x, hne2 y x⟩ := Subtype.ext herase
              rw [hsub, ← Finsupp.single_add]
              rcases lt_or_gt_of_ne hxy with hlt | hgt
              · have h1 := rankIn_erase_of_lt (w i).1 hx hlt
                have h2 := rankIn_erase_of_gt (w i).1 hlt
                rw [h2, ← h1, show rankIn ((w i).1.erase x) y + 1 + rankIn (w i).1 x =
                    (rankIn (w i).1 x + rankIn ((w i).1.erase x) y) + 1 by omega,
                  zSign_succ, add_neg_cancel, Finsupp.single_zero]
              · have h1 := rankIn_erase_of_lt (w i).1 hy hgt
                have h2 := rankIn_erase_of_gt (w i).1 hgt
                rw [h2, ← h1, show rankIn ((w i).1.erase y) x + 1 + rankIn (w i).1 y =
                    (rankIn (w i).1 y + rankIn ((w i).1.erase y) x) + 1 by omega,
                  zSign_succ, neg_add_cancel, Finsupp.single_zero]
          have h2S : (2 : ℤ) • (∑ x ∈ (w i).1, ∑ y ∈ (w i).1, F x y) = 0 := by
            rw [two_zsmul]
            conv_lhs =>
              arg 2
              rw [Finset.sum_comm]
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_eq_zero fun x hx ↦ ?_
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_eq_zero fun y hy ↦ hskew x hx y hy
          ext u
          have hu := congrArg (fun f : CubeChains a p ↦ f u) h2S
          simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.coe_zero,
            Pi.zero_apply] at hu ⊢
          omega
        · refine Finset.sum_eq_zero fun x hx ↦ ?_
          have hlt : ¬ 2 ≤ ((Function.update w i (neErase (w i) x hi)) i).1.card := by
            rw [Function.update_self]; change ¬ 2 ≤ ((w i).1.erase x).card
            rw [Finset.card_erase_of_mem hx]; omega
          simp only [hlt, ↓reduceDIte]
      · rfl
    -- Pair off-diagonal (i, j) with (j, i)
    let T : Fin p → Fin p → CubeChains a p := fun i j ↦
      if hi : 2 ≤ (w i).1.card then
        ∑ x ∈ (w i).1,
          let w' := Function.update w i (neErase (w i) x hi)
          if hj : 2 ≤ (w' j).1.card then
            ∑ y ∈ (w' j).1,
              Finsupp.single (Function.update w' j (neErase (w' j) y hj))
                (zSign (prefixDeg w i + rankIn (w i).1 x) *
                  zSign (prefixDeg w' j + rankIn (w' j).1 y))
          else 0
      else 0
    change ∑ i : Fin p, ∑ j : Fin p, T i j = 0
    have hanti (i j : Fin p) (hij : i < j) : T i j + T j i = 0 := by
      unfold T
      by_cases hi : 2 ≤ (w i).1.card
      · by_cases hj : 2 ≤ (w j).1.card
        · simp only [hi, hj, ↓reduceDIte]
          have h1 : ∀ x ∈ (w i).1,
              (if hj' : 2 ≤ ((Function.update w i (neErase (w i) x hi)) j).1.card then
                ∑ y ∈ ((Function.update w i (neErase (w i) x hi)) j).1,
                  Finsupp.single (Function.update (Function.update w i (neErase (w i) x hi)) j
                      (neErase ((Function.update w i (neErase (w i) x hi)) j) y hj'))
                    (zSign (prefixDeg w i + rankIn (w i).1 x) *
                      zSign (prefixDeg (Function.update w i (neErase (w i) x hi)) j +
                        rankIn ((Function.update w i (neErase (w i) x hi)) j).1 y))
              else 0) =
              ∑ y ∈ (w j).1,
                Finsupp.single (Function.update (Function.update w i (neErase (w i) x hi)) j
                    (neErase (w j) y hj))
                  (-zSign (prefixDeg w i + rankIn (w i).1 x +
                    (prefixDeg w j + rankIn (w j).1 y))) := by
            intro x hx
            have hj' : 2 ≤ ((Function.update w i (neErase (w i) x hi)) j).1.card := by
              rw [Function.update_of_ne hij.ne']; exact hj
            simp only [hj', ↓reduceDIte]
            have hset : ((Function.update w i (neErase (w i) x hi)) j).1 = (w j).1 := by
              rw [Function.update_of_ne hij.ne']
            refine Finset.sum_congr hset fun y _ ↦ ?_
            have hne' : neErase (Function.update w i (neErase (w i) x hi) j) y hj' =
                neErase (w j) y hj := by
              apply Subtype.ext; change ((Function.update w i _ j).1.erase y) = (w j).1.erase y
              rw [Function.update_of_ne hij.ne']
            rw [hne', hset]
            congr 1
            have hpd := prefixDeg_update_of_lt w hij hx hi
            rw [← zSign_add, ← hpd,
              show prefixDeg w i + rankIn (w i).1 x +
                  (prefixDeg (Function.update w i (neErase (w i) x hi)) j + 1 +
                    rankIn (w j).1 y) =
                (prefixDeg w i + rankIn (w i).1 x +
                  (prefixDeg (Function.update w i (neErase (w i) x hi)) j +
                    rankIn (w j).1 y)) + 1 by omega,
              zSign_succ, neg_neg]
          have h2 : ∀ y ∈ (w j).1,
              (if hi' : 2 ≤ ((Function.update w j (neErase (w j) y hj)) i).1.card then
                ∑ x ∈ ((Function.update w j (neErase (w j) y hj)) i).1,
                  Finsupp.single (Function.update (Function.update w j (neErase (w j) y hj)) i
                      (neErase ((Function.update w j (neErase (w j) y hj)) i) x hi'))
                    (zSign (prefixDeg w j + rankIn (w j).1 y) *
                      zSign (prefixDeg (Function.update w j (neErase (w j) y hj)) i +
                        rankIn ((Function.update w j (neErase (w j) y hj)) i).1 x))
              else 0) =
              ∑ x ∈ (w i).1,
                Finsupp.single (Function.update (Function.update w i (neErase (w i) x hi)) j
                    (neErase (w j) y hj))
                  (zSign (prefixDeg w i + rankIn (w i).1 x +
                    (prefixDeg w j + rankIn (w j).1 y))) := by
            intro y _
            have hi' : 2 ≤ ((Function.update w j (neErase (w j) y hj)) i).1.card := by
              rw [Function.update_of_ne hij.ne]; exact hi
            simp only [hi', ↓reduceDIte]
            have hset : ((Function.update w j (neErase (w j) y hj)) i).1 = (w i).1 := by
              rw [Function.update_of_ne hij.ne]
            refine Finset.sum_congr hset fun x _ ↦ ?_
            have hne' : neErase (Function.update w j (neErase (w j) y hj) i) x hi' =
                neErase (w i) x hi := by
              apply Subtype.ext; change ((Function.update w j _ i).1.erase x) = (w i).1.erase x
              rw [Function.update_of_ne hij.ne]
            rw [hne', hset, Function.update_comm hij.ne, prefixDeg_update_of_le w hij.le,
              ← zSign_add, add_comm (prefixDeg w j + rankIn (w j).1 y)]
          rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2]
          conv_lhs => arg 2; rw [Finset.sum_comm]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_eq_zero fun x _ ↦ ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_eq_zero fun y _ ↦ ?_
          rw [← Finsupp.single_add, neg_add_cancel, Finsupp.single_zero]
        · simp only [hi, hj, ↓reduceDIte, add_zero]
          refine Finset.sum_eq_zero fun x _ ↦ ?_
          have hnj : ¬ 2 ≤ ((Function.update w i (neErase (w i) x hi)) j).1.card := by
            rw [Function.update_of_ne hij.ne']; exact hj
          simp only [hnj, ↓reduceDIte]
      · simp only [hi, ↓reduceDIte, zero_add]
        split_ifs with hj
        · refine Finset.sum_eq_zero fun y _ ↦ ?_
          have hni : ¬ 2 ≤ ((Function.update w j (neErase (w j) y hj)) i).1.card := by
            rw [Function.update_of_ne hij.ne]; exact hi
          simp only [hni, ↓reduceDIte]
        · rfl
    have h2T : (2 : ℤ) • (∑ i : Fin p, ∑ j : Fin p, T i j) = 0 := by
      rw [two_zsmul]
      conv_lhs => arg 2; rw [Finset.sum_comm]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rcases lt_trichotomy i j with hij | rfl | hji
      · exact hanti i j hij
      · dsimp only [T]; rw [hdiag i, add_zero]
      · rw [add_comm]; exact hanti j i hji
    ext u
    have hu := congrArg (fun f : CubeChains a p ↦ f u) h2T
    simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.coe_zero,
      Pi.zero_apply] at hu ⊢
    omega

/-- Right cyclic index shift on `Fin p`: `i ↦ i - 1 (mod p)`. -/
def shiftIdx {p : ℕ} (hp : 0 < p) (i : Fin p) : Fin p :=
  ⟨(i.val + p - 1) % p, Nat.mod_lt _ hp⟩

/-- Left cyclic index shift on `Fin p`: `i ↦ i + 1 (mod p)`. -/
def shiftIdxInv {p : ℕ} (hp : 0 < p) (i : Fin p) : Fin p :=
  ⟨(i.val + 1) % p, Nat.mod_lt _ hp⟩

lemma shiftIdx_inv {p : ℕ} (hp : 0 < p) (i : Fin p) :
    shiftIdx hp (shiftIdxInv hp i) = i := by
  ext
  simp only [shiftIdx, shiftIdxInv]
  by_cases hi : i.val + 1 < p
  · rw [Nat.mod_eq_of_lt hi, show i.val + 1 + p - 1 = i.val + p by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  · have heq : i.val + 1 = p := by omega
    rw [heq, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]
    omega

lemma shiftIdxInv_inv {p : ℕ} (hp : 0 < p) (i : Fin p) :
    shiftIdxInv hp (shiftIdx hp i) = i := by
  ext
  simp only [shiftIdx, shiftIdxInv]
  have hilt := i.isLt
  by_cases hi : i.val = 0
  · rw [hi, zero_add, Nat.mod_eq_of_lt (show p - 1 < p by omega), Nat.sub_add_cancel hp,
      Nat.mod_self]
  · rw [show i.val + p - 1 = (i.val - 1) + p by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (show i.val - 1 < p by omega), Nat.sub_add_cancel (by omega),
      Nat.mod_eq_of_lt hilt]

/-- Cyclic right permutation of a basis tuple `w : CubeBasis a p`:
`(cyclicPerm w) 0 = w (p - 1)` and `(cyclicPerm w) (i + 1) = w i`. -/
def cyclicPerm {a p : ℕ} (hp : 0 < p) (w : CubeBasis a p) : CubeBasis a p :=
  fun i ↦ w (shiftIdx hp i)

@[simp] theorem cyclicPerm_apply {a p : ℕ} (hp : 0 < p) (w : CubeBasis a p) (i : Fin p) :
    cyclicPerm hp w i = w (shiftIdx hp i) := by rfl

/-- Koszul sign of `cyclicPerm hp w`: `(-1)^(neDeg (w (p - 1)) * prefixDeg w (p - 1))`. -/
def cyclicSign {a p : ℕ} (hp : 0 < p) (w : CubeBasis a p) : ℤ :=
  zSign (neDeg (w ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩) *
    prefixDeg w ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩)

theorem cyclicSign_eq {a p : ℕ} (hp : 0 < p) (w : CubeBasis a p) :
    cyclicSign hp w =
      zSign (neDeg (w ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩) *
        prefixDeg w ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩) := by rfl

/-- Koszul cyclic shift operator `σ : CubeChains a p →ₗ[ℤ] CubeChains a p`
(`\label{def:sct-wcd-chains}`). -/
def cyclicShift {a p : ℕ} (hp : 0 < p) : Module.End ℤ (CubeChains a p) :=
  Finsupp.lsum ℤ fun w ↦
    zScale (Finsupp.single (cyclicPerm hp w) (cyclicSign hp w))

theorem cyclicShift_single {a p : ℕ} (hp : 0 < p) (w : CubeBasis a p) (c : ℤ) :
    cyclicShift hp (Finsupp.single w c) =
      Finsupp.single (cyclicPerm hp w) (c * cyclicSign hp w) := by
  simp [cyclicShift, Finsupp.smul_single]

/-- Cyclic norm operator `N = ∑_{k=0}^{p-1} σ^k` on `CubeChains a p`
(`\label{def:sct-wcd-chains}`). -/
def cyclicNorm {a p : ℕ} (hp : 0 < p) : Module.End ℤ (CubeChains a p) :=
  ∑ k ∈ Finset.range p, (cyclicShift hp) ^ k

theorem cyclicNorm_apply {a p : ℕ} (hp : 0 < p) (v : CubeChains a p) :
    cyclicNorm hp v = ∑ k ∈ Finset.range p, ((cyclicShift hp) ^ k) v := by
  simp [cyclicNorm]

lemma shiftIdx_zero {p : ℕ} (hp : 0 < p) :
    shiftIdx hp ⟨0, hp⟩ = ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩ := by
  ext; simp only [shiftIdx, zero_add]; exact Nat.mod_eq_of_lt (by omega)

lemma shiftIdx_pos {p : ℕ} (hp : 0 < p) {i : Fin p} (hi : 0 < i.val) :
    shiftIdx hp i = ⟨i.val - 1, by omega⟩ := by
  ext; simp only [shiftIdx]
  rw [show i.val + p - 1 = (i.val - 1) + p by omega, Nat.add_mod_right]
  exact Nat.mod_eq_of_lt (by omega)

lemma shiftIdxInv_last {p : ℕ} (hp : 0 < p) :
    shiftIdxInv hp ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩ = ⟨0, hp⟩ := by
  ext; simp only [shiftIdxInv, Nat.sub_add_cancel hp, Nat.mod_self]

lemma shiftIdxInv_lt {p : ℕ} (hp : 0 < p) {i : Fin p} (hi : i.val + 1 < p) :
    shiftIdxInv hp i = ⟨i.val + 1, hi⟩ := by
  ext; simp only [shiftIdxInv]; exact Nat.mod_eq_of_lt hi

lemma totDeg_eq_last_add_prefixDeg {a p : ℕ} (hp : 0 < p) (w : CubeBasis a p) :
    totDeg w = neDeg (w ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩) +
      prefixDeg w ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩ := by
  unfold totDeg prefixDeg
  let last : Fin p := ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ last)]
  congr 1
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext j
  have hjlt := j.isLt
  simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_filter, true_and, Fin.lt_def,
    ne_eq, Fin.ext_iff, last]
  omega

lemma totDeg_cyclicPerm {a p : ℕ} (hp : 0 < p) (w : CubeBasis a p) :
    totDeg (cyclicPerm hp w) = totDeg w := by
  unfold totDeg cyclicPerm
  exact Fintype.sum_equiv
    ⟨shiftIdx hp, shiftIdxInv hp, shiftIdxInv_inv hp, shiftIdx_inv hp⟩ _ _ fun _ ↦ rfl

private lemma prefixDeg_cyclicPerm_of_lt {a p : ℕ} (hp : 0 < p) (w : CubeBasis a p)
    {i : Fin p} (hi : i.val + 1 < p) :
    prefixDeg (cyclicPerm hp w) (shiftIdxInv hp i) =
      neDeg (w ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩) + prefixDeg w i := by
  unfold prefixDeg cyclicPerm
  rw [shiftIdxInv_lt hp hi]
  let z0 : Fin p := ⟨0, hp⟩
  have hz0 : z0 ∈ Finset.univ.filter (· < ⟨i.val + 1, hi⟩) :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp [z0, Fin.lt_def]⟩
  rw [← Finset.add_sum_erase _ _ hz0, shiftIdx_zero hp]
  congr 1
  refine Finset.sum_bij (fun k _ ↦ shiftIdx hp k) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_erase, Finset.mem_filter] at hk
    have hk0 : 0 < k.val := Nat.pos_of_ne_zero fun h ↦ hk.1 (Fin.ext h)
    rw [shiftIdx_pos hp hk0, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by simp only [Fin.lt_def] at hk ⊢; omega⟩
  · intro k₁ _ k₂ _ heq
    have := congrArg (shiftIdxInv hp) heq
    rwa [shiftIdxInv_inv, shiftIdxInv_inv] at this
  · intro j hj
    rw [Finset.mem_filter] at hj
    have hjlt : j.val + 1 < p := by simp only [Fin.lt_def] at hj; omega
    refine ⟨⟨j.val + 1, hjlt⟩, ?_, ?_⟩
    · rw [Finset.mem_erase, Finset.mem_filter]
      refine ⟨fun h ↦ by have := congrArg Fin.val h; simp [z0] at this,
        Finset.mem_univ _, by simp only [Fin.lt_def] at hj ⊢; omega⟩
    · rw [shiftIdx_pos hp (show 0 < j.val + 1 by omega)]; ext; simp
  · intro _ _; rfl

/-- `dTensor` commutes with `cyclicShift` (`\label{lem:sct-wcd-comm}`). -/
theorem dTensor_cyclicShift {a p : ℕ} (hp : 0 < p) (v : CubeChains a p) :
    dTensor (cyclicShift hp v) = cyclicShift hp (dTensor v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | single w c =>
    rw [cyclicShift_single, dTensor_single, dTensor_single, map_smul, map_sum, mul_smul]
    congr 1
    rw [Finset.smul_sum]
    -- Reindex i ↦ shiftIdxInv hp i
    refine (Fintype.sum_equiv
      ⟨shiftIdxInv hp, shiftIdx hp, shiftIdx_inv hp, shiftIdxInv_inv hp⟩ _ _ fun i ↦ ?_).symm
    dsimp only [Equiv.coe_fn_mk]
    have hci : cyclicPerm hp w (shiftIdxInv hp i) = w i := by
      simp only [cyclicPerm, shiftIdx_inv]
    by_cases h2 : 2 ≤ (w i).1.card
    · have h2' : 2 ≤ (cyclicPerm hp w (shiftIdxInv hp i)).1.card := hci ▸ h2
      simp only [h2, h2', ↓reduceDIte, map_sum, Finset.smul_sum]
      have hset : (cyclicPerm hp w (shiftIdxInv hp i)).1 = (w i).1 := congrArg Subtype.val hci
      refine Finset.sum_congr hset.symm fun x hx ↦ ?_
      rw [hset] at hx
      rw [cyclicShift_single, Finsupp.smul_single, smul_eq_mul]
      have hne : neErase (cyclicPerm hp w (shiftIdxInv hp i)) x h2' = neErase (w i) x h2 := by
        apply Subtype.ext; change (cyclicPerm hp w (shiftIdxInv hp i)).1.erase x = (w i).1.erase x
        rw [hset]
      have hupd : Function.update (cyclicPerm hp w) (shiftIdxInv hp i)
          (neErase (cyclicPerm hp w (shiftIdxInv hp i)) x h2') =
          cyclicPerm hp (Function.update w i (neErase (w i) x h2)) := by
        rw [hne]
        funext k
        by_cases hk : k = shiftIdxInv hp i
        · subst hk; simp [cyclicPerm, shiftIdx_inv]
        · have hne2 : shiftIdx hp k ≠ i := fun h ↦ hk (by rw [← h, shiftIdxInv_inv])
          simp [cyclicPerm, Function.update_of_ne hk, Function.update_of_ne hne2]
      rw [hupd, hset]
      congr 1
      -- Compare Koszul signs: case i = last vs i < last
      let last : Fin p := ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩
      by_cases hil : i = last
      · subst hil
        have hinv : shiftIdxInv hp last = ⟨0, hp⟩ := shiftIdxInv_last hp
        have hpd0 : prefixDeg (cyclicPerm hp w) ⟨0, hp⟩ = 0 := by
          unfold prefixDeg
          have hem : Finset.univ.filter (· < (⟨0, hp⟩ : Fin p)) = ∅ := by
            ext k; simp [Fin.lt_def]
          rw [hem, Finset.sum_empty]
        rw [hinv, hpd0, zero_add]
        unfold cyclicSign
        have hpd_upd : prefixDeg (Function.update w last (neErase (w last) x h2)) last =
            prefixDeg w last := prefixDeg_update_of_le w le_rfl _
        rw [hpd_upd, Function.update_self]
        have hdeg := neDeg_neErase (w last) hx h2
        rw [← zSign_add, ← zSign_add]
        congr 1
        have hpar : neDeg (w last) * prefixDeg w last =
            (neDeg (neErase (w last) x h2) + 1) * prefixDeg w last := by rw [hdeg]
        rw [hpar, add_mul, one_mul]
        ring
      · have hilt : i.val + 1 < p := by
          have := i.isLt
          have hne : i.val ≠ p - 1 := fun h ↦ hil (Fin.ext h)
          omega
        rw [prefixDeg_cyclicPerm_of_lt hp w hilt]
        unfold cyclicSign
        have hlast_upd : Function.update w i (neErase (w i) x h2) last = w last :=
          Function.update_of_ne (Ne.symm hil) _ _
        have hpd_last := prefixDeg_update_of_lt w (show i < last by simp [last, Fin.lt_def]; omega)
          hx h2
        rw [hlast_upd, ← zSign_add, ← zSign_add]
        -- Goal: zSign (A) = zSign (B) where A and B have the same parity!
        have heq :
            neDeg (w last) * prefixDeg w last +
              (neDeg (w last) + prefixDeg w i + rankIn (w i).1 x) =
            prefixDeg w i + rankIn (w i).1 x +
              neDeg (w last) * prefixDeg (Function.update w i (neErase (w i) x h2)) last +
              2 * neDeg (w last) := by
          have h1 : neDeg (w last) * prefixDeg w last =
              neDeg (w last) * (prefixDeg (Function.update w i (neErase (w i) x h2)) last + 1) :=
            by rw [hpd_last]
          rw [h1]; ring
        conv_rhs => rw [heq, zSign_add, zSign_even (even_two_mul _), mul_one]
    · have h2' : ¬ 2 ≤ (cyclicPerm hp w (shiftIdxInv hp i)).1.card := by rwa [hci]
      simp only [h2, h2', ↓reduceDIte, map_zero, smul_zero]

lemma cyclicShift_pow_comm_dTensor {a p : ℕ} (hp : 0 < p) (k : ℕ) (v : CubeChains a p) :
    dTensor (((cyclicShift hp) ^ k) v) = ((cyclicShift hp) ^ k) (dTensor v) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, dTensor_cyclicShift, ih]

/-- `dTensor` commutes with `cyclicNorm` (`\label{lem:sct-wcd-comm}`). -/
theorem dTensor_cyclicNorm {a p : ℕ} (hp : 0 < p) (v : CubeChains a p) :
    dTensor (cyclicNorm hp v) = cyclicNorm hp (dTensor v) := by
  unfold cyclicNorm
  simp only [LinearMap.sum_apply, map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ cyclicShift_pow_comm_dTensor hp k v

/-- Explicit action of `(cyclicShift hp) ^ k` on a basis element for `k ≤ p`
(`\label{lem:sct-wcd-comm}`). -/
theorem cyclicShift_pow_single {a p : ℕ} (hp : 0 < p) (w : CubeBasis a p) {k : ℕ} (hk : k ≤ p) :
    ((cyclicShift hp) ^ k) (Finsupp.single w 1) =
      Finsupp.single (fun i : Fin p ↦ w ⟨(i.val + p - k) % p, Nat.mod_lt _ hp⟩)
        (zSign ((∑ i ∈ Finset.univ.filter (fun i : Fin p ↦ p - k ≤ i.val), neDeg (w i)) *
          (∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ j.val < p - k), neDeg (w j)))) := by
  induction k with
  | zero =>
    simp only [pow_zero, one_apply_eq_self, Nat.sub_zero, Nat.add_mod_right]
    have h1 : (fun i : Fin p ↦ w ⟨i.val % p, Nat.mod_lt _ hp⟩) = w :=
      funext fun i ↦ congrArg w (Fin.ext (Nat.mod_eq_of_lt i.isLt))
    have h2 : Finset.univ.filter (fun i : Fin p ↦ p ≤ i.val) = ∅ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_le]; exact i.isLt
    rw [h1, h2, Finset.sum_empty, zero_mul, zSign_zero]
  | succ k ih =>
    have hk' : k ≤ p := Nat.le_of_succ_le hk
    rw [pow_succ', mul_apply_eq_comp, ih hk', cyclicShift_single]
    have hperm :
        cyclicPerm hp (fun i : Fin p ↦ w ⟨(i.val + p - k) % p, Nat.mod_lt _ hp⟩) =
          (fun i : Fin p ↦ w ⟨(i.val + p - (k + 1)) % p, Nat.mod_lt _ hp⟩) := by
      funext i
      simp only [cyclicPerm, shiftIdx]
      congr 1; apply Fin.ext; dsimp only
      by_cases hi : i.val = 0
      · rw [hi, zero_add, Nat.mod_eq_of_lt (show p - 1 < p by omega),
          show p - 1 + p - k = (p - (k + 1)) + p by omega, Nat.add_mod_right]
      · rw [show i.val + p - 1 = (i.val - 1) + p by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (show i.val - 1 < p by omega)]
        congr 1; omega
    rw [hperm]
    congr 1
    set w_k : CubeBasis a p := fun i : Fin p ↦ w ⟨(i.val + p - k) % p, Nat.mod_lt _ hp⟩
    let idx0 : Fin p := ⟨p - (k + 1), by omega⟩
    have hlast : w_k ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩ = w idx0 := by
      simp only [w_k, idx0]
      congr 1; apply Fin.ext; dsimp only
      rw [show p - 1 + p - k = (p - (k + 1)) + p by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    have hpd_eq : prefixDeg w_k ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩ =
        (∑ i ∈ Finset.univ.filter (fun i : Fin p ↦ p - k ≤ i.val), neDeg (w i)) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ j.val < p - (k + 1)), neDeg (w j)) := by
      have htot : totDeg w_k = totDeg w := by
        unfold totDeg
        exact Fintype.sum_equiv
          { toFun := fun i : Fin p ↦ ⟨(i.val + p - k) % p, Nat.mod_lt _ hp⟩
            invFun := fun j : Fin p ↦ ⟨(j.val + k) % p, Nat.mod_lt _ hp⟩
            left_inv := fun i ↦ Fin.ext <| by
              dsimp only
              by_cases h : i.val < k
              · rw [show i.val + p - k = p - (k - i.val) by omega,
                  Nat.mod_eq_of_lt (show p - (k - i.val) < p by omega),
                  show p - (k - i.val) + k = i.val + p by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
              · rw [show i.val + p - k = (i.val - k) + p by omega, Nat.add_mod_right,
                  Nat.mod_eq_of_lt (show i.val - k < p by omega), Nat.sub_add_cancel (by omega),
                  Nat.mod_eq_of_lt i.isLt]
            right_inv := fun j ↦ Fin.ext <| by
              dsimp only
              by_cases h : j.val + k < p
              · rw [Nat.mod_eq_of_lt h, show j.val + k + p - k = j.val + p by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
              · rw [show j.val + k = (j.val + k - p) + p by omega, Nat.add_mod_right,
                  Nat.mod_eq_of_lt (show j.val + k - p < p by omega),
                  show j.val + k - p + p - k = j.val by omega,
                  Nat.mod_eq_of_lt j.isLt] } _ _ fun _ ↦ rfl
      have hsplit : totDeg w = neDeg (w idx0) +
          ((∑ i ∈ Finset.univ.filter (fun i : Fin p ↦ p - k ≤ i.val), neDeg (w i)) +
           (∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ j.val < p - (k + 1)), neDeg (w j))) := by
        unfold totDeg
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ idx0)]
        congr 1
        rw [← Finset.sum_union]
        · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext j; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
            Finset.mem_filter, true_and, ne_eq, Fin.ext_iff, idx0]
          omega
        · rw [Finset.disjoint_filter]
          intro j _ h1 h2; omega
      have h1 := totDeg_eq_last_add_prefixDeg hp w_k
      rw [htot, hlast] at h1
      omega
    set S1 := ∑ i ∈ Finset.univ.filter (fun i : Fin p ↦ p - k ≤ i.val), neDeg (w i)
    set S2 := ∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ j.val < p - (k + 1)), neDeg (w j)
    have hS1' : ∑ i ∈ Finset.univ.filter (fun i : Fin p ↦ p - (k + 1) ≤ i.val), neDeg (w i) =
        neDeg (w idx0) + S1 := by
      have hmem : idx0 ∈ Finset.univ.filter (fun i : Fin p ↦ p - (k + 1) ≤ i.val) :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp [idx0]⟩
      rw [← Finset.add_sum_erase _ _ hmem]
      congr 1
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext j; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
        ne_eq, Fin.ext_iff, idx0]; omega
    have hS2' : ∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ j.val < p - k), neDeg (w j) =
        neDeg (w idx0) + S2 := by
      have hmem : idx0 ∈ Finset.univ.filter (fun j : Fin p ↦ j.val < p - k) :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp [idx0]; omega⟩
      rw [← Finset.add_sum_erase _ _ hmem]
      congr 1
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext j; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
        ne_eq, Fin.ext_iff, idx0]; omega
    unfold cyclicSign
    rw [hlast, hpd_eq, hS1', hS2', ← zSign_add]
    have hdiff : S1 * (neDeg (w idx0) + S2) + neDeg (w idx0) * (S1 + S2) =
        (neDeg (w idx0) + S1) * S2 + 2 * (S1 * neDeg (w idx0)) := by ring
    rw [hdiff, zSign_add, zSign_even (even_two_mul _), mul_one]

/-- `(cyclicShift hp) ^ p = id` on every basis element of `CubeChains a p` over exact `ℤ`
(`\label{lem:sct-wcd-comm}`). -/
theorem cyclicShift_pow_p_single {a p : ℕ} (hp : 0 < p) (w : CubeBasis a p) :
    ((cyclicShift hp) ^ p) (Finsupp.single w 1) = Finsupp.single w 1 := by
  have hp_eq := cyclicShift_pow_single hp w le_rfl
  have h0 : (fun i : Fin p ↦ w ⟨(i.val + p - p) % p, Nat.mod_lt _ hp⟩) = w :=
    funext fun i ↦ congrArg w (Fin.ext (by simp [Nat.mod_eq_of_lt i.isLt]))
  have hem : Finset.univ.filter (fun j : Fin p ↦ j.val < p - p) = ∅ := by
    ext j; simp
  simpa only [h0, hem, Finset.sum_empty, mul_zero, zSign_zero] using hp_eq

/-- `(cyclicShift hp) ^ p = id` on all of `CubeChains a p` (`\label{lem:sct-wcd-comm}`). -/
theorem cyclicShift_pow_p {a p : ℕ} (hp : 0 < p) (v : CubeChains a p) :
    ((cyclicShift hp) ^ p) v = v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, hx, hy]
  | single w c =>
    rw [show Finsupp.single w c = c • Finsupp.single w 1 by simp, map_smul,
      cyclicShift_pow_p_single]

/-- `(σ - 1) ∘ N = 0` on `CubeChains a p` (`\label{lem:sct-wcd-comm}`). -/
theorem cyclicShift_sub_id_cyclicNorm {a p : ℕ} (hp : 0 < p) (v : CubeChains a p) :
    cyclicShift hp (cyclicNorm hp v) - cyclicNorm hp v = 0 := by
  unfold cyclicNorm
  simp only [LinearMap.sum_apply, map_sum]
  have hshift : ∑ k ∈ Finset.range p, cyclicShift hp (((cyclicShift hp) ^ k) v) =
      ∑ k ∈ Finset.range p, ((cyclicShift hp) ^ (k + 1)) v := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pow_succ', mul_apply_eq_comp]
  rw [hshift, ← Finset.sum_sub_distrib,
    Finset.sum_range_sub (fun k ↦ ((cyclicShift hp) ^ k) v) p,
    cyclicShift_pow_p hp v, pow_zero, one_apply_eq_self, sub_self]

/-- `N ∘ (σ - 1) = 0` on `CubeChains a p` (`\label{lem:sct-wcd-comm}`). -/
theorem cyclicNorm_cyclicShift_sub_id {a p : ℕ} (hp : 0 < p) (v : CubeChains a p) :
    cyclicNorm hp (cyclicShift hp v - v) = 0 := by
  rw [map_sub]
  unfold cyclicNorm
  simp only [LinearMap.sum_apply]
  have hshift : ∑ k ∈ Finset.range p, ((cyclicShift hp) ^ k) (cyclicShift hp v) =
      ∑ k ∈ Finset.range p, ((cyclicShift hp) ^ (k + 1)) v := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pow_succ, mul_apply_eq_comp]
  rw [hshift, ← Finset.sum_sub_distrib,
    Finset.sum_range_sub (fun k ↦ ((cyclicShift hp) ^ k) v) p,
    cyclicShift_pow_p hp v, pow_zero, one_apply_eq_self, sub_self]

/-- Simplicial coface map `Fin (a + 1) → Fin (a + 2)` skipping `i : Fin (a + 2)`. -/
def cofaceMap {a : ℕ} (i : Fin (a + 2)) : Fin (a + 1) ↪o Fin (a + 2) :=
  Fin.succAboveOrderEmb i

@[simp] theorem cofaceMap_apply {a : ℕ} (i : Fin (a + 2)) (x : Fin (a + 1)) :
    cofaceMap i x = i.succAbove x := by rfl

/-- Image of a nonempty face `s : NEFinset a` under `cofaceMap i`. -/
def neCoface {a : ℕ} (i : Fin (a + 2)) (s : NEFinset a) : NEFinset (a + 1) :=
  ⟨s.1.map (cofaceMap i).toEmbedding, ⟨cofaceMap i s.2.choose,
    Finset.mem_map.2 ⟨s.2.choose, s.2.choose_spec, rfl⟩⟩⟩

@[simp] theorem neCoface_val {a : ℕ} (i : Fin (a + 2)) (s : NEFinset a) :
    (neCoface i s).1 = s.1.map (cofaceMap i).toEmbedding := by rfl

/-- Coface map on basis tuples `CubeBasis a p → CubeBasis (a + 1) p`. -/
def basisCoface {a p : ℕ} (i : Fin (a + 2)) (w : CubeBasis a p) : CubeBasis (a + 1) p :=
  fun j ↦ neCoface i (w j)

@[simp] theorem basisCoface_apply {a p : ℕ} (i : Fin (a + 2)) (w : CubeBasis a p) (j : Fin p) :
    basisCoface i w j = neCoface i (w j) := by rfl

/-- Linear coface map `(δ_i)_*^{⊗ p} : CubeChains a p →ₗ[ℤ] CubeChains (a + 1) p`
(`\label{def:sct-wcd-chains}`). -/
def faceMap {a p : ℕ} (i : Fin (a + 2)) : CubeChains a p →ₗ[ℤ] CubeChains (a + 1) p :=
  Finsupp.lsum ℤ fun w ↦
    zScale (Finsupp.single (basisCoface i w) 1)

theorem faceMap_single {a p : ℕ} (i : Fin (a + 2)) (w : CubeBasis a p) (c : ℤ) :
    faceMap i (Finsupp.single w c) = Finsupp.single (basisCoface i w) c := by
  simp [faceMap, Finsupp.smul_single]

lemma neDeg_neCoface {a : ℕ} (i : Fin (a + 2)) (s : NEFinset a) :
    neDeg (neCoface i s) = neDeg s := by
  simp [neDeg, neCoface]

lemma totDeg_basisCoface {a p : ℕ} (i : Fin (a + 2)) (w : CubeBasis a p) :
    totDeg (basisCoface i w) = totDeg w := by
  simp [totDeg, basisCoface, neDeg_neCoface]

lemma prefixDeg_basisCoface {a p : ℕ} (i : Fin (a + 2)) (w : CubeBasis a p) (j : Fin p) :
    prefixDeg (basisCoface i w) j = prefixDeg w j := by
  simp [prefixDeg, basisCoface, neDeg_neCoface]

/-- `faceMap i` commutes with `dTensor` (`\label{lem:sct-wcd-comm}`). -/
theorem dTensor_faceMap {a p : ℕ} (i : Fin (a + 2)) (v : CubeChains a p) :
    dTensor (faceMap i v) = faceMap i (dTensor v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | single w c =>
    rw [faceMap_single, dTensor_single, dTensor_single, map_smul, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcard : (basisCoface i w j).1.card = (w j).1.card := Finset.card_map _
    by_cases h2 : 2 ≤ (w j).1.card
    · have h2' : 2 ≤ (basisCoface i w j).1.card := hcard.symm ▸ h2
      simp only [h2, h2', ↓reduceDIte, map_sum]
      change ∑ y ∈ (w j).1.map (cofaceMap i).toEmbedding, _ = _
      rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [faceMap_single, prefixDeg_basisCoface]
      have hrk : rankIn (basisCoface i w j).1 (cofaceMap i x) = rankIn (w j).1 x := by
        unfold rankIn basisCoface neCoface
        dsimp only
        rw [← Finset.card_map (cofaceMap i).toEmbedding]
        congr 1; ext y
        simp only [Finset.mem_filter, Finset.mem_map, RelEmbedding.coe_toEmbedding]
        constructor
        · rintro ⟨⟨z, hz, rfl⟩, hlt⟩
          exact ⟨z, ⟨hz, (cofaceMap i).lt_iff_lt.1 hlt⟩, rfl⟩
        · rintro ⟨z, ⟨hz, hlt⟩, rfl⟩
          exact ⟨⟨z, hz, rfl⟩, (cofaceMap i).lt_iff_lt.2 hlt⟩
      have hupd : Function.update (basisCoface i w) j
            (neErase (basisCoface i w j) (cofaceMap i x) h2') =
          basisCoface i (Function.update w j (neErase (w j) x h2)) := by
        funext k
        by_cases hk : k = j
        · subst hk
          simp only [Function.update_self, basisCoface, neErase, neCoface]
          apply Subtype.ext; dsimp only
          rw [Finset.map_erase, RelEmbedding.coe_toEmbedding]
        · simp [basisCoface, Function.update_of_ne hk]
      simp only [RelEmbedding.coe_toEmbedding]
      rw [hupd, hrk]
    · have h2' : ¬ 2 ≤ (basisCoface i w j).1.card := by omega
      simp only [h2, h2', ↓reduceDIte, map_zero]

/-- `faceMap i` commutes with `cyclicShift` (`\label{lem:sct-wcd-comm}`). -/
theorem cyclicShift_faceMap {a p : ℕ} (hp : 0 < p) (i : Fin (a + 2)) (v : CubeChains a p) :
    cyclicShift hp (faceMap i v) = faceMap i (cyclicShift hp v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | single w c =>
    rw [faceMap_single, cyclicShift_single, cyclicShift_single, faceMap_single]
    have hperm : cyclicPerm hp (basisCoface i w) = basisCoface i (cyclicPerm hp w) := rfl
    have hsgn : cyclicSign hp (basisCoface i w) = cyclicSign hp w := by
      simp [cyclicSign, basisCoface, neDeg_neCoface, prefixDeg_basisCoface]
    rw [hperm, hsgn]

theorem cyclicNorm_faceMap {a p : ℕ} (hp : 0 < p) (i : Fin (a + 2)) (v : CubeChains a p) :
    cyclicNorm hp (faceMap i v) = faceMap i (cyclicNorm hp v) := by
  have hpow (k : ℕ) :
      ((cyclicShift hp) ^ k) (faceMap i v) = faceMap i (((cyclicShift hp) ^ k) v) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih, cyclicShift_faceMap]
  unfold cyclicNorm
  simp only [LinearMap.sum_apply, map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ hpow k

private lemma succAbove_succAbove_le {n : ℕ} {i j : Fin (n + 2)} (h : i.val ≤ j.val)
    (x : Fin (n + 1)) :
    i.castSucc.succAbove (j.succAbove x) = j.succ.succAbove (i.succAbove x) := by
  ext
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ] at * <;> omega

/-- Simplicial identity `∑_i (-1)^i faceMap i (∑_j (-1)^j faceMap j v) = 0`
(`\label{lem:sct-wcd-comm}`). -/
theorem alternating_faceMap_comp {a p : ℕ} (v : CubeChains a p) :
    ∑ i : Fin (a + 3), zSign i.val • faceMap i
        (∑ j : Fin (a + 2), zSign j.val • faceMap j v) = 0 := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, smul_add, Finset.sum_add_distrib] at hx hy ⊢
    rw [hx, hy, add_zero]
  | single w c =>
    have hrew :
        (∑ i : Fin (a + 3), zSign i.val • faceMap i
          (∑ j : Fin (a + 2), zSign j.val • faceMap j (Finsupp.single w c))) =
        ∑ i : Fin (a + 3), ∑ j : Fin (a + 2),
          Finsupp.single (basisCoface i (basisCoface j w))
            (c * (zSign i.val * zSign j.val)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, faceMap_single, faceMap_single, Finsupp.smul_single, Finsupp.smul_single,
        smul_eq_mul, smul_eq_mul]
      congr 1; ring
    rw [hrew]
    -- Involution pairing (i, j) with (j.castSucc, i.pred) for j.castSucc < i
    let F : Fin (a + 3) × Fin (a + 2) → CubeChains (a + 2) p := fun pq ↦
      Finsupp.single (basisCoface pq.1 (basisCoface pq.2 w))
        (c * (zSign pq.1.val * zSign pq.2.val))
    rw [← Finset.sum_product']
    let swap : Fin (a + 3) × Fin (a + 2) → Fin (a + 3) × Fin (a + 2) := fun ⟨i, j⟩ ↦
      if h : i.val ≤ j.val then
        (j.succ, ⟨i.val, by omega⟩)
      else
        (j.castSucc, ⟨i.val - 1, by omega⟩)
    have hinv : ∀ pq, swap (swap pq) = pq := fun ⟨i, j⟩ ↦ by
      dsimp only [swap]
      by_cases h : i.val ≤ j.val
      · simp only [h, ↓reduceDIte]
        have h' : ¬ j.succ.val ≤ i.val := by simp only [Fin.val_succ]; omega
        simp only [h', ↓reduceDIte]
        ext <;> simp
      · simp only [h, ↓reduceDIte]
        have h' : j.castSucc.val ≤ i.val - 1 := by simp only [Fin.val_castSucc]; omega
        simp only [h', ↓reduceDIte]
        ext <;> simp; omega
    have hanti : ∀ pq, F (swap pq) = -F pq := fun ⟨i, j⟩ ↦ by
      dsimp only [swap, F]
      by_cases h : i.val ≤ j.val
      · simp only [h, ↓reduceDIte]
        have hcomp : basisCoface j.succ (basisCoface ⟨i.val, by omega⟩ w) =
            basisCoface i (basisCoface j w) := by
          funext k; apply Subtype.ext
          change ((w k).1.map _).map _ = ((w k).1.map _).map _
          rw [Finset.map_map, Finset.map_map]
          congr 1; ext x
          simp only [Function.Embedding.trans_apply, RelEmbedding.coe_toEmbedding, cofaceMap,
            Fin.succAboveOrderEmb_apply]
          have h1 := succAbove_succAbove_le (i := (⟨i.val, by omega⟩ : Fin (a + 2))) (j := j) h x
          have hcast : (⟨i.val, by omega⟩ : Fin (a + 2)).castSucc = i := Fin.ext rfl
          rw [hcast] at h1
          exact congrArg Fin.val h1.symm
        rw [hcomp, ← Finsupp.single_neg]
        congr 1
        simp only [Fin.val_succ, zSign_succ]
        ring
      · simp only [h, ↓reduceDIte]
        have hcomp : basisCoface j.castSucc (basisCoface ⟨i.val - 1, by omega⟩ w) =
            basisCoface i (basisCoface j w) := by
          funext k; apply Subtype.ext
          change ((w k).1.map _).map _ = ((w k).1.map _).map _
          rw [Finset.map_map, Finset.map_map]
          congr 1; ext x
          simp only [Function.Embedding.trans_apply, RelEmbedding.coe_toEmbedding, cofaceMap,
            Fin.succAboveOrderEmb_apply]
          have h1 := succAbove_succAbove_le (i := j) (j := (⟨i.val - 1, by omega⟩ : Fin (a + 2)))
            (by dsimp only; omega) x
          have hsucc : (⟨i.val - 1, by omega⟩ : Fin (a + 2)).succ = i := by
            ext; simp only [Fin.val_succ]; omega
          rw [hsucc] at h1
          exact congrArg Fin.val h1
        rw [hcomp, ← Finsupp.single_neg]
        congr 1
        simp only [Fin.val_castSucc]
        have hi : i.val = (i.val - 1) + 1 := by omega
        conv_rhs => rw [hi, zSign_succ]
        ring
    have h2 : (2 : ℤ) • (∑ pq ∈ Finset.univ ×ˢ Finset.univ, F pq) = 0 := by
      rw [show (Finset.univ : Finset (Fin (a + 3))) ×ˢ (Finset.univ : Finset (Fin (a + 2))) =
        Finset.univ from Finset.univ_product_univ, two_zsmul]
      conv_lhs =>
        arg 2
        rw [Fintype.sum_equiv ⟨swap, swap, hinv, hinv⟩ F (fun pq ↦ F (swap pq))
          (fun pq ↦ by simp [hinv])]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun pq _ ↦ by rw [hanti pq, add_neg_cancel]
    ext u
    have hu := congrArg (fun f : CubeChains (a + 2) p ↦ f u) h2
    simp only [F, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.coe_zero,
      Pi.zero_apply] at hu ⊢
    omega

/-- Vertex-`0` augmentation `ε_⊗ : CubeChains a p →ₗ[ℤ] ℤ` returning `1` on degree-`0` tuples. -/
def cubeAug {a p : ℕ} : CubeChains a p →ₗ[ℤ] ℤ :=
  Finsupp.lsum ℤ fun w ↦
    zScale (if totDeg w = 0 then (1 : ℤ) else 0)

theorem cubeAug_single {a p : ℕ} (w : CubeBasis a p) (c : ℤ) :
    cubeAug (Finsupp.single w c) = if totDeg w = 0 then c else 0 := by
  simp only [cubeAug, Finsupp.lsum_single, zScale_apply, smul_eq_mul]
  split_ifs <;> simp

/-- The base vertex tuple `fun _ ↦ {0}` in `CubeBasis a p`. -/
def baseVertexTuple (a p : ℕ) : CubeBasis a p :=
  fun _ ↦ neSingleton (0 : Fin (a + 1))

@[simp] theorem baseVertexTuple_apply (a p : ℕ) (i : Fin p) :
    baseVertexTuple a p i = neSingleton (0 : Fin (a + 1)) := by rfl

end TensorChains


/-! ### Section 2: Ground Witnesses and Sharpness -/

section GroundAndSharpness

/-- Ground witnesses and sharpness for `WreathCubeDiagonal`:
1. `dTensor (dTensor v) = 0` on `CubeChains 1 2`;
2. `(cyclicShift _)^3 = id` on `CubeChains 1 3`;
3. Sharpness: `neDeg (neUniv 1) = 1 ≠ 0` so `cubeAug` vanishes on `[0, 1]^2`. -/
theorem ground_and_sharpness_wreathCubeDiagonal :
    dTensor (dTensor (Finsupp.single (fun _ : Fin 2 ↦ neUniv 1) (1 : ℤ))) = 0 ∧
      ((cyclicShift (by omega : 0 < 3)) ^ 3)
        (Finsupp.single (fun _ : Fin 3 ↦ neUniv 1) (1 : ℤ)) =
        Finsupp.single (fun _ : Fin 3 ↦ neUniv 1) (1 : ℤ) ∧
      cubeAug (Finsupp.single (fun _ : Fin 2 ↦ neUniv 1) (1 : ℤ)) = 0 := by
  refine ⟨dTensor_dTensor _, cyclicShift_pow_p_single (by omega) _, ?_⟩
  simp only [cubeAug, Finsupp.lsum_single, zScale_apply, smul_eq_mul, one_mul]
  have hdeg : totDeg (fun _ : Fin 2 ↦ neUniv 1) = 2 := by
    simp [totDeg, neDeg, neUniv]
  rw [hdeg]; decide

end GroundAndSharpness

end PaperLib.NumberTheory.Iwasawa.SouleChernTower.WreathCubeDiagonal
