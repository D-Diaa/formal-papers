/-
Copyright (c) 2026 PaperLib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PaperLib Authors
-/
module

public import PaperLib.AlgebraicTopology.SteenrodAlgebra.AcyclicModels

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Explicit $V_4$-Equivariant Chain Homotopy for the Adem Relations

We construct the explicit closed-form $V_4$-equivariant chain family `ademPsi` on `Chain₄ K` using
Steenrod's iterated higher diagonals `iterDiag` and binomial coefficient operators `ademCoeffOp` in
the group algebra $(\mathbb{Z}/2\mathbb{Z})[\tau_1, \tau_2]$, verify its $V_4$ boundary identity
term-by-term via Pascal's identity, and apply `exists_v4_homotopy` to obtain a natural
$V_4$-homotopy connecting `ademPsi` to its transposed family `ademPsi' = τ_{23} ∘ ademPsi`.

## Main definitions and results

* `ademCoeffOp`: binomial operator in $(\mathbb{Z}/2\mathbb{Z})[\tau_1, \tau_2]$ governing the
  iterated Steenrod diagonal expansion.
* `ademPsi`, `ademPsi'`: the explicit $V_4$-equivariant families on `Chain₄ K`.
* `ademPsi_boundary`: term-by-term proof of the $V_4$ boundary identity for `ademPsi`.
* `exists_adem_homotopy`: natural $V_4$-homotopy between `ademPsi` and `ademPsi'`.
* `evalQuad_ademCoeffOp_diag`: collapse of `ademCoeffOp` to `Nat.choose a r * Nat.choose b r` on
  `evalQuad u u u u`.

## References

* J. Adem, *The iteration of the Steenrod squares in algebraic topology*, Proc. Nat. Acad. Sci.
  U.S.A. **38** (1952), 720–726.
* N. E. Steenrod, *Products of cocycles and extensions of mappings*, Ann. of Math. (2) **48**
  (1947), 290–320.
* N. E. Steenrod and D. B. A. Epstein, *Cohomology Operations*, Annals of Mathematics Studies
  **50**, Princeton University Press, 1962.
* S. R. Bullett and I. G. Macdonald, *On the Adem relations*, Topology **21** (1982), 329–332.
-/

public section

noncomputable section

open CategoryTheory Simplicial Opposite

namespace PaperLib.AlgebraicTopology.SteenrodAlgebra

/-- Binomial operator in $(\mathbb{Z}/2\mathbb{Z})[\tau_1, \tau_2]$ used to assemble the
$V_4$-equivariant Adem family from `iterDiag K c a b`. -/
def ademCoeffOp (K : SSet.{0}) (c a b r : ℕ) : Chain₄ K →ₗ[ZMod 2] Chain₄ K :=
  if Even c then
    ((Nat.choose (a + 1) (r + 1) * Nat.choose b r : ℕ) : ZMod 2) • LinearMap.id +
      ((Nat.choose a (r + 1) * Nat.choose b r : ℕ) : ZMod 2) • tau₂ K
  else
    ((Nat.choose (b + 1) (r + 1) * Nat.choose a r : ℕ) : ZMod 2) • LinearMap.id +
      ((Nat.choose b (r + 1) * Nat.choose a r : ℕ) : ZMod 2) • tau₁ K

theorem mapQuad_ademCoeffOp {K L : SSet.{0}} (f : K ⟶ L) (c a b r : ℕ) (z : Chain₄ K) :
    mapQuad f (ademCoeffOp K c a b r z) = ademCoeffOp L c a b r (mapQuad f z) := by
  unfold ademCoeffOp; split_ifs <;>
    simp [LinearMap.add_apply, map_add, map_smul, mapQuad_tau₁, mapQuad_tau₂]

theorem dQuad_ademCoeffOp (K : SSet.{0}) (c a b r : ℕ) (z : Chain₄ K) :
    dQuad K (ademCoeffOp K c a b r z) = ademCoeffOp K c a b r (dQuad K z) := by
  unfold ademCoeffOp; split_ifs <;>
    simp [LinearMap.add_apply, map_add, map_smul, dQuad_tau₁, dQuad_tau₂]

theorem supportedInDeg_ademCoeffOp {K : SSet.{0}} {c a b r N : ℕ} {z : Chain₄ K}
    (hz : SupportedInDeg K N z) : SupportedInDeg K N (ademCoeffOp K c a b r z) := by
  unfold ademCoeffOp; split_ifs
  · exact supportedInDeg_add (supportedInDeg_smul _ hz)
      (supportedInDeg_smul _ (supportedInDeg_tau₂ hz))
  · exact supportedInDeg_add (supportedInDeg_smul _ hz)
      (supportedInDeg_smul _ (supportedInDeg_tau₁ hz))

theorem ademCoeffOp_tau₁ (K : SSet.{0}) (c a b r : ℕ) (z : Chain₄ K) :
    ademCoeffOp K c a b r (tau₁ K z) = tau₁ K (ademCoeffOp K c a b r z) := by
  unfold ademCoeffOp; split_ifs
  · simp [LinearMap.add_apply, map_add, map_smul, tau₁_tau₂, tau₂_tau₁]
  · simp [LinearMap.add_apply, map_add, map_smul]

theorem ademCoeffOp_tau₂ (K : SSet.{0}) (c a b r : ℕ) (z : Chain₄ K) :
    ademCoeffOp K c a b r (tau₂ K z) = tau₂ K (ademCoeffOp K c a b r z) := by
  unfold ademCoeffOp; split_ifs
  · simp [LinearMap.add_apply, map_add, map_smul]
  · simp [LinearMap.add_apply, map_add, map_smul, tau₁_tau₂, tau₂_tau₁]

theorem ademCoeffOp_beta₄ (K : SSet.{0}) (c a b r : ℕ) (z : Chain₄ K) :
    ademCoeffOp K (c + 1) b a r (beta₄ K z) = beta₄ K (ademCoeffOp K c a b r z) := by
  unfold ademCoeffOp
  by_cases hc : Even c
  · have hc1 : ¬ Even (c + 1) := by intro h; exact absurd (Nat.even_add_one.mp h) (not_not.mpr hc)
    simp [hc, hc1, LinearMap.add_apply, map_add, map_smul, beta₄_tau₂]
  · have hc1 : Even (c + 1) := Nat.even_add_one.mpr hc
    simp [hc, hc1, LinearMap.add_apply, map_add, map_smul, beta₄_tau₁]

theorem ademCoeffOp_zero_of_lt (K : SSet.{0}) {c a b r : ℕ} (h : a + b < r) (z : Chain₄ K) :
    ademCoeffOp K c a b r z = 0 := by
  unfold ademCoeffOp; split_ifs
  · have hb : Nat.choose b r = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [hb]
  · have ha : Nat.choose a r = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [ha]

/-- On `evalQuad u u u u`, `ademCoeffOp K c a b r` collapses to `C(a, r) * C(b, r)`
independently of the parity of `c`. -/
theorem evalQuad_ademCoeffOp_diag {K : SSet.{0}} {n : ℕ} (u : K _⦋n⦌ → ZMod 2)
    (c a b r : ℕ) (z : Chain₄ K) :
    evalQuad u u u u (ademCoeffOp K c a b r z) =
      ((Nat.choose a r * Nat.choose b r : ℕ) : ZMod 2) * evalQuad u u u u z := by
  unfold ademCoeffOp; split_ifs
  · simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, map_add, map_smul,
      evalQuad_tau₂, smul_eq_mul, ← add_mul]
    congr 1
    have hp : (Nat.choose (a + 1) (r + 1) : ZMod 2) =
        (Nat.choose a (r + 1) : ZMod 2) + (Nat.choose a r : ZMod 2) := by
      rw [Nat.choose_succ_succ, Nat.cast_add]; ring
    push_cast
    rw [hp]
    have h2 : ∀ x : ZMod 2, x + x = 0 := fun x ↦ by
      have : x + x = (2 : ZMod 2) * x := by ring
      rw [this]; decide +revert
    calc ((Nat.choose a (r + 1) : ZMod 2) + (Nat.choose a r : ZMod 2)) * (Nat.choose b r : ZMod 2) +
          (Nat.choose a (r + 1) : ZMod 2) * (Nat.choose b r : ZMod 2)
        = ((Nat.choose a (r + 1) : ZMod 2) * (Nat.choose b r : ZMod 2) +
            (Nat.choose a (r + 1) : ZMod 2) * (Nat.choose b r : ZMod 2)) +
          (Nat.choose a r : ZMod 2) * (Nat.choose b r : ZMod 2) := by ring
      _ = (Nat.choose a r : ZMod 2) * (Nat.choose b r : ZMod 2) := by rw [h2, zero_add]
  · simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, map_add, map_smul,
      evalQuad_tau₁, smul_eq_mul, ← add_mul]
    congr 1
    have hp : (Nat.choose (b + 1) (r + 1) : ZMod 2) =
        (Nat.choose b (r + 1) : ZMod 2) + (Nat.choose b r : ZMod 2) := by
      rw [Nat.choose_succ_succ, Nat.cast_add]; ring
    push_cast
    rw [hp]
    have h2 : ∀ x : ZMod 2, x + x = 0 := fun x ↦ by
      have : x + x = (2 : ZMod 2) * x := by ring
      rw [this]; decide +revert
    calc ((Nat.choose b (r + 1) : ZMod 2) + (Nat.choose b r : ZMod 2)) * (Nat.choose a r : ZMod 2) +
          (Nat.choose b (r + 1) : ZMod 2) * (Nat.choose a r : ZMod 2)
        = ((Nat.choose b (r + 1) : ZMod 2) * (Nat.choose a r : ZMod 2) +
            (Nat.choose b (r + 1) : ZMod 2) * (Nat.choose a r : ZMod 2)) +
          (Nat.choose a r : ZMod 2) * (Nat.choose b r : ZMod 2) := by ring
      _ = (Nat.choose a r : ZMod 2) * (Nat.choose b r : ZMod 2) := by rw [h2, zero_add]

private theorem zmod2_add_self_ring (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> decide

private theorem zmod2_choose_succ_succ (n k : ℕ) :
    (Nat.choose (n + 1) (k + 1) : ZMod 2) =
      (Nat.choose n k : ZMod 2) + (Nat.choose n (k + 1) : ZMod 2) := by
  rw [Nat.choose_succ_succ, Nat.cast_add]

private theorem linear_comb4_eq {K : SSet.{0}} (z : Chain₄ K)
    {c0 c1 c2 c3 d0 d1 d2 d3 : ZMod 2}
    (h0 : c0 = d0) (h1 : c1 = d1) (h2 : c2 = d2) (h3 : c3 = d3) :
    c0 • z + c1 • tau₁ K z + c2 • tau₂ K z + c3 • alpha₄ K z =
      d0 • z + d1 • tau₁ K z + d2 • tau₂ K z + d3 • alpha₄ K z := by
  rw [h0, h1, h2, h3]

private theorem alpha₄_tau₁_eq (K : SSet.{0}) (z : Chain₄ K) : alpha₄ K (tau₁ K z) = tau₂ K z := by
  rw [← tau₂_tau₁, tau₁_tau₁]

private theorem alpha₄_tau₂_eq (K : SSet.{0}) (z : Chain₄ K) : alpha₄ K (tau₂ K z) = tau₁ K z := by
  rw [← tau₁_tau₂, tau₂_tau₂]

/-- Base-case (`r = 0`) Pascal identity for `ademCoeffOp` in `(ZMod 2)[1, τ₁, τ₂, α]`. -/
private theorem ademCoeffOp_pascal_zero (K : SSet.{0}) (c a b : ℕ) (z : Chain₄ K) :
    (ademCoeffOp K c (a + 1) b 0 z + tau₁ K (ademCoeffOp K c (a + 1) b 0 z)) +
      (ademCoeffOp K c a (b + 1) 0 z + tau₂ K (ademCoeffOp K c a (b + 1) 0 z)) =
      ademCoeffOp K c a b 0 z + alpha₄ K (ademCoeffOp K c a b 0 z) := by
  unfold ademCoeffOp
  by_cases hc : Even c
  · simp only [hc, ↓reduceIte, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
      map_add, map_smul, tau₁_tau₂, tau₂_tau₂, alpha₄_tau₂_eq, Nat.choose_zero_right, mul_one,
      Nat.zero_add, Nat.choose_one_right, Nat.cast_add, Nat.cast_one]
    have hL : ∀ (x y p q : ZMod 2),
        ((x • z + y • tau₂ K z) + (x • tau₁ K z + y • alpha₄ K z)) +
          ((p • z + q • tau₂ K z) + (p • tau₂ K z + q • z)) =
        (x + p + q) • z + x • tau₁ K z + (y + p + q) • tau₂ K z + y • alpha₄ K z := fun _ _ _ _ ↦ by
      simp only [add_smul]; abel
    have hR : ∀ (u v : ZMod 2),
        (u • z + v • tau₂ K z) + (u • alpha₄ K z + v • tau₁ K z) =
        u • z + v • tau₁ K z + v • tau₂ K z + u • alpha₄ K z := fun _ _ ↦ by abel
    rw [hL, hR]
    refine linear_comb4_eq z ?_ ?_ ?_ rfl
    · have h2 : (1 : ZMod 2) + 1 = 0 := by decide
      calc ((a : ZMod 2) + 1 + 1) + ((a : ZMod 2) + 1) + (a : ZMod 2)
          = ((a : ZMod 2) + (a : ZMod 2)) + ((1 : ZMod 2) + 1) + ((a : ZMod 2) + 1) := by ring
        _ = (a : ZMod 2) + 1 := by rw [zmod2_add_self_ring, h2, zero_add, zero_add]
    · have h2 : (1 : ZMod 2) + 1 = 0 := by decide
      rw [add_assoc, h2, add_zero]
    · calc ((a : ZMod 2) + 1) + ((a : ZMod 2) + 1) + (a : ZMod 2)
          = (((a : ZMod 2) + 1) + ((a : ZMod 2) + 1)) + (a : ZMod 2) := by ring
        _ = (a : ZMod 2) := by rw [zmod2_add_self_ring, zero_add]
  · simp only [hc, ↓reduceIte, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
      map_add, map_smul, tau₁_tau₁, tau₂_tau₁, alpha₄_tau₁_eq, Nat.choose_zero_right, mul_one,
      Nat.zero_add, Nat.choose_one_right, Nat.cast_add, Nat.cast_one]
    have hL : ∀ (x y p q : ZMod 2),
        ((x • z + y • tau₁ K z) + (x • tau₁ K z + y • z)) +
          ((p • z + q • tau₁ K z) + (p • tau₂ K z + q • alpha₄ K z)) =
        (x + y + p) • z + (x + y + q) • tau₁ K z + p • tau₂ K z + q • alpha₄ K z := fun _ _ _ _ ↦ by
      simp only [add_smul]; abel
    have hR : ∀ (u v : ZMod 2),
        (u • z + v • tau₁ K z) + (u • alpha₄ K z + v • tau₂ K z) =
        u • z + v • tau₁ K z + v • tau₂ K z + u • alpha₄ K z := fun _ _ ↦ by abel
    rw [hL, hR]
    refine linear_comb4_eq z ?_ ?_ ?_ rfl
    · have h2 : (1 : ZMod 2) + 1 = 0 := by decide
      calc ((b : ZMod 2) + 1) + (b : ZMod 2) + ((b : ZMod 2) + 1 + 1)
          = ((b : ZMod 2) + (b : ZMod 2)) + ((1 : ZMod 2) + 1) + ((b : ZMod 2) + 1) := by ring
        _ = (b : ZMod 2) + 1 := by rw [zmod2_add_self_ring, h2, zero_add, zero_add]
    · calc ((b : ZMod 2) + 1) + (b : ZMod 2) + ((b : ZMod 2) + 1)
          = (((b : ZMod 2) + 1) + ((b : ZMod 2) + 1)) + (b : ZMod 2) := by ring
        _ = (b : ZMod 2) := by rw [zmod2_add_self_ring, zero_add]
    · have h2 : (1 : ZMod 2) + 1 = 0 := by decide
      rw [add_assoc, h2, add_zero]

/-- Inductive (`r + 1`) Pascal identity for `ademCoeffOp` in `(ZMod 2)[1, τ₁, τ₂, α]`. -/
private theorem ademCoeffOp_pascal_succ (K : SSet.{0}) (c a b r : ℕ) (z : Chain₄ K) :
    (ademCoeffOp K c (a + 1) b (r + 1) z + tau₁ K (ademCoeffOp K c (a + 1) b (r + 1) z)) +
      (ademCoeffOp K c a (b + 1) (r + 1) z + tau₂ K (ademCoeffOp K c a (b + 1) (r + 1) z)) +
      ademCoeffOp K (c + 1) a b r z =
      (ademCoeffOp K c a b (r + 1) z + alpha₄ K (ademCoeffOp K c a b (r + 1) z)) +
        ademCoeffOp K c a b r z := by
  unfold ademCoeffOp
  by_cases hc : Even c
  · have hc1 : ¬ Even (c + 1) := by intro h; exact absurd (Nat.even_add_one.mp h) (not_not.mpr hc)
    simp only [hc, hc1, ↓reduceIte, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
      map_add, map_smul, tau₁_tau₂, tau₂_tau₂, alpha₄_tau₂_eq]
    have hL : ∀ (x y p q s t : ZMod 2),
        (((x • z + y • tau₂ K z) + (x • tau₁ K z + y • alpha₄ K z)) +
          ((p • z + q • tau₂ K z) + (p • tau₂ K z + q • z))) + (s • z + t • tau₁ K z) =
        (x + p + q + s) • z + (x + t) • tau₁ K z + (y + p + q) • tau₂ K z + y • alpha₄ K z :=
      fun _ _ _ _ _ _ ↦ by simp only [add_smul]; abel
    have hR : ∀ (u v w k : ZMod 2),
        ((u • z + v • tau₂ K z) + (u • alpha₄ K z + v • tau₁ K z)) + (w • z + k • tau₂ K z) =
        (u + w) • z + v • tau₁ K z + (v + k) • tau₂ K z + u • alpha₄ K z :=
      fun _ _ _ _ ↦ by simp only [add_smul]; abel
    rw [hL, hR]
    refine linear_comb4_eq z ?_ ?_ ?_ rfl
    · push_cast
      rw [zmod2_choose_succ_succ (a + 1) (r + 1), zmod2_choose_succ_succ a (r + 1),
        zmod2_choose_succ_succ b r, zmod2_choose_succ_succ a r]
      set A0 : ZMod 2 := (Nat.choose a r : ZMod 2)
      set A1 : ZMod 2 := (Nat.choose a (r + 1) : ZMod 2)
      set A2 : ZMod 2 := (Nat.choose a (r + 2) : ZMod 2)
      set B0 : ZMod 2 := (Nat.choose b r : ZMod 2)
      set B1 : ZMod 2 := (Nat.choose b (r + 1) : ZMod 2)
      have h1 : ∀ t : ZMod 2, t + t = 0 := zmod2_add_self_ring
      calc ((A0 + A1) + (A1 + A2)) * B1 + (A1 + A2) * (B0 + B1) + A2 * (B0 + B1) + (B0 + B1) * A0
          = ((A1 + A2) * B1 + (A0 + A1) * B0) +
            ((A1 * B1 + A1 * B1) + (A0 * B1 + A0 * B1) +
              (A2 * B0 + A2 * B0) + (A2 * B1 + A2 * B1)) := by ring
        _ = (A1 + A2) * B1 + (A0 + A1) * B0 := by simp [h1]
    · push_cast
      rw [zmod2_choose_succ_succ (a + 1) (r + 1), zmod2_choose_succ_succ a (r + 1),
        zmod2_choose_succ_succ a r]
      set A0 : ZMod 2 := (Nat.choose a r : ZMod 2)
      set A1 : ZMod 2 := (Nat.choose a (r + 1) : ZMod 2)
      set A2 : ZMod 2 := (Nat.choose a (r + 2) : ZMod 2)
      set B1 : ZMod 2 := (Nat.choose b (r + 1) : ZMod 2)
      have h1 : ∀ t : ZMod 2, t + t = 0 := zmod2_add_self_ring
      calc ((A0 + A1) + (A1 + A2)) * B1 + B1 * A0
          = A2 * B1 + ((A0 * B1 + A0 * B1) + (A1 * B1 + A1 * B1)) := by ring
        _ = A2 * B1 := by simp [h1]
    · push_cast
      rw [zmod2_choose_succ_succ a (r + 1), zmod2_choose_succ_succ b r]
      set A1 : ZMod 2 := (Nat.choose a (r + 1) : ZMod 2)
      set A2 : ZMod 2 := (Nat.choose a (r + 2) : ZMod 2)
      set B0 : ZMod 2 := (Nat.choose b r : ZMod 2)
      set B1 : ZMod 2 := (Nat.choose b (r + 1) : ZMod 2)
      have h1 : ∀ t : ZMod 2, t + t = 0 := zmod2_add_self_ring
      calc (A1 + A2) * B1 + (A1 + A2) * (B0 + B1) + A2 * (B0 + B1)
          = (A2 * B1 + A1 * B0) +
            ((A1 * B1 + A1 * B1) + (A2 * B0 + A2 * B0) + (A2 * B1 + A2 * B1)) := by ring
        _ = A2 * B1 + A1 * B0 := by simp [h1]
  · have hc1 : Even (c + 1) := Nat.even_add_one.mpr hc
    simp only [hc, hc1, ↓reduceIte, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
      map_add, map_smul, tau₁_tau₁, tau₂_tau₁, alpha₄_tau₁_eq]
    have hL : ∀ (x y p q s t : ZMod 2),
        (((x • z + y • tau₁ K z) + (x • tau₁ K z + y • z)) +
          ((p • z + q • tau₁ K z) + (p • tau₂ K z + q • alpha₄ K z))) + (s • z + t • tau₂ K z) =
        (x + y + p + s) • z + (x + y + q) • tau₁ K z + (p + t) • tau₂ K z + q • alpha₄ K z :=
      fun _ _ _ _ _ _ ↦ by simp only [add_smul]; abel
    have hR : ∀ (u v w k : ZMod 2),
        ((u • z + v • tau₁ K z) + (u • alpha₄ K z + v • tau₂ K z)) + (w • z + k • tau₁ K z) =
        (u + w) • z + (v + k) • tau₁ K z + v • tau₂ K z + u • alpha₄ K z :=
      fun _ _ _ _ ↦ by simp only [add_smul]; abel
    rw [hL, hR]
    refine linear_comb4_eq z ?_ ?_ ?_ rfl
    · push_cast
      rw [zmod2_choose_succ_succ (b + 1) (r + 1), zmod2_choose_succ_succ b (r + 1),
        zmod2_choose_succ_succ a r, zmod2_choose_succ_succ b r]
      set B0 : ZMod 2 := (Nat.choose b r : ZMod 2)
      set B1 : ZMod 2 := (Nat.choose b (r + 1) : ZMod 2)
      set B2 : ZMod 2 := (Nat.choose b (r + 2) : ZMod 2)
      set A0 : ZMod 2 := (Nat.choose a r : ZMod 2)
      set A1 : ZMod 2 := (Nat.choose a (r + 1) : ZMod 2)
      have h1 : ∀ t : ZMod 2, t + t = 0 := zmod2_add_self_ring
      calc (B1 + B2) * (A0 + A1) + B2 * (A0 + A1) + ((B0 + B1) + (B1 + B2)) * A1 + (A0 + A1) * B0
          = ((B1 + B2) * A1 + (B0 + B1) * A0) +
            ((B1 * A1 + B1 * A1) + (B0 * A1 + B0 * A1) +
              (B2 * A0 + B2 * A0) + (B2 * A1 + B2 * A1)) := by ring
        _ = (B1 + B2) * A1 + (B0 + B1) * A0 := by simp [h1]
    · push_cast
      rw [zmod2_choose_succ_succ b (r + 1), zmod2_choose_succ_succ a r]
      set B1 : ZMod 2 := (Nat.choose b (r + 1) : ZMod 2)
      set B2 : ZMod 2 := (Nat.choose b (r + 2) : ZMod 2)
      set A0 : ZMod 2 := (Nat.choose a r : ZMod 2)
      set A1 : ZMod 2 := (Nat.choose a (r + 1) : ZMod 2)
      have h1 : ∀ t : ZMod 2, t + t = 0 := zmod2_add_self_ring
      calc (B1 + B2) * (A0 + A1) + B2 * (A0 + A1) + (B1 + B2) * A1
          = (B2 * A1 + B1 * A0) +
            ((B1 * A1 + B1 * A1) + (B2 * A0 + B2 * A0) + (B2 * A1 + B2 * A1)) := by ring
        _ = B2 * A1 + B1 * A0 := by simp [h1]
    · push_cast
      rw [zmod2_choose_succ_succ (b + 1) (r + 1), zmod2_choose_succ_succ b (r + 1),
        zmod2_choose_succ_succ b r]
      set B0 : ZMod 2 := (Nat.choose b r : ZMod 2)
      set B1 : ZMod 2 := (Nat.choose b (r + 1) : ZMod 2)
      set B2 : ZMod 2 := (Nat.choose b (r + 2) : ZMod 2)
      set A1 : ZMod 2 := (Nat.choose a (r + 1) : ZMod 2)
      have h1 : ∀ t : ZMod 2, t + t = 0 := zmod2_add_self_ring
      calc ((B0 + B1) + (B1 + B2)) * A1 + A1 * B0
          = B2 * A1 + ((B0 * A1 + B0 * A1) + (B1 * A1 + B1 * A1)) := by ring
        _ = B2 * A1 := by simp [h1]

/-- Explicit closed-form $V_4$-equivariant chain family for the Adem relations. -/
def ademPsi (K : SSet.{0}) (p q : ℕ) {m : ℕ} (σ : K _⦋m⦌) : Chain₄ K :=
  ∑ c ∈ Finset.range (q + 1), ∑ a ∈ Finset.range (p + q - c + 1),
    ademCoeffOp K c a (p + q - c - a) (q - c) (iterDiag K c a (p + q - c - a) σ)

/-- Definitional unfolding of `ademPsi`. -/
theorem ademPsi_def (K : SSet.{0}) (p q : ℕ) {m : ℕ} (σ : K _⦋m⦌) :
    ademPsi K p q σ =
      ∑ c ∈ Finset.range (q + 1), ∑ a ∈ Finset.range (p + q - c + 1),
        ademCoeffOp K c a (p + q - c - a) (q - c) (iterDiag K c a (p + q - c - a) σ) := by rfl

/-- Transposed $V_4$-equivariant family `ademPsi' K p q σ = τ_{23} (ademPsi K q p σ)`. -/
def ademPsi' (K : SSet.{0}) (p q : ℕ) {m : ℕ} (σ : K _⦋m⦌) : Chain₄ K :=
  tau₂₃ K (ademPsi K q p σ)

/-- Definitional unfolding of `ademPsi'`. -/
theorem ademPsi'_def (K : SSet.{0}) (p q : ℕ) {m : ℕ} (σ : K _⦋m⦌) :
    ademPsi' K p q σ = tau₂₃ K (ademPsi K q p σ) := by rfl

@[simp] theorem mapQuad_ademPsi {K L : SSet.{0}} (f : K ⟶ L) (p q : ℕ) {m : ℕ} (σ : K _⦋m⦌) :
    mapQuad f (ademPsi K p q σ) = ademPsi L p q (f.app _ σ) := by
  unfold ademPsi
  simp only [map_sum]
  refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  rw [mapQuad_ademCoeffOp, mapQuad_iterDiag]

theorem mapQuad_ademPsi' {K L : SSet.{0}} (f : K ⟶ L) (p q : ℕ) {m : ℕ} (σ : K _⦋m⦌) :
    mapQuad f (ademPsi' K p q σ) = ademPsi' L p q (f.app _ σ) := by
  unfold ademPsi'; rw [mapQuad_tau₂₃, mapQuad_ademPsi]

theorem supportedInDeg_ademPsi (K : SSet.{0}) (p q : ℕ) {m : ℕ} (σ : K _⦋m⦌) :
    SupportedInDeg K (m + p + q) (ademPsi K p q σ) := by
  refine supportedInDeg_sum _ _ fun c hc ↦ supportedInDeg_sum _ _ fun a ha ↦ ?_
  have hc' : c ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hc)
  have ha' : a ≤ p + q - c := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  have hd := supportedInDeg_iterDiag K c a (p + q - c - a) σ
  have heq : m + c + a + (p + q - c - a) = m + p + q := by omega
  rw [heq] at hd
  exact supportedInDeg_ademCoeffOp hd

theorem supportedInDeg_ademPsi' (K : SSet.{0}) (p q : ℕ) {m : ℕ} (σ : K _⦋m⦌) :
    SupportedInDeg K (m + p + q) (ademPsi' K p q σ) := by
  have hd := supportedInDeg_ademPsi K q p σ
  have heq : m + q + p = m + p + q := by omega
  rw [heq] at hd
  exact supportedInDeg_tau₂₃ hd

/-- **Main boundary theorem for `ademPsi`**: `ademPsi` satisfies the $V_4$-equivariant boundary
equation for all `(p, q)`. -/
theorem ademPsi_boundary (K : SSet.{0}) (p q : ℕ) {m : ℕ} (σ : K _⦋m⦌) :
    dQuad K (ademPsi K p q σ) + evalFaceSum (fun L _ τ ↦ ademPsi L p q τ) K σ =
      v4BdryTerm ademPsi K p q σ := by
  have hface : evalFaceSum (fun L _ τ ↦ ademPsi L p q τ) K σ =
      ∑ c ∈ Finset.range (q + 1), ∑ a ∈ Finset.range (p + q - c + 1),
        ademCoeffOp K c a (p + q - c - a) (q - c)
          (evalFaceSum (fun L _ τ ↦ iterDiag L c a (p + q - c - a) τ) K σ) := by
    cases m with
    | zero => simp [evalFaceSum_zero]
    | succ k =>
      simp only [evalFaceSum_succ, ademPsi, map_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Finset.sum_comm]
  rw [ademPsi, map_sum, hface, ← Finset.sum_add_distrib]
  have hterm : ∀ c ∈ Finset.range (q + 1),
      (dQuad K (∑ a ∈ Finset.range (p + q - c + 1),
          ademCoeffOp K c a (p + q - c - a) (q - c) (iterDiag K c a (p + q - c - a) σ)) +
        ∑ a ∈ Finset.range (p + q - c + 1),
          ademCoeffOp K c a (p + q - c - a) (q - c)
            (evalFaceSum (fun L _ τ ↦ iterDiag L c a (p + q - c - a) τ) K σ)) =
      ∑ a ∈ Finset.range (p + q - c + 1),
        ((match a with
            | 0 => 0
            | a' + 1 =>
              ademCoeffOp K c (a' + 1) (p + q - c - (a' + 1)) (q - c)
                (iterDiag K c a' (p + q - c - (a' + 1)) σ) +
              tau₁ K (ademCoeffOp K c (a' + 1) (p + q - c - (a' + 1)) (q - c)
                (iterDiag K c a' (p + q - c - (a' + 1)) σ))) +
          (match p + q - c - a with
            | 0 => 0
            | b' + 1 =>
              ademCoeffOp K c a (b' + 1) (q - c) (iterDiag K c a b' σ) +
              tau₂ K (ademCoeffOp K c a (b' + 1) (q - c) (iterDiag K c a b' σ))) +
          (match c with
            | 0 => 0
            | c' + 1 =>
              ademCoeffOp K (c' + 1) a (p + q - (c' + 1) - a) (q - (c' + 1))
                (iterDiag K c' a (p + q - (c' + 1) - a) σ) +
              beta₄ K (ademCoeffOp K c' (p + q - (c' + 1) - a) a (q - (c' + 1))
                (iterDiag K c' (p + q - (c' + 1) - a) a σ)))) := by
    intro c _
    rw [map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [dQuad_ademCoeffOp, ← map_add, iterDiag_boundary, map_add, map_add]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
    · cases a with
      | zero => simp
      | succ a' => rw [map_add, ademCoeffOp_tau₁]
    · generalize p + q - c - a = b
      cases b with
      | zero => simp
      | succ b' => rw [map_add, ademCoeffOp_tau₂]
    · cases c with
      | zero => simp
      | succ c' => rw [map_add, ademCoeffOp_beta₄]
  rw [Finset.sum_congr rfl hterm]
  rcases Nat.eq_zero_or_pos (p + q) with hN0 | hNpos
  · have hp0 : p = 0 := by omega
    have hq0 : q = 0 := by omega
    subst hp0; subst hq0; simp [v4BdryTerm_def]
  · obtain ⟨M, hNM⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hNpos)
    let Q : ℕ := min q M
    have hsum_split :
        (∑ c ∈ Finset.range (q + 1), ∑ a ∈ Finset.range (p + q - c + 1),
          ((match a with
              | 0 => (0 : Chain₄ K)
              | a' + 1 =>
                ademCoeffOp K c (a' + 1) (p + q - c - (a' + 1)) (q - c)
                  (iterDiag K c a' (p + q - c - (a' + 1)) σ) +
                tau₁ K (ademCoeffOp K c (a' + 1) (p + q - c - (a' + 1)) (q - c)
                  (iterDiag K c a' (p + q - c - (a' + 1)) σ))) +
            (match p + q - c - a with
              | 0 => 0
              | b' + 1 =>
                ademCoeffOp K c a (b' + 1) (q - c) (iterDiag K c a b' σ) +
                tau₂ K (ademCoeffOp K c a (b' + 1) (q - c) (iterDiag K c a b' σ))) +
            (match c with
              | 0 => 0
              | c' + 1 =>
                ademCoeffOp K (c' + 1) a (p + q - (c' + 1) - a) (q - (c' + 1))
                  (iterDiag K c' a (p + q - (c' + 1) - a) σ) +
                beta₄ K (ademCoeffOp K c' (p + q - (c' + 1) - a) a (q - (c' + 1))
                  (iterDiag K c' (p + q - (c' + 1) - a) a σ))))) =
        (∑ c ∈ Finset.range (Q + 1), ∑ a ∈ Finset.range (M - c + 1),
          ((ademCoeffOp K c (a + 1) (M - c - a) (q - c) (iterDiag K c a (M - c - a) σ) +
              tau₁ K (ademCoeffOp K c (a + 1) (M - c - a) (q - c)
                (iterDiag K c a (M - c - a) σ))) +
            (ademCoeffOp K c a (M - c - a + 1) (q - c) (iterDiag K c a (M - c - a) σ) +
              tau₂ K (ademCoeffOp K c a (M - c - a + 1) (q - c)
                (iterDiag K c a (M - c - a) σ))) +
            (if c < q then
              ademCoeffOp K (c + 1) a (M - c - a) (q - (c + 1)) (iterDiag K c a (M - c - a) σ)
            else 0))) +
        (match q with
          | 0 => 0
          | q' + 1 => beta₄ K (ademPsi K p q' σ)) := by
      have hA : (∑ c ∈ Finset.range (q + 1), ∑ a ∈ Finset.range (p + q - c + 1),
            match a with
            | 0 => (0 : Chain₄ K)
            | a' + 1 =>
              ademCoeffOp K c (a' + 1) (p + q - c - (a' + 1)) (q - c)
                (iterDiag K c a' (p + q - c - (a' + 1)) σ) +
              tau₁ K (ademCoeffOp K c (a' + 1) (p + q - c - (a' + 1)) (q - c)
                (iterDiag K c a' (p + q - c - (a' + 1)) σ))) =
          ∑ c ∈ Finset.range (Q + 1), ∑ a ∈ Finset.range (M - c + 1),
            (ademCoeffOp K c (a + 1) (M - c - a) (q - c) (iterDiag K c a (M - c - a) σ) +
              tau₁ K (ademCoeffOp K c (a + 1) (M - c - a) (q - c)
                (iterDiag K c a (M - c - a) σ))) := by
        have hstep : ∀ c ≤ Q,
            (∑ a ∈ Finset.range (p + q - c + 1), match a with
              | 0 => (0 : Chain₄ K)
              | a' + 1 =>
                ademCoeffOp K c (a' + 1) (p + q - c - (a' + 1)) (q - c)
                  (iterDiag K c a' (p + q - c - (a' + 1)) σ) +
                tau₁ K (ademCoeffOp K c (a' + 1) (p + q - c - (a' + 1)) (q - c)
                  (iterDiag K c a' (p + q - c - (a' + 1)) σ))) =
            ∑ a ∈ Finset.range (M - c + 1),
              (ademCoeffOp K c (a + 1) (M - c - a) (q - c) (iterDiag K c a (M - c - a) σ) +
                tau₁ K (ademCoeffOp K c (a + 1) (M - c - a) (q - c)
                  (iterDiag K c a (M - c - a) σ))) := by
          intro c hc
          have hsub : p + q - c = (M - c) + 1 := by omega
          rw [hsub, Finset.sum_range_succ', add_zero]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          dsimp only
          have hsub2 : M - c + 1 - (a + 1) = M - c - a := by omega
          rw [hsub2]
        by_cases hp0 : p = 0
        · have hqM : q = M + 1 := by omega
          have hQM : Q = M := by simp [Q]; omega
          rw [hqM, Finset.sum_range_succ, hQM, hp0]
          simp only [Nat.zero_add, Nat.sub_self, Finset.range_one, Finset.sum_singleton, add_zero]
          exact Finset.sum_congr rfl fun c hc ↦ by
            have := hstep c (by have := Finset.mem_range.mp hc; omega)
            simpa [hp0, hqM] using this
        · have hQq : Q = q := by simp [Q]; omega
          rw [hQq]
          exact Finset.sum_congr rfl fun c hc ↦
            hstep c (by have := Finset.mem_range.mp hc; omega)
      have hB : (∑ c ∈ Finset.range (q + 1), ∑ a ∈ Finset.range (p + q - c + 1),
            match p + q - c - a with
            | 0 => (0 : Chain₄ K)
            | b' + 1 =>
              ademCoeffOp K c a (b' + 1) (q - c) (iterDiag K c a b' σ) +
              tau₂ K (ademCoeffOp K c a (b' + 1) (q - c) (iterDiag K c a b' σ))) =
          ∑ c ∈ Finset.range (Q + 1), ∑ a ∈ Finset.range (M - c + 1),
            (ademCoeffOp K c a (M - c - a + 1) (q - c) (iterDiag K c a (M - c - a) σ) +
              tau₂ K (ademCoeffOp K c a (M - c - a + 1) (q - c)
                (iterDiag K c a (M - c - a) σ))) := by
        have hstep : ∀ c ≤ Q,
            (∑ a ∈ Finset.range (p + q - c + 1), match p + q - c - a with
              | 0 => (0 : Chain₄ K)
              | b' + 1 =>
                ademCoeffOp K c a (b' + 1) (q - c) (iterDiag K c a b' σ) +
                tau₂ K (ademCoeffOp K c a (b' + 1) (q - c) (iterDiag K c a b' σ))) =
            ∑ a ∈ Finset.range (M - c + 1),
              (ademCoeffOp K c a (M - c - a + 1) (q - c) (iterDiag K c a (M - c - a) σ) +
                tau₂ K (ademCoeffOp K c a (M - c - a + 1) (q - c)
                  (iterDiag K c a (M - c - a) σ))) := by
          intro c hc
          have hsub : p + q - c = (M - c) + 1 := by omega
          rw [hsub, Finset.sum_range_succ]
          simp only [Nat.sub_self, add_zero]
          refine Finset.sum_congr rfl fun a ha ↦ ?_
          have ha' : a ≤ M - c := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
          have hsub2 : M - c + 1 - a = (M - c - a) + 1 := by omega
          rw [hsub2]
        by_cases hp0 : p = 0
        · have hqM : q = M + 1 := by omega
          have hQM : Q = M := by simp [Q]; omega
          rw [hqM, Finset.sum_range_succ, hQM, hp0]
          simp only [Nat.zero_add, Nat.sub_self, Finset.range_one, Finset.sum_singleton, add_zero]
          exact Finset.sum_congr rfl fun c hc ↦ by
            have := hstep c (by have := Finset.mem_range.mp hc; omega)
            simpa [hp0, hqM] using this
        · have hQq : Q = q := by simp [Q]; omega
          rw [hQq]
          exact Finset.sum_congr rfl fun c hc ↦
            hstep c (by have := Finset.mem_range.mp hc; omega)
      have hC1 : (∑ c ∈ Finset.range (q + 1), ∑ a ∈ Finset.range (p + q - c + 1),
            match c with
            | 0 => (0 : Chain₄ K)
            | c' + 1 =>
              ademCoeffOp K (c' + 1) a (p + q - (c' + 1) - a) (q - (c' + 1))
                (iterDiag K c' a (p + q - (c' + 1) - a) σ)) =
          ∑ c ∈ Finset.range (Q + 1), ∑ a ∈ Finset.range (M - c + 1),
            if c < q then
              ademCoeffOp K (c + 1) a (M - c - a) (q - (c + 1)) (iterDiag K c a (M - c - a) σ)
            else 0 := by
        rw [Finset.sum_range_succ']
        simp only [Finset.sum_const_zero, add_zero]
        have hsub : ∀ c, p + q - (c + 1) = M - c := fun c ↦ by omega
        simp only [hsub]
        cases q with
        | zero => simp [Q]
        | succ q' =>
          by_cases hp0 : p = 0
          · have hQM : Q = q' := by simp [Q]; omega
            rw [hQM]
            refine Finset.sum_congr rfl fun c hc ↦ Finset.sum_congr rfl fun a _ ↦ ?_
            have hlt : c < q' + 1 := by have := Finset.mem_range.mp hc; omega
            simp [hlt]
          · have hQq : Q = q' + 1 := by simp [Q]; omega
            rw [hQq]
            symm
            rw [Finset.sum_range_succ]
            have hlast : (∑ a ∈ Finset.range (M - (q' + 1) + 1),
                if q' + 1 < q' + 1 then
                  ademCoeffOp K (q' + 1 + 1) a (M - (q' + 1) - a) (q' + 1 - (q' + 1 + 1))
                    (iterDiag K (q' + 1) a (M - (q' + 1) - a) σ)
                else 0) = 0 := by simp
            rw [hlast, add_zero]
            refine Finset.sum_congr rfl fun c hc ↦ Finset.sum_congr rfl fun a _ ↦ ?_
            have hlt : c < q' + 1 := Finset.mem_range.mp hc
            simp [hlt]
      have hC2 : (∑ c ∈ Finset.range (q + 1), ∑ a ∈ Finset.range (p + q - c + 1),
            match c with
            | 0 => (0 : Chain₄ K)
            | c' + 1 =>
              beta₄ K (ademCoeffOp K c' (p + q - (c' + 1) - a) a (q - (c' + 1))
                (iterDiag K c' (p + q - (c' + 1) - a) a σ))) =
          match q with
          | 0 => 0
          | q' + 1 => beta₄ K (ademPsi K p q' σ) := by
        rw [Finset.sum_range_succ']
        simp only [Finset.sum_const_zero, add_zero]
        cases q with
        | zero => simp
        | succ q' =>
          simp only [ademPsi, map_sum]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          have hsub : p + (q' + 1) - (c + 1) = p + q' - c := by omega
          have hsubq : q' + 1 - (c + 1) = q' - c := by omega
          rw [hsub, hsubq]
          let L := p + q' - c
          have hrefl := Finset.sum_range_reflect
            (fun a ↦ beta₄ K (ademCoeffOp K c a (L - a) (q' - c) (iterDiag K c a (L - a) σ)))
            (L + 1)
          rw [← hrefl]
          refine Finset.sum_congr rfl fun a ha ↦ ?_
          have ha' : a ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
          have h1 : L + 1 - 1 - a = L - a := by omega
          have h2 : L - (L - a) = a := by omega
          rw [h1, h2]
      have hCsplit : ∀ (c : ℕ),
          (∑ a ∈ Finset.range (p + q - c + 1), match c with
            | 0 => (0 : Chain₄ K)
            | c' + 1 =>
              ademCoeffOp K (c' + 1) a (p + q - (c' + 1) - a) (q - (c' + 1))
                (iterDiag K c' a (p + q - (c' + 1) - a) σ) +
              beta₄ K (ademCoeffOp K c' (p + q - (c' + 1) - a) a (q - (c' + 1))
                (iterDiag K c' (p + q - (c' + 1) - a) a σ))) =
          (∑ a ∈ Finset.range (p + q - c + 1), match c with
            | 0 => 0
            | c' + 1 =>
              ademCoeffOp K (c' + 1) a (p + q - (c' + 1) - a) (q - (c' + 1))
                (iterDiag K c' a (p + q - (c' + 1) - a) σ)) +
          (∑ a ∈ Finset.range (p + q - c + 1), match c with
            | 0 => 0
            | c' + 1 =>
              beta₄ K (ademCoeffOp K c' (p + q - (c' + 1) - a) a (q - (c' + 1))
                (iterDiag K c' (p + q - (c' + 1) - a) a σ))) := fun c ↦ by
        cases c <;> simp [Finset.sum_add_distrib]
      have hLsplit :
          (∑ c ∈ Finset.range (q + 1), ∑ a ∈ Finset.range (p + q - c + 1),
            ((match a with
                | 0 => (0 : Chain₄ K)
                | a' + 1 =>
                  ademCoeffOp K c (a' + 1) (p + q - c - (a' + 1)) (q - c)
                    (iterDiag K c a' (p + q - c - (a' + 1)) σ) +
                  tau₁ K (ademCoeffOp K c (a' + 1) (p + q - c - (a' + 1)) (q - c)
                    (iterDiag K c a' (p + q - c - (a' + 1)) σ))) +
              (match p + q - c - a with
                | 0 => 0
                | b' + 1 =>
                  ademCoeffOp K c a (b' + 1) (q - c) (iterDiag K c a b' σ) +
                  tau₂ K (ademCoeffOp K c a (b' + 1) (q - c) (iterDiag K c a b' σ))) +
              (match c with
                | 0 => 0
                | c' + 1 =>
                  ademCoeffOp K (c' + 1) a (p + q - (c' + 1) - a) (q - (c' + 1))
                    (iterDiag K c' a (p + q - (c' + 1) - a) σ) +
                  beta₄ K (ademCoeffOp K c' (p + q - (c' + 1) - a) a (q - (c' + 1))
                    (iterDiag K c' (p + q - (c' + 1) - a) a σ))))) =
          (∑ c ∈ Finset.range (q + 1), ∑ a ∈ Finset.range (p + q - c + 1),
            match a with
            | 0 => (0 : Chain₄ K)
            | a' + 1 =>
              ademCoeffOp K c (a' + 1) (p + q - c - (a' + 1)) (q - c)
                (iterDiag K c a' (p + q - c - (a' + 1)) σ) +
              tau₁ K (ademCoeffOp K c (a' + 1) (p + q - c - (a' + 1)) (q - c)
                (iterDiag K c a' (p + q - c - (a' + 1)) σ))) +
          (∑ c ∈ Finset.range (q + 1), ∑ a ∈ Finset.range (p + q - c + 1),
            match p + q - c - a with
            | 0 => (0 : Chain₄ K)
            | b' + 1 =>
              ademCoeffOp K c a (b' + 1) (q - c) (iterDiag K c a b' σ) +
              tau₂ K (ademCoeffOp K c a (b' + 1) (q - c) (iterDiag K c a b' σ))) +
          ((∑ c ∈ Finset.range (q + 1), ∑ a ∈ Finset.range (p + q - c + 1),
            match c with
            | 0 => (0 : Chain₄ K)
            | c' + 1 =>
              ademCoeffOp K (c' + 1) a (p + q - (c' + 1) - a) (q - (c' + 1))
                (iterDiag K c' a (p + q - (c' + 1) - a) σ)) +
          (∑ c ∈ Finset.range (q + 1), ∑ a ∈ Finset.range (p + q - c + 1),
            match c with
            | 0 => (0 : Chain₄ K)
            | c' + 1 =>
              beta₄ K (ademCoeffOp K c' (p + q - (c' + 1) - a) a (q - (c' + 1))
                (iterDiag K c' (p + q - (c' + 1) - a) a σ)))) := by
        simp only [Finset.sum_add_distrib, hCsplit]
      rw [hLsplit, hA, hB, hC1, hC2]
      simp only [Finset.sum_add_distrib, add_assoc]
    rw [hsum_split]
    have hpt : ∀ c ∈ Finset.range (Q + 1), ∀ a ∈ Finset.range (M - c + 1),
        (ademCoeffOp K c (a + 1) (M - c - a) (q - c) (iterDiag K c a (M - c - a) σ) +
          tau₁ K (ademCoeffOp K c (a + 1) (M - c - a) (q - c) (iterDiag K c a (M - c - a) σ))) +
        (ademCoeffOp K c a (M - c - a + 1) (q - c) (iterDiag K c a (M - c - a) σ) +
          tau₂ K (ademCoeffOp K c a (M - c - a + 1) (q - c) (iterDiag K c a (M - c - a) σ))) +
        (if c < q then
          ademCoeffOp K (c + 1) a (M - c - a) (q - (c + 1)) (iterDiag K c a (M - c - a) σ)
        else 0) =
        (ademCoeffOp K c a (M - c - a) (q - c) (iterDiag K c a (M - c - a) σ) +
          alpha₄ K (ademCoeffOp K c a (M - c - a) (q - c) (iterDiag K c a (M - c - a) σ))) +
        (if c < q then
          ademCoeffOp K c a (M - c - a) (q - (c + 1)) (iterDiag K c a (M - c - a) σ)
        else 0) := by
      intro c hc a _
      have hcQ : c ≤ Q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hc)
      by_cases hlt : c < q
      · have hr : q - c = (q - (c + 1)) + 1 := by omega
        simp only [hlt, ↓reduceIte, hr]
        exact ademCoeffOp_pascal_succ K c a (M - c - a) (q - (c + 1)) _
      · have hcq : q - c = 0 := by omega
        simp only [hlt, ↓reduceIte, add_zero, hcq]
        exact ademCoeffOp_pascal_zero K c a (M - c - a) _
    have hcombine :
        (∑ c ∈ Finset.range (Q + 1), ∑ a ∈ Finset.range (M - c + 1),
          ((ademCoeffOp K c (a + 1) (M - c - a) (q - c) (iterDiag K c a (M - c - a) σ) +
              tau₁ K (ademCoeffOp K c (a + 1) (M - c - a) (q - c)
                (iterDiag K c a (M - c - a) σ))) +
            (ademCoeffOp K c a (M - c - a + 1) (q - c) (iterDiag K c a (M - c - a) σ) +
              tau₂ K (ademCoeffOp K c a (M - c - a + 1) (q - c)
                (iterDiag K c a (M - c - a) σ))) +
            (if c < q then
              ademCoeffOp K (c + 1) a (M - c - a) (q - (c + 1)) (iterDiag K c a (M - c - a) σ)
            else 0))) =
        (match p with
          | 0 => 0
          | p' + 1 => ademPsi K p' q σ + alpha₄ K (ademPsi K p' q σ)) +
        (match q with
          | 0 => 0
          | q' + 1 => ademPsi K p q' σ) := by
      rw [Finset.sum_congr rfl fun c hc ↦ Finset.sum_congr rfl fun a ha ↦ hpt c hc a ha]
      have houter :
          (∑ c ∈ Finset.range (Q + 1), ∑ a ∈ Finset.range (M - c + 1),
            ((ademCoeffOp K c a (M - c - a) (q - c) (iterDiag K c a (M - c - a) σ) +
                alpha₄ K (ademCoeffOp K c a (M - c - a) (q - c)
                  (iterDiag K c a (M - c - a) σ))) +
              (if c < q then
                ademCoeffOp K c a (M - c - a) (q - (c + 1)) (iterDiag K c a (M - c - a) σ)
              else 0))) =
          (∑ c ∈ Finset.range (Q + 1), ∑ a ∈ Finset.range (M - c + 1),
            (ademCoeffOp K c a (M - c - a) (q - c) (iterDiag K c a (M - c - a) σ) +
              alpha₄ K (ademCoeffOp K c a (M - c - a) (q - c)
                (iterDiag K c a (M - c - a) σ)))) +
          (∑ c ∈ Finset.range (Q + 1), ∑ a ∈ Finset.range (M - c + 1),
            if c < q then
              ademCoeffOp K c a (M - c - a) (q - (c + 1)) (iterDiag K c a (M - c - a) σ)
            else 0) := by
        simp only [Finset.sum_add_distrib]
      rw [houter]
      congr 1
      · cases p with
        | zero =>
          dsimp only
          refine Finset.sum_eq_zero fun c hc ↦ Finset.sum_eq_zero fun a ha ↦ ?_
          have hcQ : c ≤ Q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hc)
          have haM : a ≤ M - c := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
          have hlt : a + (M - c - a) < q - c := by omega
          rw [ademCoeffOp_zero_of_lt K hlt, map_zero, add_zero]
        | succ p' =>
          dsimp only
          have hQq : Q = q := by simp [Q]; omega
          have hMp : M = p' + q := by omega
          rw [hQq, hMp, ademPsi, map_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun c _ ↦ by rw [map_sum, ← Finset.sum_add_distrib]
      · cases q with
        | zero => simp
        | succ q' =>
          dsimp only
          have hMq : M = p + q' := by omega
          by_cases hp0 : p = 0
          · have hQ : Q = q' := by simp [Q]; omega
            rw [hQ, hMq, ademPsi]
            refine Finset.sum_congr rfl fun c hc ↦ Finset.sum_congr rfl fun a _ ↦ ?_
            have hlt : c < q' + 1 := by have := Finset.mem_range.mp hc; omega
            have hsub : q' + 1 - (c + 1) = q' - c := by omega
            simp [hlt, hsub]
          · have hQ : Q = q' + 1 := by simp [Q]; omega
            rw [hQ, hMq, Finset.sum_range_succ, ademPsi]
            have hlast : (∑ a ∈ Finset.range (p + q' - (q' + 1) + 1),
                if q' + 1 < q' + 1 then
                  ademCoeffOp K (q' + 1) a (p + q' - (q' + 1) - a) (q' + 1 - (q' + 1 + 1))
                    (iterDiag K (q' + 1) a (p + q' - (q' + 1) - a) σ)
                else 0) = 0 := by simp
            rw [hlast, add_zero]
            refine Finset.sum_congr rfl fun c hc ↦ Finset.sum_congr rfl fun a _ ↦ ?_
            have hlt : c < q' + 1 := Finset.mem_range.mp hc
            have hsub : q' + 1 - (c + 1) = q' - c := by omega
            simp [hlt, hsub]
    rw [hcombine, v4BdryTerm_def]
    cases q <;> cases p <;> simp [add_assoc]

theorem ademPsi'_boundary (K : SSet.{0}) (p q : ℕ) {m : ℕ} (σ : K _⦋m⦌) :
    dQuad K (ademPsi' K p q σ) + evalFaceSum (fun L _ τ ↦ ademPsi' L p q τ) K σ =
      v4BdryTerm ademPsi' K p q σ := by
  have hface : evalFaceSum (fun L _ τ ↦ ademPsi' L p q τ) K σ =
      tau₂₃ K (evalFaceSum (fun L _ τ ↦ ademPsi L q p τ) K σ) := by
    cases m with
    | zero => simp [evalFaceSum_zero]
    | succ k => simp [evalFaceSum_succ, ademPsi', map_sum]
  rw [ademPsi', dQuad_tau₂₃, hface, ← map_add, ademPsi_boundary, v4BdryTerm_def, v4BdryTerm_def,
    map_add, add_comm]
  congr 1
  · cases p with
    | zero => simp
    | succ p' => simp [ademPsi', map_add, tau₂₃_beta₄]
  · cases q with
    | zero => simp
    | succ q' => simp [ademPsi', map_add, tau₂₃_alpha₄]

/-- **Chain-level Adem $V_4$-homotopy**: there exists a natural $V_4$-homotopy connecting
`ademPsi` and its transpose `ademPsi' = τ_{23} ∘ ademPsi`. -/
theorem exists_adem_homotopy :
    ∃ D : ∀ (K : SSet.{0}) (_ _ : ℕ) {m : ℕ}, K _⦋m⦌ → Chain₄ K,
      (∀ {K L : SSet.{0}} (f : K ⟶ L) (p q : ℕ) {m : ℕ} (σ : K _⦋m⦌),
        mapQuad f (D K p q σ) = D L p q (f.app _ σ)) ∧
      (∀ (K : SSet.{0}) (p q : ℕ) {m : ℕ} (σ : K _⦋m⦌),
        dQuad K (D K p q σ) + evalFaceSum (fun L _ τ ↦ D L p q τ) K σ =
          ademPsi K p q σ + ademPsi' K p q σ + v4BdryTerm D K p q σ) := by
  have h000 : ademPsi (Δ[0] : SSet.{0}) 0 0 (topSimplex 0) =
      ademPsi' (Δ[0] : SSet.{0}) 0 0 (topSimplex 0) := by
    simp [ademPsi, ademPsi', ademCoeffOp]
  exact exists_v4_homotopy ademPsi ademPsi'
    (fun {_ _} f p q {_} σ ↦ mapQuad_ademPsi f p q σ)
    (fun {_ _} f p q {_} σ ↦ mapQuad_ademPsi' f p q σ)
    (fun K p q {_} σ ↦ supportedInDeg_ademPsi K p q σ)
    (fun K p q {_} σ ↦ supportedInDeg_ademPsi' K p q σ)
    (fun K p q {_} σ ↦ ademPsi_boundary K p q σ)
    (fun K p q {_} σ ↦ ademPsi'_boundary K p q σ)
    h000

end PaperLib.AlgebraicTopology.SteenrodAlgebra
