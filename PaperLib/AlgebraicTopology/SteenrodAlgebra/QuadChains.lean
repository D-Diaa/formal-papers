/-
Copyright (c) 2026 PaperLib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PaperLib Authors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
public import PaperLib.AlgebraicTopology.SteenrodAlgebra.CupI

import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Four-Fold Simplicial Chain Complex and Tensor Cone Homotopy over $\mathbb{Z}/2\mathbb{Z}$

This module constructs the $4$-fold simplicial chain complex `Chain₄ K` over `ZMod 2`, its
coordinate permutation operators (`tau₁`, `tau₂`, `tau₂₃`, `alpha₄`, `beta₄`), bilinear tensor
products `tensor₂₂` and `pairApply`, $4$-fold cochain evaluation `evalQuad`, and the contracting
$4$-fold tensor cone homotopy `coneQuad` on standard simplices `Δ[n]`.

## Main definitions and results

* `SimplexQuad`, `Chain₄`, `dQuad`, `dQuad_dQuad`: $4$-fold simplicial chain complex over `ZMod 2`.
* `SupportedInDeg`, `SupportedInDeg₂`: total-degree grading on pair and $4$-fold chains.
* `tau₁`, `tau₂`, `tau₂₃`, `alpha₄`, `beta₄` (with group-relation API `tau₁_tau₂`, `tau₂_tau₁`,
  `tau₁_alpha₄`, `tau₂_alpha₄`, `beta₄_tau₁`, `beta₄_tau₂`, `beta₄_alpha₄`, `tau₂₃_alpha₄`,
  `tau₂₃_beta₄`): coordinate permutations generating the $\Sigma_4$ action used in Cartan and Adem
  homotopies.
* `tensor₂₂`, `pairApply`, `evalQuad`: tensor product of pair chains, application of two
  `Chain₁ → Chain₂` operators to a pair chain, and $4$-fold cochain evaluation.
* `coneQuad`, `dQuad_coneQuad_add_coneQuad_dQuad`, `dQuad_coneQuad_of_cycle`: $4$-fold
  contracting cone homotopy on `Δ[n]`.

## References

* S. Eilenberg and S. Mac Lane, *Acyclic models*, Amer. J. Math. **75** (1953), 189–199.
* N. E. Steenrod, *Products of cocycles and extensions of mappings*, Ann. of Math. (2) **48**
  (1947), 290–320.
* N. E. Steenrod and D. B. A. Epstein, *Cohomology Operations*, Annals of Mathematics Studies
  **50**, Princeton University Press, 1962.
-/

public section

noncomputable section

open CategoryTheory Simplicial

namespace PaperLib.AlgebraicTopology.SteenrodAlgebra

/-! ### Part 1: The 4-Fold Simplicial Chain Complex `Chain₄ K` -/

/-- A $4$-tuple of simplices of a simplicial set `K`. -/
@[ext]
structure SimplexQuad (K : SSet.{0}) where
  /-- Degree of the first simplex. -/
  p₁ : ℕ
  /-- Degree of the second simplex. -/
  p₂ : ℕ
  /-- Degree of the third simplex. -/
  p₃ : ℕ
  /-- Degree of the fourth simplex. -/
  p₄ : ℕ
  /-- First simplex. -/
  s₁ : K _⦋p₁⦌
  /-- Second simplex. -/
  s₂ : K _⦋p₂⦌
  /-- Third simplex. -/
  s₃ : K _⦋p₃⦌
  /-- Fourth simplex. -/
  s₄ : K _⦋p₄⦌

/-- Free `ZMod 2`-module of $4$-fold chains on a simplicial set `K`. -/
abbrev Chain₄ (K : SSet.{0}) : Type := SimplexQuad K →₀ ZMod 2

/-- Total degree of a simplex quadruple. -/
def quadDeg {K : SSet.{0}} (q : SimplexQuad K) : ℕ := q.p₁ + q.p₂ + q.p₃ + q.p₄

/-- Total degree of a simplex pair. -/
@[expose] def pairDeg {K : SSet.{0}} (x : SimplexPair K) : ℕ := x.p + x.q

/-- A $4$-fold chain is supported in total degree `N`. -/
def SupportedInDeg (K : SSet.{0}) (N : ℕ) (z : Chain₄ K) : Prop :=
  ∀ q ∈ z.support, quadDeg q = N

/-- A pair chain is supported in total degree `N`. -/
@[expose] def SupportedInDeg₂ (K : SSet.{0}) (N : ℕ) (z : Chain₂ K) : Prop :=
  ∀ x ∈ z.support, pairDeg x = N

theorem supportedInDeg_zero (K : SSet.{0}) (N : ℕ) : SupportedInDeg K N 0 := by
  intro q hq; simp at hq

theorem supportedInDeg_single {K : SSet.{0}} {N : ℕ} {q : SimplexQuad K} {a : ZMod 2}
    (h : quadDeg q = N) : SupportedInDeg K N (Finsupp.single q a) := by
  intro r hr
  have hmem := Finsupp.mem_support_iff.mp hr
  classical
  by_cases hqr : q = r
  · exact hqr ▸ h
  · simp [hqr] at hmem

theorem supportedInDeg_add {K : SSet.{0}} {N : ℕ} {x y : Chain₄ K}
    (hx : SupportedInDeg K N x) (hy : SupportedInDeg K N y) : SupportedInDeg K N (x + y) := by
  intro q hq
  rw [Finsupp.mem_support_iff, Finsupp.add_apply] at hq
  by_cases hx0 : x q = 0
  · exact hy q (Finsupp.mem_support_iff.mpr (by simpa [hx0] using hq))
  · exact hx q (Finsupp.mem_support_iff.mpr hx0)

theorem supportedInDeg_smul {K : SSet.{0}} {N : ℕ} (a : ZMod 2) {x : Chain₄ K}
    (hx : SupportedInDeg K N x) : SupportedInDeg K N (a • x) := by
  intro q hq; exact hx q (Finsupp.support_smul hq)

theorem supportedInDeg_sum {K : SSet.{0}} {N : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Chain₄ K) (hf : ∀ i ∈ s, SupportedInDeg K N (f i)) :
    SupportedInDeg K N (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using supportedInDeg_zero K N
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact supportedInDeg_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

theorem supportedInDeg₂_zero (K : SSet.{0}) (N : ℕ) : SupportedInDeg₂ K N 0 := by
  intro x hx; simp at hx

theorem supportedInDeg₂_single {K : SSet.{0}} {N : ℕ} {x : SimplexPair K} {a : ZMod 2}
    (h : pairDeg x = N) : SupportedInDeg₂ K N (Finsupp.single x a) := by
  intro y hy
  have hmem := Finsupp.mem_support_iff.mp hy
  classical
  by_cases hxy : x = y
  · exact hxy ▸ h
  · simp [hxy] at hmem

theorem supportedInDeg₂_add {K : SSet.{0}} {N : ℕ} {x y : Chain₂ K}
    (hx : SupportedInDeg₂ K N x) (hy : SupportedInDeg₂ K N y) : SupportedInDeg₂ K N (x + y) := by
  intro q hq
  rw [Finsupp.mem_support_iff, Finsupp.add_apply] at hq
  by_cases hx0 : x q = 0
  · exact hy q (Finsupp.mem_support_iff.mpr (by simpa [hx0] using hq))
  · exact hx q (Finsupp.mem_support_iff.mpr hx0)

theorem supportedInDeg₂_sum {K : SSet.{0}} {N : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Chain₂ K) (hf : ∀ i ∈ s, SupportedInDeg₂ K N (f i)) :
    SupportedInDeg₂ K N (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using supportedInDeg₂_zero K N
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact supportedInDeg₂_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Linear map on `Chain₄ K` induced by a function `SimplexQuad K → SimplexQuad L`. -/
def liftQuad {K L : SSet.{0}} (f : SimplexQuad K → SimplexQuad L) :
    Chain₄ K →ₗ[ZMod 2] Chain₄ L :=
  Finsupp.lsum (ZMod 2) fun q ↦ LinearMap.id.smulRight (Finsupp.single (f q) (1 : ZMod 2))

@[simp] theorem liftQuad_single {K L : SSet.{0}} (f : SimplexQuad K → SimplexQuad L)
    (q : SimplexQuad K) : liftQuad f (Finsupp.single q 1) = Finsupp.single (f q) 1 := by
  simp [liftQuad]

/-- First factor boundary on `Chain₄ K`. -/
def dQuad₁ (K : SSet.{0}) : Chain₄ K →ₗ[ZMod 2] Chain₄ K :=
  Finsupp.lsum (ZMod 2) fun q ↦ LinearMap.id.smulRight <|
    match q.p₁, q.s₁ with
    | 0, _ => 0
    | p + 1, s =>
      ∑ i : Fin (p + 2), Finsupp.single ⟨p, q.p₂, q.p₃, q.p₄, K.δ i s, q.s₂, q.s₃, q.s₄⟩ 1

/-- Second factor boundary on `Chain₄ K`. -/
def dQuad₂ (K : SSet.{0}) : Chain₄ K →ₗ[ZMod 2] Chain₄ K :=
  Finsupp.lsum (ZMod 2) fun q ↦ LinearMap.id.smulRight <|
    match q.p₂, q.s₂ with
    | 0, _ => 0
    | p + 1, s =>
      ∑ i : Fin (p + 2), Finsupp.single ⟨q.p₁, p, q.p₃, q.p₄, q.s₁, K.δ i s, q.s₃, q.s₄⟩ 1

/-- Third factor boundary on `Chain₄ K`. -/
def dQuad₃ (K : SSet.{0}) : Chain₄ K →ₗ[ZMod 2] Chain₄ K :=
  Finsupp.lsum (ZMod 2) fun q ↦ LinearMap.id.smulRight <|
    match q.p₃, q.s₃ with
    | 0, _ => 0
    | p + 1, s =>
      ∑ i : Fin (p + 2), Finsupp.single ⟨q.p₁, q.p₂, p, q.p₄, q.s₁, q.s₂, K.δ i s, q.s₄⟩ 1

/-- Fourth factor boundary on `Chain₄ K`. -/
def dQuad₄ (K : SSet.{0}) : Chain₄ K →ₗ[ZMod 2] Chain₄ K :=
  Finsupp.lsum (ZMod 2) fun q ↦ LinearMap.id.smulRight <|
    match q.p₄, q.s₄ with
    | 0, _ => 0
    | p + 1, s =>
      ∑ i : Fin (p + 2), Finsupp.single ⟨q.p₁, q.p₂, q.p₃, p, q.s₁, q.s₂, q.s₃, K.δ i s⟩ 1

/-- Total boundary differential on `Chain₄ K`: `dQuad = d₁ + d₂ + d₃ + d₄`. -/
def dQuad (K : SSet.{0}) : Chain₄ K →ₗ[ZMod 2] Chain₄ K :=
  dQuad₁ K + dQuad₂ K + dQuad₃ K + dQuad₄ K

@[simp] theorem dQuad₁_single_zero (K : SSet.{0}) {p₂ p₃ p₄ : ℕ}
    (s₁ : K _⦋0⦌) (s₂ : K _⦋p₂⦌) (s₃ : K _⦋p₃⦌) (s₄ : K _⦋p₄⦌) :
    dQuad₁ K (Finsupp.single ⟨0, p₂, p₃, p₄, s₁, s₂, s₃, s₄⟩ 1) = 0 := by simp [dQuad₁]

@[simp] theorem dQuad₁_single_succ (K : SSet.{0}) {p₁ p₂ p₃ p₄ : ℕ}
    (s₁ : K _⦋p₁ + 1⦌) (s₂ : K _⦋p₂⦌) (s₃ : K _⦋p₃⦌) (s₄ : K _⦋p₄⦌) :
    dQuad₁ K (Finsupp.single ⟨p₁ + 1, p₂, p₃, p₄, s₁, s₂, s₃, s₄⟩ 1) =
      ∑ i : Fin (p₁ + 2), Finsupp.single ⟨p₁, p₂, p₃, p₄, K.δ i s₁, s₂, s₃, s₄⟩ 1 := by
  simp [dQuad₁]

@[simp] theorem dQuad₂_single_zero (K : SSet.{0}) {p₁ p₃ p₄ : ℕ}
    (s₁ : K _⦋p₁⦌) (s₂ : K _⦋0⦌) (s₃ : K _⦋p₃⦌) (s₄ : K _⦋p₄⦌) :
    dQuad₂ K (Finsupp.single ⟨p₁, 0, p₃, p₄, s₁, s₂, s₃, s₄⟩ 1) = 0 := by simp [dQuad₂]

@[simp] theorem dQuad₂_single_succ (K : SSet.{0}) {p₁ p₂ p₃ p₄ : ℕ}
    (s₁ : K _⦋p₁⦌) (s₂ : K _⦋p₂ + 1⦌) (s₃ : K _⦋p₃⦌) (s₄ : K _⦋p₄⦌) :
    dQuad₂ K (Finsupp.single ⟨p₁, p₂ + 1, p₃, p₄, s₁, s₂, s₃, s₄⟩ 1) =
      ∑ i : Fin (p₂ + 2), Finsupp.single ⟨p₁, p₂, p₃, p₄, s₁, K.δ i s₂, s₃, s₄⟩ 1 := by
  simp [dQuad₂]

@[simp] theorem dQuad₃_single_zero (K : SSet.{0}) {p₁ p₂ p₄ : ℕ}
    (s₁ : K _⦋p₁⦌) (s₂ : K _⦋p₂⦌) (s₃ : K _⦋0⦌) (s₄ : K _⦋p₄⦌) :
    dQuad₃ K (Finsupp.single ⟨p₁, p₂, 0, p₄, s₁, s₂, s₃, s₄⟩ 1) = 0 := by simp [dQuad₃]

@[simp] theorem dQuad₃_single_succ (K : SSet.{0}) {p₁ p₂ p₃ p₄ : ℕ}
    (s₁ : K _⦋p₁⦌) (s₂ : K _⦋p₂⦌) (s₃ : K _⦋p₃ + 1⦌) (s₄ : K _⦋p₄⦌) :
    dQuad₃ K (Finsupp.single ⟨p₁, p₂, p₃ + 1, p₄, s₁, s₂, s₃, s₄⟩ 1) =
      ∑ i : Fin (p₃ + 2), Finsupp.single ⟨p₁, p₂, p₃, p₄, s₁, s₂, K.δ i s₃, s₄⟩ 1 := by
  simp [dQuad₃]

@[simp] theorem dQuad₄_single_zero (K : SSet.{0}) {p₁ p₂ p₃ : ℕ}
    (s₁ : K _⦋p₁⦌) (s₂ : K _⦋p₂⦌) (s₃ : K _⦋p₃⦌) (s₄ : K _⦋0⦌) :
    dQuad₄ K (Finsupp.single ⟨p₁, p₂, p₃, 0, s₁, s₂, s₃, s₄⟩ 1) = 0 := by simp [dQuad₄]

@[simp] theorem dQuad₄_single_succ (K : SSet.{0}) {p₁ p₂ p₃ p₄ : ℕ}
    (s₁ : K _⦋p₁⦌) (s₂ : K _⦋p₂⦌) (s₃ : K _⦋p₃⦌) (s₄ : K _⦋p₄ + 1⦌) :
    dQuad₄ K (Finsupp.single ⟨p₁, p₂, p₃, p₄ + 1, s₁, s₂, s₃, s₄⟩ 1) =
      ∑ i : Fin (p₄ + 2), Finsupp.single ⟨p₁, p₂, p₃, p₄, s₁, s₂, s₃, K.δ i s₄⟩ 1 := by
  simp [dQuad₄]

/-- `dQuad ∘ dQuad = 0` on `Chain₄ K`. -/
theorem dQuad_dQuad (K : SSet.{0}) (z : Chain₄ K) : dQuad K (dQuad K z) = 0 := by
  have h11 : (dQuad₁ K).comp (dQuad₁ K) = 0 := by
    ext ⟨p₁, p₂, p₃, p₄, s₁, s₂, s₃, s₄⟩ : 2
    dsimp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
    cases p₁ with
    | zero => simp
    | succ p₁ => cases p₁ with
      | zero => simp
      | succ p₁ =>
        simp only [LinearMap.zero_apply, dQuad₁_single_succ, map_sum]
        exact simplicial_double_face_sum_zero s₁ fun τ ↦
          Finsupp.single (⟨p₁, p₂, p₃, p₄, τ, s₂, s₃, s₄⟩ : SimplexQuad K) (1 : ZMod 2)
  have h22 : (dQuad₂ K).comp (dQuad₂ K) = 0 := by
    ext ⟨p₁, p₂, p₃, p₄, s₁, s₂, s₃, s₄⟩ : 2
    dsimp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
    cases p₂ with
    | zero => simp
    | succ p₂ => cases p₂ with
      | zero => simp
      | succ p₂ =>
        simp only [LinearMap.zero_apply, dQuad₂_single_succ, map_sum]
        exact simplicial_double_face_sum_zero s₂ fun τ ↦
          Finsupp.single (⟨p₁, p₂, p₃, p₄, s₁, τ, s₃, s₄⟩ : SimplexQuad K) (1 : ZMod 2)
  have h33 : (dQuad₃ K).comp (dQuad₃ K) = 0 := by
    ext ⟨p₁, p₂, p₃, p₄, s₁, s₂, s₃, s₄⟩ : 2
    dsimp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
    cases p₃ with
    | zero => simp
    | succ p₃ => cases p₃ with
      | zero => simp
      | succ p₃ =>
        simp only [LinearMap.zero_apply, dQuad₃_single_succ, map_sum]
        exact simplicial_double_face_sum_zero s₃ fun τ ↦
          Finsupp.single (⟨p₁, p₂, p₃, p₄, s₁, s₂, τ, s₄⟩ : SimplexQuad K) (1 : ZMod 2)
  have h44 : (dQuad₄ K).comp (dQuad₄ K) = 0 := by
    ext ⟨p₁, p₂, p₃, p₄, s₁, s₂, s₃, s₄⟩ : 2
    dsimp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
    cases p₄ with
    | zero => simp
    | succ p₄ => cases p₄ with
      | zero => simp
      | succ p₄ =>
        simp only [LinearMap.zero_apply, dQuad₄_single_succ, map_sum]
        exact simplicial_double_face_sum_zero s₄ fun τ ↦
          Finsupp.single (⟨p₁, p₂, p₃, p₄, s₁, s₂, s₃, τ⟩ : SimplexQuad K) (1 : ZMod 2)
  have h12 : (dQuad₁ K).comp (dQuad₂ K) = (dQuad₂ K).comp (dQuad₁ K) := by
    ext ⟨p₁, p₂, _, _, _, _, _, _⟩ : 2
    dsimp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
    cases p₁ with
    | zero => cases p₂ <;> simp
    | succ _ => cases p₂ with
      | zero => simp
      | succ _ =>
        simp only [dQuad₂_single_succ, map_sum, dQuad₁_single_succ]
        exact Finset.sum_comm
  have h13 : (dQuad₁ K).comp (dQuad₃ K) = (dQuad₃ K).comp (dQuad₁ K) := by
    ext ⟨p₁, _, p₃, _, _, _, _, _⟩ : 2
    dsimp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
    cases p₁ with
    | zero => cases p₃ <;> simp
    | succ _ => cases p₃ with
      | zero => simp
      | succ _ =>
        simp only [dQuad₃_single_succ, map_sum, dQuad₁_single_succ]
        exact Finset.sum_comm
  have h14 : (dQuad₁ K).comp (dQuad₄ K) = (dQuad₄ K).comp (dQuad₁ K) := by
    ext ⟨p₁, _, _, p₄, _, _, _, _⟩ : 2
    dsimp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
    cases p₁ with
    | zero => cases p₄ <;> simp
    | succ _ => cases p₄ with
      | zero => simp
      | succ _ =>
        simp only [dQuad₄_single_succ, map_sum, dQuad₁_single_succ]
        exact Finset.sum_comm
  have h23 : (dQuad₂ K).comp (dQuad₃ K) = (dQuad₃ K).comp (dQuad₂ K) := by
    ext ⟨_, p₂, p₃, _, _, _, _, _⟩ : 2
    dsimp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
    cases p₂ with
    | zero => cases p₃ <;> simp
    | succ _ => cases p₃ with
      | zero => simp
      | succ _ =>
        simp only [dQuad₃_single_succ, map_sum, dQuad₂_single_succ]
        exact Finset.sum_comm
  have h24 : (dQuad₂ K).comp (dQuad₄ K) = (dQuad₄ K).comp (dQuad₂ K) := by
    ext ⟨_, p₂, _, p₄, _, _, _, _⟩ : 2
    dsimp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
    cases p₂ with
    | zero => cases p₄ <;> simp
    | succ _ => cases p₄ with
      | zero => simp
      | succ _ =>
        simp only [dQuad₄_single_succ, map_sum, dQuad₂_single_succ]
        exact Finset.sum_comm
  have h34 : (dQuad₃ K).comp (dQuad₄ K) = (dQuad₄ K).comp (dQuad₃ K) := by
    ext ⟨_, _, p₃, p₄, _, _, _, _⟩ : 2
    dsimp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
    cases p₃ with
    | zero => cases p₄ <;> simp
    | succ _ => cases p₄ with
      | zero => simp
      | succ _ =>
        simp only [dQuad₄_single_succ, map_sum, dQuad₃_single_succ]
        exact Finset.sum_comm
  have htot : (dQuad K).comp (dQuad K) = 0 := by
    simp only [dQuad, LinearMap.add_comp, LinearMap.comp_add, h11, h22, h33, h44,
      h12, h13, h14, h23, h24, h34, add_zero, zero_add]
    refine LinearMap.ext fun q ↦ ?_
    simp only [LinearMap.add_apply, LinearMap.zero_apply]
    have hcancel : ∀ a b c d e f : Chain₄ K,
        (((a + b + c) + (a + d + e)) + (b + d + f)) + (c + e + f) = 0 := fun a b c d e f ↦ by
      calc
        (((a + b + c) + (a + d + e)) + (b + d + f)) + (c + e + f)
            = (a + a) + (b + b) + (c + c) + (d + d) + (e + e) + (f + f) := by abel
        _ = 0 := by simp [zmod2_add_self]
    exact hcancel _ _ _ _ _ _
  exact LinearMap.congr_fun htot z

theorem supportedInDeg_dQuad {K : SSet.{0}} {N : ℕ} {z : Chain₄ K}
    (hz : SupportedInDeg K (N + 1) z) : SupportedInDeg K N (dQuad K z) := by
  have hgen : ∀ (D : Chain₄ K →ₗ[ZMod 2] Chain₄ K),
      (∀ q : SimplexQuad K, quadDeg q = N + 1 → SupportedInDeg K N (D (Finsupp.single q 1))) →
      SupportedInDeg K N (D z) := by
    intro D hD
    rw [← Finsupp.sum_single z, Finsupp.sum, map_sum]
    refine supportedInDeg_sum _ _ fun q hq ↦ ?_
    have heq : Finsupp.single q (z q) = z q • Finsupp.single q 1 := by simp
    rw [heq, map_smul]
    exact supportedInDeg_smul _ (hD q (hz q hq))
  simp only [dQuad, LinearMap.add_apply]
  refine supportedInDeg_add (supportedInDeg_add (supportedInDeg_add ?_ ?_) ?_) ?_
  · refine hgen (dQuad₁ K) fun ⟨p₁, p₂, p₃, p₄, s₁, s₂, s₃, s₄⟩ hdeg ↦ ?_
    cases p₁ with
    | zero => simp [supportedInDeg_zero]
    | succ p₁ =>
      rw [dQuad₁_single_succ]
      exact supportedInDeg_sum _ _ fun _ _ ↦ supportedInDeg_single (by
        change p₁ + p₂ + p₃ + p₄ = N; change (p₁ + 1) + p₂ + p₃ + p₄ = N + 1 at hdeg; omega)
  · refine hgen (dQuad₂ K) fun ⟨p₁, p₂, p₃, p₄, s₁, s₂, s₃, s₄⟩ hdeg ↦ ?_
    cases p₂ with
    | zero => simp [supportedInDeg_zero]
    | succ p₂ =>
      rw [dQuad₂_single_succ]
      exact supportedInDeg_sum _ _ fun _ _ ↦ supportedInDeg_single (by
        change p₁ + p₂ + p₃ + p₄ = N; change p₁ + (p₂ + 1) + p₃ + p₄ = N + 1 at hdeg; omega)
  · refine hgen (dQuad₃ K) fun ⟨p₁, p₂, p₃, p₄, s₁, s₂, s₃, s₄⟩ hdeg ↦ ?_
    cases p₃ with
    | zero => simp [supportedInDeg_zero]
    | succ p₃ =>
      rw [dQuad₃_single_succ]
      exact supportedInDeg_sum _ _ fun _ _ ↦ supportedInDeg_single (by
        change p₁ + p₂ + p₃ + p₄ = N; change p₁ + p₂ + (p₃ + 1) + p₄ = N + 1 at hdeg; omega)
  · refine hgen (dQuad₄ K) fun ⟨p₁, p₂, p₃, p₄, s₁, s₂, s₃, s₄⟩ hdeg ↦ ?_
    cases p₄ with
    | zero => simp [supportedInDeg_zero]
    | succ p₄ =>
      rw [dQuad₄_single_succ]
      exact supportedInDeg_sum _ _ fun _ _ ↦ supportedInDeg_single (by
        change p₁ + p₂ + p₃ + p₄ = N; change p₁ + p₂ + p₃ + (p₄ + 1) = N + 1 at hdeg; omega)

/-- Swap factors 1 and 2 on `Chain₄ K`. -/
def tau₁ (K : SSet.{0}) : Chain₄ K →ₗ[ZMod 2] Chain₄ K :=
  liftQuad fun q ↦ ⟨q.p₂, q.p₁, q.p₃, q.p₄, q.s₂, q.s₁, q.s₃, q.s₄⟩

/-- Swap factors 3 and 4 on `Chain₄ K`. -/
def tau₂ (K : SSet.{0}) : Chain₄ K →ₗ[ZMod 2] Chain₄ K :=
  liftQuad fun q ↦ ⟨q.p₁, q.p₂, q.p₄, q.p₃, q.s₁, q.s₂, q.s₄, q.s₃⟩

/-- Swap factors 2 and 3 on `Chain₄ K`. -/
def tau₂₃ (K : SSet.{0}) : Chain₄ K →ₗ[ZMod 2] Chain₄ K :=
  liftQuad fun q ↦ ⟨q.p₁, q.p₃, q.p₂, q.p₄, q.s₁, q.s₃, q.s₂, q.s₄⟩

@[simp] theorem tau₂₃_single (K : SSet.{0}) (q : SimplexQuad K) :
    tau₂₃ K (Finsupp.single q 1) =
      Finsupp.single ⟨q.p₁, q.p₃, q.p₂, q.p₄, q.s₁, q.s₃, q.s₂, q.s₄⟩ 1 := by
  simp [tau₂₃]

/-- Double transposition `(12)(34)` on `Chain₄ K`. -/
def alpha₄ (K : SSet.{0}) : Chain₄ K →ₗ[ZMod 2] Chain₄ K :=
  liftQuad fun q ↦ ⟨q.p₂, q.p₁, q.p₄, q.p₃, q.s₂, q.s₁, q.s₄, q.s₃⟩

/-- Double transposition `(13)(24)` on `Chain₄ K`. -/
def beta₄ (K : SSet.{0}) : Chain₄ K →ₗ[ZMod 2] Chain₄ K :=
  liftQuad fun q ↦ ⟨q.p₃, q.p₄, q.p₁, q.p₂, q.s₃, q.s₄, q.s₁, q.s₂⟩

/-- Pushforward of `Chain₄` along a simplicial map `f : K ⟶ L`. -/
def mapQuad {K L : SSet.{0}} (f : K ⟶ L) : Chain₄ K →ₗ[ZMod 2] Chain₄ L :=
  liftQuad fun q ↦ ⟨q.p₁, q.p₂, q.p₃, q.p₄, f.app _ q.s₁, f.app _ q.s₂, f.app _ q.s₃, f.app _ q.s₄⟩

theorem supportedInDeg_liftQuad {K L : SSet.{0}} (f : SimplexQuad K → SimplexQuad L)
    (hdeg : ∀ q, quadDeg (f q) = quadDeg q) {N : ℕ} {z : Chain₄ K}
    (hz : SupportedInDeg K N z) : SupportedInDeg L N (liftQuad f z) := by
  rw [← Finsupp.sum_single z, Finsupp.sum, map_sum]
  refine supportedInDeg_sum _ _ fun q hq ↦ ?_
  have heq : Finsupp.single q (z q) = z q • Finsupp.single q 1 := by simp
  rw [heq, map_smul, liftQuad_single]
  exact supportedInDeg_smul _ (supportedInDeg_single ((hdeg q).trans (hz q hq)))

theorem supportedInDeg_mapQuad {K L : SSet.{0}} (f : K ⟶ L) {N : ℕ} {z : Chain₄ K}
    (hz : SupportedInDeg K N z) : SupportedInDeg L N (mapQuad f z) :=
  supportedInDeg_liftQuad _ (fun _ ↦ by unfold quadDeg; rfl) hz

theorem supportedInDeg_tau₁ {K : SSet.{0}} {N : ℕ} {z : Chain₄ K} (hz : SupportedInDeg K N z) :
    SupportedInDeg K N (tau₁ K z) :=
  supportedInDeg_liftQuad _ (fun q ↦ by unfold quadDeg; dsimp; omega) hz

theorem supportedInDeg_tau₂ {K : SSet.{0}} {N : ℕ} {z : Chain₄ K} (hz : SupportedInDeg K N z) :
    SupportedInDeg K N (tau₂ K z) :=
  supportedInDeg_liftQuad _ (fun q ↦ by unfold quadDeg; dsimp; omega) hz

theorem supportedInDeg_tau₂₃ {K : SSet.{0}} {N : ℕ} {z : Chain₄ K} (hz : SupportedInDeg K N z) :
    SupportedInDeg K N (tau₂₃ K z) :=
  supportedInDeg_liftQuad _ (fun q ↦ by unfold quadDeg; dsimp; omega) hz

theorem supportedInDeg_alpha₄ {K : SSet.{0}} {N : ℕ} {z : Chain₄ K} (hz : SupportedInDeg K N z) :
    SupportedInDeg K N (alpha₄ K z) :=
  supportedInDeg_liftQuad _ (fun q ↦ by unfold quadDeg; dsimp; omega) hz

theorem supportedInDeg_beta₄ {K : SSet.{0}} {N : ℕ} {z : Chain₄ K} (hz : SupportedInDeg K N z) :
    SupportedInDeg K N (beta₄ K z) :=
  supportedInDeg_liftQuad _ (fun q ↦ by unfold quadDeg; dsimp; omega) hz

@[simp] theorem mapQuad_id (K : SSet.{0}) (z : Chain₄ K) : mapQuad (𝟙 K) z = z := by
  have h : mapQuad (𝟙 K) = LinearMap.id := by ext _ : 2; simp [mapQuad]
  exact LinearMap.congr_fun h z

theorem mapQuad_comp {K L M : SSet.{0}} (f : K ⟶ L) (g : L ⟶ M) (z : Chain₄ K) :
    mapQuad (f ≫ g) z = mapQuad g (mapQuad f z) := by
  have h : mapQuad (f ≫ g) = (mapQuad g).comp (mapQuad f) := by ext _ : 2; simp [mapQuad]
  exact LinearMap.congr_fun h z

theorem mapQuad_dQuad {K L : SSet.{0}} (f : K ⟶ L) (z : Chain₄ K) :
    mapQuad f (dQuad K z) = dQuad L (mapQuad f z) := by
  have h : (mapQuad f).comp (dQuad K) = (dQuad L).comp (mapQuad f) := by
    ext ⟨p₁, p₂, p₃, p₄, s₁, s₂, s₃, s₄⟩ : 2
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, dQuad, LinearMap.add_apply, map_add,
      mapQuad, liftQuad_single]
    have h1 : mapQuad f (dQuad₁ K (Finsupp.single ⟨p₁, p₂, p₃, p₄, s₁, s₂, s₃, s₄⟩ 1)) =
        dQuad₁ L (Finsupp.single ⟨p₁, p₂, p₃, p₄, f.app _ s₁, f.app _ s₂, f.app _ s₃,
          f.app _ s₄⟩ 1) := by cases p₁ <;> simp [mapQuad, map_delta_apply]
    have h2 : mapQuad f (dQuad₂ K (Finsupp.single ⟨p₁, p₂, p₃, p₄, s₁, s₂, s₃, s₄⟩ 1)) =
        dQuad₂ L (Finsupp.single ⟨p₁, p₂, p₃, p₄, f.app _ s₁, f.app _ s₂, f.app _ s₃,
          f.app _ s₄⟩ 1) := by cases p₂ <;> simp [mapQuad, map_delta_apply]
    have h3 : mapQuad f (dQuad₃ K (Finsupp.single ⟨p₁, p₂, p₃, p₄, s₁, s₂, s₃, s₄⟩ 1)) =
        dQuad₃ L (Finsupp.single ⟨p₁, p₂, p₃, p₄, f.app _ s₁, f.app _ s₂, f.app _ s₃,
          f.app _ s₄⟩ 1) := by cases p₃ <;> simp [mapQuad, map_delta_apply]
    have h4 : mapQuad f (dQuad₄ K (Finsupp.single ⟨p₁, p₂, p₃, p₄, s₁, s₂, s₃, s₄⟩ 1)) =
        dQuad₄ L (Finsupp.single ⟨p₁, p₂, p₃, p₄, f.app _ s₁, f.app _ s₂, f.app _ s₃,
          f.app _ s₄⟩ 1) := by cases p₄ <;> simp [mapQuad, map_delta_apply]
    exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) h1 h2) h3) h4
  exact LinearMap.congr_fun h z

theorem mapQuad_tau₁ {K L : SSet.{0}} (f : K ⟶ L) (z : Chain₄ K) :
    mapQuad f (tau₁ K z) = tau₁ L (mapQuad f z) :=
  LinearMap.congr_fun (f := (mapQuad f).comp (tau₁ K)) (g := (tau₁ L).comp (mapQuad f))
    (by ext _ : 2; simp [mapQuad, tau₁]) z

theorem mapQuad_tau₂ {K L : SSet.{0}} (f : K ⟶ L) (z : Chain₄ K) :
    mapQuad f (tau₂ K z) = tau₂ L (mapQuad f z) :=
  LinearMap.congr_fun (f := (mapQuad f).comp (tau₂ K)) (g := (tau₂ L).comp (mapQuad f))
    (by ext _ : 2; simp [mapQuad, tau₂]) z

theorem mapQuad_tau₂₃ {K L : SSet.{0}} (f : K ⟶ L) (z : Chain₄ K) :
    mapQuad f (tau₂₃ K z) = tau₂₃ L (mapQuad f z) :=
  LinearMap.congr_fun (f := (mapQuad f).comp (tau₂₃ K)) (g := (tau₂₃ L).comp (mapQuad f))
    (by ext _ : 2; simp [mapQuad, tau₂₃]) z

theorem mapQuad_alpha₄ {K L : SSet.{0}} (f : K ⟶ L) (z : Chain₄ K) :
    mapQuad f (alpha₄ K z) = alpha₄ L (mapQuad f z) :=
  LinearMap.congr_fun (f := (mapQuad f).comp (alpha₄ K)) (g := (alpha₄ L).comp (mapQuad f))
    (by ext _ : 2; simp [mapQuad, alpha₄]) z

theorem mapQuad_beta₄ {K L : SSet.{0}} (f : K ⟶ L) (z : Chain₄ K) :
    mapQuad f (beta₄ K z) = beta₄ L (mapQuad f z) :=
  LinearMap.congr_fun (f := (mapQuad f).comp (beta₄ K)) (g := (beta₄ L).comp (mapQuad f))
    (by ext _ : 2; simp [mapQuad, beta₄]) z

@[simp] theorem tau₁_tau₁ (K : SSet.{0}) (z : Chain₄ K) : tau₁ K (tau₁ K z) = z :=
  LinearMap.congr_fun (f := (tau₁ K).comp (tau₁ K)) (g := LinearMap.id)
    (by ext _ : 2; simp [tau₁]) z

@[simp] theorem tau₂_tau₂ (K : SSet.{0}) (z : Chain₄ K) : tau₂ K (tau₂ K z) = z :=
  LinearMap.congr_fun (f := (tau₂ K).comp (tau₂ K)) (g := LinearMap.id)
    (by ext _ : 2; simp [tau₂]) z

@[simp] theorem tau₂₃_tau₂₃ (K : SSet.{0}) (z : Chain₄ K) : tau₂₃ K (tau₂₃ K z) = z :=
  LinearMap.congr_fun (f := (tau₂₃ K).comp (tau₂₃ K)) (g := LinearMap.id)
    (by ext _ : 2; simp [tau₂₃]) z

@[simp] theorem alpha₄_alpha₄ (K : SSet.{0}) (z : Chain₄ K) : alpha₄ K (alpha₄ K z) = z :=
  LinearMap.congr_fun (f := (alpha₄ K).comp (alpha₄ K)) (g := LinearMap.id)
    (by ext _ : 2; simp [alpha₄]) z

@[simp] theorem beta₄_beta₄ (K : SSet.{0}) (z : Chain₄ K) : beta₄ K (beta₄ K z) = z :=
  LinearMap.congr_fun (f := (beta₄ K).comp (beta₄ K)) (g := LinearMap.id)
    (by ext _ : 2; simp [beta₄]) z

theorem tau₁_tau₂ (K : SSet.{0}) (z : Chain₄ K) : tau₁ K (tau₂ K z) = alpha₄ K z :=
  LinearMap.congr_fun (f := (tau₁ K).comp (tau₂ K)) (g := alpha₄ K)
    (by ext _ : 2; simp [tau₁, tau₂, alpha₄]) z

theorem tau₂_tau₁ (K : SSet.{0}) (z : Chain₄ K) : tau₂ K (tau₁ K z) = alpha₄ K z :=
  LinearMap.congr_fun (f := (tau₂ K).comp (tau₁ K)) (g := alpha₄ K)
    (by ext _ : 2; simp [tau₁, tau₂, alpha₄]) z

theorem tau₁_alpha₄ (K : SSet.{0}) (z : Chain₄ K) : tau₁ K (alpha₄ K z) = tau₂ K z :=
  LinearMap.congr_fun (f := (tau₁ K).comp (alpha₄ K)) (g := tau₂ K)
    (by ext _ : 2; simp [tau₁, tau₂, alpha₄]) z

theorem tau₂_alpha₄ (K : SSet.{0}) (z : Chain₄ K) : tau₂ K (alpha₄ K z) = tau₁ K z :=
  LinearMap.congr_fun (f := (tau₂ K).comp (alpha₄ K)) (g := tau₁ K)
    (by ext _ : 2; simp [tau₁, tau₂, alpha₄]) z

theorem beta₄_tau₁ (K : SSet.{0}) (z : Chain₄ K) : beta₄ K (tau₁ K z) = tau₂ K (beta₄ K z) :=
  LinearMap.congr_fun (f := (beta₄ K).comp (tau₁ K)) (g := (tau₂ K).comp (beta₄ K))
    (by ext _ : 2; simp [beta₄, tau₁, tau₂]) z

theorem beta₄_tau₂ (K : SSet.{0}) (z : Chain₄ K) : beta₄ K (tau₂ K z) = tau₁ K (beta₄ K z) :=
  LinearMap.congr_fun (f := (beta₄ K).comp (tau₂ K)) (g := (tau₁ K).comp (beta₄ K))
    (by ext _ : 2; simp [beta₄, tau₁, tau₂]) z

theorem beta₄_alpha₄ (K : SSet.{0}) (z : Chain₄ K) : beta₄ K (alpha₄ K z) = alpha₄ K (beta₄ K z) :=
  LinearMap.congr_fun (f := (beta₄ K).comp (alpha₄ K)) (g := (alpha₄ K).comp (beta₄ K))
    (by ext _ : 2; simp [beta₄, alpha₄]) z

theorem tau₂₃_alpha₄ (K : SSet.{0}) (z : Chain₄ K) : tau₂₃ K (alpha₄ K z) = beta₄ K (tau₂₃ K z) :=
  LinearMap.congr_fun (f := (tau₂₃ K).comp (alpha₄ K)) (g := (beta₄ K).comp (tau₂₃ K))
    (by ext _ : 2; simp [tau₂₃, alpha₄, beta₄]) z

theorem tau₂₃_beta₄ (K : SSet.{0}) (z : Chain₄ K) : tau₂₃ K (beta₄ K z) = alpha₄ K (tau₂₃ K z) :=
  LinearMap.congr_fun (f := (tau₂₃ K).comp (beta₄ K)) (g := (alpha₄ K).comp (tau₂₃ K))
    (by ext _ : 2; simp [tau₂₃, alpha₄, beta₄]) z

theorem dQuad_tau₁ (K : SSet.{0}) (z : Chain₄ K) : dQuad K (tau₁ K z) = tau₁ K (dQuad K z) := by
  have h : (dQuad K).comp (tau₁ K) = (tau₁ K).comp (dQuad K) := by
    ext ⟨p₁, p₂, p₃, p₄, _, _, _, _⟩ : 2
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, dQuad, LinearMap.add_apply, map_add,
      tau₁, liftQuad_single]
    cases p₁ <;> cases p₂ <;> cases p₃ <;> cases p₄ <;> simp <;> abel
  exact LinearMap.congr_fun h z

theorem dQuad_tau₂ (K : SSet.{0}) (z : Chain₄ K) : dQuad K (tau₂ K z) = tau₂ K (dQuad K z) := by
  have h : (dQuad K).comp (tau₂ K) = (tau₂ K).comp (dQuad K) := by
    ext ⟨p₁, p₂, p₃, p₄, _, _, _, _⟩ : 2
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, dQuad, LinearMap.add_apply, map_add,
      tau₂, liftQuad_single]
    cases p₁ <;> cases p₂ <;> cases p₃ <;> cases p₄ <;> simp <;> abel
  exact LinearMap.congr_fun h z

theorem dQuad_tau₂₃ (K : SSet.{0}) (z : Chain₄ K) : dQuad K (tau₂₃ K z) = tau₂₃ K (dQuad K z) := by
  have h : (dQuad K).comp (tau₂₃ K) = (tau₂₃ K).comp (dQuad K) := by
    ext ⟨p₁, p₂, p₃, p₄, _, _, _, _⟩ : 2
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, dQuad, LinearMap.add_apply, map_add,
      tau₂₃, liftQuad_single]
    cases p₁ <;> cases p₂ <;> cases p₃ <;> cases p₄ <;> simp <;> abel
  exact LinearMap.congr_fun h z

theorem dQuad_alpha₄ (K : SSet.{0}) (z : Chain₄ K) :
    dQuad K (alpha₄ K z) = alpha₄ K (dQuad K z) := by
  rw [← tau₁_tau₂, dQuad_tau₁, dQuad_tau₂, tau₁_tau₂]

theorem dQuad_beta₄ (K : SSet.{0}) (z : Chain₄ K) :
    dQuad K (beta₄ K z) = beta₄ K (dQuad K z) := by
  have h : beta₄ K z = tau₂₃ K (alpha₄ K (tau₂₃ K z)) := by rw [tau₂₃_alpha₄, tau₂₃_tau₂₃]
  rw [h, dQuad_tau₂₃, dQuad_alpha₄, dQuad_tau₂₃, tau₂₃_alpha₄, tau₂₃_tau₂₃]

/-- Bilinear tensor product `Chain₂ K × Chain₂ K → Chain₄ K`. -/
def tensor₂₂ (K : SSet.{0}) : Chain₂ K →ₗ[ZMod 2] Chain₂ K →ₗ[ZMod 2] Chain₄ K :=
  Finsupp.lsum (ZMod 2) fun x ↦ LinearMap.id.smulRight <|
    Finsupp.lsum (ZMod 2) fun y ↦ LinearMap.id.smulRight <|
      Finsupp.single ⟨x.p, x.q, y.p, y.q, x.fst, x.snd, y.fst, y.snd⟩ (1 : ZMod 2)

@[simp] theorem tensor₂₂_single (K : SSet.{0}) (x y : SimplexPair K) :
    tensor₂₂ K (Finsupp.single x 1) (Finsupp.single y 1) =
      Finsupp.single ⟨x.p, x.q, y.p, y.q, x.fst, x.snd, y.fst, y.snd⟩ 1 := by
  simp [tensor₂₂]

theorem supportedInDeg_tensor₂₂ {K : SSet.{0}} {M N : ℕ} {x y : Chain₂ K}
    (hx : SupportedInDeg₂ K M x) (hy : SupportedInDeg₂ K N y) :
    SupportedInDeg K (M + N) (tensor₂₂ K x y) := by
  rw [← Finsupp.sum_single x, Finsupp.sum, map_sum, LinearMap.sum_apply]
  refine supportedInDeg_sum _ _ fun a ha ↦ ?_
  rw [← Finsupp.sum_single y, Finsupp.sum, map_sum]
  refine supportedInDeg_sum _ _ fun b hb ↦ ?_
  have h1 : Finsupp.single a (x a) = x a • Finsupp.single a 1 := by simp
  have h2 : Finsupp.single b (y b) = y b • Finsupp.single b 1 := by simp
  rw [h1, map_smul, LinearMap.smul_apply, h2, map_smul, tensor₂₂_single]
  refine supportedInDeg_smul _ (supportedInDeg_smul _ (supportedInDeg_single ?_))
  have ha' := hx a ha
  have hb' := hy b hb
  unfold quadDeg pairDeg at *
  dsimp
  omega

theorem dQuad_tensor₂₂ (K : SSet.{0}) (x y : Chain₂ K) :
    dQuad K (tensor₂₂ K x y) = tensor₂₂ K (dPair K x) y + tensor₂₂ K x (dPair K y) := by
  have h : ∀ a : SimplexPair K, ∀ b : SimplexPair K,
      dQuad K (tensor₂₂ K (Finsupp.single a 1) (Finsupp.single b 1)) =
        tensor₂₂ K (dPair K (Finsupp.single a 1)) (Finsupp.single b 1) +
          tensor₂₂ K (Finsupp.single a 1) (dPair K (Finsupp.single b 1)) := by
    rintro ⟨p₁, p₂, s₁, s₂⟩ ⟨p₃, p₄, s₃, s₄⟩
    simp only [tensor₂₂_single, dQuad, dPair_apply, LinearMap.add_apply, map_add]
    cases p₁ <;> cases p₂ <;> cases p₃ <;> cases p₄ <;>
      simp [LinearMap.sum_apply, map_sum] <;> abel
  have hlin : (dQuad K).comp (tensor₂₂ K x) =
      tensor₂₂ K (dPair K x) + (tensor₂₂ K x).comp (dPair K) := by
    ext b : 2
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.add_apply]
    have h' : (dQuad K).comp ((LinearMap.flip (tensor₂₂ K)) (Finsupp.single b 1)) =
        ((LinearMap.flip (tensor₂₂ K)) (Finsupp.single b 1)).comp (dPair K) +
          (LinearMap.flip (tensor₂₂ K)) (dPair K (Finsupp.single b 1)) := by
      ext a : 2; simpa using h a b
    exact LinearMap.congr_fun h' x
  exact LinearMap.congr_fun hlin y

theorem mapQuad_tensor₂₂ {K L : SSet.{0}} (f : K ⟶ L) (x y : Chain₂ K) :
    mapQuad f (tensor₂₂ K x y) = tensor₂₂ L (mapPair f x) (mapPair f y) := by
  have h1 : ∀ a : SimplexPair K,
      (mapQuad f).comp (tensor₂₂ K (Finsupp.single a 1)) =
        (tensor₂₂ L (mapPair f (Finsupp.single a 1))).comp (mapPair f) := fun a ↦ by
    ext b : 2; simp [mapQuad]
  have h2 : (mapQuad f).comp ((LinearMap.flip (tensor₂₂ K)) y) =
      ((LinearMap.flip (tensor₂₂ L)) (mapPair f y)).comp (mapPair f) := by
    ext a : 2; exact LinearMap.congr_fun (h1 a) y
  exact LinearMap.congr_fun h2 x

theorem tau₁_tensor₂₂ (K : SSet.{0}) (x y : Chain₂ K) :
    tau₁ K (tensor₂₂ K x y) = tensor₂₂ K (swap₂ K x) y := by
  have h1 : ∀ a : SimplexPair K, (tau₁ K).comp (tensor₂₂ K (Finsupp.single a 1)) =
      tensor₂₂ K (swap₂ K (Finsupp.single a 1)) := fun a ↦ by
    ext b : 2; simp [tau₁]
  have h2 : (tau₁ K).comp ((LinearMap.flip (tensor₂₂ K)) y) =
      ((LinearMap.flip (tensor₂₂ K)) y).comp (swap₂ K) := by
    ext a : 2; exact LinearMap.congr_fun (h1 a) y
  exact LinearMap.congr_fun h2 x

theorem tau₂_tensor₂₂ (K : SSet.{0}) (x y : Chain₂ K) :
    tau₂ K (tensor₂₂ K x y) = tensor₂₂ K x (swap₂ K y) := by
  have h1 : ∀ a : SimplexPair K, (tau₂ K).comp (tensor₂₂ K (Finsupp.single a 1)) =
      (tensor₂₂ K (Finsupp.single a 1)).comp (swap₂ K) := fun a ↦ by
    ext b : 2; simp [tau₂]
  have h2 : (tau₂ K).comp ((LinearMap.flip (tensor₂₂ K)) y) =
      (LinearMap.flip (tensor₂₂ K)) (swap₂ K y) := by
    ext a : 2; exact LinearMap.congr_fun (h1 a) y
  exact LinearMap.congr_fun h2 x

theorem beta₄_tensor₂₂ (K : SSet.{0}) (x y : Chain₂ K) :
    beta₄ K (tensor₂₂ K x y) = tensor₂₂ K y x := by
  have h1 : ∀ a : SimplexPair K, (beta₄ K).comp (tensor₂₂ K (Finsupp.single a 1)) =
      (LinearMap.flip (tensor₂₂ K)) (Finsupp.single a 1) := fun a ↦ by
    ext b : 2; simp [beta₄]
  have h2 : (beta₄ K).comp ((LinearMap.flip (tensor₂₂ K)) y) = tensor₂₂ K y := by
    ext a : 2; exact LinearMap.congr_fun (h1 a) y
  exact LinearMap.congr_fun h2 x

/-- Apply two `Chain₁ K → Chain₂ K` operators componentwise to a pair chain `Chain₂ K`. -/
def pairApply (K : SSet.{0}) (F G : Chain₁ K →ₗ[ZMod 2] Chain₂ K) :
    Chain₂ K →ₗ[ZMod 2] Chain₄ K :=
  Finsupp.lsum (ZMod 2) fun x ↦ LinearMap.id.smulRight <|
    tensor₂₂ K (F (Finsupp.single ⟨x.p, x.fst⟩ 1)) (G (Finsupp.single ⟨x.q, x.snd⟩ 1))

@[simp] theorem pairApply_single (K : SSet.{0}) (F G : Chain₁ K →ₗ[ZMod 2] Chain₂ K)
    (x : SimplexPair K) :
    pairApply K F G (Finsupp.single x 1) =
      tensor₂₂ K (F (Finsupp.single ⟨x.p, x.fst⟩ 1)) (G (Finsupp.single ⟨x.q, x.snd⟩ 1)) := by
  simp [pairApply]

theorem pairApply_add_left (K : SSet.{0}) (F₁ F₂ G : Chain₁ K →ₗ[ZMod 2] Chain₂ K) (z : Chain₂ K) :
    pairApply K (F₁ + F₂) G z = pairApply K F₁ G z + pairApply K F₂ G z := by
  have h : pairApply K (F₁ + F₂) G = pairApply K F₁ G + pairApply K F₂ G := by ext _ : 2; simp
  exact LinearMap.congr_fun h z

theorem pairApply_add_right (K : SSet.{0}) (F G₁ G₂ : Chain₁ K →ₗ[ZMod 2] Chain₂ K) (z : Chain₂ K) :
    pairApply K F (G₁ + G₂) z = pairApply K F G₁ z + pairApply K F G₂ z := by
  have h : pairApply K F (G₁ + G₂) = pairApply K F G₁ + pairApply K F G₂ := by ext _ : 2; simp
  exact LinearMap.congr_fun h z

theorem pairApply_zero_left (K : SSet.{0}) (G : Chain₁ K →ₗ[ZMod 2] Chain₂ K) (z : Chain₂ K) :
    pairApply K 0 G z = 0 := by
  have h : pairApply K 0 G = 0 := by ext _ : 2; simp
  exact LinearMap.congr_fun h z

theorem pairApply_zero_right (K : SSet.{0}) (F : Chain₁ K →ₗ[ZMod 2] Chain₂ K) (z : Chain₂ K) :
    pairApply K F 0 z = 0 := by
  have h : pairApply K F 0 = 0 := by ext _ : 2; simp
  exact LinearMap.congr_fun h z

theorem dQuad_pairApply_add_pairApply_dPair (K : SSet.{0})
    (F G : Chain₁ K →ₗ[ZMod 2] Chain₂ K) (z : Chain₂ K) :
    dQuad K (pairApply K F G z) + pairApply K F G (dPair K z) =
      pairApply K ((dPair K).comp F + F.comp (dChain₁ K)) G z +
        pairApply K F ((dPair K).comp G + G.comp (dChain₁ K)) z := by
  have h : (dQuad K).comp (pairApply K F G) + (pairApply K F G).comp (dPair K) =
      pairApply K ((dPair K).comp F + F.comp (dChain₁ K)) G +
        pairApply K F ((dPair K).comp G + G.comp (dChain₁ K)) := by
    ext ⟨p, q, s, t⟩ : 2
    simp only [LinearMap.add_apply, LinearMap.comp_apply, Finsupp.lsingle_apply, pairApply_single,
      dQuad_tensor₂₂, dPair_apply, map_add]
    have hL : pairApply K F G (dLeft K (Finsupp.single ⟨p, q, s, t⟩ 1)) =
        tensor₂₂ K (F (dChain₁ K (Finsupp.single ⟨p, s⟩ 1))) (G (Finsupp.single ⟨q, t⟩ 1)) := by
      cases p <;> simp [map_sum, LinearMap.sum_apply]
    have hR : pairApply K F G (dRight K (Finsupp.single ⟨p, q, s, t⟩ 1)) =
        tensor₂₂ K (F (Finsupp.single ⟨p, s⟩ 1)) (G (dChain₁ K (Finsupp.single ⟨q, t⟩ 1))) := by
      cases q <;> simp [map_sum]
    rw [hL, hR]
    abel
  exact LinearMap.congr_fun h z

theorem tau₁_pairApply (K : SSet.{0}) (F G : Chain₁ K →ₗ[ZMod 2] Chain₂ K) (z : Chain₂ K) :
    tau₁ K (pairApply K F G z) = pairApply K ((swap₂ K).comp F) G z := by
  have h : (tau₁ K).comp (pairApply K F G) = pairApply K ((swap₂ K).comp F) G := by
    ext _ : 2; simp [tau₁_tensor₂₂]
  exact LinearMap.congr_fun h z

theorem tau₂_pairApply (K : SSet.{0}) (F G : Chain₁ K →ₗ[ZMod 2] Chain₂ K) (z : Chain₂ K) :
    tau₂ K (pairApply K F G z) = pairApply K F ((swap₂ K).comp G) z := by
  have h : (tau₂ K).comp (pairApply K F G) = pairApply K F ((swap₂ K).comp G) := by
    ext _ : 2; simp [tau₂_tensor₂₂]
  exact LinearMap.congr_fun h z

theorem alpha₄_pairApply (K : SSet.{0}) (F G : Chain₁ K →ₗ[ZMod 2] Chain₂ K) (z : Chain₂ K) :
    alpha₄ K (pairApply K F G z) = pairApply K ((swap₂ K).comp F) ((swap₂ K).comp G) z := by
  rw [← tau₁_tau₂, tau₂_pairApply, tau₁_pairApply]

theorem beta₄_pairApply (K : SSet.{0}) (F G : Chain₁ K →ₗ[ZMod 2] Chain₂ K) (z : Chain₂ K) :
    beta₄ K (pairApply K F G z) = pairApply K G F (swap₂ K z) := by
  have h : (beta₄ K).comp (pairApply K F G) = (pairApply K G F).comp (swap₂ K) := by
    ext _ : 2; simp [beta₄_tensor₂₂]
  exact LinearMap.congr_fun h z

theorem mapQuad_pairApply {K L : SSet.{0}} (f : K ⟶ L)
    (FK GK : Chain₁ K →ₗ[ZMod 2] Chain₂ K) (FL GL : Chain₁ L →ₗ[ZMod 2] Chain₂ L)
    (hF : ∀ c, mapPair f (FK c) = FL (mapChain₁ f c))
    (hG : ∀ c, mapPair f (GK c) = GL (mapChain₁ f c)) (z : Chain₂ K) :
    mapQuad f (pairApply K FK GK z) = pairApply L FL GL (mapPair f z) := by
  have h : (mapQuad f).comp (pairApply K FK GK) = (pairApply L FL GL).comp (mapPair f) := by
    ext _ : 2; simp [mapQuad_tensor₂₂, hF, hG]
  exact LinearMap.congr_fun h z

theorem supportedInDeg_pairApply {K : SSet.{0}} {a b N : ℕ}
    {F G : Chain₁ K →ₗ[ZMod 2] Chain₂ K}
    (hF : ∀ {p} (s : K _⦋p⦌), SupportedInDeg₂ K (p + a) (F (Finsupp.single ⟨p, s⟩ 1)))
    (hG : ∀ {q} (t : K _⦋q⦌), SupportedInDeg₂ K (q + b) (G (Finsupp.single ⟨q, t⟩ 1)))
    {z : Chain₂ K} (hz : SupportedInDeg₂ K N z) :
    SupportedInDeg K (N + a + b) (pairApply K F G z) := by
  rw [← Finsupp.sum_single z, Finsupp.sum, map_sum]
  refine supportedInDeg_sum _ _ fun x hx ↦ ?_
  have heq : Finsupp.single x (z x) = z x • Finsupp.single x 1 := by simp
  rw [heq, map_smul, pairApply_single]
  refine supportedInDeg_smul _ ?_
  have hdeg := supportedInDeg_tensor₂₂ (hF x.fst) (hG x.snd)
  have hx' : x.p + x.q = N := hz x hx
  have heqN : x.p + a + (x.q + b) = N + a + b := by omega
  rwa [heqN] at hdeg

/-- Evaluate four mod-`2` cochains on a $4$-fold chain `z : Chain₄ K`. -/
def evalQuad {K : SSet.{0}} {n₁ n₂ n₃ n₄ : ℕ}
    (u₁ : K _⦋n₁⦌ → ZMod 2) (u₂ : K _⦋n₂⦌ → ZMod 2)
    (u₃ : K _⦋n₃⦌ → ZMod 2) (u₄ : K _⦋n₄⦌ → ZMod 2) : Chain₄ K →ₗ[ZMod 2] ZMod 2 :=
  Finsupp.lsum (ZMod 2) fun q ↦ LinearMap.id.smulRight <|
    evalOne u₁ q.p₁ q.s₁ * evalOne u₂ q.p₂ q.s₂ * evalOne u₃ q.p₃ q.s₃ * evalOne u₄ q.p₄ q.s₄

@[simp] theorem evalQuad_single {K : SSet.{0}} {n₁ n₂ n₃ n₄ : ℕ}
    (u₁ : K _⦋n₁⦌ → ZMod 2) (u₂ : K _⦋n₂⦌ → ZMod 2)
    (u₃ : K _⦋n₃⦌ → ZMod 2) (u₄ : K _⦋n₄⦌ → ZMod 2) (q : SimplexQuad K) :
    evalQuad u₁ u₂ u₃ u₄ (Finsupp.single q 1) =
      evalOne u₁ q.p₁ q.s₁ * evalOne u₂ q.p₂ q.s₂ *
        evalOne u₃ q.p₃ q.s₃ * evalOne u₄ q.p₄ q.s₄ := by
  simp [evalQuad]

theorem evalQuad_single_eq {K : SSet.{0}} {n₁ n₂ n₃ n₄ : ℕ}
    (u₁ : K _⦋n₁⦌ → ZMod 2) (u₂ : K _⦋n₂⦌ → ZMod 2)
    (u₃ : K _⦋n₃⦌ → ZMod 2) (u₄ : K _⦋n₄⦌ → ZMod 2)
    (s₁ : K _⦋n₁⦌) (s₂ : K _⦋n₂⦌) (s₃ : K _⦋n₃⦌) (s₄ : K _⦋n₄⦌) :
    evalQuad u₁ u₂ u₃ u₄ (Finsupp.single ⟨n₁, n₂, n₃, n₄, s₁, s₂, s₃, s₄⟩ 1) =
      u₁ s₁ * u₂ s₂ * u₃ s₃ * u₄ s₄ := by
  simp [evalQuad]

theorem evalQuad_tensor₂₂ {K : SSet.{0}} {n₁ n₂ n₃ n₄ : ℕ}
    (u₁ : K _⦋n₁⦌ → ZMod 2) (u₂ : K _⦋n₂⦌ → ZMod 2)
    (u₃ : K _⦋n₃⦌ → ZMod 2) (u₄ : K _⦋n₄⦌ → ZMod 2) (x y : Chain₂ K) :
    evalQuad u₁ u₂ u₃ u₄ (tensor₂₂ K x y) = evalPair u₁ u₂ x * evalPair u₃ u₄ y := by
  have h1 : ∀ a : SimplexPair K,
      (evalQuad u₁ u₂ u₃ u₄).comp (tensor₂₂ K (Finsupp.single a 1)) =
        evalPair u₁ u₂ (Finsupp.single a 1) • evalPair u₃ u₄ := fun ⟨p₁, p₂, s₁, s₂⟩ ↦ by
    ext ⟨p₃, p₄, s₃, s₄⟩ : 2
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, tensor₂₂_single, LinearMap.smul_apply,
      smul_eq_mul, evalQuad_single, evalPair_single]
    ring
  have h2 : (evalQuad u₁ u₂ u₃ u₄).comp ((LinearMap.flip (tensor₂₂ K)) y) =
      evalPair u₃ u₄ y • evalPair u₁ u₂ := by
    ext a : 2
    simpa [mul_comm] using LinearMap.congr_fun (h1 a) y
  simpa [mul_comm] using LinearMap.congr_fun h2 x

theorem evalQuad_pairApply_steenrod {K : SSet.{0}} {n₁ n₂ n₃ n₄ : ℕ}
    (u₁ : K _⦋n₁⦌ → ZMod 2) (u₂ : K _⦋n₂⦌ → ZMod 2)
    (u₃ : K _⦋n₃⦌ → ZMod 2) (u₄ : K _⦋n₄⦌ → ZMod 2)
    (a b : ℕ) (ha : a ≤ n₁ + n₂) (hb : b ≤ n₃ + n₄) (z : Chain₂ K) :
    evalQuad u₁ u₂ u₃ u₄ (pairApply K (steenrodDiagChain K a) (steenrodDiagChain K b) z) =
      evalPair (fun (s : K _⦋n₁ + n₂ - a⦌) ↦ evalPair u₁ u₂ (steenrodDiag K a s))
        (fun (t : K _⦋n₃ + n₄ - b⦌) ↦ evalPair u₃ u₄ (steenrodDiag K b t)) z := by
  have hzero : ∀ {n m : ℕ} (v₁ : K _⦋n⦌ → ZMod 2) (v₂ : K _⦋m⦌ → ZMod 2) {N : ℕ} {w : Chain₂ K},
      SupportedInDeg₂ K N w → N ≠ n + m → evalPair v₁ v₂ w = 0 := by
    intro n m v₁ v₂ N w hw hne
    rw [← Finsupp.sum_single w, Finsupp.sum, map_sum]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have heq : Finsupp.single x (w x) = w x • Finsupp.single x 1 := by simp
    rw [heq, map_smul, evalPair_single]
    have hdeg := hw x hx
    unfold pairDeg at hdeg
    by_cases hp : x.p = n
    · have hq : x.q ≠ m := by omega
      simp [evalOne_ne _ hq]
    · simp [evalOne_ne _ hp]
  have h : (evalQuad u₁ u₂ u₃ u₄).comp
        (pairApply K (steenrodDiagChain K a) (steenrodDiagChain K b)) =
      evalPair (fun (s : K _⦋n₁ + n₂ - a⦌) ↦ evalPair u₁ u₂ (steenrodDiag K a s))
        (fun (t : K _⦋n₃ + n₄ - b⦌) ↦ evalPair u₃ u₄ (steenrodDiag K b t)) := by
    ext ⟨p, q, s, t⟩ : 2
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, pairApply_single,
      steenrodDiagChain_single, evalQuad_tensor₂₂, evalPair_single]
    by_cases hp : p = n₁ + n₂ - a
    · subst hp
      by_cases hq : q = n₃ + n₄ - b
      · subst hq; simp
      · simp only [evalOne_same, evalOne_ne _ hq, mul_zero]
        rw [hzero u₃ u₄ (steenrodDiag_support_deg K b t) (by omega), mul_zero]
    · simp only [evalOne_ne _ hp, zero_mul]
      rw [hzero u₁ u₂ (steenrodDiag_support_deg K a s) (by omega), zero_mul]
  exact LinearMap.congr_fun h z

theorem evalQuad_tau₁ {K : SSet.{0}} {n₁ n₂ n₃ n₄ : ℕ}
    (u₁ : K _⦋n₁⦌ → ZMod 2) (u₂ : K _⦋n₂⦌ → ZMod 2)
    (u₃ : K _⦋n₃⦌ → ZMod 2) (u₄ : K _⦋n₄⦌ → ZMod 2) (z : Chain₄ K) :
    evalQuad u₁ u₂ u₃ u₄ (tau₁ K z) = evalQuad u₂ u₁ u₃ u₄ z := by
  have h : (evalQuad u₁ u₂ u₃ u₄).comp (tau₁ K) = evalQuad u₂ u₁ u₃ u₄ := by
    ext ⟨p₁, p₂, p₃, p₄, s₁, s₂, s₃, s₄⟩ : 2
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, tau₁, liftQuad_single, evalQuad_single]
    ring
  exact LinearMap.congr_fun h z

theorem evalQuad_tau₂ {K : SSet.{0}} {n₁ n₂ n₃ n₄ : ℕ}
    (u₁ : K _⦋n₁⦌ → ZMod 2) (u₂ : K _⦋n₂⦌ → ZMod 2)
    (u₃ : K _⦋n₃⦌ → ZMod 2) (u₄ : K _⦋n₄⦌ → ZMod 2) (z : Chain₄ K) :
    evalQuad u₁ u₂ u₃ u₄ (tau₂ K z) = evalQuad u₁ u₂ u₄ u₃ z := by
  have h : (evalQuad u₁ u₂ u₃ u₄).comp (tau₂ K) = evalQuad u₁ u₂ u₄ u₃ := by
    ext ⟨p₁, p₂, p₃, p₄, s₁, s₂, s₃, s₄⟩ : 2
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, tau₂, liftQuad_single, evalQuad_single]
    ring
  exact LinearMap.congr_fun h z

theorem evalQuad_tau₂₃ {K : SSet.{0}} {n₁ n₂ n₃ n₄ : ℕ}
    (u₁ : K _⦋n₁⦌ → ZMod 2) (u₂ : K _⦋n₂⦌ → ZMod 2)
    (u₃ : K _⦋n₃⦌ → ZMod 2) (u₄ : K _⦋n₄⦌ → ZMod 2) (z : Chain₄ K) :
    evalQuad u₁ u₂ u₃ u₄ (tau₂₃ K z) = evalQuad u₁ u₃ u₂ u₄ z := by
  have h : (evalQuad u₁ u₂ u₃ u₄).comp (tau₂₃ K) = evalQuad u₁ u₃ u₂ u₄ := by
    ext ⟨p₁, p₂, p₃, p₄, s₁, s₂, s₃, s₄⟩ : 2
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, tau₂₃, liftQuad_single, evalQuad_single]
    ring
  exact LinearMap.congr_fun h z

theorem evalQuad_alpha₄ {K : SSet.{0}} {n₁ n₂ n₃ n₄ : ℕ}
    (u₁ : K _⦋n₁⦌ → ZMod 2) (u₂ : K _⦋n₂⦌ → ZMod 2)
    (u₃ : K _⦋n₃⦌ → ZMod 2) (u₄ : K _⦋n₄⦌ → ZMod 2) (z : Chain₄ K) :
    evalQuad u₁ u₂ u₃ u₄ (alpha₄ K z) = evalQuad u₂ u₁ u₄ u₃ z := by
  rw [← tau₁_tau₂, evalQuad_tau₁, evalQuad_tau₂]

theorem evalQuad_beta₄ {K : SSet.{0}} {n₁ n₂ n₃ n₄ : ℕ}
    (u₁ : K _⦋n₁⦌ → ZMod 2) (u₂ : K _⦋n₂⦌ → ZMod 2)
    (u₃ : K _⦋n₃⦌ → ZMod 2) (u₄ : K _⦋n₄⦌ → ZMod 2) (z : Chain₄ K) :
    evalQuad u₁ u₂ u₃ u₄ (beta₄ K z) = evalQuad u₃ u₄ u₁ u₂ z := by
  have h : beta₄ K z = tau₂₃ K (alpha₄ K (tau₂₃ K z)) := by rw [tau₂₃_alpha₄, tau₂₃_tau₂₃]
  rw [h, evalQuad_tau₂₃, evalQuad_alpha₄, evalQuad_tau₂₃]

/-- If `u₁, u₂, u₃, u₄` are cocycles, then `evalQuad u₁ u₂ u₃ u₄` vanishes on `dQuad K z`. -/
theorem evalQuad_dQuad_of_cocycle {K : SSet.{0}} {n₁ n₂ n₃ n₄ : ℕ}
    {u₁ : K _⦋n₁⦌ → ZMod 2} {u₂ : K _⦋n₂⦌ → ZMod 2}
    {u₃ : K _⦋n₃⦌ → ZMod 2} {u₄ : K _⦋n₄⦌ → ZMod 2}
    (h₁ : dCochain u₁ = 0) (h₂ : dCochain u₂ = 0)
    (h₃ : dCochain u₃ = 0) (h₄ : dCochain u₄ = 0) (z : Chain₄ K) :
    evalQuad u₁ u₂ u₃ u₄ (dQuad K z) = 0 := by
  have hsum : ∀ {n p : ℕ} {u : K _⦋n⦌ → ZMod 2} (hu : dCochain u = 0) (s : K _⦋p + 1⦌),
      (∑ i : Fin (p + 2), evalOne u p (K.δ i s)) = 0 := by
    intro n p u hu s
    by_cases hp : p = n
    · subst hp
      simp only [evalOne_same]
      have h0 : dCochain u s = 0 := congrFun hu s
      rwa [dCochain_apply] at h0
    · exact Finset.sum_eq_zero fun _ _ ↦ evalOne_ne u hp _
  have h : (evalQuad u₁ u₂ u₃ u₄).comp (dQuad K) = 0 := by
    ext ⟨p₁, p₂, p₃, p₄, s₁, s₂, s₃, s₄⟩ : 2
    have he1 : evalQuad u₁ u₂ u₃ u₄
        (dQuad₁ K (Finsupp.single ⟨p₁, p₂, p₃, p₄, s₁, s₂, s₃, s₄⟩ 1)) = 0 := by
      cases p₁ with
      | zero => simp
      | succ p₁ =>
        rw [dQuad₁_single_succ, map_sum]
        simp only [evalQuad_single, ← Finset.sum_mul, hsum h₁ s₁, zero_mul]
    have he2 : evalQuad u₁ u₂ u₃ u₄
        (dQuad₂ K (Finsupp.single ⟨p₁, p₂, p₃, p₄, s₁, s₂, s₃, s₄⟩ 1)) = 0 := by
      cases p₂ with
      | zero => simp
      | succ p₂ =>
        rw [dQuad₂_single_succ, map_sum]
        simp only [evalQuad_single, ← Finset.sum_mul, ← Finset.mul_sum, hsum h₂ s₂,
          mul_zero, zero_mul]
    have he3 : evalQuad u₁ u₂ u₃ u₄
        (dQuad₃ K (Finsupp.single ⟨p₁, p₂, p₃, p₄, s₁, s₂, s₃, s₄⟩ 1)) = 0 := by
      cases p₃ with
      | zero => simp
      | succ p₃ =>
        rw [dQuad₃_single_succ, map_sum]
        simp only [evalQuad_single, ← Finset.sum_mul, ← Finset.mul_sum, hsum h₃ s₃,
          mul_zero, zero_mul]
    have he4 : evalQuad u₁ u₂ u₃ u₄
        (dQuad₄ K (Finsupp.single ⟨p₁, p₂, p₃, p₄, s₁, s₂, s₃, s₄⟩ 1)) = 0 := by
      cases p₄ with
      | zero => simp
      | succ p₄ =>
        rw [dQuad₄_single_succ, map_sum]
        simp only [evalQuad_single, ← Finset.mul_sum, hsum h₄ s₄, mul_zero]
    simp [dQuad, he1, he2, he3, he4]
  exact LinearMap.congr_fun h z

/-! ### Part 2: Four-Fold Tensor Cone Homotopy on `Δ[n]` -/

/-- The base vertex `0` of `Δ[n]`. -/
private def baseVertex (n : ℕ) : (Δ[n] : SSet.{0}) _⦋0⦌ :=
  SSet.stdSimplex.const n 0 _

private def simplexCone {n m : ℕ} (s : (Δ[n] : SSet.{0}) _⦋m⦌) :
    (Δ[n] : SSet.{0}) _⦋m + 1⦌ :=
  SSet.stdSimplex.objMk ⟨Fin.cases 0 s, fun i j hij ↦ by
    cases i using Fin.cases with
    | zero => exact Fin.zero_le _
    | succ i' =>
      cases j using Fin.cases with
      | zero => exact absurd hij (Fin.succ_pos i').not_ge
      | succ j' => exact s.down.toOrderHom.monotone (Fin.succ_le_succ_iff.mp hij)⟩

private theorem delta_zero_simplexCone {n m : ℕ} (s : (Δ[n] : SSet.{0}) _⦋m⦌) :
    (Δ[n] : SSet.{0}).δ 0 (simplexCone s) = s := by
  ext i; simp [simplexCone, SSet.stdSimplex.δ_apply]; rfl

private theorem delta_one_simplexCone {n : ℕ} (s : (Δ[n] : SSet.{0}) _⦋0⦌) :
    (Δ[n] : SSet.{0}).δ 1 (simplexCone s) = baseVertex n := by
  ext i; fin_cases i
  simp [simplexCone, baseVertex, SSet.stdSimplex.δ_apply]; rfl

private theorem delta_succ_simplexCone {n m : ℕ} (s : (Δ[n] : SSet.{0}) _⦋m + 1⦌)
    (i : Fin (m + 2)) :
    (Δ[n] : SSet.{0}).δ i.succ (simplexCone s) = simplexCone ((Δ[n] : SSet.{0}).δ i s) := by
  ext j
  cases j using Fin.cases with
  | zero => simp [simplexCone, SSet.stdSimplex.δ_apply]; rfl
  | succ j' =>
    simp [simplexCone, SSet.stdSimplex.δ_apply, Fin.succ_succAbove_succ]; rfl

private def coneH₁ (n : ℕ) : Chain₄ (Δ[n] : SSet.{0}) →ₗ[ZMod 2] Chain₄ (Δ[n] : SSet.{0}) :=
  liftQuad fun q ↦ ⟨q.p₁ + 1, q.p₂, q.p₃, q.p₄, simplexCone q.s₁, q.s₂, q.s₃, q.s₄⟩

private def coneH₂ (n : ℕ) : Chain₄ (Δ[n] : SSet.{0}) →ₗ[ZMod 2] Chain₄ (Δ[n] : SSet.{0}) :=
  Finsupp.lsum (ZMod 2) fun q ↦ LinearMap.id.smulRight <|
    if q.p₁ = 0 then
      Finsupp.single
        ⟨0, q.p₂ + 1, q.p₃, q.p₄, baseVertex n, simplexCone q.s₂, q.s₃, q.s₄⟩ 1
    else 0

private def coneH₃ (n : ℕ) : Chain₄ (Δ[n] : SSet.{0}) →ₗ[ZMod 2] Chain₄ (Δ[n] : SSet.{0}) :=
  Finsupp.lsum (ZMod 2) fun q ↦ LinearMap.id.smulRight <|
    if q.p₁ = 0 ∧ q.p₂ = 0 then
      Finsupp.single
        ⟨0, 0, q.p₃ + 1, q.p₄, baseVertex n, baseVertex n, simplexCone q.s₃, q.s₄⟩ 1
    else 0

private def coneH₄ (n : ℕ) : Chain₄ (Δ[n] : SSet.{0}) →ₗ[ZMod 2] Chain₄ (Δ[n] : SSet.{0}) :=
  Finsupp.lsum (ZMod 2) fun q ↦ LinearMap.id.smulRight <|
    if q.p₁ = 0 ∧ q.p₂ = 0 ∧ q.p₃ = 0 then
      Finsupp.single
        ⟨0, 0, 0, q.p₄ + 1, baseVertex n, baseVertex n, baseVertex n, simplexCone q.s₄⟩ 1
    else 0

/-- Augmentation on `Chain₄ Δ[n]` collapsing `(0,0,0,0)`-quads to `(0,0,0,0)` and killing higher
degrees. -/
def augQuad (n : ℕ) : Chain₄ (Δ[n] : SSet.{0}) →ₗ[ZMod 2] Chain₄ (Δ[n] : SSet.{0}) :=
  Finsupp.lsum (ZMod 2) fun q ↦ LinearMap.id.smulRight <|
    if q.p₁ = 0 ∧ q.p₂ = 0 ∧ q.p₃ = 0 ∧ q.p₄ = 0 then
      Finsupp.single ⟨0, 0, 0, 0, baseVertex n, baseVertex n, baseVertex n, baseVertex n⟩ 1
    else 0

/-- Contracting cone homotopy `h₁ + h₂ + h₃ + h₄` on `Chain₄ Δ[n]`. -/
def coneQuad (n : ℕ) : Chain₄ (Δ[n] : SSet.{0}) →ₗ[ZMod 2] Chain₄ (Δ[n] : SSet.{0}) :=
  coneH₁ n + coneH₂ n + coneH₃ n + coneH₄ n

private def aug₁Quad (n : ℕ) : Chain₄ (Δ[n] : SSet.{0}) →ₗ[ZMod 2] Chain₄ (Δ[n] : SSet.{0}) :=
  Finsupp.lsum (ZMod 2) fun q ↦ LinearMap.id.smulRight <|
    if q.p₁ = 0 then Finsupp.single ⟨0, q.p₂, q.p₃, q.p₄, baseVertex n, q.s₂, q.s₃, q.s₄⟩ 1 else 0

private def aug₂Quad (n : ℕ) : Chain₄ (Δ[n] : SSet.{0}) →ₗ[ZMod 2] Chain₄ (Δ[n] : SSet.{0}) :=
  Finsupp.lsum (ZMod 2) fun q ↦ LinearMap.id.smulRight <|
    if q.p₁ = 0 ∧ q.p₂ = 0 then
      Finsupp.single ⟨0, 0, q.p₃, q.p₄, baseVertex n, baseVertex n, q.s₃, q.s₄⟩ 1
    else 0

private def aug₃Quad (n : ℕ) : Chain₄ (Δ[n] : SSet.{0}) →ₗ[ZMod 2] Chain₄ (Δ[n] : SSet.{0}) :=
  Finsupp.lsum (ZMod 2) fun q ↦ LinearMap.id.smulRight <|
    if q.p₁ = 0 ∧ q.p₂ = 0 ∧ q.p₃ = 0 then
      Finsupp.single ⟨0, 0, 0, q.p₄, baseVertex n, baseVertex n, baseVertex n, q.s₄⟩ 1
    else 0

private theorem sum_two_const_zero {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x : M) :
    (∑ _ : Fin 2, x) = 0 := by
  rw [Fin.sum_univ_two, zmod2_add_self]

private theorem coneH₁_single (n : ℕ) (q : SimplexQuad (Δ[n] : SSet.{0})) :
    coneH₁ n (Finsupp.single q 1) =
      Finsupp.single
        ⟨q.p₁ + 1, q.p₂, q.p₃, q.p₄, simplexCone q.s₁, q.s₂, q.s₃, q.s₄⟩ 1 := by
  simp [coneH₁]

private theorem coneH₂_single (n : ℕ) (q : SimplexQuad (Δ[n] : SSet.{0})) :
    coneH₂ n (Finsupp.single q 1) =
      if q.p₁ = 0 then
        Finsupp.single
          ⟨0, q.p₂ + 1, q.p₃, q.p₄, baseVertex n, simplexCone q.s₂, q.s₃, q.s₄⟩ 1
      else 0 := by
  simp [coneH₂]

private theorem coneH₃_single (n : ℕ) (q : SimplexQuad (Δ[n] : SSet.{0})) :
    coneH₃ n (Finsupp.single q 1) =
      if q.p₁ = 0 ∧ q.p₂ = 0 then
        Finsupp.single
          ⟨0, 0, q.p₃ + 1, q.p₄, baseVertex n, baseVertex n, simplexCone q.s₃, q.s₄⟩ 1
      else 0 := by
  simp [coneH₃]

private theorem coneH₄_single (n : ℕ) (q : SimplexQuad (Δ[n] : SSet.{0})) :
    coneH₄ n (Finsupp.single q 1) =
      if q.p₁ = 0 ∧ q.p₂ = 0 ∧ q.p₃ = 0 then
        Finsupp.single ⟨0, 0, 0, q.p₄ + 1, baseVertex n, baseVertex n, baseVertex n,
          simplexCone q.s₄⟩ 1
      else 0 := by
  simp [coneH₄]

private theorem aug₁Quad_single (n : ℕ) (q : SimplexQuad (Δ[n] : SSet.{0})) :
    aug₁Quad n (Finsupp.single q 1) =
      if q.p₁ = 0 then Finsupp.single ⟨0, q.p₂, q.p₃, q.p₄, baseVertex n, q.s₂, q.s₃, q.s₄⟩ 1
      else 0 := by
  simp [aug₁Quad]

private theorem aug₂Quad_single (n : ℕ) (q : SimplexQuad (Δ[n] : SSet.{0})) :
    aug₂Quad n (Finsupp.single q 1) =
      if q.p₁ = 0 ∧ q.p₂ = 0 then
        Finsupp.single ⟨0, 0, q.p₃, q.p₄, baseVertex n, baseVertex n, q.s₃, q.s₄⟩ 1
      else 0 := by
  simp [aug₂Quad]

private theorem aug₃Quad_single (n : ℕ) (q : SimplexQuad (Δ[n] : SSet.{0})) :
    aug₃Quad n (Finsupp.single q 1) =
      if q.p₁ = 0 ∧ q.p₂ = 0 ∧ q.p₃ = 0 then
        Finsupp.single ⟨0, 0, 0, q.p₄, baseVertex n, baseVertex n, baseVertex n, q.s₄⟩ 1
      else 0 := by
  simp [aug₃Quad]

private theorem augQuad_single (n : ℕ) (q : SimplexQuad (Δ[n] : SSet.{0})) :
    augQuad n (Finsupp.single q 1) =
      if q.p₁ = 0 ∧ q.p₂ = 0 ∧ q.p₃ = 0 ∧ q.p₄ = 0 then
        Finsupp.single ⟨0, 0, 0, 0, baseVertex n, baseVertex n, baseVertex n, baseVertex n⟩ 1
      else 0 := by
  simp [augQuad]

/-- Fundamental contracting-homotopy identity on `Chain₄ Δ[n]`:
`dQuad (coneQuad n z) + coneQuad n (dQuad z) = z + augQuad n z`. -/
theorem dQuad_coneQuad_add_coneQuad_dQuad (n : ℕ) (z : Chain₄ (Δ[n] : SSet.{0})) :
    dQuad (Δ[n] : SSet.{0}) (coneQuad n z) + coneQuad n (dQuad (Δ[n] : SSet.{0}) z) =
      z + augQuad n z := by
  have hh1 : (dQuad (Δ[n] : SSet.{0})).comp (coneH₁ n) + (coneH₁ n).comp (dQuad (Δ[n] : SSet.{0})) =
      LinearMap.id + aug₁Quad n := by
    ext ⟨p₁, p₂, p₃, p₄, s₁, s₂, s₃, s₄⟩ : 2
    simp only [LinearMap.add_apply, LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.id_apply,
      coneH₁_single, aug₁Quad_single, dQuad, map_add]
    have h2 : dQuad₂ (Δ[n] : SSet.{0})
          (Finsupp.single ⟨p₁ + 1, p₂, p₃, p₄, simplexCone s₁, s₂, s₃, s₄⟩ 1) =
        coneH₁ n (dQuad₂ (Δ[n] : SSet.{0})
          (Finsupp.single ⟨p₁, p₂, p₃, p₄, s₁, s₂, s₃, s₄⟩ 1)) := by
      cases p₂ <;> simp [coneH₁_single]
    have h3 : dQuad₃ (Δ[n] : SSet.{0})
          (Finsupp.single ⟨p₁ + 1, p₂, p₃, p₄, simplexCone s₁, s₂, s₃, s₄⟩ 1) =
        coneH₁ n (dQuad₃ (Δ[n] : SSet.{0})
          (Finsupp.single ⟨p₁, p₂, p₃, p₄, s₁, s₂, s₃, s₄⟩ 1)) := by
      cases p₃ <;> simp [coneH₁_single]
    have h4 : dQuad₄ (Δ[n] : SSet.{0})
          (Finsupp.single ⟨p₁ + 1, p₂, p₃, p₄, simplexCone s₁, s₂, s₃, s₄⟩ 1) =
        coneH₁ n (dQuad₄ (Δ[n] : SSet.{0})
          (Finsupp.single ⟨p₁, p₂, p₃, p₄, s₁, s₂, s₃, s₄⟩ 1)) := by
      cases p₄ <;> simp [coneH₁_single]
    have h1 : dQuad₁ (Δ[n] : SSet.{0})
          (Finsupp.single ⟨p₁ + 1, p₂, p₃, p₄, simplexCone s₁, s₂, s₃, s₄⟩ 1) +
        coneH₁ n (dQuad₁ (Δ[n] : SSet.{0}) (Finsupp.single ⟨p₁, p₂, p₃, p₄, s₁, s₂, s₃, s₄⟩ 1)) =
        Finsupp.single ⟨p₁, p₂, p₃, p₄, s₁, s₂, s₃, s₄⟩ 1 +
          if p₁ = 0 then Finsupp.single ⟨0, p₂, p₃, p₄, baseVertex n, s₂, s₃, s₄⟩ 1 else 0 := by
      rw [dQuad₁_single_succ, Fin.sum_univ_succ, delta_zero_simplexCone]
      cases p₁ with
      | zero => simp [delta_one_simplexCone, baseVertex]
      | succ k =>
        simp only [dQuad₁_single_succ, map_sum, coneH₁_single,
          delta_succ_simplexCone, Nat.succ_ne_zero, ↓reduceIte, add_zero]
        rw [add_assoc, zmod2_add_self, add_zero]
    rw [h2, h3, h4]
    calc
      (dQuad₁ _ _ + coneH₁ n (dQuad₂ _ _) + coneH₁ n (dQuad₃ _ _) + coneH₁ n (dQuad₄ _ _)) +
          (coneH₁ n (dQuad₁ _ _) + coneH₁ n (dQuad₂ _ _) + coneH₁ n (dQuad₃ _ _) +
            coneH₁ n (dQuad₄ _ _))
          = (dQuad₁ _ _ + coneH₁ n (dQuad₁ _ _)) +
            (coneH₁ n (dQuad₂ _ _) + coneH₁ n (dQuad₂ _ _)) +
            (coneH₁ n (dQuad₃ _ _) + coneH₁ n (dQuad₃ _ _)) +
            (coneH₁ n (dQuad₄ _ _) + coneH₁ n (dQuad₄ _ _)) := by abel
      _ = _ := by
        rw [h1, zmod2_add_self, zmod2_add_self, zmod2_add_self, add_zero, add_zero, add_zero]
  have hh2 : (dQuad (Δ[n] : SSet.{0})).comp (coneH₂ n) + (coneH₂ n).comp (dQuad (Δ[n] : SSet.{0})) =
      aug₁Quad n + aug₂Quad n := by
    ext ⟨p₁, p₂, p₃, p₄, s₁, s₂, s₃, s₄⟩ : 2
    cases p₁ with
    | zero =>
      simp only [LinearMap.add_apply, LinearMap.comp_apply, Finsupp.lsingle_apply, coneH₂_single,
        aug₁Quad_single, aug₂Quad_single, ↓reduceIte, true_and, dQuad, map_add,
        dQuad₁_single_zero, zero_add]
      have h3 : dQuad₃ (Δ[n] : SSet.{0})
            (Finsupp.single ⟨0, p₂ + 1, p₃, p₄, baseVertex n, simplexCone s₂, s₃, s₄⟩ 1) =
          coneH₂ n (dQuad₃ (Δ[n] : SSet.{0})
            (Finsupp.single ⟨0, p₂, p₃, p₄, s₁, s₂, s₃, s₄⟩ 1)) := by
        cases p₃ <;> simp [coneH₂_single]
      have h4 : dQuad₄ (Δ[n] : SSet.{0})
            (Finsupp.single ⟨0, p₂ + 1, p₃, p₄, baseVertex n, simplexCone s₂, s₃, s₄⟩ 1) =
          coneH₂ n (dQuad₄ (Δ[n] : SSet.{0})
            (Finsupp.single ⟨0, p₂, p₃, p₄, s₁, s₂, s₃, s₄⟩ 1)) := by
        cases p₄ <;> simp [coneH₂_single]
      have h2 : dQuad₂ (Δ[n] : SSet.{0})
            (Finsupp.single ⟨0, p₂ + 1, p₃, p₄, baseVertex n, simplexCone s₂, s₃, s₄⟩ 1) +
          coneH₂ n (dQuad₂ (Δ[n] : SSet.{0}) (Finsupp.single ⟨0, p₂, p₃, p₄, s₁, s₂, s₃, s₄⟩ 1)) =
          Finsupp.single ⟨0, p₂, p₃, p₄, baseVertex n, s₂, s₃, s₄⟩ 1 +
            if p₂ = 0 then
              Finsupp.single ⟨0, 0, p₃, p₄, baseVertex n, baseVertex n, s₃, s₄⟩ 1
            else 0 := by
        rw [dQuad₂_single_succ, Fin.sum_univ_succ, delta_zero_simplexCone]
        cases p₂ with
        | zero => simp [delta_one_simplexCone, baseVertex]
        | succ k =>
          simp only [dQuad₂_single_succ, map_sum, coneH₂_single, ↓reduceIte,
            delta_succ_simplexCone, Nat.succ_ne_zero, add_zero]
          rw [add_assoc, zmod2_add_self, add_zero]
      rw [h3, h4]
      calc
        (dQuad₂ _ _ + coneH₂ n (dQuad₃ _ _) + coneH₂ n (dQuad₄ _ _)) +
            (coneH₂ n (dQuad₂ _ _) + coneH₂ n (dQuad₃ _ _) + coneH₂ n (dQuad₄ _ _))
            = (dQuad₂ _ _ + coneH₂ n (dQuad₂ _ _)) +
              (coneH₂ n (dQuad₃ _ _) + coneH₂ n (dQuad₃ _ _)) +
              (coneH₂ n (dQuad₄ _ _) + coneH₂ n (dQuad₄ _ _)) := by abel
        _ = _ := by rw [h2, zmod2_add_self, zmod2_add_self, add_zero, add_zero]
    | succ k =>
      simp only [LinearMap.add_apply, LinearMap.comp_apply, Finsupp.lsingle_apply, coneH₂_single,
        aug₁Quad_single, aug₂Quad_single, Nat.succ_ne_zero, false_and, ↓reduceIte, map_zero,
        zero_add, dQuad, map_add, add_zero]
      have h2 : coneH₂ n (dQuad₂ (Δ[n] : SSet.{0})
          (Finsupp.single ⟨k + 1, p₂, p₃, p₄, s₁, s₂, s₃, s₄⟩ 1)) = 0 := by
        cases p₂ <;> simp [coneH₂_single]
      have h3 : coneH₂ n (dQuad₃ (Δ[n] : SSet.{0})
          (Finsupp.single ⟨k + 1, p₂, p₃, p₄, s₁, s₂, s₃, s₄⟩ 1)) = 0 := by
        cases p₃ <;> simp [coneH₂_single]
      have h4 : coneH₂ n (dQuad₄ (Δ[n] : SSet.{0})
          (Finsupp.single ⟨k + 1, p₂, p₃, p₄, s₁, s₂, s₃, s₄⟩ 1)) = 0 := by
        cases p₄ <;> simp [coneH₂_single]
      have h1 : coneH₂ n (dQuad₁ (Δ[n] : SSet.{0})
          (Finsupp.single ⟨k + 1, p₂, p₃, p₄, s₁, s₂, s₃, s₄⟩ 1)) = 0 := by
        cases k with
        | zero =>
          simp only [dQuad₁_single_succ, map_sum, coneH₂_single, ↓reduceIte]
          exact sum_two_const_zero _
        | succ _ => simp [coneH₂_single]
      rw [h1, h2, h3, h4]; simp
  have hh3 : (dQuad (Δ[n] : SSet.{0})).comp (coneH₃ n) + (coneH₃ n).comp (dQuad (Δ[n] : SSet.{0})) =
      aug₂Quad n + aug₃Quad n := by
    ext ⟨p₁, p₂, p₃, p₄, s₁, s₂, s₃, s₄⟩ : 2
    cases p₁ with
    | zero =>
      cases p₂ with
      | zero =>
        simp only [LinearMap.add_apply, LinearMap.comp_apply, Finsupp.lsingle_apply, coneH₃_single,
          aug₂Quad_single, aug₃Quad_single, and_self, ↓reduceIte, true_and, dQuad, map_add,
          dQuad₁_single_zero, dQuad₂_single_zero, zero_add]
        have h4 : dQuad₄ (Δ[n] : SSet.{0})
              (Finsupp.single ⟨0, 0, p₃ + 1, p₄, baseVertex n, baseVertex n,
                simplexCone s₃, s₄⟩ 1) =
            coneH₃ n (dQuad₄ (Δ[n] : SSet.{0})
              (Finsupp.single ⟨0, 0, p₃, p₄, s₁, s₂, s₃, s₄⟩ 1)) := by
          cases p₄ <;> simp [coneH₃_single]
        have h3 : dQuad₃ (Δ[n] : SSet.{0})
              (Finsupp.single ⟨0, 0, p₃ + 1, p₄, baseVertex n, baseVertex n,
                simplexCone s₃, s₄⟩ 1) +
            coneH₃ n (dQuad₃ (Δ[n] : SSet.{0})
              (Finsupp.single ⟨0, 0, p₃, p₄, s₁, s₂, s₃, s₄⟩ 1)) =
            Finsupp.single ⟨0, 0, p₃, p₄, baseVertex n, baseVertex n, s₃, s₄⟩ 1 +
              if p₃ = 0 then
                Finsupp.single ⟨0, 0, 0, p₄, baseVertex n, baseVertex n, baseVertex n, s₄⟩ 1
              else 0 := by
          rw [dQuad₃_single_succ, Fin.sum_univ_succ, delta_zero_simplexCone]
          cases p₃ with
          | zero => simp [delta_one_simplexCone, baseVertex]
          | succ k =>
            simp only [dQuad₃_single_succ, map_sum, coneH₃_single, and_self, ↓reduceIte,
              delta_succ_simplexCone, Nat.succ_ne_zero, add_zero]
            rw [add_assoc, zmod2_add_self, add_zero]
        rw [h4]
        calc
          (dQuad₃ _ _ + coneH₃ n (dQuad₄ _ _)) + (coneH₃ n (dQuad₃ _ _) + coneH₃ n (dQuad₄ _ _))
              = (dQuad₃ _ _ + coneH₃ n (dQuad₃ _ _)) +
                (coneH₃ n (dQuad₄ _ _) + coneH₃ n (dQuad₄ _ _)) := by abel
          _ = _ := by rw [h3, zmod2_add_self, add_zero]
      | succ k₂ =>
        simp only [LinearMap.add_apply, LinearMap.comp_apply, Finsupp.lsingle_apply, coneH₃_single,
          aug₂Quad_single, aug₃Quad_single, Nat.succ_ne_zero, and_false, false_and, ↓reduceIte,
          map_zero, zero_add, dQuad, map_add, add_zero, dQuad₁_single_zero]
        have h3 : coneH₃ n (dQuad₃ (Δ[n] : SSet.{0})
            (Finsupp.single ⟨0, k₂ + 1, p₃, p₄, s₁, s₂, s₃, s₄⟩ 1)) = 0 := by
          cases p₃ <;> simp [coneH₃_single]
        have h4 : coneH₃ n (dQuad₄ (Δ[n] : SSet.{0})
            (Finsupp.single ⟨0, k₂ + 1, p₃, p₄, s₁, s₂, s₃, s₄⟩ 1)) = 0 := by
          cases p₄ <;> simp [coneH₃_single]
        have h2 : coneH₃ n (dQuad₂ (Δ[n] : SSet.{0})
            (Finsupp.single ⟨0, k₂ + 1, p₃, p₄, s₁, s₂, s₃, s₄⟩ 1)) = 0 := by
          cases k₂ with
          | zero =>
            simp only [dQuad₂_single_succ, map_sum, coneH₃_single, and_self, ↓reduceIte]
            exact sum_two_const_zero _
          | succ _ => simp [coneH₃_single]
        rw [h2, h3, h4]; simp
    | succ k₁ =>
      simp only [LinearMap.add_apply, LinearMap.comp_apply, Finsupp.lsingle_apply, coneH₃_single,
        aug₂Quad_single, aug₃Quad_single, Nat.succ_ne_zero, false_and, ↓reduceIte, map_zero,
        zero_add, dQuad, map_add, add_zero]
      have h2 : coneH₃ n (dQuad₂ (Δ[n] : SSet.{0})
          (Finsupp.single ⟨k₁ + 1, p₂, p₃, p₄, s₁, s₂, s₃, s₄⟩ 1)) = 0 := by
        cases p₂ <;> simp [coneH₃_single]
      have h3 : coneH₃ n (dQuad₃ (Δ[n] : SSet.{0})
          (Finsupp.single ⟨k₁ + 1, p₂, p₃, p₄, s₁, s₂, s₃, s₄⟩ 1)) = 0 := by
        cases p₃ <;> simp [coneH₃_single]
      have h4 : coneH₃ n (dQuad₄ (Δ[n] : SSet.{0})
          (Finsupp.single ⟨k₁ + 1, p₂, p₃, p₄, s₁, s₂, s₃, s₄⟩ 1)) = 0 := by
        cases p₄ <;> simp [coneH₃_single]
      have h1 : coneH₃ n (dQuad₁ (Δ[n] : SSet.{0})
          (Finsupp.single ⟨k₁ + 1, p₂, p₃, p₄, s₁, s₂, s₃, s₄⟩ 1)) = 0 := by
        cases k₁ with
        | zero =>
          cases p₂ with
          | zero =>
            simp only [dQuad₁_single_succ, map_sum, coneH₃_single, and_self, ↓reduceIte]
            exact sum_two_const_zero _
          | succ _ => simp [coneH₃_single]
        | succ _ => simp [coneH₃_single]
      rw [h1, h2, h3, h4]; simp
  have hh4 : (dQuad (Δ[n] : SSet.{0})).comp (coneH₄ n) + (coneH₄ n).comp (dQuad (Δ[n] : SSet.{0})) =
      aug₃Quad n + augQuad n := by
    ext ⟨p₁, p₂, p₃, p₄, s₁, s₂, s₃, s₄⟩ : 2
    cases p₁ with
    | zero =>
      cases p₂ with
      | zero =>
        cases p₃ with
        | zero =>
          simp only [LinearMap.add_apply, LinearMap.comp_apply, Finsupp.lsingle_apply,
            coneH₄_single, aug₃Quad_single, augQuad_single, and_self, ↓reduceIte, true_and, dQuad,
            dQuad₁_single_zero, dQuad₂_single_zero, dQuad₃_single_zero, zero_add]
          rw [dQuad₄_single_succ, Fin.sum_univ_succ, delta_zero_simplexCone]
          cases p₄ with
          | zero => simp [delta_one_simplexCone, baseVertex]
          | succ k =>
            simp only [dQuad₄_single_succ, map_sum, coneH₄_single, and_self, ↓reduceIte,
              delta_succ_simplexCone, Nat.succ_ne_zero, add_zero]
            rw [add_assoc, zmod2_add_self, add_zero]
        | succ k₃ =>
          simp only [LinearMap.add_apply, LinearMap.comp_apply, Finsupp.lsingle_apply,
            coneH₄_single, aug₃Quad_single, augQuad_single, Nat.succ_ne_zero, and_false, false_and,
            ↓reduceIte, map_zero, zero_add, dQuad, map_add, add_zero, dQuad₁_single_zero,
            dQuad₂_single_zero]
          have h4 : coneH₄ n (dQuad₄ (Δ[n] : SSet.{0})
              (Finsupp.single ⟨0, 0, k₃ + 1, p₄, s₁, s₂, s₃, s₄⟩ 1)) = 0 := by
            cases p₄ <;> simp [coneH₄_single]
          have h3 : coneH₄ n (dQuad₃ (Δ[n] : SSet.{0})
              (Finsupp.single ⟨0, 0, k₃ + 1, p₄, s₁, s₂, s₃, s₄⟩ 1)) = 0 := by
            cases k₃ with
            | zero =>
              simp only [dQuad₃_single_succ, map_sum, coneH₄_single, and_self, ↓reduceIte]
              exact sum_two_const_zero _
            | succ _ => simp [coneH₄_single]
          rw [h3, h4]; simp
      | succ k₂ =>
        simp only [LinearMap.add_apply, LinearMap.comp_apply, Finsupp.lsingle_apply, coneH₄_single,
          aug₃Quad_single, augQuad_single, Nat.succ_ne_zero, false_and, and_false, ↓reduceIte,
          map_zero, zero_add, dQuad, map_add, add_zero, dQuad₁_single_zero]
        have h3 : coneH₄ n (dQuad₃ (Δ[n] : SSet.{0})
            (Finsupp.single ⟨0, k₂ + 1, p₃, p₄, s₁, s₂, s₃, s₄⟩ 1)) = 0 := by
          cases p₃ <;> simp [coneH₄_single]
        have h4 : coneH₄ n (dQuad₄ (Δ[n] : SSet.{0})
            (Finsupp.single ⟨0, k₂ + 1, p₃, p₄, s₁, s₂, s₃, s₄⟩ 1)) = 0 := by
          cases p₄ <;> simp [coneH₄_single]
        have h2 : coneH₄ n (dQuad₂ (Δ[n] : SSet.{0})
            (Finsupp.single ⟨0, k₂ + 1, p₃, p₄, s₁, s₂, s₃, s₄⟩ 1)) = 0 := by
          cases k₂ with
          | zero =>
            cases p₃ with
            | zero =>
              simp only [dQuad₂_single_succ, map_sum, coneH₄_single, and_self, ↓reduceIte]
              exact sum_two_const_zero _
            | succ _ => simp [coneH₄_single]
          | succ _ => simp [coneH₄_single]
        rw [h2, h3, h4]; simp
    | succ k₁ =>
      simp only [LinearMap.add_apply, LinearMap.comp_apply, Finsupp.lsingle_apply, coneH₄_single,
        aug₃Quad_single, augQuad_single, Nat.succ_ne_zero, false_and, ↓reduceIte, map_zero,
        zero_add, dQuad, map_add, add_zero]
      have h2 : coneH₄ n (dQuad₂ (Δ[n] : SSet.{0})
          (Finsupp.single ⟨k₁ + 1, p₂, p₃, p₄, s₁, s₂, s₃, s₄⟩ 1)) = 0 := by
        cases p₂ <;> simp [coneH₄_single]
      have h3 : coneH₄ n (dQuad₃ (Δ[n] : SSet.{0})
          (Finsupp.single ⟨k₁ + 1, p₂, p₃, p₄, s₁, s₂, s₃, s₄⟩ 1)) = 0 := by
        cases p₃ <;> simp [coneH₄_single]
      have h4 : coneH₄ n (dQuad₄ (Δ[n] : SSet.{0})
          (Finsupp.single ⟨k₁ + 1, p₂, p₃, p₄, s₁, s₂, s₃, s₄⟩ 1)) = 0 := by
        cases p₄ <;> simp [coneH₄_single]
      have h1 : coneH₄ n (dQuad₁ (Δ[n] : SSet.{0})
          (Finsupp.single ⟨k₁ + 1, p₂, p₃, p₄, s₁, s₂, s₃, s₄⟩ 1)) = 0 := by
        cases k₁ with
        | zero =>
          cases p₂ with
          | zero =>
            cases p₃ with
            | zero =>
              simp only [dQuad₁_single_succ, map_sum, coneH₄_single, and_self, ↓reduceIte]
              exact sum_two_const_zero _
            | succ _ => simp [coneH₄_single]
          | succ _ => simp [coneH₄_single]
        | succ _ => simp [coneH₄_single]
      rw [h1, h2, h3, h4]; simp
  have hsum : (dQuad (Δ[n] : SSet.{0})).comp (coneQuad n) +
      (coneQuad n).comp (dQuad (Δ[n] : SSet.{0})) = LinearMap.id + augQuad n := by
    have h1 : (dQuad (Δ[n] : SSet.{0})).comp (coneQuad n) +
        (coneQuad n).comp (dQuad (Δ[n] : SSet.{0})) =
        ((dQuad (Δ[n] : SSet.{0})).comp (coneH₁ n) + (coneH₁ n).comp (dQuad (Δ[n] : SSet.{0}))) +
        ((dQuad (Δ[n] : SSet.{0})).comp (coneH₂ n) + (coneH₂ n).comp (dQuad (Δ[n] : SSet.{0}))) +
        ((dQuad (Δ[n] : SSet.{0})).comp (coneH₃ n) + (coneH₃ n).comp (dQuad (Δ[n] : SSet.{0}))) +
        ((dQuad (Δ[n] : SSet.{0})).comp (coneH₄ n) +
          (coneH₄ n).comp (dQuad (Δ[n] : SSet.{0}))) := by
      simp only [coneQuad, LinearMap.comp_add, LinearMap.add_comp]; abel
    rw [h1, hh1, hh2, hh3, hh4]
    refine LinearMap.ext fun q ↦ ?_
    simp only [LinearMap.add_apply, LinearMap.id_apply]
    calc
      (((q + aug₁Quad n q) + (aug₁Quad n q + aug₂Quad n q)) +
          (aug₂Quad n q + aug₃Quad n q)) + (aug₃Quad n q + augQuad n q)
          = q + (aug₁Quad n q + aug₁Quad n q) + (aug₂Quad n q + aug₂Quad n q) +
            (aug₃Quad n q + aug₃Quad n q) + augQuad n q := by abel
      _ = q + augQuad n q := by simp [zmod2_add_self]
  exact LinearMap.congr_fun hsum z

theorem augQuad_eq_zero_of_supportedInDeg_succ {n N : ℕ} {z : Chain₄ (Δ[n] : SSet.{0})}
    (hz : SupportedInDeg (Δ[n] : SSet.{0}) (N + 1) z) : augQuad n z = 0 := by
  rw [← Finsupp.sum_single z, Finsupp.sum, map_sum]
  refine Finset.sum_eq_zero fun q hq ↦ ?_
  have heq : Finsupp.single q (z q) = z q • Finsupp.single q 1 := by simp
  rw [heq, map_smul, augQuad_single]
  have hnot : ¬ (q.p₁ = 0 ∧ q.p₂ = 0 ∧ q.p₃ = 0 ∧ q.p₄ = 0) := by
    rintro ⟨h1, h2, h3, h4⟩
    have := hz q hq; unfold quadDeg at this; omega
  simp [hnot]

theorem supportedInDeg_coneQuad {n N : ℕ} {z : Chain₄ (Δ[n] : SSet.{0})}
    (hz : SupportedInDeg (Δ[n] : SSet.{0}) N z) :
    SupportedInDeg (Δ[n] : SSet.{0}) (N + 1) (coneQuad n z) := by
  have hgen : ∀ (H : Chain₄ (Δ[n] : SSet.{0}) →ₗ[ZMod 2] Chain₄ (Δ[n] : SSet.{0})),
      (∀ q : SimplexQuad (Δ[n] : SSet.{0}),
        quadDeg q = N → SupportedInDeg (Δ[n] : SSet.{0}) (N + 1) (H (Finsupp.single q 1))) →
      SupportedInDeg (Δ[n] : SSet.{0}) (N + 1) (H z) := by
    intro H hH
    rw [← Finsupp.sum_single z, Finsupp.sum, map_sum]
    refine supportedInDeg_sum _ _ fun q hq ↦ ?_
    have heq : Finsupp.single q (z q) = z q • Finsupp.single q 1 := by simp
    rw [heq, map_smul]
    exact supportedInDeg_smul _ (hH q (hz q hq))
  simp only [coneQuad, LinearMap.add_apply]
  refine supportedInDeg_add (supportedInDeg_add (supportedInDeg_add ?_ ?_) ?_) ?_
  · refine hgen (coneH₁ n) fun q hq ↦ ?_
    rw [coneH₁_single]
    exact supportedInDeg_single (by unfold quadDeg at hq ⊢; dsimp; omega)
  · refine hgen (coneH₂ n) fun q hq ↦ ?_
    rw [coneH₂_single]
    split_ifs with h
    · exact supportedInDeg_single (by unfold quadDeg at hq ⊢; dsimp; omega)
    · exact supportedInDeg_zero _ _
  · refine hgen (coneH₃ n) fun q hq ↦ ?_
    rw [coneH₃_single]
    split_ifs with h
    · exact supportedInDeg_single (by unfold quadDeg at hq ⊢; dsimp; omega)
    · exact supportedInDeg_zero _ _
  · refine hgen (coneH₄ n) fun q hq ↦ ?_
    rw [coneH₄_single]
    split_ifs with h
    · exact supportedInDeg_single (by unfold quadDeg at hq ⊢; dsimp; omega)
    · exact supportedInDeg_zero _ _

/-- Every positive-degree cycle in `Chain₄ Δ[n]` is bounded by `coneQuad n`. -/
theorem dQuad_coneQuad_of_cycle {n N : ℕ} {z : Chain₄ (Δ[n] : SSet.{0})}
    (hdeg : SupportedInDeg (Δ[n] : SSet.{0}) (N + 1) z)
    (hcyc : dQuad (Δ[n] : SSet.{0}) z = 0) :
    dQuad (Δ[n] : SSet.{0}) (coneQuad n z) = z := by
  have h := dQuad_coneQuad_add_coneQuad_dQuad n z
  rw [hcyc, map_zero, add_zero, augQuad_eq_zero_of_supportedInDeg_succ hdeg, add_zero] at h
  exact h

end PaperLib.AlgebraicTopology.SteenrodAlgebra
