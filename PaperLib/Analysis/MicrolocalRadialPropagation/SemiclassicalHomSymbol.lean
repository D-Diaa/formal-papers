module

public import PaperLib.Analysis.MicrolocalRadialPropagation.SemiclassicalOps
public import PaperLib.Analysis.MicrolocalRadialPropagation.SemiclassicalPhase

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Homogeneous $\mathrm{b}$-Symbols of Smooth $\mathrm{b}$-Differential Operators

This module constructs canonical, representation-independent degree-$d$ homogeneous symbols
`AdaptedAtlas.homSymbol` on the radially compactified $\mathrm{b}$-cotangent bundle `A.Phase` for
smooth $\mathrm{b}$-differential operators $P \in \mathrm{Diff}_{\mathrm{b}}^d(X)$ acting on
$\dot{C}^\infty(X; \mathbb{C})$, together with their polynomial extensions
`AdaptedAtlas.localHomPoly` to all covectors $\eta \in \mathbb{R}^{n+1}$ in each adapted box chart.

## Main declarations

- `Microlocal.SemiclassicalAnalysis.adMul`, `Microlocal.SemiclassicalAnalysis.adMulPow`:
  iterated commutator with smooth multipliers and its Leibniz composition formula.
- `Microlocal.SemiclassicalAnalysis.exists_vanishing_eval_one`: existence of a smooth function
  in $\dot{C}^\infty(X; \mathbb{C})$ equal to $1$ at any interior point.
- `Microlocal.SemiclassicalAnalysis.AdaptedAtlas.bCotCoord`,
  `Microlocal.SemiclassicalAnalysis.AdaptedAtlas.bVectorFieldSymbol`: chart-invariant local
  $\mathrm{b}$-cotangent coordinates and degree-$1$ symbol of a $\mathrm{b}$-vector field.
- `Microlocal.SemiclassicalAnalysis.AdaptedAtlas.dense_isInteriorPoint_and_fiberNorm_lt_one`:
  density of the interior finite-momentum locus in `A.Phase`.
- `Microlocal.SemiclassicalAnalysis.AdaptedAtlas.IsHomSymbol`,
  `Microlocal.SemiclassicalAnalysis.AdaptedAtlas.homSymbol`: unique smooth degree-$d$ homogeneous
  symbol on `A.Phase`, with linearity, composition, vanishing on lower orders, and formal-adjoint
  conjugation laws.
- `Microlocal.SemiclassicalAnalysis.AdaptedAtlas.localHomPoly`: homogeneous degree-$d$ polynomial
  extension of `homSymbol` to $A.\mathrm{box}\ i \times \mathbb{R}^{n+1}$.
-/

public section

open Set Topology Filter
open scoped Manifold ContDiff RealInnerProductSpace Matrix

namespace Microlocal

namespace SemiclassicalAnalysis

universe u

local notation "𝓡c" => modelWithCornersEuclideanQuadrant

/-! ### Section 1: Iterated Multiplier Commutators and Interior Test Functions -/

section AdMul

variable {n : ℕ} {X : Type u} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) X]
  (ρ : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯)

/-- Commutator $\mathrm{ad}_{M_\varphi}(P) = P M_\varphi - M_\varphi P$ on
$\dot{C}^\infty(X; \mathbb{C})$. -/
noncomputable def adMul (φ : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯)
    (P : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ) :
    vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ :=
  P.comp (mulOnVanishing ρ φ) - (mulOnVanishing ρ φ).comp P

@[simp] lemma adMul_zero (φ : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯) :
    adMul ρ φ 0 = 0 := by
  simp [adMul]

lemma adMul_add (φ : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯)
    (P Q : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ) :
    adMul ρ φ (P + Q) = adMul ρ φ P + adMul ρ φ Q := by
  ext u x
  simp only [adMul, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, map_add,
    Submodule.coe_add, Submodule.coe_sub, ContMDiffMap.coe_add, ContMDiffMap.coe_sub,
    Pi.add_apply, Pi.sub_apply]
  ring

lemma adMul_smul (φ : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯) (c : ℂ)
    (P : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ) :
    adMul ρ φ (c • P) = c • adMul ρ φ P := by
  ext u x
  simp only [adMul, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply, map_smul,
    Submodule.coe_smul, Submodule.coe_sub, ContMDiffMap.coe_sub, ContMDiffMap.complex_smul_apply,
    Pi.sub_apply]
  ring

lemma adMul_sub (φ : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯)
    (P Q : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ) :
    adMul ρ φ (P - Q) = adMul ρ φ P - adMul ρ φ Q := by
  rw [sub_eq_add_neg, adMul_add, ← neg_one_smul ℂ Q, adMul_smul, neg_one_smul,
    ← sub_eq_add_neg]

lemma adMul_sum {ι : Type*} (s : Finset ι)
    (φ : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯)
    (f : ι → (vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ)) :
    adMul ρ φ (∑ j ∈ s, f j) = ∑ j ∈ s, adMul ρ φ (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, adMul_add, ih, Finset.sum_insert ha]

lemma adMul_mulOnVanishing (φ f : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯) :
    adMul ρ φ (mulOnVanishing ρ f) = 0 :=
  comm_eq_zero_of_mem_bDiffOpSubmodule_zero
    (mulOnVanishing_mem_bDiffOpSubmodule ρ f) (mulOnVanishing_mem_bDiffOpSubmodule ρ φ)

lemma adMul_bVectorFieldOnVanishing (φ : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯)
    (V : Derivation ℂ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯
      C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯)
    (hV : IsBVectorField ρ V) :
    adMul ρ φ (bVectorFieldOnVanishing ρ V hV) = mulOnVanishing ρ (V φ) :=
  bVectorFieldOnVanishing_comm_mulOnVanishing ρ V hV φ

lemma adMul_comp (φ : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯)
    (P Q : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ) :
    adMul ρ φ (P.comp Q) = P.comp (adMul ρ φ Q) + (adMul ρ φ P).comp Q := by
  ext u x
  simp only [adMul, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, map_sub,
    Submodule.coe_add, Submodule.coe_sub, ContMDiffMap.coe_add, ContMDiffMap.coe_sub,
    Pi.add_apply, Pi.sub_apply]
  ring

/-- Iterated commutator $\mathrm{ad}_{M_\varphi}^d(P)$ on $\dot{C}^\infty(X; \mathbb{C})$. -/
noncomputable def adMulPow (d : ℕ) (φ : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯)
    (P : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ) :
    vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ :=
  (adMul ρ φ)^[d] P

@[simp] lemma adMulPow_zero (φ : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯)
    (P : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ) :
    adMulPow ρ 0 φ P = P := by
  unfold adMulPow; rfl

lemma adMulPow_succ (d : ℕ) (φ : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯)
    (P : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ) :
    adMulPow ρ (d + 1) φ P = adMul ρ φ (adMulPow ρ d φ P) :=
  Function.iterate_succ_apply' (adMul ρ φ) d P

lemma adMulPow_succ' (d : ℕ) (φ : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯)
    (P : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ) :
    adMulPow ρ (d + 1) φ P = adMulPow ρ d φ (adMul ρ φ P) :=
  Function.iterate_succ_apply (adMul ρ φ) d P

@[simp] lemma adMulPow_zero_op (d : ℕ) (φ : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯) :
    adMulPow ρ d φ 0 = 0 := by
  induction d with
  | zero => exact adMulPow_zero ρ φ 0
  | succ d ih => rw [adMulPow_succ, ih, adMul_zero]

lemma adMulPow_add (d : ℕ) (φ : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯)
    (P Q : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ) :
    adMulPow ρ d φ (P + Q) = adMulPow ρ d φ P + adMulPow ρ d φ Q := by
  induction d with
  | zero => simp
  | succ d ih => rw [adMulPow_succ, ih, adMul_add, ← adMulPow_succ, ← adMulPow_succ]

lemma adMulPow_smul (d : ℕ) (φ : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯) (c : ℂ)
    (P : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ) :
    adMulPow ρ d φ (c • P) = c • adMulPow ρ d φ P := by
  induction d with
  | zero => simp
  | succ d ih => rw [adMulPow_succ, ih, adMul_smul, ← adMulPow_succ]

lemma adMul_eq_zero_of_mem_zero (φ : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯)
    {P : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    (hP : P ∈ bDiffOpSubmodule ρ 0) :
    adMul ρ φ P = 0 :=
  comm_eq_zero_of_mem_bDiffOpSubmodule_zero hP (mulOnVanishing_mem_bDiffOpSubmodule ρ φ)

lemma adMul_mem_bDiffOpSubmodule (φ : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯) {k : ℕ}
    {P : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    (hP : P ∈ bDiffOpSubmodule ρ (k + 1)) :
    adMul ρ φ P ∈ bDiffOpSubmodule ρ k := by
  have hm := comm_mem_bDiffOpSubmodule hP (mulOnVanishing_mem_bDiffOpSubmodule ρ φ)
  unfold adMul
  simpa using hm

lemma adMul_mem_bDiffOpSubmodule_self (φ : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯)
    {k : ℕ} {P : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    (hP : P ∈ bDiffOpSubmodule ρ k) :
    adMul ρ φ P ∈ bDiffOpSubmodule ρ k := by
  have hm := comm_mem_bDiffOpSubmodule hP (mulOnVanishing_mem_bDiffOpSubmodule ρ φ)
  unfold adMul
  exact bDiffOpSubmodule_mono ρ (by omega) hm

lemma adMulPow_mem_bDiffOpSubmodule (φ : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯) :
    ∀ {k d : ℕ} {P : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ},
      P ∈ bDiffOpSubmodule ρ (k + d) → adMulPow ρ d φ P ∈ bDiffOpSubmodule ρ k := by
  intro k d
  induction d generalizing k with
  | zero => intro P hP; simpa using hP
  | succ d ih =>
    intro P hP
    rw [adMulPow_succ']
    have h1 : adMul ρ φ P ∈ bDiffOpSubmodule ρ (k + d) :=
      adMul_mem_bDiffOpSubmodule ρ φ (by simpa [Nat.add_assoc] using hP)
    exact ih h1

lemma adMulPow_eq_zero_of_lt (φ : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯)
    {k d : ℕ} (hkd : k < d)
    {P : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    (hP : P ∈ bDiffOpSubmodule ρ k) :
    adMulPow ρ d φ P = 0 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hkd)
  have hiter :
      adMulPow ρ (k + 1 + r) φ P = adMulPow ρ r φ (adMul ρ φ (adMulPow ρ k φ P)) := by
    unfold adMulPow
    rw [show k + 1 + r = r + (1 + k) by omega, Function.iterate_add_apply,
      show 1 + k = k + 1 by omega, Function.iterate_succ_apply']
  rw [hiter]
  have h0 : adMulPow ρ k φ P ∈ bDiffOpSubmodule ρ 0 :=
    adMulPow_mem_bDiffOpSubmodule ρ φ (by simpa using hP)
  rw [adMul_eq_zero_of_mem_zero ρ φ h0, adMulPow_zero_op]

lemma exists_mulOnVanishing_of_mem_zero
    {P : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    (hP : P ∈ bDiffOpSubmodule ρ 0) :
    ∃ f : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯, P = mulOnVanishing ρ f := by
  have hall :
      ∀ {k : ℕ} {Q : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ},
      Q ∈ bDiffOpSubmodule ρ k → k = 0 →
        ∃ f : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯, Q = mulOnVanishing ρ f := by
    refine bDiffOpSubmodule_rec
      (fun k Q ↦ k = 0 →
        ∃ f : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯, Q = mulOnVanishing ρ f)
      (fun _ _ ↦ ⟨0, by ext u x; simp⟩)
      (fun _ _ _ h₁ h₂ hk ↦ by
        rcases h₁ hk with ⟨f₁, rfl⟩
        rcases h₂ hk with ⟨f₂, rfl⟩
        exact ⟨f₁ + f₂, (mulOnVanishing_add ρ f₁ f₂).symm⟩)
      (fun _ c _ h₁ hk ↦ by
        rcases h₁ hk with ⟨f, rfl⟩
        exact ⟨c • f, (mulOnVanishing_smul ρ c f).symm⟩)
      (fun f _ ↦ ⟨f, rfl⟩)
      (fun _ _ _ _ hk ↦ absurd hk (Nat.succ_ne_zero _))
      (fun _ _ _ _ _ _ hk ↦ absurd hk (Nat.succ_ne_zero _))
  exact hall hP rfl

private lemma adMulPow_comp_leibniz (d : ℕ)
    (φ : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯)
    (P Q : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ) :
    adMulPow ρ d φ (P.comp Q) =
      ∑ j ∈ Finset.range (d + 1),
        (Nat.choose d j : ℂ) • (adMulPow ρ j φ P).comp (adMulPow ρ (d - j) φ Q) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [adMulPow_succ, ih, adMul_sum]
    have hsplit : ∑ j ∈ Finset.range (d + 1),
        adMul ρ φ
          ((Nat.choose d j : ℂ) • (adMulPow ρ j φ P).comp (adMulPow ρ (d - j) φ Q)) =
        (∑ j ∈ Finset.range (d + 1),
          (Nat.choose d j : ℂ) • (adMulPow ρ j φ P).comp (adMulPow ρ (d + 1 - j) φ Q)) +
        (∑ j ∈ Finset.range (d + 1),
          (Nat.choose d j : ℂ) •
            (adMulPow ρ (j + 1) φ P).comp (adMulPow ρ (d - j) φ Q)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjle : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [adMul_smul, adMul_comp, smul_add, ← adMulPow_succ, ← adMulPow_succ]
      have hsub : d - j + 1 = d + 1 - j := by omega
      rw [hsub]
    rw [hsplit]
    let T : ℕ → (vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ) :=
      fun k ↦ (adMulPow ρ k φ P).comp (adMulPow ρ (d + 1 - k) φ Q)
    have hrhs : ∑ k ∈ Finset.range (d + 2), (Nat.choose (d + 1) k : ℂ) • T k =
        (Nat.choose d 0 : ℂ) • T 0 +
        (∑ j ∈ Finset.range (d + 1), (Nat.choose d j : ℂ) • T (j + 1)) +
        (∑ j ∈ Finset.range (d + 1), (Nat.choose d (j + 1) : ℂ) • T (j + 1)) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.choose_zero_right, Nat.cast_one]
      have hmid : ∑ j ∈ Finset.range (d + 1), (Nat.choose (d + 1) (j + 1) : ℂ) • T (j + 1) =
          (∑ j ∈ Finset.range (d + 1), (Nat.choose d j : ℂ) • T (j + 1)) +
          (∑ j ∈ Finset.range (d + 1), (Nat.choose d (j + 1) : ℂ) • T (j + 1)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Nat.choose_succ_succ, Nat.cast_add, add_smul]
      rw [hmid]
      abel
    have hfirst : (Nat.choose d 0 : ℂ) • T 0 +
        (∑ j ∈ Finset.range (d + 1), (Nat.choose d (j + 1) : ℂ) • T (j + 1)) =
        ∑ j ∈ Finset.range (d + 1), (Nat.choose d j : ℂ) • T j := by
      rw [Finset.sum_range_succ, Nat.choose_succ_self, Nat.cast_zero, zero_smul, add_zero,
        Finset.sum_range_succ']
      abel
    change (∑ j ∈ Finset.range (d + 1), (Nat.choose d j : ℂ) • T j) +
      (∑ j ∈ Finset.range (d + 1),
        (Nat.choose d j : ℂ) • (adMulPow ρ (j + 1) φ P).comp (adMulPow ρ (d - j) φ Q)) =
      ∑ k ∈ Finset.range (d + 2), (Nat.choose (d + 1) k : ℂ) • T k
    have hTsucc : ∀ j : ℕ,
        (adMulPow ρ (j + 1) φ P).comp (adMulPow ρ (d - j) φ Q) = T (j + 1) := fun j ↦ by
      simp [T]
    simp_rw [hTsucc]
    rw [hrhs, ← hfirst]
    abel

/-- Top-order $(k + l)$-fold multiplier commutator of $P \circ Q$ for
$P \in \mathrm{Diff}_{\mathrm{b}}^k(X)$ and $Q \in \mathrm{Diff}_{\mathrm{b}}^l(X)$. -/
theorem adMulPow_comp_eq (φ : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯) {k l : ℕ}
    {P Q : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    (hP : P ∈ bDiffOpSubmodule ρ k) (hQ : Q ∈ bDiffOpSubmodule ρ l) :
    adMulPow ρ (k + l) φ (P.comp Q) =
      (Nat.choose (k + l) k : ℂ) • (adMulPow ρ k φ P).comp (adMulPow ρ l φ Q) := by
  rw [adMulPow_comp_leibniz, Finset.sum_eq_single k]
  · simp
  · intro j _ hjk
    rcases lt_or_gt_of_ne hjk with hlt | hgt
    · have hlt' : l < k + l - j := by omega
      rw [adMulPow_eq_zero_of_lt ρ φ hlt' hQ, LinearMap.comp_zero, smul_zero]
    · rw [adMulPow_eq_zero_of_lt ρ φ hgt hP, LinearMap.zero_comp, smul_zero]
  · intro hnot
    exact absurd (Finset.mem_range.mpr (by omega)) hnot

/-- At any interior point $x \in X \setminus \partial X$, there exists $u \in
\dot{C}^\infty(X; \mathbb{C})$ with $u(x) = 1$. -/
theorem exists_vanishing_eval_one [T2Space X] [SecondCountableTopology X] [CompactSpace X]
    [IsManifold (𝓡∂ (n + 1)) ∞ X]
    (hρ : IsSmoothBoundaryDefFun ρ) {x : X} (hx : (𝓡∂ (n + 1)).IsInteriorPoint x) :
    ∃ u : vanishingToInfiniteOrder ρ, u.1 x = 1 := by
  let U : Set X := {y : X | 0 < ρ y}
  have hU : IsOpen U := isOpen_lt continuous_const ρ.contMDiff.continuous
  have hxU : x ∈ U := (hρ.pos_iff_isInteriorPoint x).mpr hx
  obtain ⟨ψ, _, hψ_one, hψ_supp⟩ := exists_smooth_cutoff_tsupport (n := n)
    (isClosed_singleton (x := x)) hU (Set.singleton_subset_iff.mpr hxU)
  have hψx : ψ x = 1 := hψ_one.self_of_nhdsSet x rfl
  have hmem : ContMDiffMap.ofReal ψ ∈ vanishingToInfiniteOrder ρ := by
    rw [mem_vanishingToInfiniteOrder_iff]
    intro k
    let v : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ :=
      ⟨fun y ↦ U.indicator (fun z ↦ (((ρ z)⁻¹ ^ k * ψ z : ℝ) : ℂ)) y, by
        refine contMDiff_of_open_cover_two hU (isClosed_tsupport ψ).isOpen_compl ?_ ?_ ?_
        · intro y
          by_cases hy : y ∈ tsupport ψ
          · exact Or.inl (hψ_supp hy)
          · exact Or.inr hy
        · have hreal : ContMDiffOn (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) ∞
              (fun z ↦ (ρ z)⁻¹ ^ k * ψ z) U :=
            ((ρ.contMDiff.contMDiffOn.inv₀ fun y hy ↦ (hy : 0 < ρ y).ne').pow k).mul
              ψ.contMDiff.contMDiffOn
          exact (Complex.ofRealCLM.contDiff.contMDiff.comp_contMDiffOn hreal).congr
            fun y hy ↦ Set.indicator_of_mem hy _
        · refine (contMDiffOn_const (c := (0 : ℂ))).congr fun y hy ↦ ?_
          by_cases hyU : y ∈ U
          · rw [Set.indicator_of_mem hyU, image_eq_zero_of_notMem_tsupport hy, mul_zero,
              Complex.ofReal_zero]
          · exact Set.indicator_of_notMem hyU _⟩
    refine ⟨v, ?_⟩
    ext y
    simp only [ContMDiffMap.coe_mul, ContMDiffMap.coe_pow, ContMDiffMap.ofReal_apply,
      Pi.mul_apply, Pi.pow_apply]
    change (ψ y : ℂ) =
      (ρ y : ℂ) ^ k * U.indicator (fun z ↦ (((ρ z)⁻¹ ^ k * ψ z : ℝ) : ℂ)) y
    by_cases hyU : y ∈ U
    · rw [Set.indicator_of_mem hyU, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_inv,
        ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hyU.ne'), one_pow,
        one_mul]
    · have hnot : y ∉ tsupport ψ := fun h ↦ hyU (hψ_supp h)
      rw [Set.indicator_of_notMem hyU, mul_zero, image_eq_zero_of_notMem_tsupport hnot,
        Complex.ofReal_zero]
  exact ⟨⟨ContMDiffMap.ofReal ψ, hmem⟩, by simp [hψx]⟩

end AdMul

/-! ### Section 2: Local $\mathrm{b}$-Cotangent Coordinates, Vector Field Symbols, and Density -/

namespace AdaptedAtlas

section PhaseSymbolSetup

variable {n : ℕ} {X : Type u} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) X] [IsManifold (𝓡∂ (n + 1)) ∞ X]
  {ρ : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯} (A : AdaptedAtlas ρ)

/-- Local $\mathrm{b}$-cotangent coordinates $\eta_i(q) = M_i(\pi(q))^{-1} \xi_i(q)$ of
`q : A.Phase` in chart `i`. -/
noncomputable def bCotCoord (i : Fin A.card) (q : A.Phase) : EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 ((A.cotFrameMat i q.base)⁻¹ *ᵥ (q.fiberCoord i : Fin (n + 1) → ℝ))

lemma bCotCoord_apply (i : Fin A.card) (q : A.Phase) (a : Fin (n + 1)) :
    A.bCotCoord i q a =
      ((A.cotFrameMat i q.base)⁻¹ *ᵥ (q.fiberCoord i : Fin (n + 1) → ℝ)) a := by
  unfold bCotCoord; rfl

@[simp] lemma bCotCoord_mkOrtho {i : Fin A.card} {x : X} (hx : x ∈ A.chartOpen i)
    (ξ : EuclideanSpace ℝ (Fin (n + 1))) (hξ : ‖ξ‖ ≤ 1) :
    A.bCotCoord i (A.mkOrtho i x hx ξ hξ) =
      WithLp.toLp 2 ((A.cotFrameMat i x)⁻¹ *ᵥ (ξ : Fin (n + 1) → ℝ)) := by
  ext a
  rw [A.bCotCoord_apply, mkOrtho_base, mkOrtho_fiberCoord]

lemma cotFrameMat_mulVec_bCotCoord {i : Fin A.card} {q : A.Phase} (hq : q.base ∈ A.chartOpen i) :
    WithLp.toLp 2 (A.cotFrameMat i q.base *ᵥ (A.bCotCoord i q : Fin (n + 1) → ℝ)) =
      q.fiberCoord i := by
  ext a
  change (A.cotFrameMat i q.base *ᵥ
      ((A.cotFrameMat i q.base)⁻¹ *ᵥ (q.fiberCoord i : Fin (n + 1) → ℝ))) a = _
  rw [Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (A.cotFrameMat_det_ne_zero hq)),
    Matrix.one_mulVec]

lemma fiberCoord_trans {i j : Fin A.card} {q : A.Phase}
    (hqi : q.base ∈ A.chartOpen i) (hqj : q.base ∈ A.chartOpen j) :
    A.orthoRot i j q.base (q.fiberCoord j) = q.fiberCoord i := by
  ext a
  rw [A.orthoRot_apply_coord]
  have h1 : q.fiberCoord i = A.orthoFrameAdj i q.base (A.orthoFrame i q.base (q.fiberCoord i)) :=
    (A.orthoFrameAdj_orthoFrame hqi (q.fiberCoord i)).symm
  rw [q.orthoFrame_fiberCoord hqi, ← q.orthoFrame_fiberCoord hqj] at h1
  conv_rhs => rw [h1]
  rw [A.orthoFrameAdj_apply, A.orthoFrame_apply, inner_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [real_inner_smul_right, mul_comm]

lemma bCotCoord_trans {i j : Fin A.card} {q : A.Phase}
    (hqi : q.base ∈ A.chartOpen i) (hqj : q.base ∈ A.chartOpen j) :
    A.bCotCoord i q =
      WithLp.toLp 2 (A.bCotrans i j q.base *ᵥ (A.bCotCoord j q : Fin (n + 1) → ℝ)) := by
  have hrot : q.fiberCoord i =
      WithLp.toLp 2 (A.cotFrameMat i q.base *ᵥ
        (A.bCotrans i j q.base *ᵥ (A.bCotCoord j q : Fin (n + 1) → ℝ))) := by
    rw [← A.fiberCoord_trans hqi hqj, ← A.cotFrameMat_mulVec_bCotCoord hqj,
      A.cotFrameMat_trans hqi hqj]
  ext a
  rw [A.bCotCoord_apply, hrot]
  change ((A.cotFrameMat i q.base)⁻¹ *ᵥ (A.cotFrameMat i q.base *ᵥ
      (A.bCotrans i j q.base *ᵥ (A.bCotCoord j q : Fin (n + 1) → ℝ)))) a = _
  rw [Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (A.cotFrameMat_det_ne_zero hqi)),
    Matrix.one_mulVec]

lemma sum_bCoeff_mul_bCotCoord_eq [T2Space X]
    {V : Derivation ℂ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯
      C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯}
    (hV : IsBVectorField ρ V) {i j : Fin A.card} {q : A.Phase}
    (hqi : q.base ∈ A.chartOpen i) (hqj : q.base ∈ A.chartOpen j) :
    ∑ a : Fin (n + 1), A.bCoeff V hV i a q.base * (A.bCotCoord i q a : ℂ) =
      ∑ b : Fin (n + 1), A.bCoeff V hV j b q.base * (A.bCotCoord j q b : ℂ) := by
  have hstep : ∀ a : Fin (n + 1),
      A.bCoeff V hV i a q.base * (A.bCotCoord i q a : ℂ) =
        ∑ b : Fin (n + 1),
          A.bCoeff V hV j b q.base *
            (((A.bTrans i j q.base a b : ℝ) : ℂ) * (A.bCotCoord i q a : ℂ)) := fun a ↦ by
    rw [A.bCoeff_trans hV hqi hqj a, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ ↦ by ring
  simp_rw [hstep]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [← Finset.mul_sum]
  congr 1
  have htr : A.bCotCoord j q b =
      ∑ a : Fin (n + 1), A.bTrans i j q.base a b * A.bCotCoord i q a := by
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin (n + 1)) ↦ v b)
      (A.bCotCoord_trans hqj hqi)
    simpa [Matrix.mulVec, dotProduct, A.bCotrans_apply] using h
  rw [htr, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Complex.ofReal_mul]

/-- Smooth degree-$1$ homogeneous symbol $\sigma_1(V) \in C^\infty({}^{\mathrm{b}}\overline{T}^* X;
\mathbb{C})$ of a smooth $\mathrm{b}$-vector field $V \in \mathcal{V}_{\mathrm{b}}(X)$. -/
noncomputable def bVectorFieldSymbol [T2Space X]
    (V : Derivation ℂ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯
      C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯)
    (hV : IsBVectorField ρ V) :
    C^∞⟮𝓡c (2 * n + 2), A.Phase; 𝓘(ℝ, ℂ), ℂ⟯ :=
  ⟨fun q ↦
      let i := Classical.choose (A.exists_mem_chartOpen q.base)
      Complex.I * ∑ a : Fin (n + 1), A.bCoeff V hV i a q.base * (A.bCotCoord i q a : ℂ), by
    refine A.contMDiff_phase_of_local fun i ↦ ?_
    refine ⟨fun p ↦ Complex.I * ∑ a : Fin (n + 1),
        A.bCoeff V hV i a ((A.extChart i).symm p.1) *
          ((∑ b : Fin (n + 1),
              (A.cotFrameMat i ((A.extChart i).symm p.1))⁻¹ a b * p.2 b : ℝ) : ℂ),
      ?_, ?_⟩
    · refine contDiffOn_const.mul (ContDiffOn.sum fun a _ ↦ ?_)
      have hc : ContDiffOn ℝ ∞
          (fun p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) ↦
            A.bCoeff V hV i a ((A.extChart i).symm p.1))
          (A.box i ×ˢ Metric.closedBall 0 1) := by
        have h1 : ContDiffOn ℝ ∞
            (fun z ↦ A.bCoeff V hV i a ((A.extChart i).symm z)) (A.box i) :=
          ((A.bCoeff V hV i a).contMDiff.comp_contMDiffOn
            ((contMDiffOn_extChartAt_symm (A.center i)).mono
              (A.box_subset_target i))).contDiffOn
        exact h1.comp contDiffOn_fst fun p hp ↦ hp.1
      have hη_real : ContDiffOn ℝ ∞
          (fun p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) ↦
            ∑ b : Fin (n + 1),
              (A.cotFrameMat i ((A.extChart i).symm p.1))⁻¹ a b * p.2 b)
          (A.box i ×ˢ Metric.closedBall 0 1) := by
        refine ContDiffOn.sum fun b _ ↦ ?_
        have hm : ContDiffOn ℝ ∞
            (fun p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) ↦
              (A.cotFrameMat i ((A.extChart i).symm p.1))⁻¹ a b)
            (A.box i ×ˢ Metric.closedBall 0 1) := by
          have h1 : ContDiffOn ℝ ∞
              (fun z ↦ (A.cotFrameMat i ((A.extChart i).symm z))⁻¹ a b) (A.box i) :=
            ((A.cotFrameMat_inv_contMDiffOn i a b).comp
              ((contMDiffOn_extChartAt_symm (A.center i)).mono (A.box_subset_target i))
              (fun z hz ↦ A.mem_chartOpen_symm hz)).contDiffOn
          exact h1.comp contDiffOn_fst fun p hp ↦ hp.1
        have hp2 : ContDiffOn ℝ ∞
            (fun p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) ↦ p.2 b)
            (A.box i ×ˢ Metric.closedBall 0 1) :=
          ((EuclideanSpace.proj (𝕜 := ℝ) b).contDiff.comp contDiff_snd).contDiffOn
        exact hm.mul hp2
      exact hc.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn hη_real)
    · intro q hq
      dsimp only
      rw [A.sum_bCoeff_mul_bCotCoord_eq hV (Classical.choose_spec (A.exists_mem_chartOpen q.base))
        hq, (A.extChart i).left_inv hq.1]
      congr 1⟩

lemma bVectorFieldSymbol_apply_of_mem [T2Space X]
    {V : Derivation ℂ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯
      C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯}
    (hV : IsBVectorField ρ V) {i : Fin A.card} {q : A.Phase} (hq : q.base ∈ A.chartOpen i) :
    A.bVectorFieldSymbol V hV q =
      Complex.I * ∑ a : Fin (n + 1), A.bCoeff V hV i a q.base * (A.bCotCoord i q a : ℂ) := by
  change Complex.I * _ = _
  rw [A.sum_bCoeff_mul_bCotCoord_eq hV (Classical.choose_spec (A.exists_mem_chartOpen q.base)) hq]

/-- Pointwise complex conjugation of a smooth complex function on `A.Phase`. -/
def conjPhase (F : C^∞⟮𝓡c (2 * n + 2), A.Phase; 𝓘(ℝ, ℂ), ℂ⟯) :
    C^∞⟮𝓡c (2 * n + 2), A.Phase; 𝓘(ℝ, ℂ), ℂ⟯ :=
  ⟨fun q ↦ starRingEnd ℂ (F q), Complex.conjCLE.contDiff.contMDiff.comp F.contMDiff⟩

@[simp] lemma conjPhase_apply (F : C^∞⟮𝓡c (2 * n + 2), A.Phase; 𝓘(ℝ, ℂ), ℂ⟯)
    (q : A.Phase) :
    A.conjPhase F q = starRingEnd ℂ (F q) := by
  unfold conjPhase; rfl

/-- Density of interior finite-momentum points `{q : A.Phase | IsInteriorPoint q.base ∧
‖q.fiber‖ < 1}` in `A.Phase`. -/
theorem dense_isInteriorPoint_and_fiberNorm_lt_one :
    Dense {q : A.Phase | (𝓡∂ (n + 1)).IsInteriorPoint q.base ∧ ‖q.fiber‖ < 1} := by
  intro q
  rw [mem_closure_iff_nhds]
  intro V hV
  obtain ⟨i, hqi⟩ := A.exists_mem_chartOpen q.base
  have hnhds : 𝓝 q = Filter.comap (Subtype.val : A.Phase → X × A.FiberAmbient) (𝓝 q.1) :=
    A.isInducing_phaseVal.nhds_eq_comap q
  rw [hnhds] at hV
  rcases Filter.mem_comap.mp hV with ⟨W, hW, hWV⟩
  have hW' : W ∈ 𝓝 (q.base, q.fiber) := by
    have hq1 : q.1 = (q.base, q.fiber) := Prod.ext q.val_fst q.val_snd
    rwa [← hq1]
  rcases mem_nhds_prod_iff.mp hW' with ⟨W₁, hW₁, W₂, hW₂, hWsub⟩
  have hframe_cont : ContinuousAt
      (fun p : X × EuclideanSpace ℝ (Fin (n + 1)) ↦ A.orthoFrame i p.1 p.2)
      (q.base, q.fiberCoord i) := by
    have heq : (fun p : X × EuclideanSpace ℝ (Fin (n + 1)) ↦ A.orthoFrame i p.1 p.2) =
        fun p ↦ ∑ a : Fin (n + 1), p.2 a • A.orthoVec i p.1 a := by
      funext p; exact A.orthoFrame_apply i p.1 p.2
    rw [heq]
    have hcontOn : ContinuousOn
        (fun p : X × EuclideanSpace ℝ (Fin (n + 1)) ↦
          ∑ a : Fin (n + 1), p.2 a • A.orthoVec i p.1 a)
        (A.chartOpen i ×ˢ Set.univ) :=
      continuousOn_finsetSum Finset.univ fun a _ ↦
        ((EuclideanSpace.proj (𝕜 := ℝ) a).continuous.comp continuous_snd).continuousOn.smul
          ((A.orthoVec_contMDiffOn i a).continuousOn.comp continuous_fst.continuousOn fun _ hp ↦
            hp.1)
    exact hcontOn.continuousAt
      (((A.isOpen_chartOpen i).prod isOpen_univ).mem_nhds ⟨hqi, trivial⟩)
  have hpre :
      (fun p : X × EuclideanSpace ℝ (Fin (n + 1)) ↦ A.orthoFrame i p.1 p.2) ⁻¹' W₂ ∈
        𝓝 (q.base, q.fiberCoord i) := by
    refine hframe_cont.preimage_mem_nhds ?_
    simpa [q.orthoFrame_fiberCoord hqi] using hW₂
  rcases mem_nhds_prod_iff.mp hpre with ⟨U₁, hU₁, U₂, hU₂, hUsub⟩
  let G : Set X := interior (W₁ ∩ U₁ ∩ A.chartOpen i)
  have hG_open : IsOpen G := isOpen_interior
  have hqG : q.base ∈ G := mem_interior_iff_mem_nhds.mpr
    (Filter.inter_mem (Filter.inter_mem hW₁ hU₁) ((A.isOpen_chartOpen i).mem_nhds hqi))
  have hcl : q.base ∈ closure (G ∩ {y : X | (𝓡∂ (n + 1)).IsInteriorPoint y}) :=
    A.dense_inter_isInteriorPoint hG_open hqG
  obtain ⟨y, hyG, hy_int⟩ := mem_closure_iff_nhds.mp hcl G (hG_open.mem_nhds hqG)
  have hy_mem : y ∈ W₁ ∩ U₁ ∩ A.chartOpen i := interior_subset hyG
  have hscale_cont : ContinuousAt (fun t : ℝ ↦ t • q.fiberCoord i) 1 :=
    (continuous_id.smul continuous_const).continuousAt
  have hscale_pre : (fun t : ℝ ↦ t • q.fiberCoord i) ⁻¹' U₂ ∈ 𝓝 (1 : ℝ) := by
    refine hscale_cont.preimage_mem_nhds ?_
    simpa using hU₂
  rcases Metric.mem_nhds_iff.mp hscale_pre with ⟨ε, hε, hball⟩
  let t : ℝ := max (1 / 2) (1 - ε / 2)
  have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have ht1 : t < 1 := max_lt (by norm_num) (by linarith)
  have ht_ball : t ∈ Metric.ball (1 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor
    · have : 1 - ε / 2 ≤ t := le_max_right _ _
      linarith
    · linarith
  have htU₂ : t • q.fiberCoord i ∈ U₂ := hball ht_ball
  have hnorm_lt : ‖t • q.fiberCoord i‖ < 1 := by
    rw [norm_smul, Real.norm_of_nonneg ht0.le]
    calc t * ‖q.fiberCoord i‖ ≤ t * 1 :=
          mul_le_mul_of_nonneg_left (q.norm_fiberCoord_le_one hqi) ht0.le
      _ < 1 := by linarith
  let p : A.Phase := A.mkOrtho i y hy_mem.2 (t • q.fiberCoord i) hnorm_lt.le
  refine ⟨p, ?_, ?_, ?_⟩
  · have hp1 : p.1 ∈ W := by
      have hp_eq : p.1 = (p.base, p.fiber) := Prod.ext p.val_fst p.val_snd
      have hp_W₂ : p.fiber ∈ W₂ := by
        have hmem := hUsub (show (y, t • q.fiberCoord i) ∈ U₁ ×ˢ U₂ from ⟨hy_mem.1.2, htU₂⟩)
        simp only [p, mkOrtho_fiber]
        exact hmem
      rw [hp_eq]
      exact hWsub (show (p.base, p.fiber) ∈ W₁ ×ˢ W₂ from
        ⟨by simpa [p] using hy_mem.1.1, hp_W₂⟩)
    exact hWV hp1
  · simpa [p] using hy_int.2
  · simp only [p, mkOrtho_fiber, A.norm_orthoFrame hy_mem.2]
    exact hnorm_lt

lemma dense_isInteriorPoint_phase :
    Dense {q : A.Phase | (𝓡∂ (n + 1)).IsInteriorPoint q.base} := by
  refine A.dense_isInteriorPoint_and_fiberNorm_lt_one.mono ?_
  intro q hq
  exact hq.1

end PhaseSymbolSetup

/-! ### Section 3: Canonical Degree-$d$ Homogeneous Symbol on `A.Phase` -/

section HomSymbol

variable {n : ℕ} {X : Type u} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) X] [IsManifold (𝓡∂ (n + 1)) ∞ X]
  {ρ : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯} (A : AdaptedAtlas ρ)

/-- Representation-independent characterization of the degree-$d$ homogeneous symbol `F` of a
$\mathrm{b}$-differential operator `P` via iterated commutators `adMulPow ρ d φ P`. -/
def IsHomSymbol (d : ℕ)
    (P : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ)
    (F : C^∞⟮𝓡c (2 * n + 2), A.Phase; 𝓘(ℝ, ℂ), ℂ⟯) : Prop :=
  ∀ (i : Fin A.card) (q : A.Phase),
    q.base ∈ A.chartOpen i → (𝓡∂ (n + 1)).IsInteriorPoint q.base →
    ∀ (φ : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯),
      (∀ a : Fin (n + 1),
        (A.bScale i (A.extChart i q.base) a : ℂ) *
          fderivWithin ℝ (fun z ↦ φ ((A.extChart i).symm z)) (A.box i) (A.extChart i q.base)
            (EuclideanSpace.single a (1 : ℝ)) =
          Complex.I * (A.bCotCoord i q a : ℂ)) →
    ∀ u : vanishingToInfiniteOrder ρ, u.1 q.base = 1 →
      F q = ((Nat.factorial d : ℂ)⁻¹) * (adMulPow ρ d φ P u).1 q.base

private lemma exists_phase_test_fun {i : Fin A.card} {q : A.Phase}
    (hq : q.base ∈ A.chartOpen i) (hint : (𝓡∂ (n + 1)).IsInteriorPoint q.base) :
    ∃ φ : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯,
      ∀ a : Fin (n + 1),
        (A.bScale i (A.extChart i q.base) a : ℂ) *
          fderivWithin ℝ (fun z ↦ φ ((A.extChart i).symm z)) (A.box i) (A.extChart i q.base)
            (EuclideanSpace.single a (1 : ℝ)) =
          Complex.I * (A.bCotCoord i q a : ℂ) := by
  let c : Fin (n + 1) → ℂ := fun b ↦
    Complex.I * (A.bCotCoord i q b : ℂ) / (A.bScale i (A.extChart i q.base) b : ℂ)
  let φ : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ :=
    ∑ b : Fin (n + 1), c b • ContMDiffMap.ofReal (A.coordFun i b)
  refine ⟨φ, fun a ↦ ?_⟩
  have hbox_nhds : A.box i ∈ 𝓝 (A.extChart i q.base) :=
    A.box_mem_nhds_of_isInteriorPoint hq hint
  let L : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℂ :=
    ∑ b : Fin (n + 1),
      (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (c b)).comp
        (EuclideanSpace.proj b)
  have hhas : HasFDerivAt (fun z ↦ φ ((A.extChart i).symm z)) L (A.extChart i q.base) := by
    have hev : (fun z ↦ φ ((A.extChart i).symm z)) =ᶠ[𝓝 (A.extChart i q.base)]
        fun z ↦ L z := by
      filter_upwards [hbox_nhds] with z hz
      have hsymm : (A.extChart i).symm z ∈ A.chartOpen i := A.mem_chartOpen_symm hz
      have hrz : A.extChart i ((A.extChart i).symm z) = z :=
        (A.extChart i).right_inv (A.box_subset_target i hz)
      simp only [φ, L, ContMDiffMap.coe_sum, Finset.sum_apply, ContMDiffMap.complex_smul_apply,
        ContMDiffMap.ofReal_apply, FunLike.coe_sum, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      change c b * (A.coordFun i b ((A.extChart i).symm z) : ℂ) = z.ofLp b • c b
      rw [A.coordFun_apply_of_mem hsymm, hrz, Complex.real_smul, mul_comm]
    exact L.hasFDerivAt.congr_of_eventuallyEq hev
  rw [fderivWithin_of_mem_nhds hbox_nhds, hhas.fderiv]
  have hLval : L (EuclideanSpace.single a (1 : ℝ)) = c a := by
    simp only [L, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply]
    rw [Finset.sum_eq_single a]
    · change (EuclideanSpace.single a (1 : ℝ)).ofLp a • c a = c a
      simp
    · intro b _ hba
      change (EuclideanSpace.single a (1 : ℝ)).ofLp b • c b = 0
      simp [hba]
    · intro h; exact absurd (Finset.mem_univ a) h
  rw [hLval]
  have hne : (A.bScale i (A.extChart i q.base) a : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (A.bScale_pos_of_isInteriorPoint hq hint a).ne'
  simp only [c]
  field_simp [hne]

/-- Uniqueness of the smooth degree-$d$ homogeneous symbol of any operator `P`. -/
theorem isHomSymbol_unique [T2Space X] [CompactSpace X] [SecondCountableTopology X]
    (hρ : IsSmoothBoundaryDefFun ρ)
    {d : ℕ} {P : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    {F₁ F₂ : C^∞⟮𝓡c (2 * n + 2), A.Phase; 𝓘(ℝ, ℂ), ℂ⟯}
    (h₁ : A.IsHomSymbol d P F₁) (h₂ : A.IsHomSymbol d P F₂) : F₁ = F₂ := by
  ext q
  exact congrFun
    (Continuous.ext_on A.dense_isInteriorPoint_phase
      F₁.contMDiff.continuous F₂.contMDiff.continuous fun p hp ↦ by
        obtain ⟨i, hpi⟩ := A.exists_mem_chartOpen p.base
        obtain ⟨φ, hφ⟩ := A.exists_phase_test_fun hpi hp
        obtain ⟨u, hu⟩ := exists_vanishing_eval_one ρ hρ hp
        exact (h₁ i p hpi hp φ hφ u hu).trans (h₂ i p hpi hp φ hφ u hu).symm)
    q

lemma isHomSymbol_zero (d : ℕ) :
    A.IsHomSymbol d
      (0 : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ) 0 := by
  intro i q _ _ φ _ u _
  simp

/-- Non-vacuity witness: on a nonempty manifold, the constant symbol `1` is not a degree-$d$
homogeneous symbol of the zero operator. -/
theorem not_isHomSymbol_const_one_zero [Nonempty X] [T2Space X] [CompactSpace X]
    [SecondCountableTopology X] (hρ : IsSmoothBoundaryDefFun ρ) (d : ℕ) :
    ¬A.IsHomSymbol d (0 : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ)
      (ContMDiffMap.const (1 : ℂ)) := by
  intro h
  obtain ⟨x⟩ := ‹Nonempty X›
  have h0 := DFunLike.congr_fun (A.isHomSymbol_unique hρ h (A.isHomSymbol_zero d)) (A.zeroPhase x)
  exact one_ne_zero (show (1 : ℂ) = 0 from h0)

lemma isHomSymbol_of_lt {k d : ℕ} (hkd : k < d)
    {P : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    (hP : P ∈ bDiffOpSubmodule ρ k) :
    A.IsHomSymbol d P 0 := by
  intro i q _ _ φ _ u _
  rw [adMulPow_eq_zero_of_lt ρ φ hkd hP]
  simp

lemma isHomSymbol_mulOnVanishing (f : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯) :
    A.IsHomSymbol 0 (mulOnVanishing ρ f) (f.comp A.baseProj) := by
  intro i q _ _ φ _ u hu
  simp [hu]

lemma isHomSymbol_bVectorFieldOnVanishing [T2Space X]
    (V : Derivation ℂ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯
      C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯)
    (hV : IsBVectorField ρ V) :
    A.IsHomSymbol 1 (bVectorFieldOnVanishing ρ V hV) (A.bVectorFieldSymbol V hV) := by
  intro i q hqi _ φ hφ u hu
  rw [A.bVectorFieldSymbol_apply_of_mem hV hqi, adMulPow_succ, adMulPow_zero,
    adMul_bVectorFieldOnVanishing, Nat.factorial_one, Nat.cast_one, inv_one, one_mul,
    mulOnVanishing_apply, ContMDiffMap.coe_mul, Pi.mul_apply, hu, mul_one,
    A.bCoeff_apply_eq hV φ hqi, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [mul_assoc, hφ a]
  ring

lemma isHomSymbol_add {d : ℕ}
    {P Q : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    {F G : C^∞⟮𝓡c (2 * n + 2), A.Phase; 𝓘(ℝ, ℂ), ℂ⟯}
    (hF : A.IsHomSymbol d P F) (hG : A.IsHomSymbol d Q G) :
    A.IsHomSymbol d (P + Q) (F + G) := by
  intro i q hqi hint φ hφ u hu
  rw [ContMDiffMap.coe_add, Pi.add_apply, hF i q hqi hint φ hφ u hu, hG i q hqi hint φ hφ u hu,
    adMulPow_add, LinearMap.add_apply, Submodule.coe_add, ContMDiffMap.coe_add, Pi.add_apply,
    mul_add]

lemma isHomSymbol_smul {d : ℕ} (c : ℂ)
    {P : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    {F : C^∞⟮𝓡c (2 * n + 2), A.Phase; 𝓘(ℝ, ℂ), ℂ⟯}
    (hF : A.IsHomSymbol d P F) :
    A.IsHomSymbol d (c • P) (c • F) := by
  intro i q hqi hint φ hφ u hu
  rw [ContMDiffMap.complex_smul_apply, hF i q hqi hint φ hφ u hu, adMulPow_smul,
    LinearMap.smul_apply, Submodule.coe_smul, ContMDiffMap.complex_smul_apply]
  ring

lemma isHomSymbol_comp {k l : ℕ}
    {P Q : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    (hP : P ∈ bDiffOpSubmodule ρ k) (hQ : Q ∈ bDiffOpSubmodule ρ l)
    {F G : C^∞⟮𝓡c (2 * n + 2), A.Phase; 𝓘(ℝ, ℂ), ℂ⟯}
    (hF : A.IsHomSymbol k P F) (hG : A.IsHomSymbol l Q G) :
    A.IsHomSymbol (k + l) (P.comp Q) (F * G) := by
  intro i q hqi hint φ hφ u hu
  rw [ContMDiffMap.coe_mul, Pi.mul_apply, hF i q hqi hint φ hφ u hu, hG i q hqi hint φ hφ u hu,
    adMulPow_comp_eq ρ φ hP hQ]
  obtain ⟨g₁, hg₁⟩ := exists_mulOnVanishing_of_mem_zero ρ
    (adMulPow_mem_bDiffOpSubmodule ρ φ (by simpa using hP))
  obtain ⟨g₂, hg₂⟩ := exists_mulOnVanishing_of_mem_zero ρ
    (adMulPow_mem_bDiffOpSubmodule ρ φ (by simpa using hQ))
  rw [hg₁, hg₂]
  simp only [LinearMap.smul_apply, LinearMap.comp_apply, mulOnVanishing_apply, Submodule.coe_smul,
    ContMDiffMap.complex_smul_apply, ContMDiffMap.coe_mul, Pi.mul_apply, hu, mul_one]
  have hch : (Nat.choose (k + l) k : ℂ) * (Nat.factorial k : ℂ) * (Nat.factorial l : ℂ) =
      (Nat.factorial (k + l) : ℂ) := by
    have hnat := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right k l)
    rw [Nat.add_sub_cancel_left] at hnat
    exact_mod_cast hnat
  have hfk : (Nat.factorial k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hfl : (Nat.factorial l : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
  have hch_ne : (Nat.choose (k + l) k : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_right k l)).ne'
  have hfac : ((Nat.factorial (k + l) : ℂ)⁻¹) * (Nat.choose (k + l) k : ℂ) =
      ((Nat.factorial k : ℂ)⁻¹) * ((Nat.factorial l : ℂ)⁻¹) := by
    rw [← hch]
    field_simp [hfk, hfl, hch_ne]
  calc (Nat.factorial k : ℂ)⁻¹ * g₁ q.base * ((Nat.factorial l : ℂ)⁻¹ * g₂ q.base)
      = ((Nat.factorial k : ℂ)⁻¹ * (Nat.factorial l : ℂ)⁻¹) *
          (g₁ q.base * g₂ q.base) := by ring
    _ = ((Nat.factorial (k + l) : ℂ)⁻¹ * (Nat.choose (k + l) k : ℂ)) *
          (g₁ q.base * g₂ q.base) := by rw [hfac]
    _ = (Nat.factorial (k + l) : ℂ)⁻¹ *
          ((Nat.choose (k + l) k : ℂ) * (g₁ q.base * g₂ q.base)) := by ring

private lemma adMul_opFormalAdjoint [T2Space X] [CompactSpace X]
    (φ : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯) {k : ℕ}
    {P : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    (hP : P ∈ bDiffOpSubmodule ρ k) :
    adMul ρ φ (A.opFormalAdjoint P) = A.opFormalAdjoint (adMul ρ (-conjSmooth φ) P) := by
  have hconj : conjSmooth (-conjSmooth φ) = -φ := by
    ext x
    simp [conjSmooth_apply]
  have hmul_neg : mulOnVanishing ρ (-φ) = -(mulOnVanishing ρ φ) := by
    ext w x; simp
  unfold adMul
  rw [map_sub, A.opFormalAdjoint_comp hP (mulOnVanishing_mem_bDiffOpSubmodule ρ (-conjSmooth φ)),
    A.opFormalAdjoint_comp (mulOnVanishing_mem_bDiffOpSubmodule ρ (-conjSmooth φ)) hP,
    A.opFormalAdjoint_mulOnVanishing, hconj, hmul_neg]
  simp only [LinearMap.neg_comp, LinearMap.comp_neg]
  abel

private lemma adMulPow_opFormalAdjoint [T2Space X] [CompactSpace X] (d : ℕ)
    (φ : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯) {k : ℕ}
    {P : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    (hP : P ∈ bDiffOpSubmodule ρ k) :
    adMulPow ρ d φ (A.opFormalAdjoint P) =
      A.opFormalAdjoint (adMulPow ρ d (-conjSmooth φ) P) := by
  induction d generalizing P with
  | zero => simp
  | succ d ih =>
    rw [adMulPow_succ', A.adMul_opFormalAdjoint φ hP,
      ih (adMul_mem_bDiffOpSubmodule_self ρ (-conjSmooth φ) hP), ← adMulPow_succ']

lemma isHomSymbol_opFormalAdjoint [T2Space X] [CompactSpace X] {d : ℕ}
    {P : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    (hP : P ∈ bDiffOpSubmodule ρ d)
    {F : C^∞⟮𝓡c (2 * n + 2), A.Phase; 𝓘(ℝ, ℂ), ℂ⟯}
    (hF : A.IsHomSymbol d P F) :
    A.IsHomSymbol d (A.opFormalAdjoint P) (A.conjPhase F) := by
  intro i q hqi hint φ hφ u hu
  let ψ : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ := -conjSmooth φ
  have hψ : ∀ a : Fin (n + 1),
      (A.bScale i (A.extChart i q.base) a : ℂ) *
        fderivWithin ℝ (fun z ↦ ψ ((A.extChart i).symm z)) (A.box i) (A.extChart i q.base)
          (EuclideanSpace.single a (1 : ℝ)) =
        Complex.I * (A.bCotCoord i q a : ℂ) := fun a ↦ by
    have hφ_cd : ContDiffOn ℝ ∞ (fun z ↦ φ ((A.extChart i).symm z)) (A.box i) :=
      (φ.contMDiff.comp_contMDiffOn
        ((contMDiffOn_extChartAt_symm (A.center i)).mono (A.box_subset_target i))).contDiffOn
    have hfd := (hφ_cd.differentiableOn (by simp) _ hqi.2).hasFDerivWithinAt
    let negConj : ℂ →L[ℝ] ℂ := -(Complex.conjCLE.toContinuousLinearMap)
    have hcomp := negConj.hasFDerivAt.comp_hasFDerivWithinAt (A.extChart i q.base) hfd
    have hfun : ((negConj : ℂ → ℂ) ∘ fun z ↦ φ ((A.extChart i).symm z)) =
        fun z ↦ ψ ((A.extChart i).symm z) := by
      funext z; simp [ψ, negConj, conjSmooth_apply]
    rw [hfun] at hcomp
    have hfeq := hcomp.fderivWithin (A.uniqueDiffOn_box i _ hqi.2)
    have hval := congrArg (fun L ↦ L (EuclideanSpace.single a (1 : ℝ))) hfeq
    simp only [negConj, ContinuousLinearMap.comp_apply, neg_apply,
      ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply] at hval
    rw [hval]
    have hconj_eq : (A.bScale i (A.extChart i q.base) a : ℂ) *
        -starRingEnd ℂ (fderivWithin ℝ (fun z ↦ φ ((A.extChart i).symm z)) (A.box i)
          (A.extChart i q.base) (EuclideanSpace.single a (1 : ℝ))) =
        -starRingEnd ℂ ((A.bScale i (A.extChart i q.base) a : ℂ) *
          fderivWithin ℝ (fun z ↦ φ ((A.extChart i).symm z)) (A.box i)
            (A.extChart i q.base) (EuclideanSpace.single a (1 : ℝ))) := by
      rw [map_mul, Complex.conj_ofReal, mul_neg]
    rw [hconj_eq, hφ a, map_mul, Complex.conj_I, Complex.conj_ofReal]
    ring
  rw [A.conjPhase_apply, hF i q hqi hint ψ hψ u hu, A.adMulPow_opFormalAdjoint d φ hP]
  obtain ⟨g, hg⟩ := exists_mulOnVanishing_of_mem_zero ρ
    (adMulPow_mem_bDiffOpSubmodule ρ ψ (by simpa using hP))
  rw [hg, A.opFormalAdjoint_mulOnVanishing g]
  simp only [mulOnVanishing_apply, ContMDiffMap.coe_mul, Pi.mul_apply, hu, mul_one,
    conjSmooth_apply, map_mul, map_inv₀, map_natCast]

/-- Existence of a smooth degree-$d$ homogeneous symbol for every $P \in
\mathrm{Diff}_{\mathrm{b}}^d(X)$. -/
theorem exists_isHomSymbol [T2Space X] {d : ℕ}
    {P : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    (hP : P ∈ bDiffOpSubmodule ρ d) :
    ∃ F : C^∞⟮𝓡c (2 * n + 2), A.Phase; 𝓘(ℝ, ℂ), ℂ⟯, A.IsHomSymbol d P F := by
  refine bDiffOpSubmodule_rec
    (fun k Q ↦
      ∃ F : C^∞⟮𝓡c (2 * n + 2), A.Phase; 𝓘(ℝ, ℂ), ℂ⟯, A.IsHomSymbol k Q F)
    (fun k ↦ ⟨0, A.isHomSymbol_zero k⟩)
    (fun k _ _ ⟨F, hF⟩ ⟨G, hG⟩ ↦ ⟨F + G, A.isHomSymbol_add hF hG⟩)
    (fun k c _ ⟨F, hF⟩ ↦ ⟨c • F, A.isHomSymbol_smul c hF⟩)
    (fun f ↦ ⟨f.comp A.baseProj, A.isHomSymbol_mulOnVanishing f⟩)
    (fun k Q hQ _ ↦ ⟨0, A.isHomSymbol_of_lt (Nat.lt_succ_self k) hQ⟩)
    (fun k V hV Q hQ ⟨G, hG⟩ ↦
      ⟨A.bVectorFieldSymbol V hV * G, by
        have hcomp := A.isHomSymbol_comp (bVectorFieldOnVanishing_mem_bDiffOpSubmodule ρ V hV) hQ
          (A.isHomSymbol_bVectorFieldOnVanishing V hV) hG
        simpa [Nat.add_comm] using hcomp⟩)
    hP

/-- Canonical degree-$d$ homogeneous symbol $\sigma_d(P) \in
C^\infty({}^{\mathrm{b}}\overline{T}^* X; \mathbb{C})$ of $P \in \mathrm{Diff}_{\mathrm{b}}^d(X)$,
extended by `0` outside `bDiffOpSubmodule ρ d`. -/
noncomputable def homSymbol [T2Space X] (d : ℕ)
    (P : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ) :
    C^∞⟮𝓡c (2 * n + 2), A.Phase; 𝓘(ℝ, ℂ), ℂ⟯ := by
  classical
  exact if h : P ∈ bDiffOpSubmodule ρ d then
    Classical.choose (A.exists_isHomSymbol h)
  else 0

lemma isHomSymbol_homSymbol [T2Space X] {d : ℕ}
    {P : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    (hP : P ∈ bDiffOpSubmodule ρ d) :
    A.IsHomSymbol d P (A.homSymbol d P) := by
  unfold homSymbol
  simp only [hP, ↓reduceDIte]
  exact Classical.choose_spec (A.exists_isHomSymbol hP)

section HomSymbolAlgebra

variable [T2Space X] [CompactSpace X]

lemma homSymbol_eq_of_isHomSymbol [SecondCountableTopology X] (hρ : IsSmoothBoundaryDefFun ρ)
    {d : ℕ} {P : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    (hP : P ∈ bDiffOpSubmodule ρ d)
    {F : C^∞⟮𝓡c (2 * n + 2), A.Phase; 𝓘(ℝ, ℂ), ℂ⟯}
    (hF : A.IsHomSymbol d P F) :
    A.homSymbol d P = F :=
  A.isHomSymbol_unique hρ (A.isHomSymbol_homSymbol hP) hF

lemma homSymbol_zero [SecondCountableTopology X] (hρ : IsSmoothBoundaryDefFun ρ)
    (d : ℕ) :
    A.homSymbol d (0 : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ) = 0 :=
  A.homSymbol_eq_of_isHomSymbol hρ (Submodule.zero_mem _) (A.isHomSymbol_zero d)

lemma homSymbol_of_lt [SecondCountableTopology X] (hρ : IsSmoothBoundaryDefFun ρ)
    {k d : ℕ} (hkd : k < d)
    {P : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    (hP : P ∈ bDiffOpSubmodule ρ k) :
    A.homSymbol d P = 0 :=
  A.homSymbol_eq_of_isHomSymbol hρ
    (bDiffOpSubmodule_mono ρ hkd.le hP) (A.isHomSymbol_of_lt hkd hP)

lemma homSymbol_mulOnVanishing [SecondCountableTopology X] (hρ : IsSmoothBoundaryDefFun ρ)
    (f : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯) :
    A.homSymbol 0 (mulOnVanishing ρ f) = f.comp A.baseProj :=
  A.homSymbol_eq_of_isHomSymbol hρ (mulOnVanishing_mem_bDiffOpSubmodule ρ f)
    (A.isHomSymbol_mulOnVanishing f)

lemma homSymbol_id [SecondCountableTopology X] (hρ : IsSmoothBoundaryDefFun ρ) :
    A.homSymbol 0
      (LinearMap.id : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ) = 1 := by
  rw [← mulOnVanishing_one ρ, A.homSymbol_mulOnVanishing hρ]
  ext q; simp

lemma homSymbol_bVectorFieldOnVanishing [SecondCountableTopology X]
    (hρ : IsSmoothBoundaryDefFun ρ)
    (V : Derivation ℂ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯
      C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯)
    (hV : IsBVectorField ρ V) :
    A.homSymbol 1 (bVectorFieldOnVanishing ρ V hV) = A.bVectorFieldSymbol V hV :=
  A.homSymbol_eq_of_isHomSymbol hρ (bVectorFieldOnVanishing_mem_bDiffOpSubmodule ρ V hV)
    (A.isHomSymbol_bVectorFieldOnVanishing V hV)

lemma homSymbol_add [SecondCountableTopology X] (hρ : IsSmoothBoundaryDefFun ρ) {d : ℕ}
    {P Q : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    (hP : P ∈ bDiffOpSubmodule ρ d) (hQ : Q ∈ bDiffOpSubmodule ρ d) :
    A.homSymbol d (P + Q) = A.homSymbol d P + A.homSymbol d Q :=
  A.homSymbol_eq_of_isHomSymbol hρ (Submodule.add_mem _ hP hQ)
    (A.isHomSymbol_add (A.isHomSymbol_homSymbol hP) (A.isHomSymbol_homSymbol hQ))

lemma homSymbol_smul [SecondCountableTopology X] (hρ : IsSmoothBoundaryDefFun ρ)
    {d : ℕ} (c : ℂ)
    {P : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    (hP : P ∈ bDiffOpSubmodule ρ d) :
    A.homSymbol d (c • P) = c • A.homSymbol d P :=
  A.homSymbol_eq_of_isHomSymbol hρ (Submodule.smul_mem _ c hP)
    (A.isHomSymbol_smul c (A.isHomSymbol_homSymbol hP))

lemma homSymbol_sub [SecondCountableTopology X] (hρ : IsSmoothBoundaryDefFun ρ) {d : ℕ}
    {P Q : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    (hP : P ∈ bDiffOpSubmodule ρ d) (hQ : Q ∈ bDiffOpSubmodule ρ d) :
    A.homSymbol d (P - Q) = A.homSymbol d P - A.homSymbol d Q := by
  rw [sub_eq_add_neg, A.homSymbol_add hρ hP (Submodule.neg_mem _ hQ),
    ← neg_one_smul ℂ Q, A.homSymbol_smul hρ (-1 : ℂ) hQ, neg_one_smul, ← sub_eq_add_neg]

lemma homSymbol_sum [SecondCountableTopology X] (hρ : IsSmoothBoundaryDefFun ρ)
    {ι : Type*} (s : Finset ι) {d : ℕ}
    (f : ι → (vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ))
    (hf : ∀ j ∈ s, f j ∈ bDiffOpSubmodule ρ d) :
    A.homSymbol d (∑ j ∈ s, f j) = ∑ j ∈ s, A.homSymbol d (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [A.homSymbol_zero hρ]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, A.homSymbol_add hρ (hf a (Finset.mem_insert_self a t))
      (Submodule.sum_mem _ fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj), Finset.sum_insert ha]

lemma homSymbol_comp [SecondCountableTopology X] (hρ : IsSmoothBoundaryDefFun ρ) {k l : ℕ}
    {P Q : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    (hP : P ∈ bDiffOpSubmodule ρ k) (hQ : Q ∈ bDiffOpSubmodule ρ l) :
    A.homSymbol (k + l) (P.comp Q) = A.homSymbol k P * A.homSymbol l Q :=
  A.homSymbol_eq_of_isHomSymbol hρ (comp_mem_bDiffOpSubmodule ρ hP hQ)
    (A.isHomSymbol_comp hP hQ (A.isHomSymbol_homSymbol hP) (A.isHomSymbol_homSymbol hQ))

lemma homSymbol_opFormalAdjoint [SecondCountableTopology X] (hρ : IsSmoothBoundaryDefFun ρ)
    {d : ℕ} {P : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    (hP : P ∈ bDiffOpSubmodule ρ d) :
    A.homSymbol d (A.opFormalAdjoint P) = A.conjPhase (A.homSymbol d P) :=
  A.homSymbol_eq_of_isHomSymbol hρ (A.opFormalAdjoint_mem_bDiffOpSubmodule hP)
    (A.isHomSymbol_opFormalAdjoint hP (A.isHomSymbol_homSymbol hP))

/-- Fiber-scaling homogeneity of `A.homSymbol d P` on `A.Phase`. -/
theorem homSymbol_smul_fiber [SecondCountableTopology X] (hρ : IsSmoothBoundaryDefFun ρ) {d : ℕ}
    {P : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    (hP : P ∈ bDiffOpSubmodule ρ d) {i : Fin A.card} {x : X} (hx : x ∈ A.chartOpen i)
    (ξ : EuclideanSpace ℝ (Fin (n + 1))) (hξ : ‖ξ‖ ≤ 1)
    (t : ℝ) (htξ : ‖t • ξ‖ ≤ 1) :
    A.homSymbol d P (A.mkOrtho i x hx (t • ξ) htξ) =
      (t : ℂ) ^ d * A.homSymbol d P (A.mkOrtho i x hx ξ hξ) := by
  have hall :
      ∀ {k : ℕ} {Q : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ},
      Q ∈ bDiffOpSubmodule ρ k →
        Q ∈ bDiffOpSubmodule ρ k ∧
          A.homSymbol k Q (A.mkOrtho i x hx (t • ξ) htξ) =
            (t : ℂ) ^ k * A.homSymbol k Q (A.mkOrtho i x hx ξ hξ) := by
    refine bDiffOpSubmodule_rec
      (fun k Q ↦ Q ∈ bDiffOpSubmodule ρ k ∧
        A.homSymbol k Q (A.mkOrtho i x hx (t • ξ) htξ) =
          (t : ℂ) ^ k * A.homSymbol k Q (A.mkOrtho i x hx ξ hξ))
      (fun k ↦ ⟨Submodule.zero_mem _, by simp [A.homSymbol_zero hρ]⟩)
      (fun k Q₁ Q₂ h₁ h₂ ↦ ⟨Submodule.add_mem _ h₁.1 h₂.1, by
        rw [A.homSymbol_add hρ h₁.1 h₂.1]
        simp only [ContMDiffMap.coe_add, Pi.add_apply, h₁.2, h₂.2]
        ring⟩)
      (fun k c Q h₁ ↦ ⟨Submodule.smul_mem _ c h₁.1, by
        rw [A.homSymbol_smul hρ c h₁.1]
        simp only [ContMDiffMap.complex_smul_apply, h₁.2]
        ring⟩)
      (fun f ↦ ⟨mulOnVanishing_mem_bDiffOpSubmodule ρ f, by
        simp [A.homSymbol_mulOnVanishing hρ]⟩)
      (fun k Q hQ _ ↦ ⟨bDiffOpSubmodule_mono ρ (Nat.le_succ k) hQ, by
        simp [A.homSymbol_of_lt hρ (Nat.lt_succ_self k) hQ]⟩)
      (fun k V hV Q hQ hQ_eq ↦ ?_)
    have hVmem := bVectorFieldOnVanishing_mem_bDiffOpSubmodule ρ V hV
    have hcomp_mem :
        (bVectorFieldOnVanishing ρ V hV).comp Q ∈ bDiffOpSubmodule ρ (k + 1) := by
      have hm := comp_mem_bDiffOpSubmodule ρ hVmem hQ
      simpa [Nat.add_comm] using hm
    refine ⟨hcomp_mem, ?_⟩
    have hsym_comp :
        A.homSymbol (k + 1) ((bVectorFieldOnVanishing ρ V hV).comp Q) =
          A.bVectorFieldSymbol V hV * A.homSymbol k Q := by
      have h1 := A.homSymbol_comp hρ hVmem hQ
      rw [A.homSymbol_bVectorFieldOnVanishing hρ V hV] at h1
      simpa [Nat.add_comm] using h1
    rw [hsym_comp]
    simp only [ContMDiffMap.coe_mul, Pi.mul_apply, hQ_eq.2]
    have hV_scale :
        A.bVectorFieldSymbol V hV (A.mkOrtho i x hx (t • ξ) htξ) =
          (t : ℂ) * A.bVectorFieldSymbol V hV (A.mkOrtho i x hx ξ hξ) := by
      rw [A.bVectorFieldSymbol_apply_of_mem hV (by simpa using hx),
        A.bVectorFieldSymbol_apply_of_mem hV (by simpa using hx)]
      simp only [mkOrtho_base, bCotCoord_mkOrtho]
      let v : Fin (n + 1) → ℝ := (A.cotFrameMat i x)⁻¹ *ᵥ (ξ : Fin (n + 1) → ℝ)
      let tξ : EuclideanSpace ℝ (Fin (n + 1)) := t • ξ
      let vt : Fin (n + 1) → ℝ := (A.cotFrameMat i x)⁻¹ *ᵥ (tξ : Fin (n + 1) → ℝ)
      have hmul : ∀ a : Fin (n + 1), vt a = t * v a := fun a ↦ by
        have h1 : (tξ : Fin (n + 1) → ℝ) = t • (ξ : Fin (n + 1) → ℝ) := rfl
        simp only [vt, v, h1, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
      have hsum :
          ∑ a : Fin (n + 1), A.bCoeff V hV i a x * ((WithLp.toLp 2 vt a : ℝ) : ℂ) =
          (t : ℂ) * ∑ a : Fin (n + 1),
            A.bCoeff V hV i a x * ((WithLp.toLp 2 v a : ℝ) : ℂ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        change A.bCoeff V hV i a x * (vt a : ℂ) = (t : ℂ) * (A.bCoeff V hV i a x * (v a : ℂ))
        rw [hmul a, Complex.ofReal_mul]
        ring
      rw [hsum]
      ring
    rw [hV_scale, pow_succ']
    ring
  exact (hall hP).2

end HomSymbolAlgebra

end HomSymbol

/-! ### Section 4: Local Homogeneous Polynomial Extension `localHomPoly` -/

section LocalHomPoly

variable {n : ℕ} {X : Type u} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) X] [IsManifold (𝓡∂ (n + 1)) ∞ X]
  {ρ : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯} (A : AdaptedAtlas ρ)

/-- Degree-$d$ homogeneous polynomial extension of `A.homSymbol d P` to all $\mathrm{b}$-covectors
$\eta \in \mathbb{R}^{n+1}$ over the box chart `A.box i`. -/
noncomputable def localHomPoly (d : ℕ)
    (P : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ)
    (i : Fin A.card) (z η : EuclideanSpace ℝ (Fin (n + 1))) : ℂ := by
  classical
  exact if hz : z ∈ A.box i then
    let x := (A.extChart i).symm z
    let ξ : EuclideanSpace ℝ (Fin (n + 1)) :=
      WithLp.toLp 2 (A.cotFrameMat i x *ᵥ (η : Fin (n + 1) → ℝ))
    let s : ℝ := 1 + ‖ξ‖
    have hs : ‖s⁻¹ • ξ‖ ≤ 1 := by
      have hspos : 0 < s := by positivity
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hspos.le),
        inv_mul_le_iff₀ hspos, mul_one]
      linarith [norm_nonneg ξ]
    (s : ℂ) ^ d * A.homSymbol d P (A.mkOrtho i x (A.mem_chartOpen_symm hz) (s⁻¹ • ξ) hs)
  else 0

lemma localHomPoly_eq_zero_of_notMem {d : ℕ}
    {P : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    {i : Fin A.card} {z η : EuclideanSpace ℝ (Fin (n + 1))} (hz : z ∉ A.box i) :
    A.localHomPoly d P i z η = 0 := by
  unfold localHomPoly
  simp [hz]

section LocalHomPolyAlgebra

variable [CompactSpace X]

lemma localHomPoly_eq_of_scale [SecondCountableTopology X] (hρ : IsSmoothBoundaryDefFun ρ)
    {d : ℕ} {P : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    (hP : P ∈ bDiffOpSubmodule ρ d) {i : Fin A.card} {z η : EuclideanSpace ℝ (Fin (n + 1))}
    (hz : z ∈ A.box i) {s : ℝ} (hs_pos : 0 < s)
    (hs_le : ‖s⁻¹ • WithLp.toLp 2
      (A.cotFrameMat i ((A.extChart i).symm z) *ᵥ (η : Fin (n + 1) → ℝ))‖ ≤ 1) :
    A.localHomPoly d P i z η =
      (s : ℂ) ^ d * A.homSymbol d P
        (A.mkOrtho i ((A.extChart i).symm z) (A.mem_chartOpen_symm hz)
          (s⁻¹ • WithLp.toLp 2
            (A.cotFrameMat i ((A.extChart i).symm z) *ᵥ (η : Fin (n + 1) → ℝ)))
          hs_le) := by
  unfold localHomPoly
  simp only [hz, ↓reduceDIte]
  set x := (A.extChart i).symm z
  set ξ : EuclideanSpace ℝ (Fin (n + 1)) :=
    WithLp.toLp 2 (A.cotFrameMat i x *ᵥ (η : Fin (n + 1) → ℝ))
  set s₀ : ℝ := 1 + ‖ξ‖
  have hs₀_pos : 0 < s₀ := by positivity
  have hs₀_le : ‖s₀⁻¹ • ξ‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs₀_pos.le),
      inv_mul_le_iff₀ hs₀_pos, mul_one]
    linarith [norm_nonneg ξ]
  have hrel : s₀⁻¹ • ξ = (s₀⁻¹ * s) • (s⁻¹ • ξ) := by
    rw [smul_smul, mul_assoc, mul_inv_cancel₀ hs_pos.ne', mul_one]
  have hht : ‖(s₀⁻¹ * s) • (s⁻¹ • ξ)‖ ≤ 1 := by
    rw [← hrel]; exact hs₀_le
  have hhom := A.homSymbol_smul_fiber hρ hP (A.mem_chartOpen_symm hz) (s⁻¹ • ξ) hs_le
    (s₀⁻¹ * s) hht
  have hmk_eq :
      A.mkOrtho i x (A.mem_chartOpen_symm hz) (s₀⁻¹ • ξ) hs₀_le =
        A.mkOrtho i x (A.mem_chartOpen_symm hz) ((s₀⁻¹ * s) • (s⁻¹ • ξ)) hht :=
    Phase.ext (by simp only [mkOrtho_base]) (by simp only [mkOrtho_fiber, hrel])
  rw [hmk_eq, hhom]
  have hs₀_ne : (s₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs₀_pos.ne'
  rw [Complex.ofReal_mul, Complex.ofReal_inv, mul_pow, inv_pow, ← mul_assoc, ← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero d hs₀_ne), one_mul]

lemma localHomPoly_apply_phase_scaled [SecondCountableTopology X] (hρ : IsSmoothBoundaryDefFun ρ)
    {d : ℕ} {P : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    (hP : P ∈ bDiffOpSubmodule ρ d) {i : Fin A.card} {q : A.Phase}
    (hq : q.base ∈ A.chartOpen i) {μ : ℝ} (hμ : 0 < μ) :
    A.localHomPoly d P i (A.extChart i q.base) (μ⁻¹ • A.bCotCoord i q) =
      ((μ⁻¹ : ℝ) : ℂ) ^ d * A.homSymbol d P q := by
  have hz : A.extChart i q.base ∈ A.box i := hq.2
  have hsymm : (A.extChart i).symm (A.extChart i q.base) = q.base :=
    (A.extChart i).left_inv hq.1
  set η : EuclideanSpace ℝ (Fin (n + 1)) := μ⁻¹ • A.bCotCoord i q
  set ξ : EuclideanSpace ℝ (Fin (n + 1)) :=
    WithLp.toLp 2 (A.cotFrameMat i ((A.extChart i).symm (A.extChart i q.base)) *ᵥ
      (η : Fin (n + 1) → ℝ))
  have hvec : ξ = μ⁻¹ • q.fiberCoord i := by
    simp only [ξ, hsymm]
    have h1 :
        (η : Fin (n + 1) → ℝ) = μ⁻¹ • (A.bCotCoord i q : Fin (n + 1) → ℝ) := rfl
    rw [h1, Matrix.mulVec_smul]
    change μ⁻¹ • WithLp.toLp 2
      (A.cotFrameMat i q.base *ᵥ (A.bCotCoord i q : Fin (n + 1) → ℝ)) = _
    rw [A.cotFrameMat_mulVec_bCotCoord hq]
  have hscaled : (μ⁻¹)⁻¹ • ξ = q.fiberCoord i := by
    rw [hvec, inv_inv, smul_smul, mul_inv_cancel₀ hμ.ne', one_smul]
  have hle : ‖(μ⁻¹)⁻¹ • ξ‖ ≤ 1 := by
    rw [hscaled]
    exact q.norm_fiberCoord_le_one hq
  rw [A.localHomPoly_eq_of_scale hρ hP hz (inv_pos.mpr hμ) hle]
  congr 1
  have hmk :
      A.mkOrtho i ((A.extChart i).symm (A.extChart i q.base)) (A.mem_chartOpen_symm hz)
        ((μ⁻¹)⁻¹ • ξ) hle = q := by
    refine Phase.ext ?_ ?_
    · simp only [mkOrtho_base, hsymm]
    · simp only [mkOrtho_fiber, hsymm, hscaled]
      exact q.orthoFrame_fiberCoord hq
  rw [hmk]

lemma localHomPoly_apply_phase [SecondCountableTopology X] (hρ : IsSmoothBoundaryDefFun ρ)
    {d : ℕ} {P : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    (hP : P ∈ bDiffOpSubmodule ρ d) {i : Fin A.card} {q : A.Phase}
    (hq : q.base ∈ A.chartOpen i) :
    A.localHomPoly d P i (A.extChart i q.base) (A.bCotCoord i q) = A.homSymbol d P q := by
  have h := A.localHomPoly_apply_phase_scaled hρ hP hq one_pos
  simpa using h

lemma localHomPoly_smul [SecondCountableTopology X] (hρ : IsSmoothBoundaryDefFun ρ)
    {d : ℕ} {P : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    (hP : P ∈ bDiffOpSubmodule ρ d) (i : Fin A.card)
    (z η : EuclideanSpace ℝ (Fin (n + 1))) (t : ℝ) :
    A.localHomPoly d P i z (t • η) = (t : ℂ) ^ d * A.localHomPoly d P i z η := by
  by_cases hz : z ∈ A.box i
  · set x := (A.extChart i).symm z
    set ξ : EuclideanSpace ℝ (Fin (n + 1)) :=
      WithLp.toLp 2 (A.cotFrameMat i x *ᵥ (η : Fin (n + 1) → ℝ))
    have hξt :
        WithLp.toLp 2 (A.cotFrameMat i x *ᵥ
          ((t • η : EuclideanSpace ℝ (Fin (n + 1))) : Fin (n + 1) → ℝ)) = t • ξ := by
      have h1 : ((t • η : EuclideanSpace ℝ (Fin (n + 1))) : Fin (n + 1) → ℝ) =
          t • (η : Fin (n + 1) → ℝ) := rfl
      rw [h1, Matrix.mulVec_smul]
      rfl
    set s : ℝ := (1 + |t|) * (1 + ‖ξ‖)
    have hs_pos : 0 < s := by positivity
    have hs1 : ‖ξ‖ ≤ s := by
      have h1 : 1 ≤ 1 + |t| := by linarith [abs_nonneg t]
      nlinarith [norm_nonneg ξ]
    have hs2 : ‖t • ξ‖ ≤ s := by
      rw [norm_smul, Real.norm_eq_abs]
      nlinarith [abs_nonneg t, norm_nonneg ξ]
    have hle1 : ‖s⁻¹ • ξ‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le),
        inv_mul_le_iff₀ hs_pos, mul_one]
      exact hs1
    have hle2 : ‖s⁻¹ • WithLp.toLp 2 (A.cotFrameMat i x *ᵥ
        ((t • η : EuclideanSpace ℝ (Fin (n + 1))) : Fin (n + 1) → ℝ))‖ ≤ 1 := by
      rw [hξt, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le),
        inv_mul_le_iff₀ hs_pos, mul_one]
      exact hs2
    have hle3 : ‖t • (s⁻¹ • ξ)‖ ≤ 1 := by
      rw [smul_comm, ← hξt]
      exact hle2
    rw [A.localHomPoly_eq_of_scale hρ hP hz hs_pos hle2,
      A.localHomPoly_eq_of_scale hρ hP hz hs_pos hle1]
    have hmk :
        A.mkOrtho i x (A.mem_chartOpen_symm hz)
          (s⁻¹ • WithLp.toLp 2 (A.cotFrameMat i x *ᵥ
            ((t • η : EuclideanSpace ℝ (Fin (n + 1))) : Fin (n + 1) → ℝ))) hle2 =
        A.mkOrtho i x (A.mem_chartOpen_symm hz) (t • (s⁻¹ • ξ)) hle3 := by
      refine Phase.ext ?_ ?_
      · simp only [mkOrtho_base]
      · rw [mkOrtho_fiber, mkOrtho_fiber, hξt, smul_comm]
    rw [hmk, A.homSymbol_smul_fiber hρ hP (A.mem_chartOpen_symm hz) (s⁻¹ • ξ) hle1 t hle3]
    ring
  · simp [A.localHomPoly_eq_zero_of_notMem hz]

lemma localHomPoly_zero [SecondCountableTopology X] (hρ : IsSmoothBoundaryDefFun ρ)
    (d : ℕ) (i : Fin A.card) (z η : EuclideanSpace ℝ (Fin (n + 1))) :
    A.localHomPoly d
      (0 : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ) i z η = 0 := by
  unfold localHomPoly
  by_cases hz : z ∈ A.box i
  · simp [hz, A.homSymbol_zero hρ]
  · simp [hz]

lemma localHomPoly_of_lt [SecondCountableTopology X] (hρ : IsSmoothBoundaryDefFun ρ)
    {k d : ℕ} (hkd : k < d)
    {P : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    (hP : P ∈ bDiffOpSubmodule ρ k) (i : Fin A.card) (z η : EuclideanSpace ℝ (Fin (n + 1))) :
    A.localHomPoly d P i z η = 0 := by
  unfold localHomPoly
  by_cases hz : z ∈ A.box i
  · simp [hz, A.homSymbol_of_lt hρ hkd hP]
  · simp [hz]

lemma localHomPoly_mulOnVanishing [SecondCountableTopology X] (hρ : IsSmoothBoundaryDefFun ρ)
    (f : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯) {i : Fin A.card}
    {z η : EuclideanSpace ℝ (Fin (n + 1))} (hz : z ∈ A.box i) :
    A.localHomPoly 0 (mulOnVanishing ρ f) i z η = f ((A.extChart i).symm z) := by
  unfold localHomPoly
  simp [hz, A.homSymbol_mulOnVanishing hρ]

lemma localHomPoly_bVectorFieldOnVanishing [SecondCountableTopology X]
    (hρ : IsSmoothBoundaryDefFun ρ)
    (V : Derivation ℂ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯
      C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯)
    (hV : IsBVectorField ρ V) {i : Fin A.card}
    {z η : EuclideanSpace ℝ (Fin (n + 1))} (hz : z ∈ A.box i) :
    A.localHomPoly 1 (bVectorFieldOnVanishing ρ V hV) i z η =
      Complex.I * ∑ a : Fin (n + 1),
        A.bCoeff V hV i a ((A.extChart i).symm z) * (η a : ℂ) := by
  unfold localHomPoly
  simp only [hz, ↓reduceDIte, pow_one, A.homSymbol_bVectorFieldOnVanishing hρ V hV]
  set x := (A.extChart i).symm z
  set ξ : EuclideanSpace ℝ (Fin (n + 1)) :=
    WithLp.toLp 2 (A.cotFrameMat i x *ᵥ (η : Fin (n + 1) → ℝ))
  set s : ℝ := 1 + ‖ξ‖
  have hs_pos : 0 < s := by positivity
  have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
  rw [A.bVectorFieldSymbol_apply_of_mem hV (by simpa using A.mem_chartOpen_symm hz)]
  simp only [mkOrtho_base, bCotCoord_mkOrtho]
  have hbc : ∀ a : Fin (n + 1),
      ((A.cotFrameMat i x)⁻¹ *ᵥ
        ((s⁻¹ • ξ : EuclideanSpace ℝ (Fin (n + 1))) : Fin (n + 1) → ℝ)) a =
        s⁻¹ * η a := fun a ↦ by
    have h1 : ((s⁻¹ • ξ : EuclideanSpace ℝ (Fin (n + 1))) : Fin (n + 1) → ℝ) =
        s⁻¹ • (A.cotFrameMat i x *ᵥ (η : Fin (n + 1) → ℝ)) := rfl
    rw [h1, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _
        (isUnit_iff_ne_zero.mpr (A.cotFrameMat_det_ne_zero (A.mem_chartOpen_symm hz))),
      Matrix.one_mulVec]
  rw [mul_left_comm, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  change (s : ℂ) * (A.bCoeff V hV i a x *
      (((A.cotFrameMat i x)⁻¹ *ᵥ
        ((s⁻¹ • ξ : EuclideanSpace ℝ (Fin (n + 1))) : Fin (n + 1) → ℝ)) a : ℂ)) = _
  rw [hbc a, Complex.ofReal_mul, Complex.ofReal_inv]
  field_simp [hs_ne]
  ring

lemma localHomPoly_add [SecondCountableTopology X] (hρ : IsSmoothBoundaryDefFun ρ) {d : ℕ}
    {P Q : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    (hP : P ∈ bDiffOpSubmodule ρ d) (hQ : Q ∈ bDiffOpSubmodule ρ d)
    (i : Fin A.card) (z η : EuclideanSpace ℝ (Fin (n + 1))) :
    A.localHomPoly d (P + Q) i z η = A.localHomPoly d P i z η + A.localHomPoly d Q i z η := by
  unfold localHomPoly
  by_cases hz : z ∈ A.box i
  · simp only [hz, ↓reduceDIte, A.homSymbol_add hρ hP hQ, ContMDiffMap.coe_add, Pi.add_apply]
    ring
  · simp [hz]

lemma localHomPoly_smul_op [SecondCountableTopology X] (hρ : IsSmoothBoundaryDefFun ρ) {d : ℕ}
    (c : ℂ) {P : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    (hP : P ∈ bDiffOpSubmodule ρ d)
    (i : Fin A.card) (z η : EuclideanSpace ℝ (Fin (n + 1))) :
    A.localHomPoly d (c • P) i z η = c * A.localHomPoly d P i z η := by
  unfold localHomPoly
  by_cases hz : z ∈ A.box i
  · simp only [hz, ↓reduceDIte, A.homSymbol_smul hρ c hP, ContMDiffMap.complex_smul_apply]
    ring
  · simp [hz]

lemma localHomPoly_sub [SecondCountableTopology X] (hρ : IsSmoothBoundaryDefFun ρ) {d : ℕ}
    {P Q : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    (hP : P ∈ bDiffOpSubmodule ρ d) (hQ : Q ∈ bDiffOpSubmodule ρ d)
    (i : Fin A.card) (z η : EuclideanSpace ℝ (Fin (n + 1))) :
    A.localHomPoly d (P - Q) i z η = A.localHomPoly d P i z η - A.localHomPoly d Q i z η := by
  rw [sub_eq_add_neg, A.localHomPoly_add hρ hP (Submodule.neg_mem _ hQ),
    ← neg_one_smul ℂ Q, A.localHomPoly_smul_op hρ (-1 : ℂ) hQ]
  ring

lemma localHomPoly_sum [SecondCountableTopology X] (hρ : IsSmoothBoundaryDefFun ρ)
    {ι : Type*} (s : Finset ι) {d : ℕ}
    (f : ι → (vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ))
    (hf : ∀ j ∈ s, f j ∈ bDiffOpSubmodule ρ d)
    (i : Fin A.card) (z η : EuclideanSpace ℝ (Fin (n + 1))) :
    A.localHomPoly d (∑ j ∈ s, f j) i z η = ∑ j ∈ s, A.localHomPoly d (f j) i z η := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [A.localHomPoly_zero hρ]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, A.localHomPoly_add hρ (hf a (Finset.mem_insert_self a t))
      (Submodule.sum_mem _ fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj), Finset.sum_insert ha]

lemma localHomPoly_comp [SecondCountableTopology X] (hρ : IsSmoothBoundaryDefFun ρ) {k l : ℕ}
    {P Q : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    (hP : P ∈ bDiffOpSubmodule ρ k) (hQ : Q ∈ bDiffOpSubmodule ρ l)
    (i : Fin A.card) (z η : EuclideanSpace ℝ (Fin (n + 1))) :
    A.localHomPoly (k + l) (P.comp Q) i z η =
      A.localHomPoly k P i z η * A.localHomPoly l Q i z η := by
  unfold localHomPoly
  by_cases hz : z ∈ A.box i
  · simp only [hz, ↓reduceDIte, A.homSymbol_comp hρ hP hQ, ContMDiffMap.coe_mul, Pi.mul_apply,
      pow_add]
    ring
  · simp [hz]

lemma localHomPoly_opFormalAdjoint [SecondCountableTopology X] (hρ : IsSmoothBoundaryDefFun ρ)
    {d : ℕ} {P : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    (hP : P ∈ bDiffOpSubmodule ρ d)
    (i : Fin A.card) (z η : EuclideanSpace ℝ (Fin (n + 1))) :
    A.localHomPoly d (A.opFormalAdjoint P) i z η =
      starRingEnd ℂ (A.localHomPoly d P i z η) := by
  unfold localHomPoly
  by_cases hz : z ∈ A.box i
  · simp only [hz, ↓reduceDIte, A.homSymbol_opFormalAdjoint hρ hP, conjPhase_apply, map_mul,
      map_pow, Complex.conj_ofReal]
  · simp [hz]

/-- Smoothness of `localHomPoly d P i` on `A.box i ×ˢ Set.univ`. -/
theorem localHomPoly_contDiffOn [SecondCountableTopology X] (hρ : IsSmoothBoundaryDefFun ρ)
    {d : ℕ} {P : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    (hP : P ∈ bDiffOpSubmodule ρ d) (i : Fin A.card) :
    ContDiffOn ℝ ∞
      (fun p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) ↦
        A.localHomPoly d P i p.1 p.2)
      (A.box i ×ˢ Set.univ) := by
  have hall :
      ∀ {k : ℕ} {Q : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ},
      Q ∈ bDiffOpSubmodule ρ k →
        Q ∈ bDiffOpSubmodule ρ k ∧
          ContDiffOn ℝ ∞
            (fun p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) ↦
              A.localHomPoly k Q i p.1 p.2)
            (A.box i ×ˢ Set.univ) := by
    refine bDiffOpSubmodule_rec
      (fun k Q ↦ Q ∈ bDiffOpSubmodule ρ k ∧
        ContDiffOn ℝ ∞
          (fun p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) ↦
            A.localHomPoly k Q i p.1 p.2)
          (A.box i ×ˢ Set.univ))
      (fun k ↦ ⟨Submodule.zero_mem _, by
        refine contDiffOn_const.congr fun p _ ↦ A.localHomPoly_zero hρ k i p.1 p.2⟩)
      (fun k Q₁ Q₂ h₁ h₂ ↦ ⟨Submodule.add_mem _ h₁.1 h₂.1,
        (h₁.2.add h₂.2).congr fun p _ ↦ A.localHomPoly_add hρ h₁.1 h₂.1 i p.1 p.2⟩)
      (fun k c Q h₁ ↦ ⟨Submodule.smul_mem _ c h₁.1,
        (contDiffOn_const.mul h₁.2).congr fun p _ ↦
          A.localHomPoly_smul_op hρ c h₁.1 i p.1 p.2⟩)
      (fun f ↦ ⟨mulOnVanishing_mem_bDiffOpSubmodule ρ f, by
        have hf : ContDiffOn ℝ ∞ (fun z ↦ f ((A.extChart i).symm z)) (A.box i) :=
          (f.contMDiff.comp_contMDiffOn
            ((contMDiffOn_extChartAt_symm (A.center i)).mono
              (A.box_subset_target i))).contDiffOn
        exact (hf.comp (contDiffOn_fst (s := A.box i ×ˢ Set.univ)) fun p hp ↦ hp.1).congr
          fun p (hp : p ∈ A.box i ×ˢ Set.univ) ↦ A.localHomPoly_mulOnVanishing hρ f hp.1⟩)
      (fun k Q hQ _ ↦ ⟨bDiffOpSubmodule_mono ρ (Nat.le_succ k) hQ,
        contDiffOn_const.congr fun p _ ↦
          A.localHomPoly_of_lt hρ (Nat.lt_succ_self k) hQ i p.1 p.2⟩)
      (fun k V hV Q hQ hQ_cd ↦ ?_)
    have hVmem := bVectorFieldOnVanishing_mem_bDiffOpSubmodule ρ V hV
    have hcomp_mem :
        (bVectorFieldOnVanishing ρ V hV).comp Q ∈ bDiffOpSubmodule ρ (k + 1) := by
      have hm := comp_mem_bDiffOpSubmodule ρ hVmem hQ
      simpa [Nat.add_comm] using hm
    refine ⟨hcomp_mem, ?_⟩
    have hV_cd : ContDiffOn ℝ ∞
        (fun p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) ↦
          Complex.I * ∑ a : Fin (n + 1),
            A.bCoeff V hV i a ((A.extChart i).symm p.1) * (p.2 a : ℂ))
        (A.box i ×ˢ Set.univ) := by
      refine contDiffOn_const.mul (ContDiffOn.sum fun a _ ↦ ?_)
      have hc : ContDiffOn ℝ ∞
          (fun z ↦ A.bCoeff V hV i a ((A.extChart i).symm z)) (A.box i) :=
        ((A.bCoeff V hV i a).contMDiff.comp_contMDiffOn
          ((contMDiffOn_extChartAt_symm (A.center i)).mono
            (A.box_subset_target i))).contDiffOn
      have hη : ContDiffOn ℝ ∞
          (fun p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) ↦
            (p.2 a : ℂ)) (A.box i ×ˢ Set.univ) :=
        (Complex.ofRealCLM.contDiff.comp
          ((EuclideanSpace.proj (𝕜 := ℝ) a).contDiff.comp contDiff_snd)).contDiffOn
      exact (hc.comp (contDiffOn_fst (s := A.box i ×ˢ Set.univ)) fun p hp ↦ hp.1).mul hη
    refine (hV_cd.mul hQ_cd.2).congr fun p (hp : p ∈ A.box i ×ˢ Set.univ) ↦ ?_
    have h1 := A.localHomPoly_comp hρ hVmem hQ i p.1 p.2
    rw [A.localHomPoly_bVectorFieldOnVanishing hρ V hV hp.1] at h1
    simpa [Nat.add_comm] using h1
  exact (hall hP).2

end LocalHomPolyAlgebra

end LocalHomPoly

end AdaptedAtlas

end SemiclassicalAnalysis

end Microlocal
