/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.IsometryEquiv
public import TauCeti.AlgebraicTopology.FundamentalGroup.VanKampen.Basic
public import TauCeti.LinearAlgebra.BilinearForm.Prod

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Algebra.Module.Torsion.Free
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Data.Int.Cast.Field
import Mathlib.Data.Matrix.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Quotient.Prod

/-!
# Morse Handle Chain Complexes, Van Kampen Pushouts, and Gay–Kirby Triple-Lagrangian Forms

Foundations for Gay–Kirby trisections under standard Lean axioms: (1) `MorseHandleChainComplex`,
`euler_poincare`, `weak_morse_inequalities`, and trisection Euler identities via
`IsTrisectionProfile`; (2) Van Kampen quotient presentations of $\pi_1$ with the `TriodSpace`
witness; (3) `stdSymplecticForm`, `IsIntegralLagrangian`, `IsSaturatedSubmodule`,
`GayKirbyLagrangianTriple`, `wallForm`, `wallFormTorsFree_nondegenerate`, `mem_wallRadicalℚ_iff`,
`tripleForm`, `wallTripleMaslov_intersectionForm_iso`, symmetries, and
$S^4, \mathbb{CP}^2, S^2 \times S^2$.
-/
public section
noncomputable section
open CategoryTheory Matrix Module Set Topology
open scoped BigOperators
namespace PaperLib.LowDimTopology.PachnerWuTrisection

/-! ### Part 1: Cerf–Morse Handlebody Chain Complex and Trisection Euler Identities -/
section MorseHandleChain
/-- Cellular handle chain complex of a four-manifold handle decomposition: free abelian groups
$\mathbb{Z}^{c_k}$ ($0 \le k \le 4$) with boundary maps $d_k \circ d_{k+1} = 0$. -/
@[ext] structure MorseHandleChainComplex where
  /-- Number of $0$-handles. -/ c₀ : ℕ
  /-- Number of $1$-handles. -/ c₁ : ℕ
  /-- Number of $2$-handles. -/ c₂ : ℕ
  /-- Number of $3$-handles. -/ c₃ : ℕ
  /-- Number of $4$-handles. -/ c₄ : ℕ
  /-- Boundary map $\partial_1 : C_1 \to C_0$. -/ d₁ : (Fin c₁ → ℤ) →ₗ[ℤ] (Fin c₀ → ℤ)
  /-- Boundary map $\partial_2 : C_2 \to C_1$. -/ d₂ : (Fin c₂ → ℤ) →ₗ[ℤ] (Fin c₁ → ℤ)
  /-- Boundary map $\partial_3 : C_3 \to C_2$. -/ d₃ : (Fin c₃ → ℤ) →ₗ[ℤ] (Fin c₂ → ℤ)
  /-- Boundary map $\partial_4 : C_4 \to C_3$. -/ d₄ : (Fin c₄ → ℤ) →ₗ[ℤ] (Fin c₃ → ℤ)
  /-- Chain complex identity $\partial_1 \circ \partial_2 = 0$. -/ d₁_comp_d₂ : d₁.comp d₂ = 0
  /-- Chain complex identity $\partial_2 \circ \partial_3 = 0$. -/ d₂_comp_d₃ : d₂.comp d₃ = 0
  /-- Chain complex identity $\partial_3 \circ \partial_4 = 0$. -/ d₃_comp_d₄ : d₃.comp d₄ = 0

namespace MorseHandleChainComplex
/-- Alternating handle-count Euler characteristic $c_0 - c_1 + c_2 - c_3 + c_4$. -/
def eulerChar (C : MorseHandleChainComplex) : ℤ := (C.c₀ : ℤ) - C.c₁ + C.c₂ - C.c₃ + C.c₄
@[grind =] theorem eulerChar_def (C : MorseHandleChainComplex) :
    C.eulerChar = (C.c₀ : ℤ) - C.c₁ + C.c₂ - C.c₃ + C.c₄ := by unfold eulerChar; rfl
/-- Handle-count profile $(1, k_1, g - k_2, k_3, 1)$ of a $(g; k_1, k_2, k_3)$-trisection. -/
def IsTrisectionProfile (C : MorseHandleChainComplex) (g k₁ k₂ k₃ : ℕ) : Prop :=
  C.c₀ = 1 ∧ C.c₁ = k₁ ∧ C.c₂ = g - k₂ ∧ C.c₃ = k₃ ∧ C.c₄ = 1
private def ratMap {n m : ℕ} (f : (Fin n → ℤ) →ₗ[ℤ] (Fin m → ℤ)) : (Fin n → ℚ) →ₗ[ℚ] (Fin m → ℚ) :=
  Matrix.toLin' ((LinearMap.toMatrix' f).map (Int.castRingHom ℚ))
private theorem ratMap_comp_eq_zero {k m n : ℕ} {f : (Fin m → ℤ) →ₗ[ℤ] (Fin k → ℤ)}
    {g : (Fin n → ℤ) →ₗ[ℤ] (Fin m → ℤ)} (h : f.comp g = 0) : (ratMap f).comp (ratMap g) = 0 := by
  rw [ratMap, ratMap, ← Matrix.toLin'_mul, ← Matrix.map_mul, ← LinearMap.toMatrix'_comp, h]; simp
/-- Rationalized boundary map $\partial_1 \otimes \mathbb{Q}$. -/
def d₁ℚ (C : MorseHandleChainComplex) : (Fin C.c₁ → ℚ) →ₗ[ℚ] (Fin C.c₀ → ℚ) := ratMap C.d₁
/-- Second rationalized boundary map. -/
def d₂ℚ (C : MorseHandleChainComplex) : (Fin C.c₂ → ℚ) →ₗ[ℚ] (Fin C.c₁ → ℚ) := ratMap C.d₂
/-- Third rationalized boundary map. -/
def d₃ℚ (C : MorseHandleChainComplex) : (Fin C.c₃ → ℚ) →ₗ[ℚ] (Fin C.c₂ → ℚ) := ratMap C.d₃
/-- Fourth rationalized boundary map. -/
def d₄ℚ (C : MorseHandleChainComplex) : (Fin C.c₄ → ℚ) →ₗ[ℚ] (Fin C.c₃ → ℚ) := ratMap C.d₄
/-- Rational chain identity $d_{1,\mathbb{Q}} \circ d_{2,\mathbb{Q}} = 0$. -/
theorem d₁ℚ_comp_d₂ℚ (C : MorseHandleChainComplex) :
    C.d₁ℚ.comp C.d₂ℚ = 0 := ratMap_comp_eq_zero C.d₁_comp_d₂
/-- Rational chain identity $d_{2,\mathbb{Q}} \circ d_{3,\mathbb{Q}} = 0$. -/
theorem d₂ℚ_comp_d₃ℚ (C : MorseHandleChainComplex) :
    C.d₂ℚ.comp C.d₃ℚ = 0 := ratMap_comp_eq_zero C.d₂_comp_d₃
/-- Rational chain identity $d_{3,\mathbb{Q}} \circ d_{4,\mathbb{Q}} = 0$. -/
theorem d₃ℚ_comp_d₄ℚ (C : MorseHandleChainComplex) :
    C.d₃ℚ.comp C.d₄ℚ = 0 := ratMap_comp_eq_zero C.d₃_comp_d₄
/-- Zeroth rational homology group $H_0(C; \mathbb{Q})$. -/
abbrev H₀ℚ (C : MorseHandleChainComplex) := (Fin C.c₀ → ℚ) ⧸ LinearMap.range C.d₁ℚ
/-- First rational homology group $H_1(C; \mathbb{Q})$. -/
abbrev H₁ℚ (C : MorseHandleChainComplex) :=
  LinearMap.ker C.d₁ℚ ⧸ (LinearMap.range C.d₂ℚ).comap (LinearMap.ker C.d₁ℚ).subtype
/-- Second rational homology group $H_2(C; \mathbb{Q})$. -/
abbrev H₂ℚ (C : MorseHandleChainComplex) :=
  LinearMap.ker C.d₂ℚ ⧸ (LinearMap.range C.d₃ℚ).comap (LinearMap.ker C.d₂ℚ).subtype
/-- Third rational homology group $H_3(C; \mathbb{Q})$. -/
abbrev H₃ℚ (C : MorseHandleChainComplex) :=
  LinearMap.ker C.d₃ℚ ⧸ (LinearMap.range C.d₄ℚ).comap (LinearMap.ker C.d₃ℚ).subtype
/-- Fourth rational homology group $H_4(C; \mathbb{Q})$. -/
abbrev H₄ℚ (C : MorseHandleChainComplex) := LinearMap.ker C.d₄ℚ
/-- Zeroth rational Betti number $b_0$. -/
def betti₀ (C : MorseHandleChainComplex) : ℕ := finrank ℚ C.H₀ℚ
/-- First rational Betti number $b_1$. -/
def betti₁ (C : MorseHandleChainComplex) : ℕ := finrank ℚ C.H₁ℚ
/-- Second rational Betti number $b_2$. -/
def betti₂ (C : MorseHandleChainComplex) : ℕ := finrank ℚ C.H₂ℚ
/-- Third rational Betti number $b_3$. -/
def betti₃ (C : MorseHandleChainComplex) : ℕ := finrank ℚ C.H₃ℚ
/-- Fourth rational Betti number $b_4$. -/
def betti₄ (C : MorseHandleChainComplex) : ℕ := finrank ℚ C.H₄ℚ
private theorem finrank_quot_ker_range {a b c : ℕ} {f : (Fin b → ℚ) →ₗ[ℚ] (Fin a → ℚ)}
    {g : (Fin c → ℚ) →ₗ[ℚ] (Fin b → ℚ)} (hfg : f.comp g = 0) :
    finrank ℚ (LinearMap.ker f ⧸ (LinearMap.range g).comap (LinearMap.ker f).subtype) +
      finrank ℚ (LinearMap.range g) = finrank ℚ (LinearMap.ker f) := by
  have hle : LinearMap.range g ≤ LinearMap.ker f := fun _ ⟨x, hx⟩ ↦ hx ▸ LinearMap.congr_fun hfg x
  rw [← (Submodule.comapSubtypeEquivOfLe hle).finrank_eq]
  exact Submodule.finrank_quotient_add_finrank _
private theorem finrank_range_add_ker {m n : ℕ} (f : (Fin m → ℚ) →ₗ[ℚ] (Fin n → ℚ)) :
    finrank ℚ (LinearMap.range f) + finrank ℚ (LinearMap.ker f) = m := by
  simpa [finrank_fin_fun] using LinearMap.finrank_range_add_finrank_ker f
private theorem rank_nullity_eqs (C : MorseHandleChainComplex) :
    C.betti₀ + finrank ℚ C.d₁ℚ.range = C.c₀ ∧
    C.betti₁ + finrank ℚ C.d₂ℚ.range = finrank ℚ C.d₁ℚ.ker ∧
    C.betti₂ + finrank ℚ C.d₃ℚ.range = finrank ℚ C.d₂ℚ.ker ∧
    C.betti₃ + finrank ℚ C.d₄ℚ.range = finrank ℚ C.d₃ℚ.ker ∧
    finrank ℚ C.d₁ℚ.range + finrank ℚ C.d₁ℚ.ker = C.c₁ ∧
    finrank ℚ C.d₂ℚ.range + finrank ℚ C.d₂ℚ.ker = C.c₂ ∧
    finrank ℚ C.d₃ℚ.range + finrank ℚ C.d₃ℚ.ker = C.c₃ ∧ finrank ℚ C.d₄ℚ.range + C.betti₄ = C.c₄ :=
  ⟨by simpa [betti₀, finrank_fin_fun] using Submodule.finrank_quotient_add_finrank C.d₁ℚ.range,
   finrank_quot_ker_range C.d₁ℚ_comp_d₂ℚ, finrank_quot_ker_range C.d₂ℚ_comp_d₃ℚ,
   finrank_quot_ker_range C.d₃ℚ_comp_d₄ℚ, finrank_range_add_ker C.d₁ℚ,
   finrank_range_add_ker C.d₂ℚ, finrank_range_add_ker C.d₃ℚ, finrank_range_add_ker C.d₄ℚ⟩
/-- **Euler–Poincaré identity**: alternating sum of handle counts equals Betti alternating sum. -/
theorem euler_poincare (C : MorseHandleChainComplex) :
    C.eulerChar = (C.betti₀ : ℤ) - C.betti₁ + C.betti₂ - C.betti₃ + C.betti₄ := by
  rcases C.rank_nullity_eqs with ⟨_, _, _, _, _, _, _, _⟩; rw [eulerChar_def]; omega
/-- **Weak Morse inequalities**: $b_k \le c_k$ for all $0 \le k \le 4$. -/
theorem weak_morse_inequalities (C : MorseHandleChainComplex) :
    C.betti₀ ≤ C.c₀ ∧ C.betti₁ ≤ C.c₁ ∧ C.betti₂ ≤ C.c₂ ∧ C.betti₃ ≤ C.c₃ ∧ C.betti₄ ≤ C.c₄ := by
  rcases C.rank_nullity_eqs with ⟨_, _, _, _, _, _, _, _⟩; omega
end MorseHandleChainComplex
/-- Zero-differential Morse handle complex with trisection counts $(1, k_1, g - k_2, k_3, 1)$. -/
def trisectionZeroComplex (g k₁ k₂ k₃ : ℕ) : MorseHandleChainComplex :=
  ⟨1, k₁, g - k₂, k₃, 1, 0, 0, 0, 0, by simp, by simp, by simp⟩
/-- `trisectionZeroComplex g k₁ k₂ k₃` realizes the $(g; k_1, k_2, k_3)$ trisection profile. -/
theorem trisectionZeroComplex_isTrisectionProfile (g k₁ k₂ k₃ : ℕ) :
    (trisectionZeroComplex g k₁ k₂ k₃).IsTrisectionProfile g k₁ k₂ k₃ := ⟨rfl, rfl, rfl, rfl, rfl⟩
/-- Morse handle complex with counts $(1, 1, 1, 0, 1)$ and boundary $\partial_2 = \mathrm{id}$. -/
def cancellingPairMorseComplex : MorseHandleChainComplex :=
  ⟨1, 1, 1, 0, 1, 0, LinearMap.id, 0, 0, by simp, by simp, by simp⟩
/-- Non-vacuity witness for `MorseHandleChainComplex`: rational Betti numbers $(1, 0, 0, 0, 1)$,
strict weak Morse inequalities $b_1 < c_1$ and $b_2 < c_2$, and Euler characteristic $2$. -/
private theorem cancellingPairMorseComplex_witness :
    cancellingPairMorseComplex.betti₀ = 1 ∧ cancellingPairMorseComplex.betti₁ = 0 ∧
      cancellingPairMorseComplex.betti₂ = 0 ∧ cancellingPairMorseComplex.betti₃ = 0 ∧
      cancellingPairMorseComplex.betti₄ = 1 ∧ cancellingPairMorseComplex.eulerChar = 2 := by
  have hr := cancellingPairMorseComplex.rank_nullity_eqs
  have h0 {m n : ℕ} : Matrix.toLin' ((LinearMap.toMatrix' (0 : (Fin n → ℤ) →ₗ[ℤ] (Fin m → ℤ))).map
      (Int.castRingHom ℚ)) = 0 := by simp
  have hfr0 {m n : ℕ} {f : (Fin n → ℚ) →ₗ[ℚ] (Fin m → ℚ)} (hf : f = 0) :
      finrank ℚ f.range = 0 ∧ finrank ℚ f.ker = n := by
    subst hf; exact ⟨by rw [LinearMap.range_zero]; exact finrank_bot ℚ _,
      by rw [LinearMap.ker_zero]; simp [finrank_top]⟩
  have h1 := hfr0 (show cancellingPairMorseComplex.d₁ℚ = 0 from h0)
  have h3 := hfr0 (show cancellingPairMorseComplex.d₃ℚ = 0 from h0)
  have h4 := hfr0 (show cancellingPairMorseComplex.d₄ℚ = 0 from h0)
  have h2k : finrank ℚ cancellingPairMorseComplex.d₂ℚ.ker = 0 := by
    have hk : cancellingPairMorseComplex.d₂ℚ.ker = ⊥ := LinearMap.ker_eq_bot'.mpr fun x hx ↦ by
      have hid : ∀ y : Fin 1 → ℚ, cancellingPairMorseComplex.d₂ℚ y = y := fun y ↦ by
        change Matrix.toLin'
          ((LinearMap.toMatrix' (LinearMap.id : (Fin 1 → ℤ) →ₗ[ℤ] _)).map _) y = y
        rw [LinearMap.toMatrix'_id, Matrix.map_one (Int.castRingHom ℚ) (map_zero _) (map_one _),
          Matrix.toLin'_one]; rfl
      exact (hid x).symm.trans hx
    rw [hk]; exact finrank_bot ℚ _
  have hc : cancellingPairMorseComplex.c₀ = 1 ∧ cancellingPairMorseComplex.c₁ = 1 ∧
      cancellingPairMorseComplex.c₂ = 1 ∧ cancellingPairMorseComplex.c₃ = 0 ∧
      cancellingPairMorseComplex.c₄ = 1 := ⟨rfl, rfl, rfl, rfl, rfl⟩
  exact ⟨by omega, by omega, by omega, by omega, by omega,
    by rw [MorseHandleChainComplex.eulerChar_def]; rfl⟩
/-- **Balanced trisection Euler identity**: for any Morse handle complex with balanced
$(g; k, k, k)$-profile ($k \le g$), handle and Betti Euler characteristics equal $2 + g - 3k$. -/
theorem trisectionEuler_chiEqTwoAddGSubThreeK (C : MorseHandleChainComplex) {g k : ℕ}
    (hP : C.IsTrisectionProfile g k k k) (hk : k ≤ g) :
    C.eulerChar = 2 + (g : ℤ) - 3 * (k : ℤ) ∧
      (C.betti₀ : ℤ) - C.betti₁ + C.betti₂ - C.betti₃ + C.betti₄ = 2 + (g : ℤ) - 3 * (k : ℤ) := by
  rcases hP with ⟨h0, h1, h2, h3, h4⟩
  have hχ : C.eulerChar = 2 + (g : ℤ) - 3 * (k : ℤ) := by
    rw [MorseHandleChainComplex.eulerChar_def, h0, h1, h2, h3, h4]; omega
  exact ⟨hχ, C.euler_poincare.symm.trans hχ⟩
/-- **General trisection Euler identity** via handle counts, Mayer–Vietoris, and Betti sum. -/
theorem trisectionEuler_general (C : MorseHandleChainComplex) {g k₁ k₂ k₃ : ℕ}
    (hP : C.IsTrisectionProfile g k₁ k₂ k₃) (hk₂ : k₂ ≤ g) :
    C.eulerChar = 2 + (g : ℤ) - k₁ - k₂ - k₃ ∧
      C.eulerChar = (1 - (k₁ : ℤ)) + (1 - k₂) + (1 - k₃) - 3 * (1 - (g : ℤ)) + (2 - 2 * (g : ℤ)) ∧
      (C.betti₀ : ℤ) - C.betti₁ + C.betti₂ - C.betti₃ + C.betti₄ = 2 + (g : ℤ) - k₁ - k₂ - k₃ := by
  rcases hP with ⟨h0, h1, h2, h3, h4⟩
  have hχ : C.eulerChar = 2 + (g : ℤ) - k₁ - k₂ - k₃ := by
    rw [MorseHandleChainComplex.eulerChar_def, h0, h1, h2, h3, h4]; omega
  exact ⟨hχ, by rw [hχ]; ring, C.euler_poincare.symm.trans hχ⟩
/-- **Balanced stabilization invariance**: profiles $(g+3; k+1, k+1, k+1)$ and $(g; k, k, k)$
have the same Euler characteristic. -/
theorem trisectionEuler_balanced_stabilize (C C' : MorseHandleChainComplex) {g k : ℕ}
    (hP : C.IsTrisectionProfile g k k k)
    (hP' : C'.IsTrisectionProfile (g + 3) (k + 1) (k + 1) (k + 1)) (hk : k ≤ g) :
    C'.eulerChar = C.eulerChar := by
  rw [(trisectionEuler_chiEqTwoAddGSubThreeK C' hP' (by omega)).1,
    (trisectionEuler_chiEqTwoAddGSubThreeK C hP hk).1]; push_cast; ring
/-- **Connected-sum additivity**: $\chi(X \# Y) = \chi(X) + \chi(Y) - 2$ for trisections. -/
theorem trisectionEuler_connectedSum (C₁ C₂ C₁₂ : MorseHandleChainComplex)
    {g₁ k₁ k₂ k₃ g₂ k₁' k₂' k₃' : ℕ} (hP₁ : C₁.IsTrisectionProfile g₁ k₁ k₂ k₃)
    (hP₂ : C₂.IsTrisectionProfile g₂ k₁' k₂' k₃')
    (hP₁₂ : C₁₂.IsTrisectionProfile (g₁ + g₂) (k₁ + k₁') (k₂ + k₂') (k₃ + k₃'))
    (hk₂ : k₂ ≤ g₁) (hk₂' : k₂' ≤ g₂) : C₁₂.eulerChar = C₁.eulerChar + C₂.eulerChar - 2 := by
  rw [(trisectionEuler_general C₁₂ hP₁₂ (by omega)).1, (trisectionEuler_general C₁ hP₁ hk₂).1,
    (trisectionEuler_general C₂ hP₂ hk₂').1]; push_cast; ring
end MorseHandleChain

/-! ### Part 2: Van Kampen Central Pushout Presentation of $\pi_1(X)$ -/
section TrisectionVanKampen
universe u
private theorem pairwise_inter_isPathConnected {X : Type u} [TopologicalSpace X]
    {U : Fin 3 → Set X} {C : Set X} (hUp : ∀ i, IsPathConnected (U i)) (hC : IsPathConnected C)
    (hCU : ∀ i, C ⊆ U i) (hUC : Pairwise fun i j ↦ U i ∩ U j ⊆ C) (i j : Fin 3) :
    IsPathConnected (U i ∩ U j) :=
  if hij : i = j then by subst hij; simpa only [Set.inter_self] using hUp i
  else (Set.Subset.antisymm (hUC hij) (Set.subset_inter (hCU i) (hCU j))).symm ▸ hC
/-- **Quotient presentation of $\pi_1(X)$** when each $\pi_1(C, x) \to \pi_1(U_i, x)$ is
surjective. -/
def trisectionFundamentalGroupQuotientEquiv {X : Type u} [TopologicalSpace X]
    {U : Fin 3 → Set X} {C : Set X} {x : X}
    (hU : ∀ y, ∃ i, U i ∈ 𝓝 y) (hUp : ∀ i, IsPathConnected (U i))
    (hC : IsPathConnected C) (hCU : ∀ i, C ⊆ U i)
    (hUC : Pairwise fun i j ↦ U i ∩ U j ⊆ C) (hx : x ∈ C)
    (hsurj : ∀ i : Fin 3,
      Function.Surjective (FundamentalGroup.map (ContinuousMap.inclusion (hCU i)) ⟨x, hx⟩)) :
    (FundamentalGroup C ⟨x, hx⟩ ⧸
      Subgroup.normalClosure (⋃ i : Fin 3,
        ((FundamentalGroup.map (ContinuousMap.inclusion (hCU i)) ⟨x, hx⟩).ker :
          Set (FundamentalGroup C ⟨x, hx⟩)))) ≃* FundamentalGroup X x :=
  let ι (i : Fin 3) := FundamentalGroup.map (ContinuousMap.inclusion (hCU i)) ⟨x, hx⟩
  let φ := FundamentalGroup.map (ContinuousMap.subtypeVal C) ⟨x, hx⟩
  let N := Subgroup.normalClosure (⋃ i : Fin 3, ((ι i).ker : Set _))
  have : N.Normal := Subgroup.normalClosure_normal
  have hcomp (i : Fin 3) (g) :
      FundamentalGroup.map (ContinuousMap.subtypeVal (U i)) ⟨x, hCU i hx⟩ (ι i g) = φ g :=
    (DFunLike.congr_fun (FundamentalGroup.map_comp _ _ ⟨x, hx⟩) g).symm
  let hn_le : N ≤ φ.ker := Subgroup.normalClosure_le_normal fun g ⟨_, ⟨i, rfl⟩, hgi⟩ ↦
    (MonoidHom.mem_ker (f := φ)).mpr
      ((hcomp i g).symm.trans (by rw [show ι i g = 1 from hgi]; exact map_one _))
  let toFun := QuotientGroup.lift N φ hn_le; let mkN := QuotientGroup.mk' N
  let hker_le : ∀ i, (ι i).ker ≤ mkN.ker := fun i g hg ↦
    (QuotientGroup.eq_one_iff g).mpr (Subgroup.subset_normalClosure (Set.mem_iUnion.mpr ⟨i, hg⟩))
  let f (i : Fin 3) : FundamentalGroup (U i) ⟨x, hCU i hx⟩ →* (FundamentalGroup C ⟨x, hx⟩ ⧸ N) :=
    (QuotientGroup.lift (ι i).ker mkN (hker_le i)).comp
      (QuotientGroup.quotientKerEquivOfSurjective (ι i) (hsurj i)).symm.toMonoidHom
  have hf_comp (i : Fin 3) : (f i).comp (ι i) = mkN := MonoidHom.ext fun g ↦
    congrArg (QuotientGroup.lift (ι i).ker mkN (hker_le i)) <|
      (QuotientGroup.quotientKerEquivOfSurjective (ι i) (hsurj i)).symm_apply_apply
        (QuotientGroup.mk g)
  let hf_eq : ∀ i j : Fin 3, (f i).comp (ι i) = (f j).comp (ι j) :=
    fun i j ↦ (hf_comp i).trans (hf_comp j).symm
  let invFun := TauCeti.vanKampenWideDesc hU hUp hC hCU hUC hx f hf_eq
  have hdesc := TauCeti.vanKampenWideDesc_map hU hUp hC hCU hUC hx f hf_eq
  { toFun := toFun, invFun := invFun, map_mul' := toFun.map_mul
    left_inv := fun q ↦ QuotientGroup.induction_on q fun g ↦
      ((congrArg invFun (hcomp 0 g).symm).trans (hdesc 0 (ι 0 g))).trans
        (DFunLike.congr_fun (hf_comp 0) g)
    right_inv := fun y ↦ DFunLike.congr_fun (TauCeti.vanKampenWide_hom_ext hU (fun i ↦ hCU i hx)
      (pairwise_inter_isPathConnected hUp hC hCU hUC) (f := toFun.comp invFun)
      (g := MonoidHom.id _) fun i ↦ MonoidHom.ext fun u ↦ by
        obtain ⟨g, rfl⟩ := hsurj i u
        exact ((congrArg toFun ((hdesc i (ι i g)).trans (DFunLike.congr_fun (hf_comp i) g))).trans
          (QuotientGroup.lift_mk' (N := N) (φ := φ) (HN := hn_le) g)).trans
          (hcomp i g).symm) y }
/-- If every sector $U_i$ has trivial $\pi_1$, then $\pi_1(X, x)$ is trivial (`Subsingleton`). -/
theorem trisection_fundamentalGroup_subsingleton_of_zero_sectors {X : Type u} [TopologicalSpace X]
    {U : Fin 3 → Set X} {C : Set X} {x : X} (hU : ∀ y, ∃ i, U i ∈ 𝓝 y)
    (hUp : ∀ i, IsPathConnected (U i)) (hC : IsPathConnected C) (hCU : ∀ i, C ⊆ U i)
    (hUC : Pairwise fun i j ↦ U i ∩ U j ⊆ C) (hx : x ∈ C)
    (htriv : ∀ i : Fin 3, Subsingleton (FundamentalGroup (U i) ⟨x, hCU i hx⟩)) :
    Subsingleton (FundamentalGroup X x) :=
  have hid : (MonoidHom.id (FundamentalGroup X x)) = 1 :=
    TauCeti.vanKampenWide_hom_ext hU (fun i ↦ hCU i hx)
      (pairwise_inter_isPathConnected hUp hC hCU hUC) fun i ↦ MonoidHom.ext fun u ↦ by
        rw [@Subsingleton.elim _ (htriv i) u 1]; simp
  ⟨fun a b ↦ (DFunLike.congr_fun hid a).trans (DFunLike.congr_fun hid b).symm⟩
/-- If every sector $U_i$ has trivial fundamental group, then $X$ is simply connected. -/
theorem trisection_simplyConnected_of_zero_sectors {X : Type u} [TopologicalSpace X]
    {U : Fin 3 → Set X} {C : Set X} {x : X} (hU : ∀ y, ∃ i, U i ∈ 𝓝 y)
    (hUp : ∀ i, IsPathConnected (U i)) (hC : IsPathConnected C) (hCU : ∀ i, C ⊆ U i)
    (hUC : Pairwise fun i j ↦ U i ∩ U j ⊆ C) (hx : x ∈ C)
    (htriv : ∀ i : Fin 3, Subsingleton (FundamentalGroup (U i) ⟨x, hCU i hx⟩)) :
    SimplyConnectedSpace X :=
  have _ := trisection_fundamentalGroup_subsingleton_of_zero_sectors hU hUp hC hCU hUC hx htriv
  have _ : PathConnectedSpace X := ⟨⟨x⟩, fun y z ↦
    let jx (w : X) : Joined x w :=
      let ⟨i, hi⟩ := hU w; ((hUp i).joinedIn x (hCU i hx) w (mem_of_mem_nhds hi)).joined
    (jx y).symm.trans (jx z)⟩
  TauCeti.simplyConnectedSpace_of_subsingleton_fundamentalGroup x
/-- Three-ray star (triod) subspace of $\mathbb{R}^3$, an infinite non-degenerate space carrying
a canonical open trisection cover by three star-shaped sectors over an open central star. -/
abbrev TriodSpace := { p : Fin 3 → ℝ // ∀ i j : Fin 3, i ≠ j → p i = 0 ∨ p j = 0 }
/-- Origin of the three-ray star `TriodSpace`. -/
def triodZero : TriodSpace := ⟨0, fun _ _ _ ↦ Or.inl rfl⟩
/-- Open star-shaped center $\{p \mid \forall i, |p_i| < 1\}$ of `TriodSpace`. -/
def triodCenter : Set TriodSpace := { p | ∀ i : Fin 3, |p.1 i| < 1 }
/-- Open $k$-th star-shaped sector $C \cup \{p \mid p_k \neq 0\}$ of `TriodSpace`. -/
def triodSector (k : Fin 3) : Set TriodSpace := triodCenter ∪ { p | p.1 k ≠ 0 }
/-- The origin lies in the open center of `TriodSpace`. -/
theorem triodZero_mem_triodCenter : triodZero ∈ triodCenter :=
  fun _ ↦ by change |(0 : ℝ)| < 1; norm_num
/-- The open center is contained in every sector of `TriodSpace`. -/
theorem triodCenter_subset_triodSector (k : Fin 3) :
    triodCenter ⊆ triodSector k := Set.subset_union_left
private def triodScale (t : ℝ) (p : TriodSpace) : TriodSpace :=
  ⟨fun i ↦ t * p.1 i, fun i j hij ↦ (p.2 i j hij).imp (by simp [·]) (by simp [·])⟩
private theorem triodStar_props {S : Set TriodSpace} (h0 : triodZero ∈ S)
    (hS : ∀ (t : unitInterval) (p : TriodSpace), p ∈ S → triodScale t p ∈ S) :
    IsPathConnected S ∧ Subsingleton (FundamentalGroup S ⟨triodZero, h0⟩) :=
  have hc : Continuous fun x : ℝ × TriodSpace ↦ triodScale x.1 x.2 := Continuous.subtype_mk
    (continuous_pi fun i ↦ continuous_fst.mul
      ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd))) _
  ⟨⟨triodZero, h0, fun p hp ↦ ⟨⟨⟨fun t ↦ triodScale t p,
      hc.comp (continuous_subtype_val.prodMk continuous_const)⟩,
    Subtype.ext <| funext fun _ ↦ by simp [triodScale, triodZero],
    Subtype.ext <| funext fun _ ↦ by simp [triodScale]⟩, fun t ↦ hS t p hp⟩⟩,
   TauCeti.subsingleton_fundamentalGroup_iff.mpr fun γ ↦ ⟨{
    toFun := fun x ↦ ⟨triodScale (1 - (x.1 : ℝ)) (γ x.2).1,
      hS ⟨1 - (x.1 : ℝ), sub_nonneg.mpr x.1.2.2, sub_le_self _ x.1.2.1⟩ _ (γ x.2).2⟩
    continuous_toFun := Continuous.subtype_mk (hc.comp
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).prodMk
        (continuous_subtype_val.comp (γ.continuous.comp continuous_snd)))) _
    map_zero_left := fun _ ↦ Subtype.ext <| Subtype.ext <| funext fun _ ↦ by simp [triodScale]
    map_one_left := fun _ ↦ Subtype.ext <| Subtype.ext <| funext fun _ ↦ by
      simp [triodScale, triodZero]
    prop' := fun _ _ ht ↦ ht.elim
      (fun h ↦ h ▸ Subtype.ext (Subtype.ext <| funext fun i ↦ by
        change (1 - _) * (γ 0).1.1 i = (γ 0).1.1 i; rw [γ.source]; simp [triodZero]))
      (fun h ↦ h ▸ Subtype.ext (Subtype.ext <| funext fun i ↦ by
        change (1 - _) * (γ 1).1.1 i = (γ 1).1.1 i; rw [γ.target]; simp [triodZero])) }⟩⟩
/-- Non-vacuity witness for Van Kampen trisections: `TriodSpace` is infinite, satisfies all
trisection cover hypotheses, realizes the $\pi_1$ quotient, and is simply connected. -/
private theorem triodSpace_vanKampen_witness :
    Infinite TriodSpace ∧ SimplyConnectedSpace TriodSpace ∧
      Nonempty ((FundamentalGroup triodCenter ⟨triodZero, triodZero_mem_triodCenter⟩ ⧸
        Subgroup.normalClosure (⋃ k : Fin 3,
          ((FundamentalGroup.map (ContinuousMap.inclusion (triodCenter_subset_triodSector k))
            ⟨triodZero, triodZero_mem_triodCenter⟩).ker :
            Set (FundamentalGroup triodCenter ⟨triodZero, triodZero_mem_triodCenter⟩)))) ≃*
        FundamentalGroup TriodSpace triodZero) := by
  have hInf : Infinite TriodSpace := Infinite.of_injective
    (fun r : ℝ ↦ (⟨fun i ↦ if i = 0 then r else 0, fun i j hij ↦ by
      by_cases hi : i = 0
      · exact Or.inr (ite_eq_right_iff.mpr fun hj ↦ absurd (hi.trans hj.symm) hij)
      · exact Or.inl (ite_eq_right_iff.mpr fun h ↦ absurd h hi)⟩ : TriodSpace))
    fun _ _ h ↦ by simpa using congrFun (congrArg Subtype.val h) 0
  have hSopen (k : Fin 3) : IsOpen (triodSector k) :=
    ((show triodCenter = ⋂ i : Fin 3, { p : TriodSpace | |p.1 i| < 1 } by ext; simp [triodCenter]) ▸
      isOpen_iInter_of_finite fun i ↦ isOpen_lt
        (continuous_abs.comp ((continuous_apply i).comp continuous_subtype_val)) continuous_const)
      |>.union (isOpen_ne_fun ((continuous_apply k).comp continuous_subtype_val) continuous_const)
  have hU : ∀ y : TriodSpace, ∃ k : Fin 3, triodSector k ∈ 𝓝 y := fun y ↦ by
    by_cases h : ∃ k : Fin 3, y.1 k ≠ 0
    · obtain ⟨k, hk⟩ := h; exact ⟨k, (hSopen k).mem_nhds (Or.inr hk)⟩
    · push Not at h
      exact ⟨0, (hSopen 0).mem_nhds (Or.inl fun i ↦ by rw [h i, abs_zero]; norm_num)⟩
  have hScaleC (t : unitInterval) (p : TriodSpace) (hp : p ∈ triodCenter) :
      triodScale t p ∈ triodCenter := fun i ↦ by
    change |(t : ℝ) * p.1 i| < 1; rw [abs_mul, abs_of_nonneg t.2.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) t.2.2) (hp i)
  have hS (k : Fin 3) := triodStar_props
    (triodCenter_subset_triodSector k triodZero_mem_triodCenter) fun t p hp ↦ hp.elim
      (fun hC ↦ Or.inl (hScaleC t p hC)) fun hk ↦ if ht : (t : ℝ) = 0 then
        Or.inl fun i ↦ by change |(t : ℝ) * p.1 i| < 1; simp [ht] else Or.inr (mul_ne_zero ht hk)
  have hC := (triodStar_props triodZero_mem_triodCenter hScaleC).1
  have hUC : Pairwise fun i j : Fin 3 ↦ triodSector i ∩ triodSector j ⊆ triodCenter :=
    fun i j hij p ⟨hi, hj⟩ ↦ hi.elim id fun hpi ↦ hj.elim id fun hpj ↦
      ((p.2 i j hij).elim hpi hpj).elim
  exact ⟨hInf, trisection_simplyConnected_of_zero_sectors hU (fun k ↦ (hS k).1) hC
      triodCenter_subset_triodSector hUC triodZero_mem_triodCenter (fun k ↦ (hS k).2),
    ⟨trisectionFundamentalGroupQuotientEquiv hU (fun k ↦ (hS k).1) hC
      triodCenter_subset_triodSector hUC triodZero_mem_triodCenter
      fun k y ↦ ⟨1, @Subsingleton.elim _ (hS k).2 _ y⟩⟩⟩
end TrisectionVanKampen
/-! ### Part 3: Gay–Kirby Lagrangian Triples and Wall's Triple-Lagrangian Intersection Form -/
section GayKirbyLagrangians
/-- Rank-$2g$ integral symplectic module $\mathbb{Z}^g \oplus \mathbb{Z}^g$. -/
abbrev SympVec (g : ℕ) := Fin g ⊕ Fin g → ℤ
/-- $2g$-dimensional rational symplectic space $\mathbb{Q}^g \oplus \mathbb{Q}^g$. -/
abbrev SympVecℚ (g : ℕ) := Fin g ⊕ Fin g → ℚ
private def stdSympFormR (R : Type*) [CommRing R] (g : ℕ) :
    LinearMap.BilinForm R (Fin g ⊕ Fin g → R) :=
  LinearMap.mk₂ R (fun u v ↦ ∑ i : Fin g, (u (.inl i) * v (.inr i) - u (.inr i) * v (.inl i)))
    (fun _ _ _ ↦ by simp only [Pi.add_apply, add_mul, ← Finset.sum_add_distrib, sub_add_sub_comm])
    (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_sub, mul_assoc])
    (fun _ _ _ ↦ by simp only [Pi.add_apply, mul_add, ← Finset.sum_add_distrib, sub_add_sub_comm])
    (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_sub, mul_left_comm])
/-- Standard integral symplectic form on `SympVec g`. -/
def stdSymplecticForm (g : ℕ) : LinearMap.BilinForm ℤ (SympVec g) := stdSympFormR ℤ g
/-- Standard rational symplectic form on `SympVecℚ g`. -/
def stdSymplecticFormℚ (g : ℕ) : LinearMap.BilinForm ℚ (SympVecℚ g) := stdSympFormR ℚ g
@[simp, grind =] theorem stdSymplecticForm_apply (g : ℕ) (u v : SympVec g) :
    stdSymplecticForm g u v = ∑ i : Fin g, (u (.inl i) * v (.inr i) - u (.inr i) * v (.inl i)) :=
  by unfold stdSymplecticForm stdSympFormR; rfl
@[simp, grind =] theorem stdSymplecticFormℚ_apply (g : ℕ) (u v : SympVecℚ g) :
    stdSymplecticFormℚ g u v = ∑ i : Fin g, (u (.inl i) * v (.inr i) - u (.inr i) * v (.inl i)) :=
  by unfold stdSymplecticFormℚ stdSympFormR; rfl
/-- Standard symplectic basis vector $e_i$. -/
def sympE {g : ℕ} (i : Fin g) : SympVec g := Pi.single (Sum.inl i) 1
/-- Standard dual symplectic basis vector $f_i$. -/
def sympF {g : ℕ} (i : Fin g) : SympVec g := Pi.single (Sum.inr i) 1
@[simp] theorem sympE_apply_inl {g : ℕ} (i j : Fin g) :
    sympE i (Sum.inl j) = if j = i then 1 else 0 := by simp [sympE, Pi.single_apply]
@[simp] theorem sympE_apply_inr {g : ℕ} (i j : Fin g) : sympE i (Sum.inr j) = 0 := by simp [sympE]
@[simp] theorem sympF_apply_inl {g : ℕ} (i j : Fin g) : sympF i (Sum.inl j) = 0 := by simp [sympF]
@[simp] theorem sympF_apply_inr {g : ℕ} (i j : Fin g) :
    sympF i (Sum.inr j) = if j = i then 1 else 0 := by simp [sympF, Pi.single_apply]
theorem stdSymplecticForm_sympE_sympF {g : ℕ} (i j : Fin g) :
    stdSymplecticForm g (sympE i) (sympF j) = if i = j then 1 else 0 := by
  simp [stdSymplecticForm_apply, eq_comm]
private theorem stdSympFormR_skew (R : Type*) [CommRing R] (g : ℕ) (u v : Fin g ⊕ Fin g → R) :
    stdSympFormR R g u v = -stdSympFormR R g v u := by
  change (∑ i : Fin g, _) = -(∑ i : Fin g, _); rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
private theorem stdSympFormR_nondegenerate (R : Type*) [CommRing R] (g : ℕ) :
    (stdSympFormR R g).Nondegenerate :=
  have hleft : (stdSympFormR R g).SeparatingLeft := fun u hu ↦ funext fun x ↦ x.casesOn
    (fun i ↦ by
      simpa [stdSympFormR, Pi.single_apply, Finset.sum_ite_eq'] using hu (Pi.single (.inr i) 1))
    (fun i ↦ by simpa [stdSympFormR, Pi.single_apply, Finset.sum_neg_distrib,
      Finset.sum_ite_eq'] using hu (Pi.single (.inl i) 1))
  ⟨hleft, fun v hv ↦ hleft v fun u ↦ by rw [stdSympFormR_skew, hv u, neg_zero]⟩
/-- Standard integral symplectic form is alternating. -/
theorem stdSymplecticForm_isAlt (g : ℕ) : (stdSymplecticForm g).IsAlt := fun u ↦ by
  rw [stdSymplecticForm_apply]; exact Finset.sum_eq_zero fun _ _ ↦ by ring
/-- Standard integral symplectic form is skew-symmetric. -/
theorem stdSymplecticForm_skew (g : ℕ) (u v : SympVec g) :
    stdSymplecticForm g u v = -stdSymplecticForm g v u := stdSympFormR_skew ℤ g u v
/-- Standard integral symplectic form is nondegenerate. -/
theorem stdSymplecticForm_nondegenerate (g : ℕ) :
    (stdSymplecticForm g).Nondegenerate := stdSympFormR_nondegenerate ℤ g
/-- Standard rational symplectic form is nondegenerate. -/
theorem stdSymplecticFormℚ_nondegenerate (g : ℕ) :
    (stdSymplecticFormℚ g).Nondegenerate := stdSympFormR_nondegenerate ℚ g
/-- Canonical symplectic splitting `SympVec (g₁ + g₂) ≃ₗ[ℤ] SympVec g₁ × SympVec g₂`. -/
def sympVecAddEquiv (g₁ g₂ : ℕ) : (stdSymplecticForm (g₁ + g₂)).IsometryEquiv
    ((stdSymplecticForm g₁).prod (stdSymplecticForm g₂)) :=
  ⟨⟨⟨⟨fun u ↦ (Sum.elim (fun i ↦ u (.inl (Fin.castAdd g₂ i))) (fun i ↦ u (.inr (Fin.castAdd g₂ i))),
      Sum.elim (fun j ↦ u (.inl (Fin.natAdd g₁ j))) (fun j ↦ u (.inr (Fin.natAdd g₁ j)))),
    fun _ _ ↦ by ext x <;> cases x <;> rfl⟩, fun _ _ ↦ by ext x <;> cases x <;> rfl⟩,
    fun p ↦ Sum.elim (Fin.addCases (fun i ↦ p.1 (.inl i)) (fun j ↦ p.2 (.inl j)))
      (Fin.addCases (fun i ↦ p.1 (.inr i)) (fun j ↦ p.2 (.inr j))),
    fun u ↦ by ext x; rcases x with k | k <;>
      exact Fin.addCases (m := g₁) (n := g₂) (fun _ ↦ by simp) (fun _ ↦ by simp) k,
    fun p ↦ by rcases p with ⟨_, _⟩; ext x <;> cases x <;> simp⟩,
   fun u v ↦ by
    simp only [LinearMap.BilinForm.prod_apply, stdSymplecticForm_apply]
    exact (Fin.sum_univ_add (f := fun i : Fin (g₁ + g₂) ↦
      u (.inl i) * v (.inr i) - u (.inr i) * v (.inl i))).symm⟩
private abbrev sympAdd (g₁ g₂ : ℕ) : SympVec (g₁ + g₂) ≃ₗ[ℤ] SympVec g₁ × SympVec g₂ :=
  (sympVecAddEquiv g₁ g₂).toLinearEquiv
/-- A submodule $L \subseteq \mathbb{Z}^{2g}$ is an **integral Lagrangian** when
$L^{\perp_\omega} = L$. -/
def IsIntegralLagrangian (g : ℕ) (L : Submodule ℤ (SympVec g)) : Prop :=
  ∀ x : SympVec g, (∀ y ∈ L, stdSymplecticForm g x y = 0) ↔ x ∈ L
/-- A submodule $M \subseteq \mathbb{Z}^{2g}$ is **saturated** when $n v \in M$ ($n \neq 0$)
implies $v \in M$. -/
def IsSaturatedSubmodule {g : ℕ} (M : Submodule ℤ (SympVec g)) : Prop :=
  ∀ (n : ℤ) (v : SympVec g), n ≠ 0 → n • v ∈ M → v ∈ M
/-- $M$ is saturated if and only if $\mathbb{Z}^{2g}/M$ is torsion-free. -/
theorem isSaturatedSubmodule_iff_isTorsionFree_quotient {g : ℕ} (M : Submodule ℤ (SympVec g)) :
    IsSaturatedSubmodule M ↔ IsTorsionFree ℤ (SympVec g ⧸ M) := by
  rw [isTorsionFree_iff_smul_eq_zero]
  exact ⟨fun hs n a h ↦ Quotient.inductionOn' a (fun u hu ↦ or_iff_not_imp_left.mpr fun hn ↦
      (Submodule.Quotient.mk_eq_zero M).mpr (hs n u hn
        ((Submodule.Quotient.mk_eq_zero M).mp (by rwa [Submodule.Quotient.mk_smul])))) h,
    fun htf n v hn hnv ↦ (Submodule.Quotient.mk_eq_zero M).mp ((htf n (Submodule.Quotient.mk v)
      (by rwa [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero])).resolve_left hn)⟩
/-- Any two elements of an integral Lagrangian have vanishing symplectic pairing. -/
theorem IsIntegralLagrangian.isotropic {g : ℕ} {L : Submodule ℤ (SympVec g)}
    (hL : IsIntegralLagrangian g L) {x y : SympVec g} (hx : x ∈ L) (hy : y ∈ L) :
    stdSymplecticForm g x y = 0 := (hL x).mpr hx y hy
/-- Every integral Lagrangian submodule is saturated. -/
theorem IsIntegralLagrangian.isSaturated {g : ℕ} {L : Submodule ℤ (SympVec g)}
    (hL : IsIntegralLagrangian g L) : IsSaturatedSubmodule L := fun n v hn hnv ↦
  (hL v).mp fun y hy ↦ by
    have h0 := hL.isotropic hnv hy; rw [map_smul, LinearMap.smul_apply, smul_eq_mul] at h0
    exact (mul_eq_zero.mp h0).resolve_left hn
/-- **Gay–Kirby Lagrangian triple** of genus $g$: three integral Lagrangians
$L_1, L_2, L_3 \subseteq \mathbb{Z}^{2g}$ whose pairwise sums are saturated. -/
@[ext] structure GayKirbyLagrangianTriple (g : ℕ) where
  /-- First integral Lagrangian $L_1$. -/ L₁ : Submodule ℤ (SympVec g)
  /-- Second integral Lagrangian $L_2$. -/ L₂ : Submodule ℤ (SympVec g)
  /-- Third integral Lagrangian $L_3$. -/ L₃ : Submodule ℤ (SympVec g)
  /-- Self-orthogonality of $L_1$. -/ isLag₁ : IsIntegralLagrangian g L₁
  /-- Self-orthogonality of $L_2$. -/ isLag₂ : IsIntegralLagrangian g L₂
  /-- Self-orthogonality of $L_3$. -/ isLag₃ : IsIntegralLagrangian g L₃
  /-- Saturation of $L_1 + L_2$. -/ sat₁₂ : IsSaturatedSubmodule (L₁ ⊔ L₂)
  /-- Saturation of $L_2 + L_3$. -/ sat₂₃ : IsSaturatedSubmodule (L₂ ⊔ L₃)
  /-- Saturation of $L_3 + L_1$. -/ sat₃₁ : IsSaturatedSubmodule (L₃ ⊔ L₁)
namespace GayKirbyLagrangianTriple
variable {g g₁ g₂ : ℕ}
/-- First sector genus $k_1 = \mathrm{rank}(L_1 \cap L_2)$. -/
def k₁ (T : GayKirbyLagrangianTriple g) : ℕ := Module.finrank ℤ ↥(T.L₁ ⊓ T.L₂)
/-- Second sector genus $k_2 = \mathrm{rank}(L_2 \cap L_3)$. -/
def k₂ (T : GayKirbyLagrangianTriple g) : ℕ := Module.finrank ℤ ↥(T.L₂ ⊓ T.L₃)
/-- Third sector genus $k_3 = \mathrm{rank}(L_3 \cap L_1)$. -/
def k₃ (T : GayKirbyLagrangianTriple g) : ℕ := Module.finrank ℤ ↥(T.L₃ ⊓ T.L₁)
/-- Cyclic permutation $(L_1, L_2, L_3) \mapsto (L_2, L_3, L_1)$. -/
def rotate (T : GayKirbyLagrangianTriple g) : GayKirbyLagrangianTriple g :=
  ⟨T.L₂, T.L₃, T.L₁, T.isLag₂, T.isLag₃, T.isLag₁, T.sat₂₃, T.sat₃₁, T.sat₁₂⟩
@[simp] theorem rotate_rotate_rotate (T : GayKirbyLagrangianTriple g) :
    T.rotate.rotate.rotate = T := by ext <;> rfl
/-- Orientation reversal $(L_1, L_2, L_3) \mapsto (L_2, L_1, L_3)$. -/
def swap (T : GayKirbyLagrangianTriple g) : GayKirbyLagrangianTriple g :=
  ⟨T.L₂, T.L₁, T.L₃, T.isLag₂, T.isLag₁, T.isLag₃,
   by simpa only [sup_comm] using T.sat₁₂, by simpa only [sup_comm] using T.sat₃₁,
   by simpa only [sup_comm] using T.sat₂₃⟩
@[simp] theorem swap_swap (T : GayKirbyLagrangianTriple g) : T.swap.swap = T := by ext <;> rfl
private def directSumSubmodule (A : Submodule ℤ (SympVec g₁)) (B : Submodule ℤ (SympVec g₂)) :
    Submodule ℤ (SympVec (g₁ + g₂)) := (A.prod B).comap (sympAdd g₁ g₂).toLinearMap
private theorem mem_directSumSubmodule {A : Submodule ℤ (SympVec g₁)}
    {B : Submodule ℤ (SympVec g₂)} {u : SympVec (g₁ + g₂)} :
    u ∈ directSumSubmodule A B ↔ (sympAdd g₁ g₂ u).1 ∈ A ∧ (sympAdd g₁ g₂ u).2 ∈ B := Iff.rfl
private theorem directSum_fst {A : Submodule ℤ (SympVec g₁)} {B : Submodule ℤ (SympVec g₂)}
    (a : SympVec g₁) (b : SympVec g₂) :
    (sympAdd g₁ g₂).symm (a, b) ∈ directSumSubmodule A B ↔ a ∈ A ∧ b ∈ B := by
  rw [mem_directSumSubmodule, LinearEquiv.apply_symm_apply]
private theorem isIntegralLagrangian_directSum {A : Submodule ℤ (SympVec g₁)}
    {B : Submodule ℤ (SympVec g₂)} (hA : IsIntegralLagrangian g₁ A)
    (hB : IsIntegralLagrangian g₂ B) : IsIntegralLagrangian (g₁ + g₂) (directSumSubmodule A B) :=
  fun u ↦ by
    rw [mem_directSumSubmodule]
    have hmap (x y : SympVec (g₁ + g₂)) : stdSymplecticForm (g₁ + g₂) x y =
        stdSymplecticForm g₁ (sympAdd g₁ g₂ x).1 (sympAdd g₁ g₂ y).1 +
          stdSymplecticForm g₂ (sympAdd g₁ g₂ x).2 (sympAdd g₁ g₂ y).2 :=
      ((sympVecAddEquiv g₁ g₂).map_app y x).symm.trans (LinearMap.BilinForm.prod_apply ..)
    refine ⟨fun hu ↦ ⟨(hA _).mp fun y₁ hy₁ ↦ ?_, (hB _).mp fun y₂ hy₂ ↦ ?_⟩, fun ⟨h₁, h₂⟩ y hy ↦ ?_⟩
    · simpa [hmap] using hu ((sympAdd g₁ g₂).symm (y₁, 0)) ((directSum_fst y₁ 0).mpr ⟨hy₁,
      B.zero_mem⟩)
    · simpa [hmap] using hu ((sympAdd g₁ g₂).symm (0, y₂)) ((directSum_fst 0 y₂).mpr ⟨A.zero_mem,
      hy₂⟩)
    · rw [mem_directSumSubmodule] at hy
      rw [hmap, hA.isotropic h₁ hy.1, hB.isotropic h₂ hy.2, add_zero]
private theorem directSumSubmodule_sup (A₁ A₂ : Submodule ℤ (SympVec g₁))
    (B₁ B₂ : Submodule ℤ (SympVec g₂)) :
    directSumSubmodule A₁ B₁ ⊔ directSumSubmodule A₂ B₂ =
      directSumSubmodule (A₁ ⊔ A₂) (B₁ ⊔ B₂) := by
  ext u; rw [Submodule.mem_sup, mem_directSumSubmodule, Submodule.mem_sup, Submodule.mem_sup]
  exact ⟨fun ⟨_, hv, _, hw, h⟩ ↦ ⟨⟨_, hv.1, _, hw.1, by rw [← h, map_add]; rfl⟩,
      ⟨_, hv.2, _, hw.2, by rw [← h, map_add]; rfl⟩⟩,
    fun ⟨⟨a₁, ha₁, a₂, ha₂, ha⟩, ⟨b₁, hb₁, b₂, hb₂, hb⟩⟩ ↦
      ⟨_, (directSum_fst a₁ b₁).mpr ⟨ha₁, hb₁⟩, _, (directSum_fst a₂ b₂).mpr ⟨ha₂, hb₂⟩,
        (sympAdd g₁ g₂).injective (by simp [map_add, ha, hb])⟩⟩
private theorem directSumSubmodule_inf (A₁ A₂ : Submodule ℤ (SympVec g₁))
    (B₁ B₂ : Submodule ℤ (SympVec g₂)) :
    directSumSubmodule A₁ B₁ ⊓ directSumSubmodule A₂ B₂ =
      directSumSubmodule (A₁ ⊓ A₂) (B₁ ⊓ B₂) := by
  ext u; simp only [Submodule.mem_inf, mem_directSumSubmodule]; tauto
private theorem isSaturated_directSumSubmodule {A : Submodule ℤ (SympVec g₁)}
    {B : Submodule ℤ (SympVec g₂)} (hA : IsSaturatedSubmodule A) (hB : IsSaturatedSubmodule B) :
    IsSaturatedSubmodule (directSumSubmodule A B) := fun n u hn hnu ↦ by
  rw [mem_directSumSubmodule, map_smul] at hnu; exact ⟨hA n _ hn hnu.1, hB n _ hn hnu.2⟩
/-- Connected sum (orthogonal direct sum) of two Gay–Kirby Lagrangian triples. -/
def directSum (T₁ : GayKirbyLagrangianTriple g₁) (T₂ : GayKirbyLagrangianTriple g₂) :
    GayKirbyLagrangianTriple (g₁ + g₂) :=
  ⟨directSumSubmodule T₁.L₁ T₂.L₁, directSumSubmodule T₁.L₂ T₂.L₂, directSumSubmodule T₁.L₃ T₂.L₃,
   isIntegralLagrangian_directSum T₁.isLag₁ T₂.isLag₁,
   isIntegralLagrangian_directSum T₁.isLag₂ T₂.isLag₂,
   isIntegralLagrangian_directSum T₁.isLag₃ T₂.isLag₃,
   directSumSubmodule_sup .. ▸ isSaturated_directSumSubmodule T₁.sat₁₂ T₂.sat₁₂,
   directSumSubmodule_sup .. ▸ isSaturated_directSumSubmodule T₁.sat₂₃ T₂.sat₂₃,
   directSumSubmodule_sup .. ▸ isSaturated_directSumSubmodule T₁.sat₃₁ T₂.sat₃₁⟩
private def directSumSubmoduleEquiv (A : Submodule ℤ (SympVec g₁))
    (B : Submodule ℤ (SympVec g₂)) : ↥(directSumSubmodule A B) ≃ₗ[ℤ] ↥A × ↥B :=
  ⟨⟨⟨fun u ↦ (⟨(sympAdd g₁ g₂ u.1).1, u.2.1⟩, ⟨(sympAdd g₁ g₂ u.1).2, u.2.2⟩),
    fun _ _ ↦ by ext <;> simp⟩,
   fun c u ↦ Prod.ext (Subtype.ext (congrArg Prod.fst ((sympAdd g₁ g₂).map_smul c u.1)))
     (Subtype.ext (congrArg Prod.snd ((sympAdd g₁ g₂).map_smul c u.1)))⟩,
   fun p ↦ ⟨(sympAdd g₁ g₂).symm (p.1.1, p.2.1), (directSum_fst p.1.1 p.2.1).mpr ⟨p.1.2, p.2.2⟩⟩,
   fun u ↦ Subtype.ext ((sympAdd g₁ g₂).symm_apply_apply u.1), fun _ ↦ by ext <;> simp⟩
private theorem finrank_directSumSubmodule (A : Submodule ℤ (SympVec g₁))
    (B : Submodule ℤ (SympVec g₂)) :
    Module.finrank ℤ ↥(directSumSubmodule A B) = Module.finrank ℤ ↥A + Module.finrank ℤ ↥B := by
  have : Free ℤ ↥A := free_of_finite_type_torsion_free'
  have : Free ℤ ↥B := free_of_finite_type_torsion_free'
  rw [(directSumSubmoduleEquiv A B).finrank_eq, Module.finrank_prod]
/-- Additivity of the first sector genus $k_1$ under direct sum. -/
theorem directSum_k₁ (T₁ : GayKirbyLagrangianTriple g₁) (T₂ : GayKirbyLagrangianTriple g₂) :
    (T₁.directSum T₂).k₁ = T₁.k₁ + T₂.k₁ := by
  rw [k₁, k₁, k₁, directSum, directSumSubmodule_inf]; exact finrank_directSumSubmodule _ _
/-- Additivity of the second sector genus $k_2$ under direct sum. -/
theorem directSum_k₂ (T₁ : GayKirbyLagrangianTriple g₁) (T₂ : GayKirbyLagrangianTriple g₂) :
    (T₁.directSum T₂).k₂ = T₁.k₂ + T₂.k₂ := by
  rw [k₂, k₂, k₂, directSum, directSumSubmodule_inf]; exact finrank_directSumSubmodule _ _
/-- Additivity of the third sector genus $k_3$ under direct sum. -/
theorem directSum_k₃ (T₁ : GayKirbyLagrangianTriple g₁) (T₂ : GayKirbyLagrangianTriple g₂) :
    (T₁.directSum T₂).k₃ = T₁.k₃ + T₂.k₃ := by
  rw [k₃, k₃, k₃, directSum, directSumSubmodule_inf]; exact finrank_directSumSubmodule _ _
/-! #### Wall's Triple-Lagrangian Module and Form -/
/-- Ambient subspace $(L_1 + L_2) \cap L_3 \subseteq \mathbb{Z}^{2g}$. -/
abbrev wallAmbient (T : GayKirbyLagrangianTriple g) : Submodule ℤ (SympVec g) :=
  (T.L₁ ⊔ T.L₂) ⊓ T.L₃
/-- Null submodule $((L_1 \cap L_3) + (L_2 \cap L_3))$ inside $(L_1 + L_2) \cap L_3$. -/
def wallNullSubmodule (T : GayKirbyLagrangianTriple g) : Submodule ℤ T.wallAmbient :=
  ((T.L₁ ⊓ T.L₃) ⊔ (T.L₂ ⊓ T.L₃)).comap T.wallAmbient.subtype
/-- Wall's triple-Lagrangian module
$W(L_1, L_2, L_3) = ((L_1 + L_2) \cap L_3) / ((L_1 \cap L_3) + (L_2 \cap L_3))$. -/
abbrev WallModule (T : GayKirbyLagrangianTriple g) := T.wallAmbient ⧸ T.wallNullSubmodule
private theorem wallPairing_wellDefined (T : GayKirbyLagrangianTriple g)
    {x₁ y₁ x₁' y₁' x₂ y₂ x₂' y₂' : SympVec g} (hx₂ : x₂ ∈ T.L₂) (hy₁ : y₁ ∈ T.L₁)
    (hy₂ : y₂ ∈ T.L₂) (hx₁' : x₁' ∈ T.L₁) (hx₂' : x₂' ∈ T.L₂) (hy₁' : y₁' ∈ T.L₁)
    (h1 : x₁ + x₂ = y₁ + y₂) (h2 : x₁' + x₂' = y₁' + y₂') :
    stdSymplecticForm g x₁ x₂' = stdSymplecticForm g y₁ y₂' := by
  have s1 := T.isLag₂.isotropic ((show y₁ - x₁ = x₂ - y₂ from
    sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm x₂ x₁, h1])) ▸ T.L₂.sub_mem hx₂ hy₂) hx₂'
  have s2 := T.isLag₁.isotropic hy₁ ((show y₂' - x₂' = x₁' - y₁' from
    sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm y₂' y₁', h2])) ▸ T.L₁.sub_mem hx₁' hy₁')
  rw [LinearMap.BilinForm.sub_left] at s1; rw [map_sub] at s2; linarith
private theorem wallPairing_symm (T : GayKirbyLagrangianTriple g) {x₁ x₂ x₁' x₂' : SympVec g}
    (hx₁ : x₁ ∈ T.L₁) (hx₂ : x₂ ∈ T.L₂) (hz : x₁ + x₂ ∈ T.L₃) (hx₁' : x₁' ∈ T.L₁)
    (hx₂' : x₂' ∈ T.L₂) (hz' : x₁' + x₂' ∈ T.L₃) :
    stdSymplecticForm g x₁ x₂' = stdSymplecticForm g x₁' x₂ := by
  have h3 := T.isLag₃.isotropic hz hz'
  rw [LinearMap.BilinForm.add_left, map_add, map_add, T.isLag₁.isotropic hx₁ hx₁',
    T.isLag₂.isotropic hx₂ hx₂', zero_add, add_zero, stdSymplecticForm_skew g x₂ x₁'] at h3
  linarith
private def wallRaw (T : GayKirbyLagrangianTriple g) (z z' : T.wallAmbient) : ℤ :=
  stdSymplecticForm g (Submodule.mem_sup.mp z.2.1).choose
    (Submodule.mem_sup.mp z'.2.1).choose_spec.2.choose
private theorem wallRaw_eq (T : GayKirbyLagrangianTriple g) {z z' : T.wallAmbient}
    {x₁ x₂ x₁' x₂' : SympVec g} (hx₁ : x₁ ∈ T.L₁) (hx₂ : x₂ ∈ T.L₂) (hz : x₁ + x₂ = z)
    (hx₁' : x₁' ∈ T.L₁) (hz' : x₁' + x₂' = z') : T.wallRaw z z' = stdSymplecticForm g x₁ x₂' :=
  have h1 := (Submodule.mem_sup.mp z.2.1).choose_spec
  have h2 := (Submodule.mem_sup.mp z'.2.1).choose_spec
  wallPairing_wellDefined T h1.2.choose_spec.1 hx₁ hx₂ h2.1 h2.2.choose_spec.1 hx₁'
    (h1.2.choose_spec.2.trans hz.symm) (h2.2.choose_spec.2.trans hz'.symm)
private theorem wallRaw_left (T : GayKirbyLagrangianTriple g) {z z' : T.wallAmbient}
    {x₁ x₂ : SympVec g} (hx₁ : x₁ ∈ T.L₁) (hx₂ : x₂ ∈ T.L₂) (hz : x₁ + x₂ = z) :
    T.wallRaw z z' = stdSymplecticForm g x₁ z' := by
  rcases Submodule.mem_sup.mp z'.2.1 with ⟨x₁', hx₁', _, _, hz'⟩
  rw [wallRaw_eq T hx₁ hx₂ hz hx₁' hz', ← hz', map_add, T.isLag₁.isotropic hx₁ hx₁', zero_add]
private theorem wallRaw_symm (T : GayKirbyLagrangianTriple g) (z z' : T.wallAmbient) :
    T.wallRaw z z' = T.wallRaw z' z := by
  rcases Submodule.mem_sup.mp z.2.1 with ⟨x₁, hx₁, x₂, hx₂, hz⟩
  rcases Submodule.mem_sup.mp z'.2.1 with ⟨x₁', hx₁', x₂', hx₂', hz'⟩
  rw [wallRaw_eq T hx₁ hx₂ hz hx₁' hz', wallRaw_eq T hx₁' hx₂' hz' hx₁ hz]
  exact wallPairing_symm T hx₁ hx₂ (hz.symm ▸ z.2.2) hx₁' hx₂' (hz'.symm ▸ z'.2.2)
/-- Raw Wall bilinear form on $(L_1 + L_2) \cap L_3$. -/
def wallPreForm (T : GayKirbyLagrangianTriple g) : LinearMap.BilinForm ℤ T.wallAmbient :=
  have addL (z₁ z₂ z' : T.wallAmbient) :
      T.wallRaw (z₁ + z₂) z' = T.wallRaw z₁ z' + T.wallRaw z₂ z' := by
    rcases Submodule.mem_sup.mp z₁.2.1 with ⟨a₁, ha₁, b₁, hb₁, h₁⟩
    rcases Submodule.mem_sup.mp z₂.2.1 with ⟨a₂, ha₂, b₂, hb₂, h₂⟩
    rw [wallRaw_left T (T.L₁.add_mem ha₁ ha₂) (T.L₂.add_mem hb₁ hb₂)
        (by change (a₁ + a₂) + (b₁ + b₂) = z₁.1 + z₂.1; rw [← h₁, ← h₂]; abel),
      wallRaw_left T ha₁ hb₁ h₁, wallRaw_left T ha₂ hb₂ h₂, LinearMap.BilinForm.add_left]
  have smulL (c : ℤ) (z z' : T.wallAmbient) : T.wallRaw (c • z) z' = c • T.wallRaw z z' := by
    rcases Submodule.mem_sup.mp z.2.1 with ⟨a, ha, b, hb, h⟩
    rw [wallRaw_left T (T.L₁.smul_mem c ha) (T.L₂.smul_mem c hb)
        (by change c • a + c • b = c • z.1; rw [← smul_add, h]),
      wallRaw_left T ha hb h, LinearMap.BilinForm.smul_left]; rfl
  LinearMap.mk₂ ℤ T.wallRaw addL smulL
    (fun z z₁ z₂ ↦ by rw [wallRaw_symm, addL, wallRaw_symm T z₁ z, wallRaw_symm T z₂ z])
    (fun c z z' ↦ by rw [wallRaw_symm, smulL, wallRaw_symm T z' z])
/-- Evaluate `T.wallPreForm` via decompositions in $L_1 + L_2$. -/
theorem wallPreForm_apply_decomp (T : GayKirbyLagrangianTriple g) {z z' : T.wallAmbient}
    {x₁ x₂ x₁' x₂' : SympVec g} (hx₁ : x₁ ∈ T.L₁) (hx₂ : x₂ ∈ T.L₂) (hz : x₁ + x₂ = z)
    (hx₁' : x₁' ∈ T.L₁) (hz' : x₁' + x₂' = z') :
    T.wallPreForm z z' = stdSymplecticForm g x₁ x₂' := wallRaw_eq T hx₁ hx₂ hz hx₁' hz'
/-- Evaluate `T.wallPreForm z z'` against $z'$ directly using $x_1 \in L_1$. -/
theorem wallPreForm_apply_left (T : GayKirbyLagrangianTriple g) {z z' : T.wallAmbient}
    {x₁ x₂ : SympVec g} (hx₁ : x₁ ∈ T.L₁) (hx₂ : x₂ ∈ T.L₂) (hz : x₁ + x₂ = z) :
    T.wallPreForm z z' = stdSymplecticForm g x₁ z' := wallRaw_left T hx₁ hx₂ hz
/-- The raw Wall bilinear form `T.wallPreForm` is symmetric. -/
theorem wallPreForm_isSymm (T : GayKirbyLagrangianTriple g) : T.wallPreForm.IsSymm :=
  ⟨T.wallRaw_symm⟩
private theorem wallPreForm_null_left (T : GayKirbyLagrangianTriple g) {z : T.wallAmbient}
    (hz : z ∈ T.wallNullSubmodule) (z' : T.wallAmbient) : T.wallPreForm z z' = 0 := by
  rcases Submodule.mem_sup.mp hz with ⟨u, ⟨hu₁, hu₃⟩, v, ⟨hv₂, _⟩, huv⟩
  rw [wallPreForm_apply_left T hu₁ hv₂ huv]; exact T.isLag₃.isotropic hu₃ z'.2.2
private def liftSymmBilinQ {M : Type*} [AddCommGroup M] (S : Submodule ℤ M)
    (B : LinearMap.BilinForm ℤ M) (hSymm : B.IsSymm) (hNull : ∀ x ∈ S, ∀ y : M, B x y = 0) :
    LinearMap.BilinForm ℤ (M ⧸ S) :=
  Submodule.liftQ S (LinearMap.flip (Submodule.liftQ S B.flip fun y hy ↦
    LinearMap.mem_ker.mpr <| LinearMap.ext fun x ↦ (hSymm.eq x y).trans (hNull y hy x)))
    fun x hx ↦ LinearMap.mem_ker.mpr <| LinearMap.ext fun q ↦ Quotient.inductionOn' q (hNull x hx)
private theorem liftSymmBilinQ_isSymm {M : Type*} [AddCommGroup M] (S : Submodule ℤ M)
    (B : LinearMap.BilinForm ℤ M) (hSymm : B.IsSymm) (hNull : ∀ x ∈ S, ∀ y : M, B x y = 0) :
    (liftSymmBilinQ S B hSymm hNull).IsSymm :=
  ⟨fun a b ↦ Quotient.inductionOn₂' a b fun x y ↦ hSymm.eq x y⟩
/-- **Wall's triple-Lagrangian intersection form** on `T.WallModule`. -/
def wallForm (T : GayKirbyLagrangianTriple g) : LinearMap.BilinForm ℤ T.WallModule :=
  liftSymmBilinQ T.wallNullSubmodule T.wallPreForm T.wallPreForm_isSymm
    fun _ hz z' ↦ T.wallPreForm_null_left hz z'
@[simp] theorem wallForm_mk (T : GayKirbyLagrangianTriple g) (z z' : T.wallAmbient) :
    T.wallForm (Submodule.Quotient.mk z) (Submodule.Quotient.mk z') = T.wallPreForm z z' := by
  unfold wallForm liftSymmBilinQ; rfl
/-- Wall's triple-Lagrangian intersection form is symmetric. -/
theorem wallForm_isSymm (T : GayKirbyLagrangianTriple g) : T.wallForm.IsSymm :=
  liftSymmBilinQ_isSymm _ _ _ _
/-- Torsion submodule of `T.WallModule`. -/
def wallTorsionSubmodule (T : GayKirbyLagrangianTriple g) : Submodule ℤ T.WallModule :=
  ⟨⟨⟨{ w | ∃ n : ℤ, n ≠ 0 ∧ n • w = 0 }, fun ⟨m, hm, ha⟩ ⟨n, hn, hb⟩ ↦ ⟨m * n, mul_ne_zero hm hn, by
      rw [smul_add, mul_comm m n, mul_smul, ha, smul_zero, zero_add, mul_comm n m, mul_smul, hb,
        smul_zero]⟩⟩, ⟨1, one_ne_zero, smul_zero 1⟩⟩,
   fun _ _ ⟨n, hn, ha⟩ ↦ ⟨n, hn, by rw [smul_comm, ha, smul_zero]⟩⟩
/-- Torsion-free quotient $W_{\mathrm{tf}}(T) = W(T)/\mathrm{Tors}(W(T))$. -/
abbrev WallModuleTorsFree (T : GayKirbyLagrangianTriple g) := T.WallModule ⧸ T.wallTorsionSubmodule
/-- The torsion-free quotient $W_{\mathrm{tf}}(T)$ is torsion-free over $\mathbb{Z}$. -/
theorem isTorsionFree_wallModuleTorsFree (T : GayKirbyLagrangianTriple g) :
    IsTorsionFree ℤ T.WallModuleTorsFree :=
  IsTorsionFree.of_smul_eq_zero fun n a hna ↦ Quotient.inductionOn' a (fun u hu ↦
    or_iff_not_imp_left.mpr fun hn ↦ (Submodule.Quotient.mk_eq_zero _).mpr <| by
      change n • Submodule.Quotient.mk u = 0 at hu; rw [← Submodule.Quotient.mk_smul] at hu
      rcases (Submodule.Quotient.mk_eq_zero T.wallTorsionSubmodule).mp hu with ⟨m, hm, hmn⟩
      exact ⟨m * n, mul_ne_zero hm hn, by rwa [mul_smul]⟩) hna
/-- Wall's intersection form descended to `T.WallModuleTorsFree`. -/
def wallFormTorsFree (T : GayKirbyLagrangianTriple g) :
    LinearMap.BilinForm ℤ T.WallModuleTorsFree :=
  liftSymmBilinQ T.wallTorsionSubmodule T.wallForm T.wallForm_isSymm fun w ⟨n, hn, hnw⟩ w' ↦
    (mul_eq_zero.mp <| (LinearMap.BilinForm.smul_left n w w').symm.trans <| by
      rw [hnw, map_zero, LinearMap.zero_apply]).resolve_left hn
@[simp] theorem wallFormTorsFree_mk (T : GayKirbyLagrangianTriple g) (w w' : T.WallModule) :
    T.wallFormTorsFree (Submodule.Quotient.mk w) (Submodule.Quotient.mk w') = T.wallForm w w' := by
  unfold wallFormTorsFree liftSymmBilinQ; rfl
/-- The descended intersection form on `T.WallModuleTorsFree` is symmetric. -/
theorem wallFormTorsFree_isSymm (T : GayKirbyLagrangianTriple g) : T.wallFormTorsFree.IsSymm :=
  liftSymmBilinQ_isSymm _ _ _ _
/-! #### Rational Radical Characterization and Nondegeneracy -/
private def castSympVec (g : ℕ) : SympVec g →ₗ[ℤ] SympVecℚ g :=
  ⟨⟨fun u x ↦ (u x : ℚ), fun _ _ ↦ by ext; simp⟩, fun _ _ ↦ by ext; simp⟩
private theorem castSympVec_injective (g : ℕ) : Function.Injective (castSympVec g) :=
  fun _ _ huv ↦ funext fun x ↦ Int.cast_injective (congrFun huv x)
private theorem stdSymplecticFormℚ_cast (g : ℕ) (u v : SympVec g) :
    stdSymplecticFormℚ g (castSympVec g u) (castSympVec g v) = (stdSymplecticForm g u v : ℚ) := by
  simp [stdSymplecticFormℚ_apply, stdSymplecticForm_apply, castSympVec]
/-- Rational span of an integral submodule `L ≤ SympVec g` inside `SympVecℚ g`. -/
def ratSpan (L : Submodule ℤ (SympVec g)) : Submodule ℚ (SympVecℚ g) :=
  Submodule.span ℚ (castSympVec g '' (L : Set (SympVec g)))
private def sympOrth (W : Submodule ℚ (SympVecℚ g)) : Submodule ℚ (SympVecℚ g) :=
  ⟨⟨⟨{ u | ∀ y ∈ W, stdSymplecticFormℚ g u y = 0 }, fun ha hb y hy ↦ by
      rw [LinearMap.BilinForm.add_left, ha y hy, hb y hy, add_zero]⟩, fun _ _ ↦ by simp⟩,
   fun _ _ ha y hy ↦ by rw [LinearMap.BilinForm.smul_left, ha y hy, mul_zero]⟩
private theorem nat_mul_rat_eq_num_mul_div (N : ℕ) (q : ℚ) (hdvd : q.den ∣ N) :
    (N : ℚ) * q = (q.num : ℚ) * ((N / q.den : ℕ) : ℚ) := by
  have hmul : (q.den : ℚ) * ((N / q.den : ℕ) : ℚ) = N := by exact_mod_cast Nat.mul_div_cancel' hdvd
  rw [← hmul, mul_right_comm, mul_comm _ q, Rat.mul_den_eq_num]
private theorem exists_pos_nat_smul_eq_cast (v : SympVecℚ g) :
    ∃ (N : ℕ) (w : SympVec g), 0 < N ∧ (N : ℚ) • v = castSympVec g w :=
  let N : ℕ := ∏ x : Fin g ⊕ Fin g, (v x).den
  ⟨N, fun x ↦ (v x).num * ((N / (v x).den : ℕ) : ℤ), Finset.prod_pos fun x _ ↦ (v x).pos,
    funext fun x ↦ by simpa [castSympVec, ← Int.natCast_ediv] using
      nat_mul_rat_eq_num_mul_div N (v x) (Finset.dvd_prod_of_mem _ (Finset.mem_univ x))⟩
private theorem mem_of_cast_mem_ratSpan {L : Submodule ℤ (SympVec g)}
    (hsat : IsSaturatedSubmodule L) {u : SympVec g} (hu : castSympVec g u ∈ ratSpan L) : u ∈ L := by
  rw [ratSpan, Finsupp.mem_span_image_iff_linearCombination] at hu; rcases hu with ⟨f, hf, hsum⟩
  let N : ℕ := ∏ w ∈ f.support, (f w).den
  have hNu : (N : ℤ) • u = ∑ w ∈ f.support, ((f w).num * ((N / (f w).den : ℕ) : ℤ)) • w := by
    apply castSympVec_injective g; simp only [map_smul, map_sum, ← Int.cast_smul_eq_zsmul ℚ,
      ← hsum, Finsupp.linearCombination_apply, Finsupp.sum, Finset.smul_sum, smul_smul]
    exact Finset.sum_congr rfl fun w hw ↦ by
      congr 1; push_cast; exact nat_mul_rat_eq_num_mul_div N (f w) (Finset.dvd_prod_of_mem _ hw)
  exact hsat N u (Int.natCast_ne_zero.mpr (Finset.prod_pos fun w _ ↦ (f w).pos).ne')
    (hNu ▸ Submodule.sum_mem L fun w hw ↦ Submodule.smul_mem L _ (hf hw))
private theorem sympOrth_ratSpan_eq {L : Submodule ℤ (SympVec g)}
    (hL : IsIntegralLagrangian g L) : sympOrth (ratSpan L) = ratSpan L := by
  ext v; refine ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
  · obtain ⟨N, w, hN, hNw⟩ := exists_pos_nat_smul_eq_cast v
    have hwL : w ∈ L := (hL w).mp fun y hy ↦ Int.cast_eq_zero.mp <| by
      rw [← stdSymplecticFormℚ_cast, ← hNw, LinearMap.BilinForm.smul_left,
        hv _ (Submodule.subset_span ⟨y, hy, rfl⟩), mul_zero]
    have hmem : (N : ℚ) • v ∈ ratSpan L := hNw ▸ Submodule.subset_span ⟨w, hwL, rfl⟩
    simpa [inv_smul_smul₀ (Nat.cast_ne_zero.mpr hN.ne' : (N : ℚ) ≠ 0)] using
      Submodule.smul_mem (ratSpan L) (N : ℚ)⁻¹ hmem
  · have hsub (x : SympVec g) (hx : x ∈ L) :
        ratSpan L ≤ LinearMap.ker (stdSymplecticFormℚ g (castSympVec g x)) :=
      Submodule.span_le.mpr fun _ ⟨w, hw, hw'⟩ ↦ by
        rw [← hw', SetLike.mem_coe, LinearMap.mem_ker, stdSymplecticFormℚ_cast,
          hL.isotropic hx hw, Int.cast_zero]
    exact (show ratSpan L ≤ sympOrth (ratSpan L) from
      Submodule.span_le.mpr fun _ ⟨u, hu, hu'⟩ _ hy ↦ hu' ▸ LinearMap.mem_ker.mp (hsub u hu hy)) hv
private theorem finrank_sympOrth_add (W : Submodule ℚ (SympVecℚ g)) :
    finrank ℚ (sympOrth W) + finrank ℚ W = 2 * g := by
  let adj : SympVecℚ g →ₗ[ℚ] Dual ℚ (SympVecℚ g) := stdSymplecticFormℚ g
  have hadj : Function.Surjective adj :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank Subspace.dual_finrank_eq.symm).mp
      ((injective_iff_map_eq_zero _).mpr fun u hu ↦
        (stdSymplecticFormℚ_nondegenerate g).1 u fun v ↦ LinearMap.congr_fun hu v)
  let res : SympVecℚ g →ₗ[ℚ] Dual ℚ W := W.subtype.dualMap.comp adj
  have hker : LinearMap.ker res = sympOrth W := Submodule.ext fun u ↦
    ⟨fun hu y hy ↦ LinearMap.congr_fun hu ⟨y, hy⟩, fun hu ↦ LinearMap.ext fun ⟨y, hy⟩ ↦ hu y hy⟩
  have hsurj : Function.Surjective res := fun φ ↦ by
    obtain ⟨ψ, hψ⟩ := W.exists_isCompl
    obtain ⟨u, hu⟩ := hadj (φ.comp (Submodule.projectionOnto W ψ hψ))
    exact ⟨u, LinearMap.ext fun ⟨y, hy⟩ ↦ (LinearMap.congr_fun hu y).trans
      (congrArg φ (Submodule.projectionOnto_apply_left hψ ⟨y, hy⟩))⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker res
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, hker, Subspace.dual_finrank_eq,
    finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin] at hrn; omega
private theorem sympOrth_sup (A B : Submodule ℚ (SympVecℚ g)) :
    sympOrth (A ⊔ B) = sympOrth A ⊓ sympOrth B := Submodule.ext fun _ ↦
  ⟨fun h ↦ ⟨fun a ha ↦ h a (Submodule.mem_sup_left ha),
    fun b hb ↦ h b (Submodule.mem_sup_right hb)⟩,
   fun ⟨hA, hB⟩ _ hy ↦ by rcases Submodule.mem_sup.mp hy with ⟨a, ha, b, hb, rfl⟩
                          rw [map_add, hA a ha, hB b hb, add_zero]⟩
private theorem sympOrth_inf (A B : Submodule ℚ (SympVecℚ g)) :
    sympOrth (A ⊓ B) = sympOrth A ⊔ sympOrth B := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (sympOrth A) (sympOrth B)
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq A B
  have := finrank_sympOrth_add A; have := finrank_sympOrth_add B
  have := finrank_sympOrth_add (A ⊔ B); have := finrank_sympOrth_add (A ⊓ B)
  rw [← sympOrth_sup] at h1; exact (Submodule.eq_of_le_of_finrank_eq
    (sup_le (fun _ h _ hy ↦ h _ hy.1) (fun _ h _ hy ↦ h _ hy.2)) (by omega)).symm
/-- **Exact rational radical characterization of Wall's form**:
$z = x_1 + x_2 \in (L_{1,\mathbb{Q}} + L_{2,\mathbb{Q}}) \cap L_{3,\mathbb{Q}}$ lies in the
radical of $\Psi_{\mathbb{Q}}(z, z') = \omega(x_1, z')$ iff
$z \in (L_{1,\mathbb{Q}} \cap L_{3,\mathbb{Q}}) + (L_{2,\mathbb{Q}} \cap L_{3,\mathbb{Q}})$. -/
theorem mem_wallRadicalℚ_iff (T : GayKirbyLagrangianTriple g) {z x₁ x₂ : SympVecℚ g}
    (hx₁ : x₁ ∈ ratSpan T.L₁) (hx₂ : x₂ ∈ ratSpan T.L₂) (hz : x₁ + x₂ = z)
    (hz₃ : z ∈ ratSpan T.L₃) :
    (∀ z' ∈ (ratSpan T.L₁ ⊔ ratSpan T.L₂) ⊓ ratSpan T.L₃, stdSymplecticFormℚ g x₁ z' = 0) ↔
      z ∈ (ratSpan T.L₁ ⊓ ratSpan T.L₃) ⊔ (ratSpan T.L₂ ⊓ ratSpan T.L₃) := by
  have hIso {L : Submodule ℤ (SympVec g)} (hL : IsIntegralLagrangian g L) {a b : SympVecℚ g}
      (ha : a ∈ ratSpan L) (hb : b ∈ ratSpan L) : stdSymplecticFormℚ g a b = 0 :=
    ((sympOrth_ratSpan_eq hL).symm ▸ ha) _ hb
  refine ⟨fun hrad ↦ ?_, fun hmem z' hz' ↦ ?_⟩
  · have hx₁o : x₁ ∈ sympOrth ((ratSpan T.L₁ ⊔ ratSpan T.L₂) ⊓ ratSpan T.L₃) := hrad
    rw [sympOrth_inf, sympOrth_sup, sympOrth_ratSpan_eq T.isLag₁, sympOrth_ratSpan_eq T.isLag₂,
      sympOrth_ratSpan_eq T.isLag₃] at hx₁o
    rcases Submodule.mem_sup.mp hx₁o with ⟨a, ⟨ha₁, ha₂⟩, u, hu₃, hau⟩
    exact Submodule.mem_sup.mpr ⟨u, ⟨(eq_sub_of_add_eq' hau) ▸ Submodule.sub_mem _ hx₁ ha₁, hu₃⟩,
      x₂ + a, ⟨Submodule.add_mem _ hx₂ ha₂, (by rw [← hz, ← hau]; abel : x₂ + a = z - u) ▸
      Submodule.sub_mem _ hz₃ hu₃⟩, by rw [← hz, ← hau]; abel⟩
  · rcases Submodule.mem_sup.mp hmem with ⟨u, ⟨hu₁, hu₃⟩, v, ⟨hv₂, _⟩, huv⟩
    rcases Submodule.mem_sup.mp hz'.1 with ⟨y₁, hy₁, y₂, hy₂, hy⟩
    have hdiff : x₁ - u ∈ ratSpan T.L₂ :=
      (by rw [sub_eq_sub_iff_add_eq_add, add_comm v]; exact hz.trans huv.symm : x₁ - u = v - x₂) ▸
        Submodule.sub_mem _ hv₂ hx₂
    have h1 := hIso T.isLag₁ hx₁ hy₁; have h2 := hIso T.isLag₁ hu₁ hy₁
    have h3 := hIso T.isLag₂ hdiff hy₂; have h4 := hIso T.isLag₃ hu₃ (hy.symm ▸ hz'.2)
    rw [LinearMap.BilinForm.sub_left] at h3; rw [map_add] at h4; rw [← hy, map_add]; linarith
/-- **Nondegeneracy of Wall's intersection form on the torsion-free quotient**. -/
theorem wallFormTorsFree_nondegenerate (T : GayKirbyLagrangianTriple g) :
    T.wallFormTorsFree.Nondegenerate := by
  have hcl {L : Submodule ℤ (SympVec g)} (hL : IsSaturatedSubmodule L) {N : ℕ}
      {w' : SympVec g} {q : SympVecℚ g} (hq : q ∈ ratSpan L) (hN : (N : ℚ) • q = castSympVec g w') :
      w' ∈ L := mem_of_cast_mem_ratSpan hL (hN ▸ Submodule.smul_mem _ _ hq)
  have hleft : T.wallFormTorsFree.SeparatingLeft := fun a ha ↦
    Quotient.inductionOn' a (fun w hw ↦ Quotient.inductionOn' w (fun z hz ↦ by
      change Submodule.Quotient.mk (p := T.wallTorsionSubmodule) (Submodule.Quotient.mk z) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      rcases Submodule.mem_sup.mp z.2.1 with ⟨x₁, hx₁, x₂, hx₂, hz_eq⟩
      have hsup : ratSpan T.L₁ ⊔ ratSpan T.L₂ ≤ ratSpan (T.L₁ ⊔ T.L₂) := sup_le
        (Submodule.span_mono (Set.image_mono (SetLike.coe_mono le_sup_left)))
        (Submodule.span_mono (Set.image_mono (SetLike.coe_mono le_sup_right)))
      have hradℚ : ∀ z' ∈ (ratSpan T.L₁ ⊔ ratSpan T.L₂) ⊓ ratSpan T.L₃,
          stdSymplecticFormℚ g (castSympVec g x₁) z' = 0 := fun z' hz' ↦ by
        obtain ⟨N, w', hN, hNw'⟩ := exists_pos_nat_smul_eq_cast z'
        have h0 : T.wallPreForm z ⟨w', hcl T.sat₁₂ (hsup hz'.1) hNw',
            hcl T.isLag₃.isSaturated hz'.2 hNw'⟩ = 0 :=
          hz (Submodule.Quotient.mk (Submodule.Quotient.mk _))
        rw [wallPreForm_apply_left T hx₁ hx₂ hz_eq] at h0
        exact (mul_eq_zero.mp (by rw [← smul_eq_mul, ← map_smul, hNw', stdSymplecticFormℚ_cast,
          h0, Int.cast_zero])).resolve_left (Nat.cast_ne_zero.mpr hN.ne')
      rcases Submodule.mem_sup.mp ((mem_wallRadicalℚ_iff T (Submodule.subset_span ⟨x₁, hx₁, rfl⟩)
        (Submodule.subset_span ⟨x₂, hx₂, rfl⟩) (by rw [← map_add, hz_eq])
        (Submodule.subset_span ⟨z, z.2.2, rfl⟩)).mp hradℚ) with ⟨u, ⟨hu₁, hu₃⟩, v, ⟨hv₂, hv₃⟩, huv⟩
      obtain ⟨N₁, u', hN₁, hN₁u⟩ := exists_pos_nat_smul_eq_cast u
      obtain ⟨N₂, v', hN₂, hN₂v⟩ := exists_pos_nat_smul_eq_cast v
      refine ⟨((N₁ * N₂ : ℕ) : ℤ), by positivity, ?_⟩
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      have hEq : ((N₁ * N₂ : ℕ) : ℤ) • (z : SympVec g) = (N₂ : ℤ) • u' + (N₁ : ℤ) • v' :=
        castSympVec_injective g <| by
          simp only [map_smul, map_add, ← Int.cast_smul_eq_zsmul ℚ, Int.cast_mul, Int.cast_natCast,
            ← hN₁u, ← hN₂v, ← huv, smul_add, smul_smul, Nat.cast_mul]; rw [mul_comm (N₁ : ℚ)]
      exact show ((N₁ * N₂ : ℕ) : ℤ) • (z : SympVec g) ∈ (T.L₁ ⊓ T.L₃) ⊔ (T.L₂ ⊓ T.L₃) from
        hEq ▸ Submodule.mem_sup.mpr ⟨_, ⟨T.L₁.smul_mem _ (hcl T.isLag₁.isSaturated hu₁ hN₁u),
          T.L₃.smul_mem _ (hcl T.isLag₃.isSaturated hu₃ hN₁u)⟩, _, ⟨T.L₂.smul_mem _
          (hcl T.isLag₂.isSaturated hv₂ hN₂v), T.L₃.smul_mem _ (hcl T.isLag₃.isSaturated hv₃ hN₂v)⟩,
          rfl⟩) hw) ha
  exact ⟨hleft, fun b hb ↦ hleft b fun a ↦ (T.wallFormTorsFree_isSymm.eq b a).trans (hb a)⟩
/-! #### Symmetric Triple-Kernel Homology and Canonical Isometry -/
/-- Symmetric triple kernel
$K(T) = \{(x_1, x_2, x_3) \in L_1 \times L_2 \times L_3 \mid x_1 + x_2 + x_3 = 0\}$. -/
def TripleKernel (T : GayKirbyLagrangianTriple g) :
    Submodule ℤ (SympVec g × SympVec g × SympVec g) :=
  ⟨⟨⟨{ t | t.1 ∈ T.L₁ ∧ t.2.1 ∈ T.L₂ ∧ t.2.2 ∈ T.L₃ ∧ t.1 + t.2.1 + t.2.2 = 0 },
    fun ha hb ↦ ⟨T.L₁.add_mem ha.1 hb.1, T.L₂.add_mem ha.2.1 hb.2.1,
      T.L₃.add_mem ha.2.2.1 hb.2.2.1, by dsimp; linear_combination ha.2.2.2 + hb.2.2.2⟩⟩,
    ⟨T.L₁.zero_mem, T.L₂.zero_mem, T.L₃.zero_mem, by simp⟩⟩,
   fun c a ha ↦ ⟨T.L₁.smul_mem c ha.1, T.L₂.smul_mem c ha.2.1, T.L₃.smul_mem c ha.2.2.1, by
     change c • a.1 + c • a.2.1 + c • a.2.2 = 0; rw [← smul_add, ← smul_add, ha.2.2.2, smul_zero]⟩⟩
private def bdry₁₂ (T : GayKirbyLagrangianTriple g) : ↥(T.L₁ ⊓ T.L₂) →ₗ[ℤ] T.TripleKernel :=
  ⟨⟨fun a ↦ ⟨(a.1, -a.1, 0), a.2.1, T.L₂.neg_mem a.2.2, T.L₃.zero_mem, by simp⟩,
    fun _ _ ↦ Subtype.ext (Prod.ext rfl (Prod.ext (neg_add _ _) (add_zero _).symm))⟩,
   fun c a ↦ Subtype.ext (Prod.ext rfl (Prod.ext (smul_neg c a.1).symm (smul_zero c).symm))⟩
private def bdry₂₃ (T : GayKirbyLagrangianTriple g) : ↥(T.L₂ ⊓ T.L₃) →ₗ[ℤ] T.TripleKernel :=
  ⟨⟨fun b ↦ ⟨(0, b.1, -b.1), T.L₁.zero_mem, b.2.1, T.L₃.neg_mem b.2.2, by simp⟩,
    fun _ _ ↦ Subtype.ext (Prod.ext (add_zero _).symm (Prod.ext rfl (neg_add _ _)))⟩,
   fun c a ↦ Subtype.ext (Prod.ext (smul_zero c).symm (Prod.ext rfl (smul_neg c a.1).symm))⟩
private def bdry₃₁ (T : GayKirbyLagrangianTriple g) : ↥(T.L₃ ⊓ T.L₁) →ₗ[ℤ] T.TripleKernel :=
  ⟨⟨fun c ↦ ⟨(-c.1, 0, c.1), T.L₁.neg_mem c.2.2, T.L₂.zero_mem, c.2.1, by simp⟩,
    fun _ _ ↦ Subtype.ext (Prod.ext (neg_add _ _) (Prod.ext (add_zero _).symm rfl))⟩,
   fun k a ↦ Subtype.ext (Prod.ext (smul_neg k a.1).symm (Prod.ext (smul_zero k).symm rfl))⟩
/-- Boundary submodule $B(T) \subseteq K(T)$. -/
def tripleBoundary (T : GayKirbyLagrangianTriple g) : Submodule ℤ T.TripleKernel :=
  LinearMap.range T.bdry₁₂ ⊔ LinearMap.range T.bdry₂₃ ⊔ LinearMap.range T.bdry₃₁
/-- Symmetric triple-kernel homology module $H(T) = K(T) / B(T)$. -/
abbrev TripleHomology (T : GayKirbyLagrangianTriple g) := T.TripleKernel ⧸ T.tripleBoundary
private theorem tripleKernel_symm (T : GayKirbyLagrangianTriple g) (t s : T.TripleKernel) :
    stdSymplecticForm g t.1.1 s.1.2.1 = stdSymplecticForm g s.1.1 t.1.2.1 :=
  wallPairing_symm T t.2.1 t.2.2.1
    ((eq_neg_iff_add_eq_zero.mpr t.2.2.2.2).symm ▸ T.L₃.neg_mem t.2.2.2.1) s.2.1 s.2.2.1
    ((eq_neg_iff_add_eq_zero.mpr s.2.2.2.2).symm ▸ T.L₃.neg_mem s.2.2.2.1)
private theorem tripleKernel_cyclic (T : GayKirbyLagrangianTriple g) (t s : T.TripleKernel) :
    stdSymplecticForm g t.1.1 s.1.2.1 = stdSymplecticForm g t.1.2.1 s.1.2.2 := by
  have hs3 : s.1.2.2 = -(s.1.1 + s.1.2.1) :=
    eq_neg_iff_add_eq_zero.mpr (by rw [add_comm]; exact s.2.2.2.2)
  rw [hs3, map_neg, map_add, T.isLag₂.isotropic t.2.2.1 s.2.2.1, add_zero,
    stdSymplecticForm_skew g t.1.2.1 s.1.1, neg_neg]; exact tripleKernel_symm T t s
private def triplePreForm (T : GayKirbyLagrangianTriple g) : LinearMap.BilinForm ℤ T.TripleKernel :=
  LinearMap.mk₂ ℤ (fun t s ↦ stdSymplecticForm g t.1.1 s.1.2.1)
    (fun _ _ _ ↦ LinearMap.BilinForm.add_left _ _ _)
    (fun _ _ _ ↦ LinearMap.BilinForm.smul_left _ _ _) (fun _ _ _ ↦ map_add _ _ _)
    (fun _ _ _ ↦ by simp only [SetLike.val_smul, Prod.smul_snd, Prod.smul_fst, map_smul])
private theorem triplePreForm_bdry_left (T : GayKirbyLagrangianTriple g)
    {t : T.TripleKernel} (ht : t ∈ T.tripleBoundary) (s : T.TripleKernel) :
    T.triplePreForm t s = 0 := by
  change t ∈ LinearMap.ker (T.triplePreForm.flip s)
  refine (sup_le (sup_le ?_ ?_) ?_ : T.tripleBoundary ≤ _) ht <;> rintro _ ⟨x, rfl⟩
  · exact T.isLag₂.isotropic x.2.2 s.2.2.1
  · change stdSymplecticForm g 0 _ = 0; simp
  · exact (tripleKernel_cyclic T _ s).trans (by change stdSymplecticForm g 0 _ = 0; simp)
/-- **Symmetric triple-kernel intersection form** on `T.TripleHomology`. -/
def tripleForm (T : GayKirbyLagrangianTriple g) : LinearMap.BilinForm ℤ T.TripleHomology :=
  liftSymmBilinQ T.tripleBoundary T.triplePreForm ⟨fun t s ↦ tripleKernel_symm T t s⟩
    fun _ ht s ↦ triplePreForm_bdry_left T ht s
@[simp] theorem tripleForm_mk (T : GayKirbyLagrangianTriple g) (t s : T.TripleKernel) :
    T.tripleForm (Submodule.Quotient.mk t) (Submodule.Quotient.mk s) =
      stdSymplecticForm g t.1.1 s.1.2.1 := by unfold tripleForm liftSymmBilinQ triplePreForm; rfl
/-- The triple-kernel intersection form `T.tripleForm` is symmetric. -/
theorem tripleForm_isSymm (T : GayKirbyLagrangianTriple g) : T.tripleForm.IsSymm :=
  liftSymmBilinQ_isSymm _ _ _ _
private def tripleToWallPre (T : GayKirbyLagrangianTriple g) : T.TripleKernel →ₗ[ℤ] T.WallModule :=
  ⟨⟨fun t ↦ Submodule.Quotient.mk ⟨-t.1.2.2, Submodule.mem_sup.mpr ⟨t.1.1, t.2.1, t.1.2.1, t.2.2.1,
      eq_neg_iff_add_eq_zero.mpr t.2.2.2.2⟩, T.L₃.neg_mem t.2.2.2.1⟩,
    fun _ _ ↦ by rw [← Submodule.Quotient.mk_add]; exact congrArg _ (Subtype.ext (neg_add _ _))⟩,
   fun c t ↦ by simp only [RingHom.id_apply, ← Submodule.Quotient.mk_smul]
                exact congrArg _ (Subtype.ext (smul_neg c t.1.2.2).symm)⟩
private def tripleToWallLin (T : GayKirbyLagrangianTriple g) :
    T.TripleHomology →ₗ[ℤ] T.WallModule :=
  Submodule.liftQ T.tripleBoundary T.tripleToWallPre fun t ht ↦ LinearMap.mem_ker.mpr <| by
    have mk0 {s : T.TripleKernel} (hs : -s.1.2.2 ∈ (T.L₁ ⊓ T.L₃) ⊔ (T.L₂ ⊓ T.L₃)) :
        T.tripleToWallPre s = 0 := (Submodule.Quotient.mk_eq_zero T.wallNullSubmodule).mpr hs
    rcases Submodule.mem_sup.mp ht with ⟨u, hu, _, ⟨c, rfl⟩, rfl⟩
    rcases Submodule.mem_sup.mp hu with ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
    rw [map_add, map_add,
      mk0 (show -(0 : SympVec g) ∈ _ by rw [neg_zero]; exact Submodule.zero_mem _),
      mk0 (show -(-b.1) ∈ _ by rw [neg_neg]; exact Submodule.mem_sup_right ⟨b.2.1, b.2.2⟩),
      mk0 (Submodule.mem_sup_left ⟨T.L₁.neg_mem c.2.2, T.L₃.neg_mem c.2.1⟩), add_zero, add_zero]
private theorem tripleToWallLin_bijective (T : GayKirbyLagrangianTriple g) :
    Function.Bijective T.tripleToWallLin := by
  refine ⟨(injective_iff_map_eq_zero _).mpr fun q hq ↦ Quotient.inductionOn' q (fun t ht ↦ ?_) hq,
    fun w ↦ Quotient.inductionOn' w fun z ↦ ?_⟩
  · change T.tripleToWallPre t = 0 at ht
    rw [tripleToWallPre, LinearMap.coe_mk, AddHom.coe_mk, Submodule.Quotient.mk_eq_zero] at ht
    rcases Submodule.mem_sup.mp ht with ⟨u, ⟨hu₁, hu₃⟩, v, ⟨hv₂, hv₃⟩, huv⟩
    have huv' : u + v = -t.1.2.2 := huv
    have hdiff : t.1.1 - u = v - t.1.2.1 := sub_eq_sub_iff_add_eq_add.mpr
      (by rw [add_comm v, huv']; exact eq_neg_iff_add_eq_zero.mpr t.2.2.2.2)
    have heq : t = T.bdry₁₂ ⟨t.1.1 - u, T.L₁.sub_mem t.2.1 hu₁, hdiff ▸ T.L₂.sub_mem hv₂ t.2.2.1⟩
        + T.bdry₃₁ ⟨-u, T.L₃.neg_mem hu₃, T.L₁.neg_mem hu₁⟩ + T.bdry₂₃ ⟨v, hv₂, hv₃⟩ :=
      Subtype.ext (Prod.ext (by simp [bdry₁₂, bdry₃₁, bdry₂₃]) (Prod.ext
        (by change t.1.2.1 = -(t.1.1 - u) + 0 + v; rw [hdiff]; abel)
        (by change t.1.2.2 = 0 + (-u) + (-v); rw [← neg_neg t.1.2.2, ← huv']; abel)))
    exact (Submodule.Quotient.mk_eq_zero _).mpr <| heq ▸ T.tripleBoundary.add_mem
      (T.tripleBoundary.add_mem (Submodule.mem_sup_left (Submodule.mem_sup_left ⟨_, rfl⟩))
        (Submodule.mem_sup_right ⟨_, rfl⟩))
      (Submodule.mem_sup_left (Submodule.mem_sup_right ⟨_, rfl⟩))
  · rcases Submodule.mem_sup.mp z.2.1 with ⟨x₁, hx₁, x₂, hx₂, hz⟩
    exact ⟨Submodule.Quotient.mk ⟨(x₁, x₂, -z.1), hx₁, hx₂, T.L₃.neg_mem z.2.2,
      by rw [hz, add_neg_cancel]⟩, congrArg Submodule.Quotient.mk (Subtype.ext (neg_neg z.1))⟩
private def wallToTripleEquiv (T : GayKirbyLagrangianTriple g) :
    T.WallModule ≃ₗ[ℤ] T.TripleHomology :=
  (LinearEquiv.ofBijective T.tripleToWallLin T.tripleToWallLin_bijective).symm
private theorem tripleToWallLin_map_form (T : GayKirbyLagrangianTriple g) (a b : T.TripleHomology) :
    T.wallForm (T.tripleToWallLin a) (T.tripleToWallLin b) = T.tripleForm a b :=
  Quotient.inductionOn₂' a b fun t s ↦ by
    let mkz (u : T.TripleKernel) : T.wallAmbient := ⟨-u.1.2.2,
      Submodule.mem_sup.mpr ⟨u.1.1, u.2.1, u.1.2.1, u.2.2.1, eq_neg_iff_add_eq_zero.mpr u.2.2.2.2⟩,
      T.L₃.neg_mem u.2.2.2.1⟩
    change T.wallForm (Submodule.Quotient.mk (mkz t)) (Submodule.Quotient.mk (mkz s)) =
      T.tripleForm (Submodule.Quotient.mk t) (Submodule.Quotient.mk s)
    rw [wallForm_mk, tripleForm_mk, wallPreForm_apply_decomp T t.2.1 t.2.2.1
      (eq_neg_iff_add_eq_zero.mpr t.2.2.2.2) s.2.1 (eq_neg_iff_add_eq_zero.mpr s.2.2.2.2)]
end GayKirbyLagrangianTriple
/-- **Wall–Maslov canonical isometry** (explicit equivalence): Wall's triple-Lagrangian form on
`((L₁ + L₂) ∩ L₃) / ((L₁ ∩ L₃) + (L₂ ∩ L₃))` is canonically isometric to the symmetric
triple-kernel homology intersection form on `K(L₁, L₂, L₃) / B(L₁, L₂, L₃)`. -/
def wallTripleMaslovIso {g : ℕ} (T : GayKirbyLagrangianTriple g) :
    T.wallForm.IsometryEquiv T.tripleForm :=
  ⟨T.wallToTripleEquiv, fun w w' ↦ by
    have h (x) : T.tripleToWallLin (T.wallToTripleEquiv x) = x :=
      T.wallToTripleEquiv.symm_apply_apply x
    change T.tripleForm (T.wallToTripleEquiv w) (T.wallToTripleEquiv w') = T.wallForm w w'
    rw [← T.tripleToWallLin_map_form, h w, h w']⟩
/-- **Wall–Maslov canonical isometry**: Wall's triple-Lagrangian intersection form is isometric
to the triple-kernel homology intersection form. -/
theorem wallTripleMaslov_intersectionForm_iso {g : ℕ} (T : GayKirbyLagrangianTriple g) :
    Nonempty (T.wallForm.IsometryEquiv T.tripleForm) := ⟨wallTripleMaslovIso T⟩
namespace GayKirbyLagrangianTriple
variable {g g₁ g₂ : ℕ}
/-! #### Symmetries: Cyclic Invariance, Orientation Reversal, Direct Sum, and Stabilization -/
private def rotKEquiv (T : GayKirbyLagrangianTriple g) :
    T.TripleKernel ≃ₗ[ℤ] T.rotate.TripleKernel :=
  ⟨⟨⟨fun t ↦ ⟨(t.1.2.1, t.1.2.2, t.1.1), t.2.2.1, t.2.2.2.1, t.2.1,
      by rw [add_comm _ t.1.1, ← add_assoc]; exact t.2.2.2.2⟩, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩,
    fun t ↦ ⟨(t.1.2.2, t.1.1, t.1.2.1), t.2.2.2.1, t.2.1, t.2.2.1,
      by rw [add_assoc, add_comm t.1.2.2]; exact t.2.2.2.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
private def tripleRotateEquiv (T : GayKirbyLagrangianTriple g) :
    T.TripleHomology ≃ₗ[ℤ] T.rotate.TripleHomology :=
  Submodule.Quotient.equiv T.tripleBoundary T.rotate.tripleBoundary T.rotKEquiv <| le_antisymm
    (Submodule.map_le_iff_le_comap.mpr <| sup_le (sup_le
      (by rintro _ ⟨a, rfl⟩; exact Submodule.mem_sup_right ⟨a, rfl⟩)
      (by rintro _ ⟨b, rfl⟩; exact Submodule.mem_sup_left (Submodule.mem_sup_left ⟨b, rfl⟩)))
      (by rintro _ ⟨c, rfl⟩; exact Submodule.mem_sup_left (Submodule.mem_sup_right ⟨c, rfl⟩)))
    (sup_le (sup_le
      (by rintro _ ⟨a, rfl⟩
          exact ⟨T.bdry₂₃ a, Submodule.mem_sup_left (Submodule.mem_sup_right ⟨_, rfl⟩), rfl⟩)
      (by rintro _ ⟨b, rfl⟩; exact ⟨T.bdry₃₁ b, Submodule.mem_sup_right ⟨_, rfl⟩, rfl⟩))
      (by rintro _ ⟨c, rfl⟩
          exact ⟨T.bdry₁₂ c, Submodule.mem_sup_left (Submodule.mem_sup_left ⟨_, rfl⟩), rfl⟩))
/-- Cyclic shift isometry `T.tripleForm.IsometryEquiv T.rotate.tripleForm`. -/
def tripleFormRotateIso (T : GayKirbyLagrangianTriple g) :
    T.tripleForm.IsometryEquiv T.rotate.tripleForm :=
  ⟨T.tripleRotateEquiv, fun a b ↦ Quotient.inductionOn₂' a b fun t s ↦ by
    change T.rotate.tripleForm (T.tripleRotateEquiv (Submodule.Quotient.mk t))
        (T.tripleRotateEquiv (Submodule.Quotient.mk s)) = _
    simp only [tripleRotateEquiv, Submodule.Quotient.equiv_apply, Submodule.mapQ_apply,
      tripleForm_mk]; exact (tripleKernel_cyclic T t s).symm⟩
/-- **Cyclic invariance**: rotating $(L_1, L_2, L_3) \mapsto (L_2, L_3, L_1)$ preserves Wall's
form up to isometry. -/
def wallFormRotateIso (T : GayKirbyLagrangianTriple g) :
    T.wallForm.IsometryEquiv T.rotate.wallForm :=
  (wallTripleMaslovIso T).trans ((tripleFormRotateIso T).trans (wallTripleMaslovIso T.rotate).symm)
private def swapWallEquiv (T : GayKirbyLagrangianTriple g) : T.swap.WallModule ≃ₗ[ℤ] T.WallModule :=
  let eAmb := LinearEquiv.ofEq _ T.wallAmbient (by simp [wallAmbient, swap, sup_comm])
  Submodule.Quotient.equiv T.swap.wallNullSubmodule T.wallNullSubmodule eAmb <| by
    ext z; simp only [Submodule.mem_map, wallNullSubmodule, Submodule.mem_comap,
      Submodule.coe_subtype]
    exact ⟨fun ⟨w, hw, hweq⟩ ↦ by rw [← congrArg Subtype.val hweq, sup_comm]; exact hw,
      fun hz ↦ ⟨eAmb.symm z, by change z.1 ∈ (T.L₂ ⊓ T.L₃) ⊔ (T.L₁ ⊓ T.L₃); rwa [sup_comm],
        eAmb.apply_symm_apply z⟩⟩
/-- **Orientation reversal**: swapping $(L_1, L_2, L_3) \mapsto (L_2, L_1, L_3)$ negates Wall's
intersection form. -/
def wallFormSwapIso (T : GayKirbyLagrangianTriple g) :
    T.swap.wallForm.IsometryEquiv (-T.wallForm) :=
  ⟨T.swapWallEquiv, fun w w' ↦ Quotient.inductionOn₂' w w' fun z z' ↦ by
    have hz12 : z.1 ∈ T.L₁ ⊔ T.L₂ := sup_comm T.L₂ T.L₁ ▸ z.2.1
    have hz12' : z'.1 ∈ T.L₁ ⊔ T.L₂ := sup_comm T.L₂ T.L₁ ▸ z'.2.1
    rcases Submodule.mem_sup.mp hz12 with ⟨x₁, hx₁, x₂, hx₂, hz⟩
    rcases Submodule.mem_sup.mp hz12' with ⟨x₁', hx₁', x₂', hx₂', hz'⟩
    change -T.wallPreForm ⟨z.1, hz12, z.2.2⟩ ⟨z'.1, hz12', z'.2.2⟩ = T.swap.wallPreForm z z'
    rw [wallPreForm_apply_decomp T hx₁ hx₂ hz hx₁' hz',
      wallPreForm_apply_decomp T.swap hx₂ hx₁ (add_comm x₁ x₂ ▸ hz) hx₂' (add_comm x₁' x₂' ▸ hz'),
      stdSymplecticForm_skew g x₂ x₁',
      wallPairing_symm T hx₁' hx₂' (hz'.symm ▸ z'.2.2) hx₁ hx₂ (hz.symm ▸ z.2.2)]⟩
private def directSumAmbEquiv (T₁ : GayKirbyLagrangianTriple g₁)
    (T₂ : GayKirbyLagrangianTriple g₂) :
    (T₁.directSum T₂).wallAmbient ≃ₗ[ℤ] T₁.wallAmbient × T₂.wallAmbient :=
  (LinearEquiv.ofEq _ _ (by simp only [wallAmbient, directSum, directSumSubmodule_sup,
    directSumSubmodule_inf])).trans (directSumSubmoduleEquiv T₁.wallAmbient T₂.wallAmbient)
private def directSumWallEquiv (T₁ : GayKirbyLagrangianTriple g₁)
    (T₂ : GayKirbyLagrangianTriple g₂) :
    (T₁.directSum T₂).WallModule ≃ₗ[ℤ] T₁.WallModule × T₂.WallModule :=
  (Submodule.Quotient.equiv (T₁.directSum T₂).wallNullSubmodule
    (T₁.wallNullSubmodule.prod T₂.wallNullSubmodule) (directSumAmbEquiv T₁ T₂) (by
      have hnull : ((T₁.directSum T₂).L₁ ⊓ (T₁.directSum T₂).L₃) ⊔
          ((T₁.directSum T₂).L₂ ⊓ (T₁.directSum T₂).L₃) = directSumSubmodule
            ((T₁.L₁ ⊓ T₁.L₃) ⊔ (T₁.L₂ ⊓ T₁.L₃)) ((T₂.L₁ ⊓ T₂.L₃) ⊔ (T₂.L₂ ⊓ T₂.L₃)) := by
        simp only [directSum, directSumSubmodule_inf, directSumSubmodule_sup]
      ext ⟨z₁, z₂⟩; simp only [Submodule.mem_map, Submodule.mem_prod, wallNullSubmodule,
        Submodule.mem_comap, Submodule.coe_subtype]
      refine ⟨fun ⟨z, hz, hzeq⟩ ↦ ?_, fun ⟨h₁, h₂⟩ ↦
        ⟨(directSumAmbEquiv T₁ T₂).symm (z₁, z₂), ?_, LinearEquiv.apply_symm_apply _ _⟩⟩
      · rw [hnull, mem_directSumSubmodule] at hz
        exact ⟨congrArg (fun p ↦ p.1.1) hzeq ▸ hz.1, congrArg (fun p ↦ p.2.1) hzeq ▸ hz.2⟩
      · change (sympAdd g₁ g₂).symm (z₁.1, z₂.1) ∈ _
        rw [hnull, directSum_fst]; exact ⟨h₁, h₂⟩)).trans
    (Submodule.quotientProdEquiv T₁.wallNullSubmodule T₂.wallNullSubmodule)
/-- **Connected-sum additivity**: Wall's intersection form of a direct sum is isometric to the
orthogonal direct sum of the two forms. -/
def wallFormDirectSumIso (T₁ : GayKirbyLagrangianTriple g₁) (T₂ : GayKirbyLagrangianTriple g₂) :
    (T₁.directSum T₂).wallForm.IsometryEquiv (T₁.wallForm.prod T₂.wallForm) :=
  ⟨directSumWallEquiv T₁ T₂, fun w w' ↦ Quotient.inductionOn₂' w w' fun z z' ↦ by
    rcases Submodule.mem_sup.mp z.2.1 with ⟨x₁, hx₁, x₂, hx₂, hz⟩
    rcases Submodule.mem_sup.mp z'.2.1 with ⟨x₁', hx₁', x₂', _, hz'⟩
    have hto (u : (T₁.directSum T₂).wallAmbient) :
        directSumWallEquiv T₁ T₂ (Submodule.Quotient.mk u) =
        (Submodule.Quotient.mk (directSumAmbEquiv T₁ T₂ u).1,
         Submodule.Quotient.mk (directSumAmbEquiv T₁ T₂ u).2) := by
      rw [directSumWallEquiv, LinearEquiv.trans_apply, Submodule.Quotient.equiv_apply,
        Submodule.mapQ_apply, Submodule.quotientProdEquiv_apply_mk]; rfl
    change (T₁.wallForm.prod T₂.wallForm) (directSumWallEquiv T₁ T₂ (Submodule.Quotient.mk z))
        (directSumWallEquiv T₁ T₂ (Submodule.Quotient.mk z')) =
      (T₁.directSum T₂).wallForm (Submodule.Quotient.mk z) (Submodule.Quotient.mk z')
    rw [hto z, hto z', LinearMap.BilinForm.prod_apply, wallForm_mk, wallForm_mk, wallForm_mk,
      wallPreForm_apply_decomp (T₁.directSum T₂) hx₁ hx₂ hz hx₁' hz',
      wallPreForm_apply_decomp T₁ hx₁.1 hx₂.1 (by rw [← Prod.fst_add, ← map_add, hz]; rfl)
        hx₁'.1 (by rw [← Prod.fst_add, ← map_add, hz']; rfl),
      wallPreForm_apply_decomp T₂ hx₁.2 hx₂.2 (by rw [← Prod.snd_add, ← map_add, hz]; rfl)
        hx₁'.2 (by rw [← Prod.snd_add, ← map_add, hz']; rfl)]
    have hmap := (sympVecAddEquiv g₁ g₂).map_app x₂' x₁
    rwa [LinearMap.BilinForm.prod_apply] at hmap⟩
/-! #### Coordinate Lagrangians and Balanced $(3; 1, 1, 1)$-Stabilization -/
private def coordLag (b : Fin g → Bool) : Submodule ℤ (SympVec g) :=
  ⟨⟨⟨{ u | ∀ i, if b i then u (.inl i) = 0 else u (.inr i) = 0 },
    fun hu hv i ↦ by have := hu i; have := hv i; cases h : b i <;> simp_all⟩,
    fun i ↦ by cases b i <;> rfl⟩, fun _ _ hu i ↦ by have := hu i; cases h : b i <;> simp_all⟩
private theorem isIntegralLagrangian_coordLag (b : Fin g → Bool) :
    IsIntegralLagrangian g (coordLag b) := fun x ↦ ⟨fun hx i ↦ by
    cases h : b i
    · simpa [stdSymplecticForm_apply, Finset.sum_ite_eq', h] using
        hx (sympE i) fun j ↦ by cases hbj : b j <;> by_cases hj : j = i <;> simp_all
    · simpa [stdSymplecticForm_apply, Finset.sum_ite_eq', h] using
        hx (sympF i) fun j ↦ by cases hbj : b j <;> by_cases hj : j = i <;> simp_all,
  fun hx y hy ↦ by
    rw [stdSymplecticForm_apply]; refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hi := hx i; have hj := hy i; cases h : b i <;> simp [h] at hi hj <;> simp [hi, hj]⟩
private theorem isSaturated_coordLag_sup (b₁ b₂ : Fin g → Bool) :
    IsSaturatedSubmodule (coordLag b₁ ⊔ coordLag b₂) := fun n v hn hnv ↦ by
  rcases Submodule.mem_sup.mp hnv with ⟨a, ha, b, hb, hab⟩
  let u₁ : SympVec g := Sum.elim (fun i ↦ if b₁ i then 0 else v (.inl i))
    (fun i ↦ if b₁ i then v (.inr i) else 0)
  let u₂ : SympVec g := Sum.elim (fun i ↦ if b₁ i && !b₂ i then v (.inl i) else 0)
    (fun i ↦ if !b₁ i && b₂ i then v (.inr i) else 0)
  refine Submodule.mem_sup.mpr ⟨u₁, fun i ↦ by cases h : b₁ i <;> simp [u₁, h],
    u₂, fun i ↦ by cases h1 : b₁ i <;> cases h2 : b₂ i <;> simp [u₂, h1, h2], ?_⟩
  ext x; have h0 := congrFun hab x; rcases x with i | i <;>
    have ha' := ha i <;> have hb' := hb i <;> cases h1 : b₁ i <;> cases h2 : b₂ i <;>
    simp only [u₁, u₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Sum.elim_inl, Sum.elim_inr,
      h1, h2, Bool.false_eq_true, Bool.not_true, Bool.not_false, Bool.and_true, Bool.and_false,
      ↓reduceIte, add_zero, zero_add] at ha' hb' h0 ⊢ <;>
    exact ((mul_eq_zero.mp (by rw [← h0, ha', hb', add_zero])).resolve_left hn).symm
private def coordLagTriple (b₁ b₂ b₃ : Fin g → Bool) : GayKirbyLagrangianTriple g :=
  ⟨coordLag b₁, coordLag b₂, coordLag b₃, isIntegralLagrangian_coordLag b₁,
   isIntegralLagrangian_coordLag b₂, isIntegralLagrangian_coordLag b₃,
   isSaturated_coordLag_sup b₁ b₂, isSaturated_coordLag_sup b₂ b₃, isSaturated_coordLag_sup b₃ b₁⟩
private theorem finrank_coordLag_inf (b₁ b₂ : Fin g → Bool) :
    finrank ℤ ↥(coordLag b₁ ⊓ coordLag b₂) = Fintype.card {i : Fin g // b₁ i = b₂ i} := by
  let e : ↥(coordLag b₁ ⊓ coordLag b₂) ≃ₗ[ℤ] ({i : Fin g // b₁ i = b₂ i} → ℤ) :=
    ⟨⟨⟨fun u i ↦ if b₁ i.1 then u.1 (.inr i.1) else u.1 (.inl i.1),
      fun _ _ ↦ by ext ⟨i, _⟩; dsimp; cases b₁ i <;> simp⟩,
     fun _ _ ↦ by ext ⟨i, _⟩; dsimp; cases b₁ i <;> simp⟩,
     fun f ↦ ⟨Sum.elim (fun i ↦ if h : b₁ i = b₂ i then if b₁ i then 0 else f ⟨i, h⟩ else 0)
       (fun i ↦ if h : b₁ i = b₂ i then if b₁ i then f ⟨i, h⟩ else 0 else 0),
       ⟨fun i ↦ by cases h : b₁ i <;> simp [h],
        fun i ↦ by cases h1 : b₁ i <;> cases h2 : b₂ i <;> simp [h1, h2]⟩⟩,
     fun ⟨u, hu1, hu2⟩ ↦ Subtype.ext <| funext fun x ↦ by
       rcases x with i | i <;>
         (have := hu1 i; have := hu2 i; cases h1 : b₁ i <;> cases h2 : b₂ i <;> simp_all),
     fun f ↦ by ext ⟨i, _⟩; dsimp; split_ifs <;> simp_all⟩
  rw [e.finrank_eq, finrank_fintype_fun_eq_card]
private def maskVec {g : ℕ} (p : Fin g → Bool) (w : SympVec g) : SympVec g :=
  Sum.elim (fun i ↦ if p i then w (.inl i) else 0) (fun i ↦ if p i then w (.inr i) else 0)
private theorem maskVec_mem_coordLag_of {p b b' : Fin g → Bool} {w : SympVec g}
    (hw : w ∈ coordLag b') (hp : ∀ i, p i = true → b i = b' i) : maskVec p w ∈ coordLag b := by
  intro i; have := hw i; cases hpi : p i
  · cases b i <;> simp [maskVec, hpi]
  · have := hp i hpi; cases hb : b i <;> simp_all [maskVec]
private theorem subsingleton_wallModule_coordLagTriple (b₁ b₂ b₃ : Fin g → Bool) :
    Subsingleton (coordLagTriple b₁ b₂ b₃).WallModule := by
  have hzero (w : (coordLagTriple b₁ b₂ b₃).wallAmbient) :
      Submodule.Quotient.mk (p := (coordLagTriple b₁ b₂ b₃).wallNullSubmodule) w = 0 := by
    rw [Submodule.Quotient.mk_eq_zero]; rcases Submodule.mem_sup.mp w.2.1 with ⟨a, ha, b, hb, hab⟩
    let p₁ (i : Fin g) : Bool := b₁ i == b₃ i
    let p₂ (i : Fin g) : Bool := !(b₁ i == b₃ i) && (b₂ i == b₃ i)
    refine Submodule.mem_sup.mpr ⟨maskVec p₁ w.1,
      ⟨maskVec_mem_coordLag_of w.2.2 (fun i hi ↦ by simpa [p₁] using hi),
       maskVec_mem_coordLag_of w.2.2 (fun _ _ ↦ rfl)⟩, maskVec p₂ w.1,
      ⟨maskVec_mem_coordLag_of w.2.2 (fun i hi ↦ by
          simp only [p₂, Bool.and_eq_true, beq_iff_eq] at hi; exact hi.2),
       maskVec_mem_coordLag_of w.2.2 (fun _ _ ↦ rfl)⟩, ?_⟩
    ext x; change (maskVec p₁ w.1 + maskVec p₂ w.1) x = w.1 x
    have hsum := (congrFun hab x).symm; rcases x with i | i <;>
      have ha' := ha i <;> have hb' := hb i <;> have hw3 := w.2.2 i <;>
      cases h1 : b₁ i <;> cases h2 : b₂ i <;> cases h3 : b₃ i <;>
      simp only [maskVec, p₁, p₂, Pi.add_apply, Sum.elim_inl, Sum.elim_inr, h1, h2, h3,
        beq_self_eq_true, Bool.true_beq, Bool.false_beq, Bool.not_true, Bool.not_false,
        Bool.and_self, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        add_zero, zero_add] at ha' hb' hw3 hsum ⊢ <;>
      first | exact hw3.symm | (rw [hsum, ha', hb', add_zero])
  exact ⟨fun x y ↦ Quotient.inductionOn₂' x y fun z z' ↦ (hzero z).trans (hzero z').symm⟩
/-- Genus-$3$ balanced $(3; 1, 1, 1)$ stabilization unit triple for $S^4$. -/
def stabilizationUnitTriple : GayKirbyLagrangianTriple 3 :=
  coordLagTriple ![false, true, false] ![false, false, true] ![true, false, false]
/-- The Wall module of `stabilizationUnitTriple` is trivial (`Subsingleton`). -/
theorem subsingleton_stabilizationUnitTriple_wallModule :
    Subsingleton stabilizationUnitTriple.WallModule := subsingleton_wallModule_coordLagTriple _ _ _
/-- Sector genera of `stabilizationUnitTriple` are $(k_1, k_2, k_3) = (1, 1, 1)$. -/
theorem stabilizationUnitTriple_k : stabilizationUnitTriple.k₁ = 1 ∧
    stabilizationUnitTriple.k₂ = 1 ∧ stabilizationUnitTriple.k₃ = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> (rw [stabilizationUnitTriple, coordLagTriple]; simp only [k₁, k₂, k₃,
    finrank_coordLag_inf]; decide)
/-- **Balanced $(3; 1, 1, 1)$-stabilization** $T \mapsto T \oplus T_{\mathrm{stab}}$. -/
def stabilize (T : GayKirbyLagrangianTriple g) : GayKirbyLagrangianTriple (g + 3) :=
  T.directSum stabilizationUnitTriple
/-- Balanced stabilization increments each sector genus $k_i$ by $1$. -/
theorem stabilize_k (T : GayKirbyLagrangianTriple g) :
    T.stabilize.k₁ = T.k₁ + 1 ∧ T.stabilize.k₂ = T.k₂ + 1 ∧ T.stabilize.k₃ = T.k₃ + 1 :=
  have ⟨h1, h2, h3⟩ := stabilizationUnitTriple_k
  ⟨by rw [stabilize, directSum_k₁, h1], by rw [stabilize, directSum_k₂, h2],
   by rw [stabilize, directSum_k₃, h3]⟩
/-- **Stabilization invariance**: balanced $(3; 1, 1, 1)$-stabilization preserves Wall's form. -/
def wallFormStabilizeIso (T : GayKirbyLagrangianTriple g) :
    T.stabilize.wallForm.IsometryEquiv T.wallForm :=
  let _ := subsingleton_stabilizationUnitTriple_wallModule
  (wallFormDirectSumIso T stabilizationUnitTriple).trans
    ⟨⟨⟨⟨Prod.fst, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩, (·, 0),
      fun p ↦ Prod.ext rfl (Subsingleton.elim 0 p.2), fun _ ↦ rfl⟩,
     fun p _ ↦ by simp [LinearMap.BilinForm.prod_apply, Subsingleton.elim p.2 0]⟩
end GayKirbyLagrangianTriple
/-! #### Explicit Verified Four-Manifold Trisection Examples -/
/-- Standard $(0; 0, 0, 0)$ Gay–Kirby Lagrangian triple for $S^4$. -/
def s4Triple : GayKirbyLagrangianTriple 0 :=
  let hL : IsIntegralLagrangian 0 ⊥ := fun x ↦ ⟨fun _ ↦ Subsingleton.elim x 0, fun _ _ _ ↦ by simp⟩
  let hS : IsSaturatedSubmodule (⊥ ⊔ ⊥ : Submodule ℤ (SympVec 0)) :=
    fun _ v _ _ ↦ (Subsingleton.elim v 0).symm ▸ Submodule.zero_mem _
  ⟨⊥, ⊥, ⊥, hL, hL, hL, hS, hS, hS⟩
/-- Verified invariants for `s4Triple`: trivial Wall module, $k_i = 0$, $\chi = 2$. -/
private theorem s4Triple_witness :
    Subsingleton s4Triple.WallModule ∧ s4Triple.k₁ = 0 ∧ s4Triple.k₂ = 0 ∧ s4Triple.k₃ = 0 ∧
      (trisectionZeroComplex 0 0 0 0).eulerChar = 2 := by
  refine ⟨⟨fun a b ↦ Quotient.inductionOn₂' a b fun x y ↦ congrArg _ (Subsingleton.elim x y)⟩,
    ?_, ?_, ?_, by rw [MorseHandleChainComplex.eulerChar_def]; rfl⟩ <;>
    exact finrank_zero_of_subsingleton
private def matBilinForm {g : ℕ} (A : Matrix (Fin g) (Fin g) ℤ) :
    LinearMap.BilinForm ℤ (Fin g → ℤ) :=
  LinearMap.mk₂ ℤ (fun u v ↦ ∑ i, u i * A.mulVec v i)
    (fun _ _ _ ↦ by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum])
    (fun _ _ _ ↦ by simp only [Matrix.mulVec_add, Pi.add_apply, mul_add, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by simp only [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm,
      Finset.mul_sum])
private def graphLag {g : ℕ} (A : Matrix (Fin g) (Fin g) ℤ) : Submodule ℤ (SympVec g) :=
  ⟨⟨⟨{ u | ∀ i, u (.inr i) = A.mulVec (fun j ↦ u (.inl j)) i },
    fun {u v} hu hv i ↦ by
      change u (.inr i) + v (.inr i) = A.mulVec ((fun j ↦ u (.inl j)) + (fun j ↦ v (.inl j))) i
      rw [Matrix.mulVec_add, Pi.add_apply, hu i, hv i]⟩, fun i ↦ by change 0 = A.mulVec 0 i; simp⟩,
   fun c {u} hu i ↦ by
     change c * u (.inr i) = A.mulVec (c • fun j ↦ u (.inl j)) i
     rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, hu i]⟩
private def graphTriple {g : ℕ} (A : Matrix (Fin g) (Fin g) ℤ) (hSymm : A.IsSymm)
    (hInv : A * A = 1) : GayKirbyLagrangianTriple g :=
  ⟨GayKirbyLagrangianTriple.coordLag (fun _ ↦ false),
   GayKirbyLagrangianTriple.coordLag (fun _ ↦ true), graphLag A,
   GayKirbyLagrangianTriple.isIntegralLagrangian_coordLag _,
   GayKirbyLagrangianTriple.isIntegralLagrangian_coordLag _,
   fun x ↦ ⟨fun hx i ↦ by
      have h0 := hx (Sum.elim (Pi.single i (1 : ℤ)) (fun k ↦ A k i)) fun k ↦ by
        simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      have hs1 : ∑ k : Fin g, x (.inl k) * A k i = A.mulVec (fun j ↦ x (.inl j)) i :=
        Finset.sum_congr rfl fun k _ ↦ by rw [← hSymm.apply k i, mul_comm]
      simp only [stdSymplecticForm_apply, Sum.elim_inl, Sum.elim_inr, Finset.sum_sub_distrib, hs1,
        mul_ite, mul_one, mul_zero, Pi.single_apply, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte] at h0; linarith,
    fun hx y hy ↦ by
      have h1 : ∀ i, x (.inr i) = ∑ j, A i j * x (.inl j) := hx
      have h2 : ∀ i, y (.inr i) = ∑ j, A i j * y (.inl j) := hy
      simp only [stdSymplecticForm_apply, h1, h2, Finset.sum_sub_distrib, Finset.mul_sum,
        Finset.sum_mul]
      rw [Finset.sum_comm (f := fun i j ↦ A i j * x (.inl j) * y (.inl i))]
      exact sub_eq_zero.mpr (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        rw [hSymm.apply j i]; ring)⟩,
   GayKirbyLagrangianTriple.isSaturated_coordLag_sup _ _,
   fun _ v _ _ ↦ Submodule.mem_sup.mpr ⟨Sum.elim 0 (fun i ↦ v (.inr i) -
     A.mulVec (fun j ↦ v (.inl j)) i), fun _ ↦ rfl, Sum.elim (fun i ↦ v (.inl i))
     (A.mulVec (fun j ↦ v (.inl j))), fun _ ↦ rfl, by ext x; cases x <;> simp⟩,
   fun _ v _ _ ↦ Submodule.mem_sup.mpr
     ⟨Sum.elim (A.mulVec (fun j ↦ v (.inr j))) (fun i ↦ v (.inr i)), fun i ↦ by simp [hInv],
      Sum.elim (fun i ↦ v (.inl i) - A.mulVec (fun j ↦ v (.inr j)) i) 0, fun _ ↦ rfl,
      by ext x; cases x <;> simp⟩⟩
private theorem graphTriple_inter_bot {g : ℕ} (A : Matrix (Fin g) (Fin g) ℤ) (hSymm : A.IsSymm)
    (hInv : A * A = 1) : let T := graphTriple A hSymm hInv
    T.L₁ ⊓ T.L₂ = ⊥ ∧ T.L₂ ⊓ T.L₃ = ⊥ ∧ T.L₃ ⊓ T.L₁ = ⊥ := by
  refine ⟨?_, ?_, ?_⟩ <;> ext u <;> simp only [Submodule.mem_inf, Submodule.mem_bot] <;>
    refine ⟨fun ⟨ha, hb⟩ ↦ funext fun x ↦ ?_, fun h ↦ h ▸ ⟨by simp, by simp⟩⟩
  · exact x.casesOn hb ha
  · exact x.casesOn ha fun i ↦ by simp [hb i, show (fun j ↦ u (.inl j)) = 0 from funext ha]
  · have hl : (fun j ↦ u (.inl j)) = 0 := by
      rw [← Matrix.one_mulVec (fun j ↦ u (.inl j)), ← hInv, ← Matrix.mulVec_mulVec,
        show A.mulVec (fun j ↦ u (.inl j)) = 0 from funext fun i ↦ (ha i).symm.trans (hb i),
        Matrix.mulVec_zero]
    exact x.casesOn (congrFun hl) hb
private theorem graphTriple_k {g : ℕ} (A : Matrix (Fin g) (Fin g) ℤ) (hSymm : A.IsSymm)
    (hInv : A * A = 1) : (graphTriple A hSymm hInv).k₁ = 0 ∧
      (graphTriple A hSymm hInv).k₂ = 0 ∧ (graphTriple A hSymm hInv).k₃ = 0 :=
  have ⟨h12, h23, h31⟩ := graphTriple_inter_bot A hSymm hInv
  ⟨by rw [GayKirbyLagrangianTriple.k₁, h12, finrank_bot],
   by rw [GayKirbyLagrangianTriple.k₂, h23, finrank_bot],
   by rw [GayKirbyLagrangianTriple.k₃, h31, finrank_bot]⟩
private def graphTripleWallFormIso {g : ℕ} (A : Matrix (Fin g) (Fin g) ℤ) (hSymm : A.IsSymm)
    (hInv : A * A = 1) : (graphTriple A hSymm hInv).wallForm.IsometryEquiv (matBilinForm A) :=
  have hnull : (graphTriple A hSymm hInv).wallNullSubmodule = ⊥ := by
    have ⟨_, h23, h31⟩ := graphTriple_inter_bot A hSymm hInv
    ext z; simp only [GayKirbyLagrangianTriple.wallNullSubmodule,
      inf_comm (graphTriple A hSymm hInv).L₁, h31, h23, bot_sup_eq, Submodule.mem_comap,
      Submodule.coe_subtype, Submodule.mem_bot, ZeroMemClass.coe_eq_zero]
  let e : (graphTriple A hSymm hInv).wallPreForm.IsometryEquiv (matBilinForm A) :=
    ⟨⟨⟨⟨fun z i ↦ z.1 (.inl i), fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩,
      fun f ↦ ⟨Sum.elim f (A.mulVec f), Submodule.mem_sup.mpr ⟨Sum.elim f 0, fun _ ↦ rfl,
        Sum.elim 0 (A.mulVec f), fun _ ↦ rfl, by ext x; cases x <;> simp⟩, fun _ ↦ rfl⟩,
      fun z ↦ Subtype.ext <| funext fun x ↦ x.casesOn (fun _ ↦ rfl) fun i ↦ (z.2.2 i).symm,
      fun _ ↦ rfl⟩,
     fun z z' ↦ by
      rw [GayKirbyLagrangianTriple.wallPreForm_apply_left (graphTriple A hSymm hInv)
        (x₁ := Sum.elim (fun i ↦ z.1 (.inl i)) 0) (x₂ := Sum.elim 0 (fun i ↦ z.1 (.inr i)))
        (fun _ ↦ rfl) (fun _ ↦ rfl) (by ext x; cases x <;> simp), stdSymplecticForm_apply]
      dsimp [matBilinForm]; exact Finset.sum_congr rfl fun i _ ↦ by simp [z'.2.2 i]⟩
  ⟨(Submodule.quotEquivOfEqBot _ hnull).trans e.toLinearEquiv,
   fun w w' ↦ Quotient.inductionOn₂' w w' fun z z' ↦ e.map_app z' z⟩
private def fin1MatIso (A : Matrix (Fin 1) (Fin 1) ℤ) (B : LinearMap.BilinForm ℤ ℤ)
    (hB : ∀ u v : ℤ, B u v = u * (A 0 0 * v)) : (matBilinForm A).IsometryEquiv B :=
  ⟨⟨⟨⟨(· 0), fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩, fun c _ ↦ c,
    fun _ ↦ funext fun i ↦ by fin_cases i; rfl, fun _ ↦ rfl⟩,
   fun _ _ ↦ by simp [hB, matBilinForm, Matrix.mulVec, dotProduct]⟩
/-- Standard $(1; 0, 0, 0)$ Gay–Kirby Lagrangian triple for $\mathbb{CP}^2$. -/
def cp2Triple : GayKirbyLagrangianTriple 1 := graphTriple !![1] (by decide) (by decide)
/-- Wall's intersection form of `cp2Triple` is isometric to $\langle +1 \rangle$ on $\mathbb{Z}$. -/
def cp2TripleWallFormIso : cp2Triple.wallForm.IsometryEquiv (LinearMap.mul ℤ ℤ) :=
  (graphTripleWallFormIso _ _ _).trans (fin1MatIso !![1] (LinearMap.mul ℤ ℤ) fun _ _ ↦ by simp)
/-- Verified invariants for `cp2Triple`: $k_i = 0$ and $\chi = 3$. -/
theorem cp2Triple_invariants : cp2Triple.k₁ = 0 ∧ cp2Triple.k₂ = 0 ∧ cp2Triple.k₃ = 0 ∧
    (trisectionZeroComplex 1 0 0 0).eulerChar = 3 :=
  have ⟨h1, h2, h3⟩ := graphTriple_k !![1] (by decide) (by decide)
  ⟨h1, h2, h3, by rw [MorseHandleChainComplex.eulerChar_def]; rfl⟩
/-- Standard $(1; 0, 0, 0)$ Gay–Kirby Lagrangian triple for $\overline{\mathbb{CP}}^2$. -/
def cp2BarTriple : GayKirbyLagrangianTriple 1 := graphTriple !![-1] (by decide) (by decide)
/-- Wall's intersection form of `cp2BarTriple` is isometric to $\langle -1 \rangle$. -/
def cp2BarTripleWallFormIso : cp2BarTriple.wallForm.IsometryEquiv (-LinearMap.mul ℤ ℤ) :=
  (graphTripleWallFormIso _ _ _).trans (fin1MatIso !![-1] (-LinearMap.mul ℤ ℤ) fun _ _ ↦ by simp)
/-- Symmetric hyperbolic plane bilinear form $H((a, b), (c, d)) = ad + bc$. -/
def hyperbolicSymForm : LinearMap.BilinForm ℤ (ℤ × ℤ) :=
  LinearMap.mk₂ ℤ (fun p q ↦ p.1 * q.2 + p.2 * q.1) (fun _ _ _ ↦ by simp; ring)
    (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)
@[simp, grind =] theorem hyperbolicSymForm_apply (p q : ℤ × ℤ) :
    hyperbolicSymForm p q = p.1 * q.2 + p.2 * q.1 := by unfold hyperbolicSymForm; rfl
/-- Standard $(2; 0, 0, 0)$ Gay–Kirby Lagrangian triple for $S^2 \times S^2$. -/
def s2xS2Triple : GayKirbyLagrangianTriple 2 := graphTriple !![0, 1; 1, 0] (by decide) (by decide)
/-- Wall's intersection form of `s2xS2Triple` is isometric to `hyperbolicSymForm`. -/
def s2xS2TripleWallFormIso : s2xS2Triple.wallForm.IsometryEquiv hyperbolicSymForm :=
  (graphTripleWallFormIso _ _ _).trans
    ⟨⟨⟨⟨fun f ↦ (f 0, f 1), fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩, fun p ↦ ![p.1, p.2],
      fun _ ↦ funext fun i ↦ by fin_cases i <;> rfl, fun _ ↦ rfl⟩,
     fun _ _ ↦ by simp [matBilinForm, Matrix.mulVec, dotProduct, Fin.sum_univ_two]⟩
/-- Verified invariants for `s2xS2Triple`: $k_i = 0$ and $\chi = 4$. -/
theorem s2xS2Triple_invariants : s2xS2Triple.k₁ = 0 ∧ s2xS2Triple.k₂ = 0 ∧ s2xS2Triple.k₃ = 0 ∧
    (trisectionZeroComplex 2 0 0 0).eulerChar = 4 :=
  have ⟨h1, h2, h3⟩ := graphTriple_k !![0, 1; 1, 0] (by decide) (by decide)
  ⟨h1, h2, h3, by rw [MorseHandleChainComplex.eulerChar_def]; rfl⟩
/-- The $(4; 1, 1, 1)$ balanced stabilization of `cp2Triple`. -/
def stabilizedCp2Triple : GayKirbyLagrangianTriple 4 := cp2Triple.stabilize
/-- The stabilized $(4; 1, 1, 1)$ triple of $\mathbb{CP}^2$ has form $\langle +1 \rangle$. -/
def stabilizedCp2TripleWallFormIso :
    stabilizedCp2Triple.wallForm.IsometryEquiv (LinearMap.mul ℤ ℤ) :=
  (GayKirbyLagrangianTriple.wallFormStabilizeIso cp2Triple).trans cp2TripleWallFormIso
/-- Verified invariants for `stabilizedCp2Triple`: $k_i = 1$ and $\chi = 3$. -/
theorem stabilizedCp2Triple_invariants : stabilizedCp2Triple.k₁ = 1 ∧ stabilizedCp2Triple.k₂ = 1 ∧
    stabilizedCp2Triple.k₃ = 1 ∧ (trisectionZeroComplex 4 1 1 1).eulerChar = 3 :=
  have ⟨h1, h2, h3⟩ := cp2Triple.stabilize_k; have ⟨k1, k2, k3, _⟩ := cp2Triple_invariants
  ⟨h1.trans (by omega), h2.trans (by omega), h3.trans (by omega),
    by rw [MorseHandleChainComplex.eulerChar_def]; rfl⟩
end GayKirbyLagrangians
end PaperLib.LowDimTopology.PachnerWuTrisection
