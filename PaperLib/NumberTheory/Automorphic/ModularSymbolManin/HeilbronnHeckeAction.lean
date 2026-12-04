/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import PaperLib.NumberTheory.Automorphic.ModularSymbolManin.ManinSymbolRelations

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Boundary Map, Hecke Cosets, Heilbronn–Merel Matrices, Star Involution, and Birch–Stevens

This module develops the boundary map `∂`, cuspidal modular symbols `S₂(Γ) = ker(∂)`, Hermite
normal form Hecke right-coset matrices and reduced Heilbronn–Merel matrices of prime determinant
`p`, Hecke operators `T_p`, Merel's Condition `(C_p)` and Theorem 2 on Manin symbols, the star
involution `ι = !![-1, 0; 0, 1]` with `M⁺ ⊕ M⁻` splitting, and the Birch–Stevens twisted period
map, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
1. `∂`, `S₂(Γ) = ker(∂)`, and non-cuspidality of `{0, ∞}`.
2. `heckeCosetMatrix`, `IsHeilbronnMerel`, `heilbronnDual`, `H_1` obstruction, `p = 2, 3` lists,
   `SatisfiesMerelCondition`, and `Γ₀(N)` coset permutation.
3. `heckeOp`, `heckeOp_eq_sum_of_coset_reps`, Merel's Theorem 2 (`heckeOp_maninSymbol_eq_merel_sum`,
   `heilbronnMerel_telescoping_sum`), boundary equivariance, and `∂(T_p x) = (p + 1) • ∂(x)`.
4. `starInv`, `ι ∘ T_p = T_p ∘ ι`, `M⁺ ⊕ M⁻` splitting, `birchStevensSum`, parity vanishing,
   non-Hermite `(5, 2)` witness, and concrete realizations/counterexamples.
## References
* L. Merel, *Universal Fourier expansions of modular forms*, LNM **1585**, Springer (1994), 59–94.
* J. E. Cremona, *Algorithms for Modular Elliptic Curves*, 2nd ed., CUP (1997), §§2.4 & 2.11.
* W. A. Stein, *Modular Forms, a Computational Approach*, GSM **79**, AMS (2007), §§8.3–8.4 & 8.6.
* B. Mazur, J. Tate, J. Teitelbaum, *On p-adic analogues of BSD*, Invent. Math. **84** (1986), 1–48.
-/
public section
open Matrix OnePoint
open Matrix.SpecialLinearGroup (mapGL)
open CongruenceSubgroup (Gamma0 Gamma0_mem)
open scoped MatrixGroups BigOperators TensorProduct
namespace PaperLib.NumberTheory.Automorphic.ModularSymbolManin

/-! ### 1. Boundary Homomorphism and Cuspidal Subspace `S₂(Γ) = ker(∂)` -/
section BoundaryAndCuspidal

/-- Free abelian group `Div(ℙ¹(ℚ))` of formal cusp divisors. -/
abbrev CuspDivisor : Type := FreeAbelianGroup Cusp
/-- Degree homomorphism `deg : Div(ℙ¹(ℚ)) →+ ℤ` sending each `[c]` to `1`. -/
@[expose] def cuspDegree : CuspDivisor →+ ℤ := FreeAbelianGroup.lift (fun _ ↦ (1 : ℤ))
@[simp] theorem cuspDegree_of (c : Cusp) : cuspDegree (FreeAbelianGroup.of c) = 1 :=
  FreeAbelianGroup.lift_apply_of _ c
/-- **Universal boundary homomorphism** `∂ : ModularSymbol →+ Div(ℙ¹(ℚ))`, `{α, β} ↦ [β] - [α]`. -/
@[expose] def boundaryUniversal : ModularSymbol →+ CuspDivisor :=
  ModularSymbol.lift (fun α β ↦ FreeAbelianGroup.of β - FreeAbelianGroup.of α) (fun _ _ _ ↦ by abel)
@[simp] theorem boundaryUniversal_modSym (α β : Cusp) :
    boundaryUniversal (modSym α β) = FreeAbelianGroup.of β - FreeAbelianGroup.of α :=
  ModularSymbol.lift_modSym _ _ α β
/-- Every modular symbol maps into degree-`0` cusp divisors: `deg(∂ x) = 0`. -/
theorem cuspDegree_boundaryUniversal (x : ModularSymbol) : cuspDegree (boundaryUniversal x) = 0 :=
  ModularSymbol.induction_on (P := fun y ↦ cuspDegree (boundaryUniversal y) = 0) x
    (by simp) (fun _ _ ↦ by simp) (fun _ hy ↦ by simp [hy]) (fun _ _ hy hz ↦ by simp [hy, hz])
/-- **`GL(2, ℚ)`-equivariance of the universal boundary map**: `∂(g • x) = g • ∂(x)`. -/
theorem boundaryUniversal_gl2_smul (g : GL (Fin 2) ℚ) (x : ModularSymbol) :
    boundaryUniversal (g • x) = FreeAbelianGroup.map (g • ·) (boundaryUniversal x) :=
  congrArg (fun f : ModularSymbol →+ CuspDivisor ↦ f x)
    (ModularSymbol.hom_ext (φ := boundaryUniversal.comp (gl2End g))
      (ψ := (FreeAbelianGroup.map (g • ·)).comp boundaryUniversal) fun _ _ ↦ by simp)
/-- **`SL(2, ℤ)`-equivariance of the universal boundary map**: `∂(g • x) = g • ∂(x)`. -/
theorem boundaryUniversal_sl2_smul (g : SL(2, ℤ)) (x : ModularSymbol) :
    boundaryUniversal (g • x) = FreeAbelianGroup.map (sl2CuspAct g) (boundaryUniversal x) :=
  boundaryUniversal_gl2_smul (mapGL ℚ g) x
/-- Left inverse `Div(ℙ¹(ℚ)) →+ ModularSymbol` sending `[c] ↦ {∞, c}`. -/
@[expose] def divisorToModSym : CuspDivisor →+ ModularSymbol :=
  FreeAbelianGroup.lift (fun c : Cusp ↦ modSym ∞ c)
theorem divisorToModSym_comp_boundaryUniversal :
    divisorToModSym.comp boundaryUniversal = AddMonoidHom.id ModularSymbol :=
  ModularSymbol.hom_ext fun α β ↦ by
    simp only [AddMonoidHom.comp_apply, boundaryUniversal_modSym, map_sub, divisorToModSym,
      FreeAbelianGroup.lift_apply_of, AddMonoidHom.id_apply]
    rw [sub_eq_add_neg, ← modSym_swap, add_comm, modSym_chasles]
/-- On universal `ModularSymbol`, `boundaryUniversal` is injective. -/
theorem boundaryUniversal_injective : Function.Injective boundaryUniversal :=
  Function.LeftInverse.injective fun x ↦
    congrArg (fun f : ModularSymbol →+ ModularSymbol ↦ f x) divisorToModSym_comp_boundaryUniversal
/-- Orbit equivalence relation `c₁ ~ c₂ ↔ ∃ g ∈ Γ, g • c₁ = c₂` on cusps `ℙ¹(ℚ)`. -/
@[expose] noncomputable def cuspOrbitSetoid (Γ : Subgroup SL(2, ℤ)) : Setoid Cusp where
  r c₁ c₂ := ∃ g ∈ Γ, sl2CuspAct g c₁ = c₂
  iseqv := ⟨fun c ↦ ⟨1, Γ.one_mem, sl2CuspAct_one c⟩,
    fun ⟨g, hg, h⟩ ↦ ⟨g⁻¹, Γ.inv_mem hg, by rw [← h, sl2CuspAct_inv_sl2CuspAct]⟩,
    fun ⟨_, h₁, e₁⟩ ⟨_, h₂, e₂⟩ ↦ ⟨_, Γ.mul_mem h₂ h₁, by rw [sl2CuspAct_mul, e₁, e₂]⟩⟩
/-- Set of `Γ`-orbits of cusps `Γ \ ℙ¹(ℚ)`. -/
abbrev CuspOrbit (Γ : Subgroup SL(2, ℤ)) : Type := Quotient (cuspOrbitSetoid Γ)
/-- Canonical projection `ℙ¹(ℚ) → Γ \ ℙ¹(ℚ)`. -/
@[expose] noncomputable def cuspOrbitMk (Γ : Subgroup SL(2, ℤ)) (c : Cusp) : CuspOrbit Γ :=
  Quotient.mk (cuspOrbitSetoid Γ) c
theorem cuspOrbitMk_sl2CuspAct (Γ : Subgroup SL(2, ℤ)) {g : SL(2, ℤ)} (hg : g ∈ Γ) (c : Cusp) :
    cuspOrbitMk Γ (sl2CuspAct g c) = cuspOrbitMk Γ c :=
  (Quotient.sound (show (cuspOrbitSetoid Γ).r c (sl2CuspAct g c) from ⟨g, hg, rfl⟩)).symm
/-- Free abelian group `Div(Γ \ ℙ¹(ℚ))` of cusp divisors for `Γ ≤ SL(2, ℤ)`. -/
abbrev LevelCuspDivisor (Γ : Subgroup SL(2, ℤ)) : Type := FreeAbelianGroup (CuspOrbit Γ)
/-- Degree homomorphism `deg_Γ : Div(Γ \ ℙ¹(ℚ)) →+ ℤ`. -/
@[expose] noncomputable def levelCuspDegree (Γ : Subgroup SL(2, ℤ)) : LevelCuspDivisor Γ →+ ℤ :=
  FreeAbelianGroup.lift (fun _ ↦ (1 : ℤ))
@[simp] theorem levelCuspDegree_of (Γ : Subgroup SL(2, ℤ)) (c : CuspOrbit Γ) :
    levelCuspDegree Γ (FreeAbelianGroup.of c) = 1 := FreeAbelianGroup.lift_apply_of _ c
/-- Level-`Γ` boundary map `∂_Γ : 𝓜₂(Γ) →+ Div(Γ \ ℙ¹(ℚ))`, `{α, β}_Γ ↦ [β]_Γ - [α]_Γ`. -/
@[expose] noncomputable def boundaryMap (Γ : Subgroup SL(2, ℤ)) :
    ModularSymbolQuot Γ →+ LevelCuspDivisor Γ :=
  ModularSymbolQuot.lift ((FreeAbelianGroup.map (cuspOrbitMk Γ)).comp boundaryUniversal)
    (fun g hg x ↦ by
      change FreeAbelianGroup.map (cuspOrbitMk Γ) (boundaryUniversal (g • x)) = _
      rw [boundaryUniversal_sl2_smul, ← AddMonoidHom.comp_apply, ← FreeAbelianGroup.map_comp,
        show cuspOrbitMk Γ ∘ sl2CuspAct g = cuspOrbitMk Γ from
          funext fun c ↦ cuspOrbitMk_sl2CuspAct Γ hg c]; rfl)
@[simp] theorem boundaryMap_modSymQuot (Γ : Subgroup SL(2, ℤ)) (α β : Cusp) :
    boundaryMap Γ (modSymQuot Γ α β) = FreeAbelianGroup.of (cuspOrbitMk Γ β) -
      FreeAbelianGroup.of (cuspOrbitMk Γ α) := by simp [boundaryMap]
/-- Image of `boundaryMap Γ` lies in degree-`0` cusp divisors: `deg_Γ(∂_Γ x) = 0`. -/
theorem levelCuspDegree_boundaryMap (Γ : Subgroup SL(2, ℤ)) (x : ModularSymbolQuot Γ) :
    levelCuspDegree Γ (boundaryMap Γ x) = 0 := congrArg (fun f : _ →+ ℤ ↦ f x)
  (ModularSymbolQuot.hom_ext (φ := (levelCuspDegree Γ).comp (boundaryMap Γ)) (ψ := 0)
    fun _ _ ↦ by simp)
/-- **Cuspidal modular symbol subgroup** `S₂(Γ) = ker(∂_Γ) ≤ ModularSymbolQuot Γ`. -/
@[expose] noncomputable def cuspidalSubgroup (Γ : Subgroup SL(2, ℤ)) :
    AddSubgroup (ModularSymbolQuot Γ) := (boundaryMap Γ).ker
theorem mem_cuspidalSubgroup_iff (Γ : Subgroup SL(2, ℤ)) (x : ModularSymbolQuot Γ) :
    x ∈ cuspidalSubgroup Γ ↔ boundaryMap Γ x = 0 := Iff.rfl
/-- Every symbol `{α, g • α}_Γ` connecting two cusps in the same `Γ`-orbit is cuspidal. -/
theorem modSymQuot_mem_cuspidalSubgroup_of_orbit (Γ : Subgroup SL(2, ℤ)) {g : SL(2, ℤ)}
    (hg : g ∈ Γ) (α : Cusp) : modSymQuot Γ α (sl2CuspAct g α) ∈ cuspidalSubgroup Γ := by
  rw [mem_cuspidalSubgroup_iff, boundaryMap_modSymQuot, cuspOrbitMk_sl2CuspAct Γ hg α, sub_self]
/-- For every `N ≥ 2`, the cusps `0` and `∞` lie in distinct `Γ₀(N)`-orbits. -/
theorem cuspOrbitMk_zero_ne_infty (N : ℕ) (hN : 2 ≤ N) :
    cuspOrbitMk (Gamma0 N) ((0 : ℚ) : Cusp) ≠ cuspOrbitMk (Gamma0 N) ∞ := by
  intro heq; rcases Quotient.exact heq with ⟨g, hg, hg0⟩; rw [sl2CuspAct_zero] at hg0
  have h11 : g 1 1 = 0 := by
    by_contra hne; rw [cuspOfPair_of_ne_zero hne] at hg0; exact coe_ne_infty _ hg0
  have hdet : ((g.1.det : ℤ) : ZMod N) = 1 := by rw [g.prop]; exact Int.cast_one
  rw [Matrix.det_fin_two] at hdet; push_cast at hdet
  rw [h11, Int.cast_zero, mul_zero, Gamma0_mem.mp hg, mul_zero, sub_self] at hdet
  have : Fact (1 < N) := ⟨by omega⟩; exact zero_ne_one hdet
/-- For every `N ≥ 2`, `{0, ∞}_{Γ₀(N)}` has nonzero boundary and is therefore non-cuspidal. -/
theorem boundaryMap_baseUnimodular_ne_zero (N : ℕ) (hN : 2 ≤ N) :
    boundaryMap (Gamma0 N) (modSymQuot (Gamma0 N) ((0 : ℚ) : Cusp) ∞) ≠ 0 := by
  classical
  intro h0; rw [boundaryMap_modSymQuot] at h0
  have hev := congrArg (FreeAbelianGroup.lift
    fun c ↦ if c = cuspOrbitMk (Gamma0 N) ∞ then (1 : ℤ) else 0) h0
  simp only [map_sub, map_zero, FreeAbelianGroup.lift_apply_of, ↓reduceIte,
    cuspOrbitMk_zero_ne_infty N hN] at hev; norm_num at hev
end BoundaryAndCuspidal

/-! ### 2. Hermite Normal Form Hecke Right-Coset Matrices and Reduced Heilbronn–Merel Matrices -/
section HermiteHeckeCosetsAndHeilbronnMerel
/-- Hermite normal form determinant-`p` Hecke coset matrices (`i < p ↦ !![1, i; 0, p]`). -/
@[expose] def heckeCosetMatrix (p : ℕ) (i : Fin (p + 1)) : Matrix (Fin 2) (Fin 2) ℤ :=
  if i.val < p then !![1, (i.val : ℤ); 0, (p : ℤ)] else !![(p : ℤ), 0; 0, 1]
/-- Reduced Heilbronn condition (`det M = p`, `a > b ≥ 0`, `d > c ≥ 0`), distinct from `H_i`. -/
@[expose] def IsHeilbronnMerel (p : ℕ) (M : Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  M.det = (p : ℤ) ∧ M 0 1 < M 0 0 ∧ 0 ≤ M 0 1 ∧ M 1 0 < M 1 1 ∧ 0 ≤ M 1 0
/-- Merel's anti-transpose involution `!![a, b; c, d] ↦ !![d, c; b, a]` on `M₂(ℤ)`. -/
@[expose] def heilbronnDual (M : Matrix (Fin 2) (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![M 1 1, M 1 0; M 0 1, M 0 0]
@[simp] theorem heilbronnDual_involutive (M : Matrix (Fin 2) (Fin 2) ℤ) :
    heilbronnDual (heilbronnDual M) = M := by ext i j; fin_cases i <;> fin_cases j <;> rfl
@[simp] theorem det_heilbronnDual (M : Matrix (Fin 2) (Fin 2) ℤ) :
    (heilbronnDual M).det = M.det := by
  simp only [heilbronnDual, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring
/-- **Merel involutive duality**: `heilbronnDual` preserves `IsHeilbronnMerel p`. -/
theorem isHeilbronnMerel_heilbronnDual_iff (p : ℕ) (M : Matrix (Fin 2) (Fin 2) ℤ) :
    IsHeilbronnMerel p (heilbronnDual M) ↔ IsHeilbronnMerel p M := by
  rw [IsHeilbronnMerel, IsHeilbronnMerel, det_heilbronnDual]
  simp only [heilbronnDual, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]; tauto
/-- **Entry bounds for `IsHeilbronnMerel p`**: `0 < a, d ≤ p`, `b, c < p`, `a + d ≤ p + 1`. -/
theorem IsHeilbronnMerel.entry_bounds {p : ℕ} {M : Matrix (Fin 2) (Fin 2) ℤ}
    (hM : IsHeilbronnMerel p M) :
    0 < M 0 0 ∧ 0 < M 1 1 ∧ M 0 0 ≤ (p : ℤ) ∧ M 1 1 ≤ (p : ℤ) ∧
    M 0 1 < (p : ℤ) ∧ M 1 0 < (p : ℤ) ∧ M 0 0 + M 1 1 ≤ (p : ℤ) + 1 ∧
    M 0 0 * M 1 1 - M 0 1 * M 1 0 = (p : ℤ) := by
  rcases hM with ⟨hdet, hba, hb0, hcd, hc0⟩; rw [Matrix.det_fin_two] at hdet
  have h1 : 0 ≤ (M 0 0 - 1 - M 0 1) * (M 1 1 - 1) := mul_nonneg (by omega) (by omega)
  have h2 : 0 ≤ M 0 1 * (M 1 1 - 1 - M 1 0) := mul_nonneg hb0 (by omega)
  have hsum : M 0 0 + M 1 1 ≤ (p : ℤ) + 1 := by nlinarith
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, hsum, hdet⟩
/-- For `0 < p`, `IsHeilbronnMerel p (heckeCosetMatrix p i) ↔ i = 0 ∨ i = p`. -/
theorem isHeilbronnMerel_heckeCosetMatrix_iff {p : ℕ} (hp : 0 < p) (i : Fin (p + 1)) :
    IsHeilbronnMerel p (heckeCosetMatrix p i) ↔ i.val = 0 ∨ i.val = p := by
  dsimp only [IsHeilbronnMerel, heckeCosetMatrix]
  split_ifs with hi <;> simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;> omega
theorem det_heckeCosetMatrix (p : ℕ) (i : Fin (p + 1)) : (heckeCosetMatrix p i).det = (p : ℤ) := by
  dsimp only [heckeCosetMatrix]; split_ifs <;> simp [Matrix.det_fin_two]
@[simp] theorem heckeCosetMatrix_apply_10 (p : ℕ) (i : Fin (p + 1)) :
    heckeCosetMatrix p i 1 0 = 0 := by dsimp only [heckeCosetMatrix]; split_ifs <;> rfl
/-- Embed `heckeCosetMatrix p i` into `GL (Fin 2) ℚ` for prime `p`. -/
@[expose] noncomputable def heckeCosetGL (p : ℕ) (hp : p.Prime) (i : Fin (p + 1)) : GL (Fin 2) ℚ :=
  gl2IntMatrixToGL (heckeCosetMatrix p i) (by
    rw [det_heckeCosetMatrix]; exact Int.natCast_ne_zero.mpr hp.ne_zero)
theorem heckeCosetMatrix_injective {p : ℕ} (hp : 2 ≤ p) :
    Function.Injective (heckeCosetMatrix p) := by
  intro i j hij; dsimp only [heckeCosetMatrix] at hij
  split_ifs at hij with hi hj hj
  · exact Fin.ext (Int.ofNat.inj (by simpa using congrFun (congrFun hij 0) 1))
  · have : (1 : ℤ) = (p : ℤ) := congrFun (congrFun hij 0) 0; omega
  · have : (p : ℤ) = (1 : ℤ) := congrFun (congrFun hij 0) 0; omega
  · exact Fin.ext (by omega)
/-- Exact cardinality `p + 1` of the Hermite normal form Hecke right-coset matrix set. -/
theorem card_heckeCosetMatrix_image {p : ℕ} (hp : 2 ≤ p) :
    (Finset.univ.image (heckeCosetMatrix p)).card = p + 1 := by
  rw [Finset.card_image_of_injective _ (heckeCosetMatrix_injective hp), Finset.card_fin]
private theorem det_eq_of_sl2 (g : SL(2, ℤ)) : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
  rw [← Matrix.det_fin_two]; exact g.prop
private theorem ne_zero_of_isCoprime {u v : ℤ} (h : IsCoprime u v) : u ≠ 0 ∨ v ≠ 0 := by
  by_contra h0; push Not at h0; obtain ⟨_, _, huv⟩ := h; rw [h0.1, h0.2] at huv; norm_num at huv
private theorem sl2_inv_mul_coe (g : SL(2, ℤ)) : (g⁻¹ : SL(2, ℤ)).1 * g.1 = 1 := by
  rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel]; rfl
private theorem sl2_mul_inv_coe (g : SL(2, ℤ)) : g.1 * (g⁻¹ : SL(2, ℤ)).1 = 1 := by
  rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel]; rfl
private theorem isCoprime_div_gcd {u v : ℤ} {g : ℕ} (hg : 0 < g) {a c : ℤ}
    (ha : u = (g : ℤ) * a) (hc : v = (g : ℤ) * c) (h : Int.gcd u v = g) : IsCoprime a c := by
  rw [Int.isCoprime_iff_gcd_eq_one]
  exact Nat.eq_of_mul_eq_mul_left hg
    (by simpa [ha, hc, Int.gcd_mul_left, Int.natAbs_natCast] using h)
/-- **Pairwise disjointness of `SL(2, ℤ) · H_i`**: `g * H_i = H_j` forces `i = j ∧ g = 1`. -/
theorem heckeCoset_disjoint {p : ℕ} (hp : p.Prime) {g : SL(2, ℤ)} {i j : Fin (p + 1)}
    (h : (g : Matrix (Fin 2) (Fin 2) ℤ) * heckeCosetMatrix p i = heckeCosetMatrix p j) :
    i = j ∧ g = 1 := by
  have h00 := congrFun (congrFun h 0) 0; have h01 := congrFun (congrFun h 0) 1
  have h10 := congrFun (congrFun h 1) 0; have h11 := congrFun (congrFun h 1) 1
  dsimp only [heckeCosetMatrix] at h00 h01 h10 h11
  have hpZ : (0 : ℤ) < (p : ℤ) := Int.natCast_pos.mpr hp.pos
  split_ifs at h00 h01 h10 h11 with hi hj hj
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one, mul_zero,
      add_zero] at h00 h01 h10 h11
    rw [h10, zero_mul, zero_add] at h11; rw [h00, one_mul] at h01
    have hg11 : g 1 1 = 1 := by nlinarith
    have hg01 : g 0 1 = 0 := by nlinarith [Int.ofNat_lt.mpr hi, Int.ofNat_lt.mpr hj]
    exact ⟨Fin.ext (by nlinarith),
      by ext r s; fin_cases r <;> fin_cases s <;> simp [h00, hg01, h10, hg11]⟩
  · have h11' : g 1 1 * (p : ℤ) = 1 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two,
        show g 1 0 = 0 by simpa [Matrix.mul_apply, Fin.sum_univ_two] using h10] using h11
    have : (p : ℤ) ≤ 1 := Int.le_of_dvd one_pos ⟨g 1 1, by linarith⟩; have := hp.two_le; omega
  · have h00' : g 0 0 * (p : ℤ) = 1 := by simpa [Matrix.mul_apply, Fin.sum_univ_two] using h00
    have : (p : ℤ) ≤ 1 := Int.le_of_dvd one_pos ⟨g 0 0, by linarith⟩; have := hp.two_le; omega
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one, mul_zero,
      add_zero, zero_add] at h00 h01 h10 h11
    have hg10 : g 1 0 = 0 := by nlinarith
    have hg00 : g 0 0 = 1 := by nlinarith
    exact ⟨Fin.ext (by omega),
      by ext r s; fin_cases r <;> fin_cases s <;> simp [hg00, h01, hg10, h11]⟩
/-- **`SL(2, ℤ)` right-coset decomposition of `Δ_p`**: unique `M = g * heckeCosetMatrix p i`. -/
theorem exists_unique_sl2_mul_heckeCosetMatrix {p : ℕ} (hp : p.Prime)
    (M : Matrix (Fin 2) (Fin 2) ℤ) (hdet : M.det = (p : ℤ)) :
    ∃! pair : SL(2, ℤ) × Fin (p + 1),
      M = (pair.1 : Matrix (Fin 2) (Fin 2) ℤ) * heckeCosetMatrix p pair.2 := by
  set g₀ : ℕ := Int.gcd (M 0 0) (M 1 0)
  have hg0p : g₀ ∣ p := Int.ofNat_dvd.mp <| by
    rw [← hdet, Matrix.det_fin_two]
    exact dvd_sub (dvd_mul_of_dvd_left (Int.gcd_dvd_left _ _) _)
      (dvd_mul_of_dvd_right (Int.gcd_dvd_right _ _) _)
  have hg0_pos : 0 < g₀ := Nat.pos_of_ne_zero fun h0 ↦ hp.ne_zero (zero_dvd_iff.mp (h0 ▸ hg0p))
  obtain ⟨a', ha'⟩ := Int.gcd_dvd_left (M 0 0) (M 1 0)
  obtain ⟨c', hc'⟩ := Int.gcd_dvd_right (M 0 0) (M 1 0)
  obtain ⟨x, y, hxy⟩ := isCoprime_div_gcd hg0_pos ha' hc' rfl
  let γ : SL(2, ℤ) := ⟨!![x, y; -c', a'], by rw [Matrix.det_fin_two]; simp; linarith⟩
  set N : Matrix (Fin 2) (Fin 2) ℤ := (γ : Matrix (Fin 2) (Fin 2) ℤ) * M
  have hN00 : N 0 0 = (g₀ : ℤ) := by
    change (!![x, y; -c', a'] * M) 0 0 = (g₀ : ℤ); rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]; linear_combination x * ha' + y * hc' + (g₀ : ℤ) * hxy
  have hN10 : N 1 0 = 0 := by
    change (!![x, y; -c', a'] * M) 1 0 = 0; rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]; linear_combination -c' * ha' + a' * hc'
  have hNdet : (g₀ : ℤ) * N 1 1 = (p : ℤ) := by
    have hd : N.det = (p : ℤ) := by rw [Matrix.det_mul, γ.prop, one_mul, hdet]
    simpa [Matrix.det_fin_two, hN00, hN10] using hd
  have hstep : ∀ (k : ℤ) (i : Fin (p + 1)), !![1, k; 0, 1] * N = heckeCosetMatrix p i →
      ∃ pair : SL(2, ℤ) × Fin (p + 1), M = pair.1.1 * heckeCosetMatrix p pair.2 := fun k i h ↦
    ⟨((ModularGroup.T ^ k * γ)⁻¹, i), by
      dsimp only; rw [← h, ← ModularGroup.coe_T_zpow k]; dsimp only [N]
      rw [← Matrix.mul_assoc ((ModularGroup.T ^ k : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ),
        ← Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mul_assoc,
        ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
        Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul]⟩
  have hex : ∃ pair : SL(2, ℤ) × Fin (p + 1), M = pair.1.1 * heckeCosetMatrix p pair.2 := by
    rcases hp.eq_one_or_self_of_dvd g₀ hg0p with hg1 | hgp
    · have hN00' : N 0 0 = 1 := by simpa [hg1] using hN00
      have hN11 : N 1 1 = (p : ℤ) := by simpa [hg1] using hNdet
      set q : ℤ := N 0 1 / (p : ℤ); set r : ℕ := (N 0 1 % (p : ℤ)).toNat
      have hpZ : (0 : ℤ) < (p : ℤ) := Int.natCast_pos.mpr hp.pos
      have hrlt : r < p := by dsimp only [r]; have := Int.emod_lt_of_pos (N 0 1) hpZ; omega
      have hdiv : N 0 1 - q * (p : ℤ) = (r : ℤ) := by
        rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hpZ.ne')]
        have := Int.mul_ediv_add_emod (N 0 1) (p : ℤ); linarith
      refine hstep (-q) ⟨r, by omega⟩ ?_; simp only [heckeCosetMatrix, hrlt, ↓reduceIte]
      ext u v; fin_cases u <;> fin_cases v <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, hN00', hN10, hN11]; linarith
    · have hN00' : N 0 0 = (p : ℤ) := by rw [hN00, hgp]
      have hN11 : N 1 1 = 1 :=
        mul_left_cancel₀ (Int.natCast_ne_zero.mpr hp.ne_zero) (by rw [hgp] at hNdet; linarith)
      refine hstep (-(N 0 1)) ⟨p, Nat.lt_succ_self p⟩ ?_
      simp only [heckeCosetMatrix, lt_irrefl, ↓reduceIte]
      ext u v; fin_cases u <;> fin_cases v <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, hN00', hN10, hN11]
  obtain ⟨pair, hpair⟩ := hex
  refine ⟨pair, hpair, fun pair' hpair' ↦ ?_⟩
  obtain ⟨h2, h1⟩ := heckeCoset_disjoint hp
    (show (pair'.1⁻¹ * pair.1 : SL(2, ℤ)).1 * heckeCosetMatrix p pair.2 =
        heckeCosetMatrix p pair'.2 by
      rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc, ← hpair, hpair',
        ← Matrix.mul_assoc, sl2_inv_mul_coe, Matrix.one_mul])
  exact Prod.ext (inv_mul_eq_one.mp h1) h2.symm
/-- **`Γ₀(N)` right-coset decomposition of `Δ₀(N, p)`** (`p ∤ N` prime, `N ∣ M 1 0`). -/
theorem exists_unique_gamma0_mul_heckeCosetMatrix {N p : ℕ} (hp : p.Prime)
    (hcop : Nat.Coprime p N) (M : Matrix (Fin 2) (Fin 2) ℤ) (hdet : M.det = (p : ℤ))
    (h10 : (M 1 0 : ZMod N) = 0) :
    ∃! pair : Gamma0 N × Fin (p + 1),
      M = ((pair.1 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * heckeCosetMatrix p pair.2 := by
  obtain ⟨⟨g, i⟩, hgi, huniq⟩ := exists_unique_sl2_mul_heckeCosetMatrix hp M hdet
  have hg : g ∈ Gamma0 N := by
    rw [Gamma0_mem]
    have hM10 := congrArg (Int.castRingHom (ZMod N)) (congrFun (congrFun hgi 1) 0)
    simp only [eq_intCast, h10] at hM10; dsimp only [heckeCosetMatrix] at hM10
    split_ifs at hM10
    · simpa [Matrix.mul_apply, Fin.sum_univ_two] using hM10.symm
    · have hpMul : (g 1 0 : ZMod N) * (p : ZMod N) = 0 := by
        simpa [Matrix.mul_apply, Fin.sum_univ_two] using hM10.symm
      obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime p N).mpr hcop
      simpa [mul_assoc, ← hu] using congrArg (· * (↑(u⁻¹) : ZMod N)) hpMul
  refine ⟨(⟨g, hg⟩, i), hgi, fun ⟨⟨g', _⟩, i'⟩ h' ↦ ?_⟩
  rcases Prod.mk.inj (huniq (g', i') h') with ⟨rfl, rfl⟩; rfl
/-- Every reduced Heilbronn–Merel matrix lies in a unique `SL(2, ℤ) · H_i` right coset. -/
theorem IsHeilbronnMerel.exists_unique_sl2_mul_heckeCosetMatrix {p : ℕ} (hp : p.Prime)
    {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : IsHeilbronnMerel p M) :
    ∃! pair : SL(2, ℤ) × Fin (p + 1),
      M = (pair.1 : Matrix (Fin 2) (Fin 2) ℤ) * heckeCosetMatrix p pair.2 :=
  PaperLib.NumberTheory.Automorphic.ModularSymbolManin.exists_unique_sl2_mul_heckeCosetMatrix
    hp M hM.1
/-- `Γ₀(N)` right-coset decomposition for `IsHeilbronnMerel p M` with `N ∣ M 1 0` (non-upper-
triangular instances occur when `N < p`, e.g. `M = !![3, 2; 2, 3]` at `(N, p) = (2, 5)`). -/
theorem IsHeilbronnMerel.exists_unique_gamma0_mul_heckeCosetMatrix {N p : ℕ} (hp : p.Prime)
    (hcop : Nat.Coprime p N) {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : IsHeilbronnMerel p M)
    (h10 : (M 1 0 : ZMod N) = 0) :
    ∃! pair : Gamma0 N × Fin (p + 1),
      M = ((pair.1 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * heckeCosetMatrix p pair.2 :=
  PaperLib.NumberTheory.Automorphic.ModularSymbolManin.exists_unique_gamma0_mul_heckeCosetMatrix
    hp hcop M hM.1 h10
/-- **Obstruction on `H_1`**: for `p ≥ 2`, no `IsHeilbronnMerel p M` lies in `SL(2, ℤ) · H_1`. -/
theorem not_exists_sl2_mul_heckeCosetMatrix_one_of_isHeilbronnMerel {p : ℕ} (hp : 2 ≤ p)
    {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : IsHeilbronnMerel p M) :
    ¬ ∃ g : SL(2, ℤ), M = (g : Matrix (Fin 2) (Fin 2) ℤ) * heckeCosetMatrix p 1 := by
  rintro ⟨g, h⟩
  have h1val : (1 : Fin (p + 1)).val = 1 := by rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  rw [show heckeCosetMatrix p 1 = !![1, 1; 0, (p : ℤ)] by
    simp only [heckeCosetMatrix, h1val, show 1 < p by omega, ↓reduceIte, Nat.cast_one]] at h
  have he (r s) := congrFun (congrFun h r) s
  have h00 : M 0 0 = g 0 0 := by simpa [Matrix.mul_apply, Fin.sum_univ_two] using he 0 0
  have h01 : M 0 1 = g 0 0 + g 0 1 * p := by simpa [Matrix.mul_apply, Fin.sum_univ_two] using he 0 1
  have h10 : M 1 0 = g 1 0 := by simpa [Matrix.mul_apply, Fin.sum_univ_two] using he 1 0
  have h11 : M 1 1 = g 1 0 + g 1 1 * p := by simpa [Matrix.mul_apply, Fin.sum_univ_two] using he 1 1
  have ⟨_, _, _, _, _, _, hsum, _⟩ := hM.entry_bounds; have ⟨_, hba, hb0, hcd, hc0⟩ := hM
  have : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp
  have hg01 : g 0 1 = -1 := by
    by_contra; rcases (by omega : g 0 1 ≤ -2 ∨ 0 ≤ g 0 1) with _ | _ <;> nlinarith
  have hg11 : g 1 1 = 1 := by
    by_contra; rcases (by omega : g 1 1 ≤ 0 ∨ 2 ≤ g 1 1) with _ | _ <;> nlinarith
  nlinarith
private theorem baseUnimodular_eq : baseUnimodular = modSym ((0 : ℚ) : Cusp) ∞ := rfl
private theorem unimodularSymbol_def (g : SL(2, ℤ)) :
    unimodularSymbol g = g • baseUnimodular := rfl
/-- Modular symbol `{M(0), M(∞)} = {b / d, a / c}` attached to `M`, equal to `M • {0, ∞}`. -/
@[expose] def matBaseSymbol (M : Matrix (Fin 2) (Fin 2) ℤ) : ModularSymbol :=
  modSym (cuspOfPair (M 0 1) (M 1 1)) (cuspOfPair (M 0 0) (M 1 0))
theorem matBaseSymbol_eq_smul (M : Matrix (Fin 2) (Fin 2) ℤ) (hdet : M.det ≠ 0) :
    matBaseSymbol M = gl2IntMatrixToGL M hdet • baseUnimodular := by
  rw [baseUnimodular_eq, gl2_smul_modSym, ← cuspOfPair_zero_one, ← cuspOfPair_one_zero,
    gl2IntMatrix_smul_cuspOfPair M hdet (Or.inr one_ne_zero),
    gl2IntMatrix_smul_cuspOfPair M hdet (Or.inl one_ne_zero)]; simp [matBaseSymbol]
/-- Decidable test whether `p ∣ heckeCosetMatrix p j * M` entrywise (`M.adjugate ∈ SL₂ · H_j`). -/
@[expose] def isMerelCosetMat (p : ℕ) (j : Fin (p + 1)) (M : Matrix (Fin 2) (Fin 2) ℤ) : Bool :=
  let P := heckeCosetMatrix p j * M
  decide ((p : ℤ) ∣ P 0 0 ∧ (p : ℤ) ∣ P 0 1 ∧ (p : ℤ) ∣ P 1 0 ∧ (p : ℤ) ∣ P 1 1)
/-- **Merel's Condition `(C_p)`** (Merel 1994 §2 / Stein 2007 §8.3.2): `M.det = p` for `M ∈ L`
and each coset block `L.filter (isMerelCosetMat p j)` telescopes on `{0, ∞}` to `{0, ∞}`. -/
@[expose] def SatisfiesMerelCondition (p : ℕ) (L : List (Matrix (Fin 2) (Fin 2) ℤ)) : Prop :=
  (∀ M ∈ L, M.det = (p : ℤ)) ∧
  ∀ j : Fin (p + 1), ((L.filter (isMerelCosetMat p j)).map matBaseSymbol).sum = baseUnimodular
/-- Complete finite enumeration of the `4` reduced Heilbronn–Merel matrices of determinant `2`. -/
@[expose] def heilbronnMerelList2 : List (Matrix (Fin 2) (Fin 2) ℤ) :=
  [!![1, 0; 0, 2], !![2, 0; 0, 1], !![2, 1; 0, 1], !![1, 0; 1, 2]]
/-- Complete finite enumeration of the `7` reduced Heilbronn–Merel matrices of determinant `3`. -/
@[expose] def heilbronnMerelList3 : List (Matrix (Fin 2) (Fin 2) ℤ) :=
  [!![1, 0; 0, 3], !![3, 0; 0, 1], !![3, 1; 0, 1], !![3, 2; 0, 1],
   !![1, 0; 1, 3], !![1, 0; 2, 3], !![2, 1; 1, 2]]
private theorem mat2_eq_of_entries {M : Matrix (Fin 2) (Fin 2) ℤ} {a b c d : ℤ}
    (h00 : M 0 0 = a) (h01 : M 0 1 = b) (h10 : M 1 0 = c) (h11 : M 1 1 = d) : M = !![a, b; c, d] :=
  by ext r s; fin_cases r <;> fin_cases s <;> simp [h00, h01, h10, h11]
private theorem isHM_mk {p : ℕ} {a b c d : ℤ} (h : a * d - b * c = (p : ℤ) ∧ b < a ∧ 0 ≤ b ∧
    c < d ∧ 0 ≤ c) : IsHeilbronnMerel p !![a, b; c, d] := by
  simpa [IsHeilbronnMerel, Matrix.det_fin_two] using h
private theorem matBaseSymbol_upper (a b d : ℤ) (hd : d ≠ 0) :
    matBaseSymbol !![a, b; 0, d] = modSym (((b : ℚ) / (d : ℚ)) : Cusp) ∞ := by
  change modSym (cuspOfPair b d) (cuspOfPair a 0) = _
  rw [cuspOfPair_of_ne_zero hd, cuspOfPair_zero_right]
private theorem matBaseSymbol_ne (a b c d : ℤ) (hc : c ≠ 0) (hd : d ≠ 0) :
    matBaseSymbol !![a, b; c, d] = modSym (((b : ℚ) / (d : ℚ)) : Cusp) (((a : ℚ) / (c : ℚ)) : Cusp)
    := by change modSym (cuspOfPair b d) (cuspOfPair a c) = _; rw [cuspOfPair_of_ne_zero hd,
      cuspOfPair_of_ne_zero hc]
private theorem matBaseSymbol_diag (a : ℤ) {d : ℤ} (hd : d ≠ 0) :
    matBaseSymbol !![a, 0; 0, d] = baseUnimodular := by
  rw [matBaseSymbol_upper a 0 d hd]; norm_num [baseUnimodular_eq]
private theorem merel_filter_sum_eq {p : ℕ} {L l : List (Matrix (Fin 2) (Fin 2) ℤ)}
    {j : Fin (p + 1)} (hf : L.filter (isMerelCosetMat p j) = l)
    (hs : (l.map matBaseSymbol).sum = baseUnimodular) :
    ((L.filter (isMerelCosetMat p j)).map matBaseSymbol).sum = baseUnimodular := hf ▸ hs
/-- Exact characterization of `IsHeilbronnMerel 2` by the 4-element list `heilbronnMerelList2`. -/
theorem mem_heilbronnMerelList2_iff (M : Matrix (Fin 2) (Fin 2) ℤ) :
    M ∈ heilbronnMerelList2 ↔ IsHeilbronnMerel 2 M := by
  refine ⟨fun h ↦ ?_, fun hM ↦ ?_⟩
  · simp only [heilbronnMerelList2, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> exact isHM_mk (by decide)
  · have ⟨ha0, hd0, _, _, _, _, hsum, hdet⟩ := hM.entry_bounds; have ⟨_, hba, hb0, hcd, hc0⟩ := hM
    norm_cast at hsum hdet; have hprod : 2 ≤ M 0 0 * M 1 1 := by nlinarith
    rcases (by omega : M 0 0 = 1 ∨ M 0 0 = 2) with h1 | h1
    · have h2 : M 1 1 = 2 := by nlinarith
      rcases (by omega : M 1 0 = 0 ∨ M 1 0 = 1) with hc | hc <;>
        rw [mat2_eq_of_entries h1 (by omega : M 0 1 = 0) hc h2] <;> decide
    · have h2 : M 1 1 = 1 := by nlinarith
      rcases (by omega : M 0 1 = 0 ∨ M 0 1 = 1) with hb | hb <;>
        rw [mat2_eq_of_entries h1 hb (by omega : M 1 0 = 0) h2] <;> decide
/-- Exact characterization of `IsHeilbronnMerel 3` by the 7-element list `heilbronnMerelList3`. -/
theorem mem_heilbronnMerelList3_iff (M : Matrix (Fin 2) (Fin 2) ℤ) :
    M ∈ heilbronnMerelList3 ↔ IsHeilbronnMerel 3 M := by
  refine ⟨fun h ↦ ?_, fun hM ↦ ?_⟩
  · simp only [heilbronnMerelList3, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact isHM_mk (by decide)
  · have ⟨ha0, hd0, _, _, _, _, hsum, hdet⟩ := hM.entry_bounds; have ⟨_, hba, hb0, hcd, hc0⟩ := hM
    norm_cast at hsum hdet; have hprod : 3 ≤ M 0 0 * M 1 1 := by nlinarith
    rcases (by omega : M 0 0 = 1 ∨ M 0 0 = 2 ∨ M 0 0 = 3) with h1 | h1 | h1
    · have h2 : M 1 1 = 3 := by nlinarith
      rcases (by omega : M 1 0 = 0 ∨ M 1 0 = 1 ∨ M 1 0 = 2) with hc | hc | hc <;>
        rw [mat2_eq_of_entries h1 (by omega : M 0 1 = 0) hc h2] <;> decide
    · have h2 : M 1 1 = 2 := by nlinarith
      rw [mat2_eq_of_entries h1 (by nlinarith : M 0 1 = 1) (by nlinarith : M 1 0 = 1) h2]; decide
    · have h2 : M 1 1 = 1 := by nlinarith
      rcases (by omega : M 0 1 = 0 ∨ M 0 1 = 1 ∨ M 0 1 = 2) with hb | hb | hb <;>
        rw [mat2_eq_of_entries h1 hb (by omega : M 1 0 = 0) h2] <;> decide
/-- `heilbronnMerelList2` satisfies Merel's Condition `(C_2)`. -/
theorem satisfiesMerelCondition_heilbronnMerelList2 :
    SatisfiesMerelCondition 2 heilbronnMerelList2 := by
  refine ⟨fun M hM ↦ ((mem_heilbronnMerelList2_iff M).mp hM).1, fun j ↦ ?_⟩
  fin_cases j
  · exact merel_filter_sum_eq (l := [!![2, 0; 0, 1]]) (by decide) (by simp [matBaseSymbol_diag])
  · exact merel_filter_sum_eq (l := [!![2, 1; 0, 1], !![1, 0; 1, 2]]) (by decide) (by
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        matBaseSymbol_upper 2 1 1 (by decide), matBaseSymbol_ne 1 0 1 2 (by decide) (by decide)]
      norm_num [baseUnimodular_eq]; rw [add_comm, modSym_chasles])
  · exact merel_filter_sum_eq (l := [!![1, 0; 0, 2]]) (by decide) (by simp [matBaseSymbol_diag])
/-- `heilbronnMerelList3` satisfies Merel's Condition `(C_3)`. -/
theorem satisfiesMerelCondition_heilbronnMerelList3 :
    SatisfiesMerelCondition 3 heilbronnMerelList3 := by
  refine ⟨fun M hM ↦ ((mem_heilbronnMerelList3_iff M).mp hM).1, fun j ↦ ?_⟩
  fin_cases j
  · exact merel_filter_sum_eq (l := [!![3, 0; 0, 1]]) (by decide) (by simp [matBaseSymbol_diag])
  · exact merel_filter_sum_eq (l := [!![3, 2; 0, 1], !![1, 0; 2, 3], !![2, 1; 1, 2]]) (by decide)
      (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
            matBaseSymbol_upper 3 2 1 (by decide), matBaseSymbol_ne 1 0 2 3 (by decide) (by decide),
            matBaseSymbol_ne 2 1 1 2 (by decide) (by decide)]
          norm_num [baseUnimodular_eq]; rw [modSym_chasles, add_comm, modSym_chasles])
  · exact merel_filter_sum_eq (l := [!![3, 1; 0, 1], !![1, 0; 1, 3]]) (by decide) (by
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        matBaseSymbol_upper 3 1 1 (by decide), matBaseSymbol_ne 1 0 1 3 (by decide) (by decide)]
      norm_num [baseUnimodular_eq]; rw [add_comm, modSym_chasles])
  · exact merel_filter_sum_eq (l := [!![1, 0; 0, 3]]) (by decide) (by simp [matBaseSymbol_diag])
/-- Right action of an integer matrix `M` with unit determinant modulo `N` on `ℙ¹(ℤ / Nℤ)`. -/
@[expose] def projLineActRightMat {N : ℕ} (x : ProjLineZMod N) (M : Matrix (Fin 2) (Fin 2) ℤ)
    (hdet : IsUnit ((M.det : ℤ) : ZMod N)) : ProjLineZMod N :=
  Quotient.liftOn x (fun p ↦ projLineMk ⟨p.c * (M 0 0 : ZMod N) + p.d * (M 1 0 : ZMod N),
    p.c * (M 0 1 : ZMod N) + p.d * (M 1 1 : ZMod N), by
      obtain ⟨u, v, huv⟩ := p.unimodular; obtain ⟨w, hw⟩ := hdet.exists_left_inv
      rw [Matrix.det_fin_two] at hw; push_cast at hw
      refine ⟨w * (u * (M 1 1 : ZMod N) - v * (M 0 1 : ZMod N)),
        w * (v * (M 0 0 : ZMod N) - u * (M 1 0 : ZMod N)), ?_⟩
      linear_combination (u * p.c + v * p.d) * hw + huv⟩) (by
    rintro p q ⟨u, hc, hd⟩; exact Quotient.sound ⟨u, by
      simp only [← hc, ← hd]; ring, by simp only [← hc, ← hd]; ring⟩)
/-- **Exact `Γ₀(N)` right-action coset permutation**: `γ ∈ Γ₀(N)` permutes `Γ₀(N) · H_i`. -/
theorem exists_gamma0_heckeCoset_perm {N p : ℕ} (hp : p.Prime) (hcop : Nat.Coprime p N)
    {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N) :
    ∃ (σ : Equiv.Perm (Fin (p + 1))) (γ' : Fin (p + 1) → SL(2, ℤ)),
      (∀ i, γ' i ∈ Gamma0 N) ∧
      ∀ i, heckeCosetMatrix p i * (γ : Matrix (Fin 2) (Fin 2) ℤ) =
        (γ' i : Matrix (Fin 2) (Fin 2) ℤ) * heckeCosetMatrix p (σ i) := by
  have hstep : ∀ i : Fin (p + 1), ∃ pair : Gamma0 N × Fin (p + 1),
      heckeCosetMatrix p i * γ.1 = pair.1.1.1 * heckeCosetMatrix p pair.2 := fun i ↦
    (exists_unique_gamma0_mul_heckeCosetMatrix hp hcop _
      (by rw [Matrix.det_mul, det_heckeCosetMatrix, γ.prop, mul_one])
      (by simp [Matrix.mul_apply, Fin.sum_univ_two, heckeCosetMatrix_apply_10,
            Gamma0_mem.mp hγ])).exists
  choose pair hpair using hstep
  have hf_inj : Function.Injective (fun i ↦ (pair i).2) := fun i j hij ↦ by
    dsimp only at hij
    have hc (k) : heckeCosetMatrix p k =
        (pair k).1.1.1 * heckeCosetMatrix p (pair k).2 * (γ⁻¹ : SL(2, ℤ)).1 := by
      rw [← hpair k, Matrix.mul_assoc, sl2_mul_inv_coe, Matrix.mul_one]
    refine (heckeCoset_disjoint hp (g := (pair j).1.1 * (pair i).1.1⁻¹) ?_).1
    rw [Matrix.SpecialLinearGroup.coe_mul, hc i, hc j, Matrix.mul_assoc,
      ← Matrix.mul_assoc ((pair i).1.1⁻¹ : SL(2, ℤ)).1, ← Matrix.mul_assoc ((pair i).1.1⁻¹ : _).1,
      sl2_inv_mul_coe, Matrix.one_mul, hij, Matrix.mul_assoc]
  exact ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hf_inj),
    fun i ↦ (pair i).1.1, fun i ↦ (pair i).1.2, hpair⟩
end HermiteHeckeCosetsAndHeilbronnMerel

/-! ### 3. Hecke Operator `T_p`, Boundary Equivariance, and Cuspidal Preservation -/
section HeckeOperatorAction
/-- Universal Hecke operator `T_p : ModularSymbol →+ ModularSymbol` via `heckeCosetMatrix p`. -/
@[expose] noncomputable def heckeOpUniversal (p : ℕ) (hp : p.Prime) :
    ModularSymbol →+ ModularSymbol := ∑ i : Fin (p + 1), gl2End (heckeCosetGL p hp i)
@[simp] theorem heckeOpUniversal_apply (p : ℕ) (hp : p.Prime) (x : ModularSymbol) :
    heckeOpUniversal p hp x = ∑ i : Fin (p + 1), heckeCosetGL p hp i • x := by
  simp [heckeOpUniversal]; rfl
private theorem heckeCosetGL_mul_mapGL {p : ℕ} (hp : p.Prime) {i j : Fin (p + 1)} {γ γ' : SL(2, ℤ)}
    (h : heckeCosetMatrix p i * γ.1 = γ'.1 * heckeCosetMatrix p j) :
    heckeCosetGL p hp i * mapGL ℚ γ = mapGL ℚ γ' * heckeCosetGL p hp j := by
  rw [← gl2IntMatrixToGL_eq_mapGL γ, ← gl2IntMatrixToGL_eq_mapGL γ', heckeCosetGL, heckeCosetGL,
    ← gl2IntMatrixToGL_mul, ← gl2IntMatrixToGL_mul]; ext r s; simp only [gl2IntMatrixToGL_apply, h]
private theorem gl2_smul_sl2_sym (A : GL (Fin 2) ℚ) (g : SL(2, ℤ)) (x : ModularSymbol) :
    A • (g • x) = (A * mapGL ℚ g) • x := (mul_smul A (mapGL ℚ g) x).symm
private theorem gl2_smul_sl2_cusp (A : GL (Fin 2) ℚ) (g : SL(2, ℤ)) (c : Cusp) :
    A • sl2CuspAct g c = (A * mapGL ℚ g) • c := (mul_smul A (mapGL ℚ g) c).symm
/-- **Level-`Γ₀(N)` Hecke operator `T_p`** for prime `p ∤ N`, descending via coset permutation. -/
@[expose] noncomputable def heckeOp (N p : ℕ) (hp : p.Prime) (hcop : Nat.Coprime p N) :
    ModularSymbolQuot (Gamma0 N) →+ ModularSymbolQuot (Gamma0 N) :=
  ModularSymbolQuot.lift ((toModularSymbolQuot (Gamma0 N)).comp (heckeOpUniversal p hp))
    (fun γ hγ x ↦ by
      obtain ⟨σ, γ', hγ', hperm⟩ := exists_gamma0_heckeCoset_perm hp hcop hγ
      simp only [AddMonoidHom.comp_apply, heckeOpUniversal_apply, map_sum]
      refine Fintype.sum_equiv σ _ _ fun i ↦ ?_
      rw [gl2_smul_sl2_sym, heckeCosetGL_mul_mapGL hp (hperm i), mul_smul]
      exact toModularSymbolQuot_smul _ (hγ' i) _)
@[simp] theorem heckeOp_modSymQuot (N p : ℕ) (hp : p.Prime) (hcop : Nat.Coprime p N) (α β : Cusp) :
    heckeOp N p hp hcop (modSymQuot (Gamma0 N) α β) = ∑ i : Fin (p + 1),
      modSymQuot (Gamma0 N) (heckeCosetGL p hp i • α) (heckeCosetGL p hp i • β) := by
  rw [heckeOp, ModularSymbolQuot.lift_modSymQuot]
  simp only [AddMonoidHom.comp_apply, heckeOpUniversal_apply, map_sum, gl2_smul_modSym]; rfl
/-- Any `M` with `M.det = p` (`p ∤ N` prime) and `N ∣ M 1 0` acts on `𝓜₂(Γ₀(N))` like its `H_i`. -/
theorem toModularSymbolQuot_smul_eq_heckeCosetGL {N p : ℕ} (hp : p.Prime)
    (hcop : Nat.Coprime p N) {M : Matrix (Fin 2) (Fin 2) ℤ} (hdet : M.det = (p : ℤ))
    (h10 : (M 1 0 : ZMod N) = 0) :
    ∃! i : Fin (p + 1),
      (∃ g ∈ Gamma0 N, M = (g : Matrix (Fin 2) (Fin 2) ℤ) * heckeCosetMatrix p i) ∧
      ∀ x : ModularSymbol,
        toModularSymbolQuot (Gamma0 N)
          (gl2IntMatrixToGL M (by rw [hdet]; exact Int.natCast_ne_zero.mpr hp.ne_zero) • x) =
          toModularSymbolQuot (Gamma0 N) (heckeCosetGL p hp i • x) := by
  obtain ⟨⟨g, i⟩, hgi, huniq⟩ := exists_unique_gamma0_mul_heckeCosetMatrix hp hcop M hdet h10
  refine ⟨i, ⟨⟨g.1, g.2, hgi⟩, fun x ↦ ?_⟩, fun j ⟨⟨g', hg', hgj⟩, _⟩ ↦
    congrArg Prod.snd (huniq (⟨g', hg'⟩, j) hgj)⟩
  have hGL : gl2IntMatrixToGL M (by rw [hdet]; exact Int.natCast_ne_zero.mpr hp.ne_zero) =
      mapGL ℚ g.1 * heckeCosetGL p hp i := by
    rw [← gl2IntMatrixToGL_eq_mapGL g.1, heckeCosetGL, ← gl2IntMatrixToGL_mul]
    ext r s; simp only [gl2IntMatrixToGL_apply, hgi]
  rw [hGL, mul_smul]; exact toModularSymbolQuot_smul (Gamma0 N) g.2 _
/-- Specialization to `IsHeilbronnMerel p M` with `N ∣ M 1 0` (non-upper-triangular instances
occur when `N < p`, e.g. `M = !![3, 2; 2, 3]` at `(N, p) = (2, 5)`). -/
theorem IsHeilbronnMerel.toModularSymbolQuot_smul_eq_heckeCosetGL {N p : ℕ} (hp : p.Prime)
    (hcop : Nat.Coprime p N) {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : IsHeilbronnMerel p M)
    (h10 : (M 1 0 : ZMod N) = 0) :
    ∃! i : Fin (p + 1),
      (∃ g ∈ Gamma0 N, M = (g : Matrix (Fin 2) (Fin 2) ℤ) * heckeCosetMatrix p i) ∧
      ∀ x : ModularSymbol,
        toModularSymbolQuot (Gamma0 N)
          (gl2IntMatrixToGL M (by rw [hM.1]; exact Int.natCast_ne_zero.mpr hp.ne_zero) • x) =
          toModularSymbolQuot (Gamma0 N) (heckeCosetGL p hp i • x) :=
  PaperLib.NumberTheory.Automorphic.ModularSymbolManin.toModularSymbolQuot_smul_eq_heckeCosetGL
    hp hcop hM.1 h10
/-- **Coset-representative independence**: any `p + 1` matrices `R k` with `det = p`, `N ∣ R k 1 0`
in distinct `Γ₀(N)` right cosets compute `heckeOp N p hp hcop` on `𝓜₂(Γ₀(N))`. -/
theorem heckeOp_eq_sum_of_coset_reps {N p : ℕ} (hp : p.Prime) (hcop : Nat.Coprime p N)
    (R : Fin (p + 1) → Matrix (Fin 2) (Fin 2) ℤ) (hdet : ∀ k, (R k).det = (p : ℤ))
    (h10 : ∀ k, (R k 1 0 : ZMod N) = 0)
    (hdisj : ∀ j k, (∃ g ∈ Gamma0 N, (g : Matrix (Fin 2) (Fin 2) ℤ) * R j = R k) → j = k)
    (x : ModularSymbol) :
    heckeOp N p hp hcop (toModularSymbolQuot (Gamma0 N) x) =
      ∑ k : Fin (p + 1), toModularSymbolQuot (Gamma0 N)
      (gl2IntMatrixToGL (R k) (by rw [hdet k]; exact Int.natCast_ne_zero.mpr hp.ne_zero) • x) := by
  choose f hf using fun k ↦
    (toModularSymbolQuot_smul_eq_heckeCosetGL hp hcop (hdet k) (h10 k)).exists
  have hf_inj : Function.Injective f := fun j k hjk ↦ by
    obtain ⟨gⱼ, hgⱼ, hRj⟩ := (hf j).1; obtain ⟨gₖ, hgₖ, hRk⟩ := (hf k).1
    refine hdisj j k ⟨gₖ * gⱼ⁻¹, (Gamma0 N).mul_mem hgₖ ((Gamma0 N).inv_mem hgⱼ), ?_⟩
    rw [Matrix.SpecialLinearGroup.coe_mul, hRj, hRk]
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc _ gⱼ.1, sl2_inv_mul_coe, Matrix.one_mul, hjk]
  rw [heckeOp, ModularSymbolQuot.lift_toModularSymbolQuot]
  simp only [AddMonoidHom.comp_apply, heckeOpUniversal_apply, map_sum]
  exact (Fintype.sum_equiv (Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)) _ _
    fun k ↦ (hf k).2 x).symm
private theorem sum_filter_partition {n : ℕ} {α A : Type*} [AddCommMonoid A] (L : List α)
    (P : Fin n → α → Bool) (f : α → A) (huniq : ∀ x ∈ L, ∃! j : Fin n, P j x = true) :
    ∑ j : Fin n, ((L.filter (P j)).map f).sum = (L.map f).sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    obtain ⟨j₀, hj₀, hj₀_u⟩ := huniq a List.mem_cons_self
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    have hstep (j : Fin n) :
        (((if P j a = true then a :: t.filter (P j) else t.filter (P j)).map f).sum) =
          (if j = j₀ then f a else 0) + ((t.filter (P j)).map f).sum := by
      by_cases hj : j = j₀
      · subst hj; simp [hj₀]
      · simp [hj, show P j a ≠ true from fun ht ↦ hj (hj₀_u j ht)]
    simp only [hstep, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      ih fun x hx ↦ huniq x (List.mem_cons_of_mem a hx)]
private theorem isMerelCosetMat_iff_exists_sl2 {p : ℕ} (hp : p.Prime) {j : Fin (p + 1)}
    {M : Matrix (Fin 2) (Fin 2) ℤ} (hdet : M.det = (p : ℤ)) :
    isMerelCosetMat p j M = true ↔
      ∃ u : SL(2, ℤ), heckeCosetMatrix p j * M = (p : ℤ) • u.1 := by
  have hpZ : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.ne_zero
  simp only [isMerelCosetMat, decide_eq_true_eq]
  refine ⟨fun ⟨h00, h01, h10, h11⟩ ↦ ?_, fun ⟨u, hu⟩ ↦
    ⟨⟨u 0 0, by rw [hu]; rfl⟩, ⟨u 0 1, by rw [hu]; rfl⟩,
     ⟨u 1 0, by rw [hu]; rfl⟩, ⟨u 1 1, by rw [hu]; rfl⟩⟩⟩
  let U : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun r s ↦ (heckeCosetMatrix p j * M) r s / (p : ℤ)
  have hUeq : heckeCosetMatrix p j * M = (p : ℤ) • U := by
    ext r s; simp only [Matrix.smul_apply, smul_eq_mul, U, Matrix.of_apply]
    fin_cases r <;> fin_cases s <;>
      [exact (Int.mul_ediv_cancel' h00).symm; exact (Int.mul_ediv_cancel' h01).symm;
       exact (Int.mul_ediv_cancel' h10).symm; exact (Int.mul_ediv_cancel' h11).symm]
  refine ⟨⟨U, by
    have hd := congrArg Matrix.det hUeq
    rw [Matrix.det_mul, det_heckeCosetMatrix, hdet, Matrix.det_smul, Fintype.card_fin] at hd
    exact mul_left_cancel₀ (pow_ne_zero 2 hpZ) (by simpa [sq] using hd.symm)⟩, hUeq⟩
private theorem exists_unique_isMerelCosetMat {p : ℕ} (hp : p.Prime)
    {M : Matrix (Fin 2) (Fin 2) ℤ} (hdet : M.det = (p : ℤ)) :
    ∃! j : Fin (p + 1), isMerelCosetMat p j M = true := by
  have hpZ : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.ne_zero
  have hadj : M.adjugate.det = (p : ℤ) := by rw [Matrix.det_adjugate, Fintype.card_fin, hdet]; simp
  obtain ⟨⟨g, j⟩, hgj, huniq⟩ := exists_unique_sl2_mul_heckeCosetMatrix hp M.adjugate hadj
  have hrel (k : Fin (p + 1)) (u : SL(2, ℤ)) :
      heckeCosetMatrix p k * M = (p : ℤ) • u.1 ↔
      M.adjugate = (u⁻¹ : SL(2, ℤ)).1 * heckeCosetMatrix p k := ⟨fun h ↦ by
    have hm : (p : ℤ) • (u.1 * M.adjugate) = (p : ℤ) • heckeCosetMatrix p k := by
      rw [← Matrix.smul_mul, ← h, Matrix.mul_assoc, Matrix.mul_adjugate, hdet,
        Matrix.mul_smul, Matrix.mul_one]
    rw [show heckeCosetMatrix p k = u.1 * M.adjugate from
      Matrix.ext fun r s ↦ (mul_left_cancel₀ hpZ (congrFun (congrFun hm r) s)).symm,
      ← Matrix.mul_assoc, sl2_inv_mul_coe, Matrix.one_mul],
    fun h ↦ by
      rw [← Matrix.one_mul (heckeCosetMatrix p k * M), ← sl2_mul_inv_coe u, Matrix.mul_assoc,
        ← Matrix.mul_assoc (u⁻¹ : SL(2, ℤ)).1, ← h, Matrix.adjugate_mul, hdet,
        Matrix.mul_smul, Matrix.mul_one]⟩
  refine ⟨j, (isMerelCosetMat_iff_exists_sl2 hp hdet).mpr
      ⟨g⁻¹, (hrel j g⁻¹).mpr (by simpa using hgj)⟩, fun k hk ↦ ?_⟩
  obtain ⟨u, hu⟩ := (isMerelCosetMat_iff_exists_sl2 hp hdet).mp hk
  exact congrArg Prod.snd (huniq (u⁻¹, k) ((hrel k u).mp hu))
/-- **Universal telescoping sum under `(C_p)`**: `∑_{M ∈ L} {M(0), M(∞)} = (p + 1) • {0, ∞}`. -/
theorem merel_telescoping_sum_base {p : ℕ} (hp : p.Prime)
    {L : List (Matrix (Fin 2) (Fin 2) ℤ)} (hL : SatisfiesMerelCondition p L) :
    (L.map matBaseSymbol).sum = (p + 1) • baseUnimodular := by
  rw [← sum_filter_partition L (isMerelCosetMat p) matBaseSymbol
    fun M hM ↦ exists_unique_isMerelCosetMat hp (hL.1 M hM)]
  simp only [hL.2, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
/-- **Universal Hecke decomposition via `(C_p)`**: weighting coset blocks by `H_j` gives `T_p`. -/
theorem heckeOpUniversal_baseUnimodular_eq_merel_sum {p : ℕ} (hp : p.Prime)
    {L : List (Matrix (Fin 2) (Fin 2) ℤ)} (hL : SatisfiesMerelCondition p L) :
    heckeOpUniversal p hp baseUnimodular =
      ∑ j : Fin (p + 1),
        ((L.filter (isMerelCosetMat p j)).map
          fun M ↦ heckeCosetGL p hp j • matBaseSymbol M).sum := by
  rw [heckeOpUniversal_apply]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  change gl2End (heckeCosetGL p hp j) baseUnimodular = _
  rw [← hL.2 j, map_list_sum, List.map_map]; rfl
private theorem sl2ToProjLine_of_hecke_mul_eq_smul {N p : ℕ} (hcop : Nat.Coprime p N)
    {i : Fin (p + 1)} {g w : SL(2, ℤ)} {M : Matrix (Fin 2) (Fin 2) ℤ}
    (hdet : IsUnit ((M.det : ℤ) : ZMod N))
    (heq : heckeCosetMatrix p i * g.1 * M = (p : ℤ) • w.1) :
    sl2ToProjLine N w = projLineActRightMat (sl2ToProjLine N g) M hdet := by
  obtain ⟨up, hup⟩ := (ZMod.isUnit_iff_coprime p N).mpr hcop
  obtain ⟨uc, huc⟩ : IsUnit ((heckeCosetMatrix p i 1 1 : ℤ) : ZMod N) := by
    dsimp only [heckeCosetMatrix]; split_ifs
    · simpa using (ZMod.isUnit_iff_coprime p N).mpr hcop
    · simp
  have hcoord (j : Fin 2) : ((up⁻¹ * uc : (ZMod N)ˣ) : ZMod N) *
      ((g 1 0 : ZMod N) * (M 0 j : ZMod N) + (g 1 1 : ZMod N) * (M 1 j : ZMod N)) =
      (w 1 j : ZMod N) := by
    have h := congrArg (Int.castRingHom (ZMod N)) (congrFun (congrFun heq 1) j)
    simp only [Matrix.mul_apply, Fin.sum_univ_two, heckeCosetMatrix_apply_10, zero_mul, zero_add,
      Matrix.smul_apply, smul_eq_mul, map_add, map_mul, eq_intCast, Int.cast_natCast] at h
    have hrow : ((heckeCosetMatrix p i 1 1 : ℤ) : ZMod N) *
        ((g 1 0 : ZMod N) * (M 0 j : ZMod N) + (g 1 1 : ZMod N) * (M 1 j : ZMod N)) =
        (p : ZMod N) * (w 1 j : ZMod N) := by convert h using 1; ring
    rw [Units.val_mul, mul_assoc, huc, hrow, ← mul_assoc, ← hup, ← Units.val_mul,
      inv_mul_cancel, Units.val_one, one_mul]
  have hb (h : SL(2, ℤ)) : ((ProjLinePair.base N).actRight h).c = (h 1 0 : ZMod N) ∧
      ((ProjLinePair.base N).actRight h).d = (h 1 1 : ZMod N) :=
    ⟨by change (0 : ZMod N) * _ + 1 * _ = _; ring, by change (0 : ZMod N) * _ + 1 * _ = _; ring⟩
  exact (show projLineMk _ = projLineMk _ from Quotient.sound ⟨up⁻¹ * uc,
    by dsimp only; rw [(hb g).1, (hb g).2, (hb w).1]; exact hcoord 0,
    by dsimp only; rw [(hb g).1, (hb g).2, (hb w).2]; exact hcoord 1⟩).symm
/-- **Merel's Theorem 2** (Merel 1994 Thm. 2 / Stein 2007 §8.3.2): for `N ≥ 1`, prime `p ∤ N`,
and `SatisfiesMerelCondition p L`, `T_p([x]_N) = ∑_{M ∈ L} [x · M]_N` on `ProjLineZMod N`. -/
theorem heckeOp_maninSymbol_eq_merel_sum {N p : ℕ} [NeZero N] (hp : p.Prime)
    (hcop : Nat.Coprime p N) {L : List (Matrix (Fin 2) (Fin 2) ℤ)}
    (hL : SatisfiesMerelCondition p L) (x : ProjLineZMod N) :
    heckeOp N p hp hcop (maninSymbol N x) =
      (L.attach.map fun M ↦ maninSymbol N (projLineActRightMat x M.1 (by
        rw [hL.1 M.1 M.2, Int.cast_natCast]
        exact (ZMod.isUnit_iff_coprime p N).mpr hcop))).sum := by
  obtain ⟨g, rfl⟩ := sl2ToProjLine_surjective N x
  obtain ⟨σ, δ, _, hperm⟩ := exists_gamma0_heckeCoset_perm (N := 1) (γ := g) hp
    (Nat.coprime_one_right p) (by rw [Gamma0_mem]; exact Subsingleton.elim _ _)
  let f : {M // M ∈ L} → ModularSymbolQuot (Gamma0 N) := fun M ↦
    maninSymbol N (projLineActRightMat (sl2ToProjLine N g) M.1
      (by rw [hL.1 M.1 M.2, Int.cast_natCast]; exact (ZMod.isUnit_iff_coprime p N).mpr hcop))
  rw [maninSymbol_sl2ToProjLine, unimodularSymbol_def, heckeOp,
    ModularSymbolQuot.lift_toModularSymbolQuot]
  simp only [AddMonoidHom.comp_apply, heckeOpUniversal_apply, map_sum]
  have hterm (i : Fin (p + 1)) :
      toModularSymbolQuot (Gamma0 N) (heckeCosetGL p hp i • (g • baseUnimodular)) =
        ((L.attach.filter (fun M ↦ isMerelCosetMat p (σ i) M.1)).map f).sum := by
    have hfilt : ((L.attach.filter (isMerelCosetMat p (σ i) ∘ Subtype.val)).map
        (matBaseSymbol ∘ Subtype.val)).sum = baseUnimodular := by
      rw [← List.map_map, ← List.filter_map, show L.attach.map Subtype.val = L by simp]
      exact hL.2 (σ i)
    change ((toModularSymbolQuot (Gamma0 N)).comp
      ((gl2End (heckeCosetGL p hp i)).comp (sl2End g))) baseUnimodular = _
    rw [← hfilt, map_list_sum, List.map_map]; congr 1
    refine List.map_congr_left fun M hMmem ↦ ?_
    obtain ⟨u, hu⟩ :=
      (isMerelCosetMat_iff_exists_sl2 hp (hL.1 M.1 M.2)).mp (List.mem_filter.mp hMmem).2
    have hprod : heckeCosetMatrix p i * g.1 * M.1 = (p : ℤ) • (δ i * u : SL(2, ℤ)).1 := by
      rw [hperm i, Matrix.mul_assoc, hu, Matrix.mul_smul, Matrix.SpecialLinearGroup.coe_mul]
    have hsym : heckeCosetGL p hp i • (g • matBaseSymbol M.1) = unimodularSymbol (δ i * u) := by
      rw [matBaseSymbol_eq_smul M.1
          (by rw [hL.1 M.1 M.2]; exact Int.natCast_ne_zero.mpr hp.ne_zero),
        gl2_smul_sl2_sym, ← mul_smul, ← gl2IntMatrixToGL_eq_mapGL g, heckeCosetGL,
        ← gl2IntMatrixToGL_mul, ← gl2IntMatrixToGL_mul, ← matBaseSymbol_eq_smul, hprod,
        matBaseSymbol, unimodularSymbol_eq]
      simp only [Matrix.smul_apply, smul_eq_mul,
        cuspOfPair_mul_left (Int.natCast_ne_zero.mpr hp.ne_zero)]
    change toModularSymbolQuot (Gamma0 N) (heckeCosetGL p hp i • (g • matBaseSymbol M.1)) = f M
    rw [hsym, ← maninSymbol_sl2ToProjLine, sl2ToProjLine_of_hecke_mul_eq_smul hcop _ hprod]
  simp_rw [hterm]
  rw [Fintype.sum_equiv σ _
    (fun j ↦ ((L.attach.filter (fun M ↦ isMerelCosetMat p j M.1)).map f).sum) fun _ ↦ rfl]
  exact sum_filter_partition L.attach (fun j M ↦ isMerelCosetMat p j M.1) f
    fun M _ ↦ exists_unique_isMerelCosetMat hp (hL.1 M.1 M.2)
/-- **Heilbronn–Merel enumeration, telescoping sum, and Merel Theorem 2 for `p = 2, 3`** (cards
`4 > 3` and `7 > 4`, universal telescoping sum, `T_p` block sum, and `T_p` on all Manin symbols). -/
theorem heilbronnMerel_telescoping_sum :
    let hp2 : Nat.Prime 2 := by decide
    let hp3 : Nat.Prime 3 := by decide
    (heilbronnMerelList2.Nodup ∧ heilbronnMerelList2.length = 4 ∧
      (∀ M, M ∈ heilbronnMerelList2 ↔ IsHeilbronnMerel 2 M) ∧
      (heilbronnMerelList2.map matBaseSymbol).sum = 3 • baseUnimodular ∧
      heckeOpUniversal 2 hp2 baseUnimodular =
        ∑ j : Fin 3, ((heilbronnMerelList2.filter (isMerelCosetMat 2 j)).map
          fun M ↦ heckeCosetGL 2 hp2 j • matBaseSymbol M).sum ∧
      ∀ (N : ℕ) [NeZero N] (hcop : Nat.Coprime 2 N) (x : ProjLineZMod N),
        heckeOp N 2 hp2 hcop (maninSymbol N x) =
          (heilbronnMerelList2.attach.map fun M ↦ maninSymbol N (projLineActRightMat x M.1 (by
            rw [satisfiesMerelCondition_heilbronnMerelList2.1 _ M.2, Int.cast_natCast]
            exact (ZMod.isUnit_iff_coprime 2 N).mpr hcop))).sum) ∧
    (heilbronnMerelList3.Nodup ∧ heilbronnMerelList3.length = 7 ∧
      (∀ M, M ∈ heilbronnMerelList3 ↔ IsHeilbronnMerel 3 M) ∧
      (heilbronnMerelList3.map matBaseSymbol).sum = 4 • baseUnimodular ∧
      heckeOpUniversal 3 hp3 baseUnimodular =
        ∑ j : Fin 4, ((heilbronnMerelList3.filter (isMerelCosetMat 3 j)).map
          fun M ↦ heckeCosetGL 3 hp3 j • matBaseSymbol M).sum ∧
      ∀ (N : ℕ) [NeZero N] (hcop : Nat.Coprime 3 N) (x : ProjLineZMod N),
        heckeOp N 3 hp3 hcop (maninSymbol N x) =
          (heilbronnMerelList3.attach.map fun M ↦ maninSymbol N (projLineActRightMat x M.1 (by
            rw [satisfiesMerelCondition_heilbronnMerelList3.1 _ M.2, Int.cast_natCast]
            exact (ZMod.isUnit_iff_coprime 3 N).mpr hcop))).sum) := by
  intro hp2 hp3
  have mk {p n : ℕ} (hp : p.Prime) {L} (hL : SatisfiesMerelCondition p L)
      (hnd : L.Nodup) (hlen : L.length = n) (hiff : ∀ M, M ∈ L ↔ IsHeilbronnMerel p M) :=
    And.intro hnd (And.intro hlen (And.intro hiff (And.intro (merel_telescoping_sum_base hp hL)
      (And.intro (heckeOpUniversal_baseUnimodular_eq_merel_sum hp hL)
        (fun (N : ℕ) [NeZero N] hcop x ↦ heckeOp_maninSymbol_eq_merel_sum (N := N) hp hcop hL x)))))
  exact ⟨mk hp2 satisfiesMerelCondition_heilbronnMerelList2 (by decide) rfl
      mem_heilbronnMerelList2_iff,
    mk hp3 satisfiesMerelCondition_heilbronnMerelList3 (by decide) rfl
      mem_heilbronnMerelList3_iff⟩
/-- Induced Hecke operator `T_p^{cusp}` on level-`Γ₀(N)` cusp divisors `Div(Γ₀(N) \ ℙ¹(ℚ))`. -/
@[expose] noncomputable def heckeCuspOp (N p : ℕ) (hp : p.Prime) (hcop : Nat.Coprime p N) :
    LevelCuspDivisor (Gamma0 N) →+ LevelCuspDivisor (Gamma0 N) :=
  FreeAbelianGroup.lift fun o ↦ Quotient.liftOn o
    (fun c ↦ ∑ i : Fin (p + 1),
      FreeAbelianGroup.of (cuspOrbitMk (Gamma0 N) (heckeCosetGL p hp i • c)))
    (by
      rintro c₁ c₂ ⟨γ, hγ, rfl⟩
      obtain ⟨σ, γ', hγ', hperm⟩ := exists_gamma0_heckeCoset_perm hp hcop hγ
      refine (Fintype.sum_equiv σ _ _ fun i ↦ ?_).symm
      rw [gl2_smul_sl2_cusp, heckeCosetGL_mul_mapGL hp (hperm i), mul_smul]
      exact congrArg FreeAbelianGroup.of (cuspOrbitMk_sl2CuspAct _ (hγ' i) _))
@[simp] theorem heckeCuspOp_of (N p : ℕ) (hp : p.Prime) (hcop : Nat.Coprime p N) (c : Cusp) :
    heckeCuspOp N p hp hcop (FreeAbelianGroup.of (cuspOrbitMk (Gamma0 N) c)) =
      ∑ i : Fin (p + 1), FreeAbelianGroup.of (cuspOrbitMk (Gamma0 N) (heckeCosetGL p hp i • c)) :=
  FreeAbelianGroup.lift_apply_of _ _
/-- **Boundary equivariance of `T_p`**: `∂(T_p x) = T_p^{cusp}(∂ x)` for prime `p ∤ N`. -/
theorem boundaryMap_heckeOp (N p : ℕ) (hp : p.Prime) (hcop : Nat.Coprime p N)
    (x : ModularSymbolQuot (Gamma0 N)) :
    boundaryMap (Gamma0 N) (heckeOp N p hp hcop x) =
      heckeCuspOp N p hp hcop (boundaryMap (Gamma0 N) x) :=
  congrArg (fun f : ModularSymbolQuot (Gamma0 N) →+ _ ↦ f x)
    (ModularSymbolQuot.hom_ext (φ := (boundaryMap (Gamma0 N)).comp (heckeOp N p hp hcop))
      (ψ := (heckeCuspOp N p hp hcop).comp (boundaryMap (Gamma0 N)))
      fun _ _ ↦ by simp [Finset.sum_sub_distrib])
/-- **Cuspidal preservation**: `T_p` preserves `S₂(Γ₀(N)) = ker(∂)`. -/
theorem heckeOp_mem_cuspidalSubgroup (N p : ℕ) (hp : p.Prime) (hcop : Nat.Coprime p N)
    {x : ModularSymbolQuot (Gamma0 N)} (hx : x ∈ cuspidalSubgroup (Gamma0 N)) :
    heckeOp N p hp hcop x ∈ cuspidalSubgroup (Gamma0 N) := by
  rw [mem_cuspidalSubgroup_iff, boundaryMap_heckeOp, (mem_cuspidalSubgroup_iff _ _).mp hx, map_zero]
/-- Predicate that every Hermite normal form Hecke right-coset matrix fixes `[c]_{Γ₀(N)}`. -/
@[expose] def IsHeckeInvariantCusp (N p : ℕ) (hp : p.Prime) (c : Cusp) : Prop :=
  ∀ i : Fin (p + 1), cuspOrbitMk (Gamma0 N) (heckeCosetGL p hp i • c) = cuspOrbitMk (Gamma0 N) c
/-- The cusp `∞` is `T_p`-invariant for every level `N` and prime `p`. -/
theorem isHeckeInvariantCusp_infty (N p : ℕ) (hp : p.Prime) :
    IsHeckeInvariantCusp N p hp ∞ := fun i ↦ by
  rw [show heckeCosetGL p hp i • (∞ : Cusp) = ∞ by
    rw [← cuspOfPair_one_zero, heckeCosetGL, gl2IntMatrix_smul_cuspOfPair _ _ (Or.inl one_ne_zero)]
    simp [heckeCosetMatrix_apply_10]]
/-- The cusp `0` is `T_p`-invariant for every level `N` and prime `p` with `Nat.Coprime p N`. -/
theorem isHeckeInvariantCusp_zero (N p : ℕ) (hp : p.Prime) (hcop : Nat.Coprime p N) :
    IsHeckeInvariantCusp N p hp ((0 : ℚ) : Cusp) := fun i ↦ by
  rw [← cuspOfPair_zero_one, heckeCosetGL, gl2IntMatrix_smul_cuspOfPair _ _ (Or.inr one_ne_zero)]
  dsimp only [heckeCosetMatrix]; split_ifs with hi
  · simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_zero, zero_add, mul_one]
    by_cases hi0 : i.val = 0
    · rw [hi0, Nat.cast_zero, cuspOfPair_of_ne_zero (Int.natCast_ne_zero.mpr hp.ne_zero),
        cuspOfPair_zero_one]; simp
    · have hcop_pi : Nat.Coprime p i.val := hp.coprime_iff_not_dvd.mpr fun hd ↦
        absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hi0) hd) (by omega)
      obtain ⟨a, c', hac⟩ : IsCoprime (p : ℤ) ((N : ℤ) * (i.val : ℤ)) :=
        Nat.isCoprime_iff_coprime.mpr (by simpa [Int.natAbs_mul] using hcop.mul_right hcop_pi)
      let γ : SL(2, ℤ) := ⟨!![a, (i.val : ℤ); -((N : ℤ) * c'), (p : ℤ)],
        by rw [Matrix.det_fin_two]; simp; linarith⟩
      rw [show cuspOfPair (i.val : ℤ) (p : ℤ) = sl2CuspAct γ (cuspOfPair 0 1) by
        rw [cuspOfPair_zero_one, sl2CuspAct_zero]; rfl]
      exact cuspOrbitMk_sl2CuspAct (Gamma0 N) (by rw [Gamma0_mem]; simp [γ]) _
  · simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_zero, add_zero, zero_add, mul_one]
/-- **Exact boundary scaling `∂(T_p x) = (p + 1) • ∂(x)`** on `Γ₀(N)`-invariant cusp classes. -/
theorem boundaryMap_heckeOp_of_invariant {N p : ℕ} (hp : p.Prime) (hcop : Nat.Coprime p N)
    {α β : Cusp} (hα : IsHeckeInvariantCusp N p hp α) (hβ : IsHeckeInvariantCusp N p hp β) :
    boundaryMap (Gamma0 N) (heckeOp N p hp hcop (modSymQuot (Gamma0 N) α β)) =
      (p + 1) • boundaryMap (Gamma0 N) (modSymQuot (Gamma0 N) α β) := by
  simp only [IsHeckeInvariantCusp] at hα hβ
  rw [boundaryMap_heckeOp, boundaryMap_modSymQuot, map_sub, heckeCuspOp_of, heckeCuspOp_of]
  simp only [hβ, hα, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_sub]
private theorem cuspOrbitMk_eq_one_div_gcd_of_squarefree {N : ℕ} (hN : Squarefree N)
    {u v : ℤ} (hcop : IsCoprime u v) :
    cuspOrbitMk (Gamma0 N) (cuspOfPair u v) =
      cuspOrbitMk (Gamma0 N) (cuspOfPair 1 (Nat.gcd v.natAbs N : ℤ)) := by
  set d : ℕ := Nat.gcd v.natAbs N; set m : ℕ := N / d
  have hdm : d * m = N := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero hN.ne_zero)
  have hcop_dm : Nat.Coprime d m := Nat.coprime_iff_gcd_eq_one.mpr <| Nat.isUnit_iff.mp <|
    hN _ (hdm ▸ mul_dvd_mul (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))
  obtain ⟨w, hw⟩ : (d : ℤ) ∣ v := Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left _ _)
  have hcop_wm : Nat.Coprime w.natAbs m := by
    have hle : d * Nat.gcd w.natAbs m ∣ d := Nat.dvd_gcd
      (by simpa [hw, Int.natAbs_mul] using mul_dvd_mul_left d (Nat.gcd_dvd_left w.natAbs m))
      (hdm ▸ mul_dvd_mul_left d (Nat.gcd_dvd_right _ _))
    exact Nat.coprime_iff_gcd_eq_one.mpr <|
      Nat.eq_one_of_dvd_one ((mul_dvd_mul_iff_left hd_pos.ne').mp (by simpa using hle))
  obtain ⟨inv_v, q_v, hinv⟩ : IsCoprime v (m : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd, Int.natAbs_natCast, hw, Int.natAbs_mul,
      Int.natAbs_natCast]; exact (hcop_dm.mul_left hcop_wm).gcd_eq_one
  obtain ⟨e₀, b₀', hbez⟩ := hcop
  set t : ℤ := inv_v * (w - e₀); set e : ℤ := e₀ + t * v; set b : ℤ := -b₀' + t * u
  let γ : SL(2, ℤ) := ⟨!![u - b * (d : ℤ), b; v - e * (d : ℤ), e], by
    rw [Matrix.det_fin_two]; dsimp only [e, b]; simp; linear_combination hbez⟩
  have hγ : γ ∈ Gamma0 N := by
    rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]
    obtain ⟨k, hk⟩ : (m : ℤ) ∣ w - e := ⟨q_v * (w - e₀), by
      dsimp only [e, t]; linear_combination -(w - e₀) * hinv⟩
    exact ⟨k, by
      change v - e * (d : ℤ) = (N : ℤ) * k
      rw [hw, ← (by exact_mod_cast hdm : (d : ℤ) * (m : ℤ) = (N : ℤ)), mul_assoc, ← hk]; ring⟩
  rw [show cuspOfPair u v = sl2CuspAct γ (cuspOfPair 1 (d : ℤ)) by
    rw [sl2CuspAct_cuspOfPair γ (Or.inl one_ne_zero)]; congr 1 <;> dsimp only [γ] <;> simp]
  exact cuspOrbitMk_sl2CuspAct (Gamma0 N) hγ _
/-- For squarefree `N` and prime `p ∤ N`, every cusp in `Γ₀(N) \ ℙ¹(ℚ)` is `T_p`-invariant. -/
theorem isHeckeInvariantCusp_of_squarefree {N p : ℕ} (hp : p.Prime) (hN : Squarefree N)
    (hcop : Nat.Coprime p N) (c : Cusp) : IsHeckeInvariantCusp N p hp c := fun i ↦ by
  set u := cuspNum c; set v := cuspDen c; have hcop_uv := isCoprime_cuspNum_cuspDen c
  rw [(cuspOfPair_cuspNum_cuspDen c).symm, heckeCosetGL,
    gl2IntMatrix_smul_cuspOfPair _ _ (ne_zero_of_isCoprime hcop_uv)]
  set M := heckeCosetMatrix p i
  set u₁ := M 0 0 * u + M 0 1 * v; set v₁ := M 1 0 * u + M 1 1 * v
  set g : ℕ := Int.gcd u₁ v₁
  have hg_dvd_p : g ∣ p := Int.ofNat_dvd.mp <| by
    obtain ⟨r, s, hrs⟩ := hcop_uv
    have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = (p : ℤ) := by
      rw [← Matrix.det_fin_two]; exact det_heckeCosetMatrix p i
    convert dvd_add (dvd_mul_of_dvd_right (Int.gcd_dvd_left u₁ v₁) (r * M 1 1 - s * M 1 0))
      (dvd_mul_of_dvd_right (Int.gcd_dvd_right u₁ v₁) (s * M 0 0 - r * M 0 1)) using 1
    dsimp only [u₁, v₁]; linear_combination -(r * u + s * v) * hdet - (p : ℤ) * hrs
  have hg_pos : 0 < g := Nat.pos_of_ne_zero fun h0 ↦ hp.ne_zero (zero_dvd_iff.mp (h0 ▸ hg_dvd_p))
  obtain ⟨u₂, hu₂⟩ := Int.gcd_dvd_left u₁ v₁; obtain ⟨v₂, hv₂⟩ := Int.gcd_dvd_right u₁ v₁
  have hcusp_eq : cuspOfPair u₁ v₁ = cuspOfPair u₂ v₂ :=
    (congrArg₂ cuspOfPair hu₂ hv₂).trans (cuspOfPair_mul_left (Int.natCast_ne_zero.mpr hg_pos.ne'))
  have hgcd_eq : Nat.gcd v₂.natAbs N = Nat.gcd v.natAbs N := by
    rw [← (hcop.coprime_dvd_left hg_dvd_p).gcd_mul_left_cancel v₂.natAbs, ← Int.natAbs_natCast g,
      ← Int.natAbs_mul, ← hv₂]
    dsimp only [v₁, M]; rw [heckeCosetMatrix_apply_10, zero_mul, zero_add]
    rcases (by dsimp only [heckeCosetMatrix]; split_ifs <;> simp :
      heckeCosetMatrix p i 1 1 = (p : ℤ) ∨ heckeCosetMatrix p i 1 1 = 1) with h11 | h11
    · rw [h11, Int.natAbs_mul, Int.natAbs_natCast]; exact hcop.gcd_mul_left_cancel v.natAbs
    · rw [h11, one_mul]
  rw [hcusp_eq, cuspOrbitMk_eq_one_div_gcd_of_squarefree hN (isCoprime_div_gcd hg_pos hu₂ hv₂ rfl),
    hgcd_eq, ← cuspOrbitMk_eq_one_div_gcd_of_squarefree hN hcop_uv]
/-- **Squarefree boundary Hecke formula**: for `Squarefree N`, prime `p ∤ N`, `∂(T_p x)=(p+1)∂x`. -/
theorem boundaryMap_heckeOp_of_squarefree {N p : ℕ} (hp : p.Prime) (hN : Squarefree N)
    (hcop : Nat.Coprime p N) (x : ModularSymbolQuot (Gamma0 N)) :
    boundaryMap (Gamma0 N) (heckeOp N p hp hcop x) = (p + 1) • boundaryMap (Gamma0 N) x :=
  congrArg (fun f : ModularSymbolQuot (Gamma0 N) →+ _ ↦ f x)
    (ModularSymbolQuot.hom_ext (φ := (boundaryMap (Gamma0 N)).comp (heckeOp N p hp hcop))
      (ψ := (p + 1) • boundaryMap (Gamma0 N)) fun α β ↦ boundaryMap_heckeOp_of_invariant hp hcop
        (isHeckeInvariantCusp_of_squarefree hp hN hcop α)
        (isHeckeInvariantCusp_of_squarefree hp hN hcop β))
end HeckeOperatorAction

/-! ### 4. Star Involution `ι = !![-1, 0; 0, 1]` and `M⁺ ⊕ M⁻` Eigenspace Decomposition -/
section StarInvolutionAndSplitting
/-- The star-involution matrix `ι = !![-1, 0; 0, 1]` of determinant `-1`. -/
@[expose] def matIota : Matrix (Fin 2) (Fin 2) ℤ := !![-1, 0; 0, 1]
@[simp] theorem det_matIota : matIota.det = -1 := by decide
@[simp] theorem matIota_sq : matIota * matIota = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> decide
/-- Star involution embedded in `GL (Fin 2) ℚ`. -/
@[expose] noncomputable def starGL : GL (Fin 2) ℚ := gl2IntMatrixToGL matIota (by decide)
@[simp] theorem starGL_sq : starGL * starGL = 1 := by
  rw [starGL, ← gl2IntMatrixToGL_mul]; ext i j
  simp only [gl2IntMatrixToGL_apply, matIota_sq, Matrix.GeneralLinearGroup.coe_one,
    Matrix.one_apply]
  split_ifs <;> simp
@[simp] theorem starGL_smul_infty : starGL • (∞ : Cusp) = ∞ := by
  rw [← cuspOfPair_one_zero, starGL, gl2IntMatrix_smul_cuspOfPair _ _ (Or.inl one_ne_zero)]
  simp [matIota]
@[simp] theorem starGL_smul_coe (q : ℚ) : starGL • (q : Cusp) = ((-q : ℚ) : Cusp) := by
  have hden : (q.den : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr q.den_nz
  rw [show (q : Cusp) = cuspOfPair q.num q.den by
    rw [cuspOfPair_of_ne_zero hden, Int.cast_natCast, Rat.num_div_den],
    starGL, gl2IntMatrix_smul_cuspOfPair _ _ (Or.inr hden)]
  simp only [matIota, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, neg_one_mul, zero_mul, add_zero, zero_add, one_mul,
    cuspOfPair_of_ne_zero hden, Int.cast_neg, Int.cast_natCast, neg_div, Rat.num_div_den]
/-- Conjugation by `ι` preserves `Γ₀(N)` via `!![a, b; c, d] ↦ !![a, -b; -c, d]`. -/
theorem starGL_conj_gamma0 (N : ℕ) {g : SL(2, ℤ)} (hg : g ∈ Gamma0 N) :
    ∃ g' ∈ Gamma0 N, starGL * mapGL ℚ g = mapGL ℚ g' * starGL := by
  let g' : SL(2, ℤ) := ⟨!![g 0 0, -g 0 1; -g 1 0, g 1 1], by
    have hd := det_eq_of_sl2 g; rw [Matrix.det_fin_two]; simp; linarith⟩
  refine ⟨g', by rw [Gamma0_mem] at hg ⊢; simp [g', hg], ?_⟩
  rw [← gl2IntMatrixToGL_eq_mapGL g, ← gl2IntMatrixToGL_eq_mapGL g', starGL,
    ← gl2IntMatrixToGL_mul, ← gl2IntMatrixToGL_mul]
  ext i j; simp only [gl2IntMatrixToGL_apply]; congr 1
  fin_cases i <;> fin_cases j <;> simp [matIota, g', Matrix.mul_apply, Fin.sum_univ_two]
/-- Universal star involution `ι : ModularSymbol →+ ModularSymbol`. -/
@[expose] noncomputable def starInvUniversal : ModularSymbol →+ ModularSymbol := gl2End starGL
@[simp] theorem starInvUniversal_modSym (α β : Cusp) :
    starInvUniversal (modSym α β) = modSym (starGL • α) (starGL • β) := gl2End_modSym starGL α β
theorem starInvUniversal_involutive (x : ModularSymbol) :
    starInvUniversal (starInvUniversal x) = x := by
  change (gl2End starGL).comp (gl2End starGL) x = x; rw [← gl2End_mul, starGL_sq, gl2End_one]; rfl
/-- **Level-`Γ₀(N)` star involution `ι : 𝓜₂(Γ₀(N)) →+ 𝓜₂(Γ₀(N))`**. -/
@[expose] noncomputable def starInv (N : ℕ) :
    ModularSymbolQuot (Gamma0 N) →+ ModularSymbolQuot (Gamma0 N) :=
  ModularSymbolQuot.lift ((toModularSymbolQuot (Gamma0 N)).comp starInvUniversal) (fun g hg x ↦ by
    obtain ⟨g', hg', hconj⟩ := starGL_conj_gamma0 N hg
    change toModularSymbolQuot (Gamma0 N) (starGL • (g • x)) = _
    rw [gl2_smul_sl2_sym, hconj, mul_smul]; exact toModularSymbolQuot_smul _ hg' _)
@[simp] theorem starInv_modSymQuot (N : ℕ) (α β : Cusp) :
    starInv N (modSymQuot (Gamma0 N) α β) =
      modSymQuot (Gamma0 N) (starGL • α) (starGL • β) := rfl
/-- Exact involutivity `ι(ι(x)) = x` on `𝓜₂(Γ₀(N))`. -/
theorem starInv_involutive (N : ℕ) (x : ModularSymbolQuot (Gamma0 N)) :
    starInv N (starInv N x) = x :=
  congrArg (fun f : ModularSymbolQuot (Gamma0 N) →+ _ ↦ f x)
    (ModularSymbolQuot.hom_ext (φ := (starInv N).comp (starInv N)) (ψ := AddMonoidHom.id _)
      fun _ _ ↦ by simp [← mul_smul])
/-- The star involution preserves the cuspidal subspace `S₂(Γ₀(N)) = ker(∂)`. -/
theorem starInv_mem_cuspidalSubgroup (N : ℕ) {x : ModularSymbolQuot (Gamma0 N)}
    (hx : x ∈ cuspidalSubgroup (Gamma0 N)) : starInv N x ∈ cuspidalSubgroup (Gamma0 N) := by
  let starCusp : LevelCuspDivisor (Gamma0 N) →+ LevelCuspDivisor (Gamma0 N) :=
    FreeAbelianGroup.lift fun o ↦ Quotient.liftOn o
      (fun c ↦ FreeAbelianGroup.of (cuspOrbitMk (Gamma0 N) (starGL • c))) (by
        rintro c₁ c₂ ⟨g, hg, rfl⟩; obtain ⟨g', hg', hconj⟩ := starGL_conj_gamma0 N hg
        rw [gl2_smul_sl2_cusp, hconj, mul_smul]
        exact (congrArg FreeAbelianGroup.of (cuspOrbitMk_sl2CuspAct _ hg' _)).symm)
  have hcomm : (boundaryMap (Gamma0 N)).comp (starInv N) =
      starCusp.comp (boundaryMap (Gamma0 N)) := ModularSymbolQuot.hom_ext fun _ _ ↦ rfl
  rw [mem_cuspidalSubgroup_iff] at hx ⊢
  rw [show boundaryMap _ (starInv N x) = starCusp (boundaryMap _ x) from
    congrArg (fun f : ModularSymbolQuot (Gamma0 N) →+ _ ↦ f x) hcomm, hx, map_zero]
/-- **Commutativity `ι ∘ T_p = T_p ∘ ι`** on `𝓜₂(Γ₀(N))` for prime `p ∤ N`. -/
theorem starInv_heckeOp (N p : ℕ) (hp : p.Prime) (hcop : Nat.Coprime p N)
    (x : ModularSymbolQuot (Gamma0 N)) :
    starInv N (heckeOp N p hp hcop x) = heckeOp N p hp hcop (starInv N x) := by
  refine congrArg (fun f : ModularSymbolQuot (Gamma0 N) →+ _ ↦ f x)
    (ModularSymbolQuot.hom_ext (φ := (starInv N).comp (heckeOp N p hp hcop))
      (ψ := (heckeOp N p hp hcop).comp (starInv N)) fun α β ↦ ?_)
  simp only [AddMonoidHom.comp_apply, heckeOp_modSymQuot, starInv_modSymQuot, map_sum]
  let σ : Fin (p + 1) → Fin (p + 1) := fun i ↦
    if _ : i.val = 0 then i else if _ : i.val < p then ⟨p - i.val, by omega⟩ else i
  have hσ_inv : Function.Involutive σ := fun i ↦ by
    dsimp only [σ]; by_cases h1 : i.val = 0
    · simp [h1]
    · by_cases h2 : i.val < p
      · simp only [h1, h2, show p - i.val ≠ 0 by omega, show p - i.val < p by omega, ↓reduceDIte]
        exact Fin.ext (by dsimp only; omega)
      · simp [h1, h2]
  refine Fintype.sum_equiv hσ_inv.toPerm _ _ fun i ↦ ?_
  simp only [Function.Involutive.coe_toPerm, ← mul_smul]; dsimp only [σ]
  have hdiag (a d : ℤ) : matIota * !![a, 0; 0, d] = !![a, 0; 0, d] * matIota := by
    ext r s; fin_cases r <;> fin_cases s <;> simp [matIota, Matrix.mul_apply, Fin.sum_univ_two]
  have hcommGL (i : Fin (p + 1)) (hmat : matIota * heckeCosetMatrix p i =
      heckeCosetMatrix p i * matIota) :
      starGL * heckeCosetGL p hp i = heckeCosetGL p hp i * starGL := by
    rw [starGL, heckeCosetGL, ← gl2IntMatrixToGL_mul, ← gl2IntMatrixToGL_mul]
    ext r s; simp only [gl2IntMatrixToGL_apply, hmat]
  by_cases h1 : i.val = 0
  · simp only [h1, ↓reduceDIte, hcommGL i (by
      simp only [heckeCosetMatrix, h1, hp.pos, ↓reduceIte, Nat.cast_zero]; exact hdiag 1 p)]
  · by_cases h2 : i.val < p
    · have hmat : matIota * heckeCosetMatrix p i =
          (matT⁻¹ : SL(2, ℤ)).1 * (heckeCosetMatrix p ⟨p - i.val, by omega⟩ * matIota) := by
        rw [ModularGroup.coe_T_inv,
          show heckeCosetMatrix p i = !![1, (i.val : ℤ); 0, (p : ℤ)] by
            simp [heckeCosetMatrix, h2],
          show heckeCosetMatrix p ⟨p - i.val, by omega⟩ = !![1, (p : ℤ) - i.val; 0, (p : ℤ)] by
            simp [heckeCosetMatrix, show p - i.val < p by omega, Int.ofNat_sub (le_of_lt h2)]]
        ext r s; fin_cases r <;> fin_cases s <;>
          simp [matIota, Matrix.mul_apply, Fin.sum_univ_two, sub_eq_add_neg, add_comm,
            add_left_comm]
      have hGL : starGL * heckeCosetGL p hp i =
          mapGL ℚ matT⁻¹ * (heckeCosetGL p hp ⟨p - i.val, by omega⟩ * starGL) := by
        rw [starGL, heckeCosetGL, heckeCosetGL, ← gl2IntMatrixToGL_eq_mapGL matT⁻¹,
          ← gl2IntMatrixToGL_mul, ← gl2IntMatrixToGL_mul, ← gl2IntMatrixToGL_mul]
        ext r s; simp only [gl2IntMatrixToGL_apply, hmat]
      simp only [h1, h2, ↓reduceDIte, hGL, mul_smul]
      exact modSymQuot_smul (Gamma0 N) (by rw [Gamma0_mem, ModularGroup.coe_T_inv]; simp) _ _
    · simp only [h1, h2, ↓reduceDIte, hcommGL i (by
        simp only [heckeCosetMatrix, h2, ↓reduceIte]; exact hdiag p 1)]
section Eigenspace
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
/-- Plus eigenspace `M⁺ = ker(τ - id)` of an `R`-linear involution `τ : M →ₗ[R] M`. -/
@[expose] def plusEigenspace (τ : M →ₗ[R] M) : Submodule R M := LinearMap.ker (τ - LinearMap.id)
/-- Minus eigenspace `M⁻ = ker(τ + id)` of an `R`-linear involution `τ : M →ₗ[R] M`. -/
@[expose] def minusEigenspace (τ : M →ₗ[R] M) : Submodule R M := LinearMap.ker (τ + LinearMap.id)
theorem mem_plusEigenspace_iff {τ : M →ₗ[R] M} {x : M} :
    x ∈ plusEigenspace τ ↔ τ x = x := by simp [plusEigenspace, sub_eq_zero]
theorem mem_minusEigenspace_iff {τ : M →ₗ[R] M} {x : M} :
    x ∈ minusEigenspace τ ↔ τ x = -x := by simp [minusEigenspace, add_eq_zero_iff_eq_neg]
/-- Canonical plus projector `x ↦ 2⁻¹ • (x + τ x)` over any `CommRing R` with `IsUnit (2 : R)`. -/
@[expose] noncomputable def plusProj (h2 : IsUnit (2 : R)) (τ : M →ₗ[R] M) : M →ₗ[R] M :=
  (↑(h2.unit⁻¹) : R) • (LinearMap.id + τ)
/-- Canonical minus projector `x ↦ 2⁻¹ • (x - τ x)` over any `CommRing R` with `IsUnit (2 : R)`. -/
@[expose] noncomputable def minusProj (h2 : IsUnit (2 : R)) (τ : M →ₗ[R] M) : M →ₗ[R] M :=
  (↑(h2.unit⁻¹) : R) • (LinearMap.id - τ)
private theorem inv_two_mul_two (h2 : IsUnit (2 : R)) : (↑(h2.unit⁻¹) : R) * (2 : R) = 1 := by simp
private theorem eq_zero_of_two_smul_eq_zero (h2 : IsUnit (2 : R)) {x : M} (hx : (2 : R) • x = 0) :
    x = 0 := by rw [← one_smul R x, ← inv_two_mul_two h2, mul_smul, hx, smul_zero]
theorem plusProj_add_minusProj (h2 : IsUnit (2 : R)) (τ : M →ₗ[R] M) (x : M) :
    plusProj h2 τ x + minusProj h2 τ x = x := by
  simp only [plusProj, minusProj, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.id_apply, ← smul_add]
  rw [show x + τ x + (x - τ x) = (2 : R) • x by rw [two_smul]; abel, smul_smul,
    inv_two_mul_two h2, one_smul]
theorem plusProj_mem_plusEigenspace (h2 : IsUnit (2 : R)) {τ : M →ₗ[R] M}
    (hτ : τ.comp τ = LinearMap.id) (x : M) : plusProj h2 τ x ∈ plusEigenspace τ := by
  rw [mem_plusEigenspace_iff]; simp only [plusProj, LinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.id_apply, _root_.map_smul, map_add, show τ (τ x) = x from
      congrArg (fun f : M →ₗ[R] M ↦ f x) hτ, add_comm]
theorem minusProj_mem_minusEigenspace (h2 : IsUnit (2 : R)) {τ : M →ₗ[R] M}
    (hτ : τ.comp τ = LinearMap.id) (x : M) : minusProj h2 τ x ∈ minusEigenspace τ := by
  rw [mem_minusEigenspace_iff]; simp only [minusProj, LinearMap.smul_apply, LinearMap.sub_apply,
    LinearMap.id_apply, _root_.map_smul, map_sub, show τ (τ x) = x from
      congrArg (fun f : M →ₗ[R] M ↦ f x) hτ, ← smul_neg, neg_sub]
/-- **General eigenspace splitting `M = M⁺ ⊕ M⁻`** when `IsUnit (2 : R)` and `τ² = id`. -/
theorem isCompl_plusEigenspace_minusEigenspace (h2 : IsUnit (2 : R)) {τ : M →ₗ[R] M}
    (hτ : τ.comp τ = LinearMap.id) : IsCompl (plusEigenspace τ) (minusEigenspace τ) :=
  ⟨Submodule.disjoint_def.mpr fun x hx₁ hx₂ ↦ eq_zero_of_two_smul_eq_zero h2 <| by
    rw [mem_plusEigenspace_iff] at hx₁; rw [mem_minusEigenspace_iff] at hx₂
    rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp (hx₁.symm.trans hx₂),
   codisjoint_iff.mpr <| eq_top_iff.mpr fun x _ ↦ plusProj_add_minusProj h2 τ x ▸
    Submodule.add_mem_sup (plusProj_mem_plusEigenspace h2 hτ x)
      (minusProj_mem_minusEigenspace h2 hτ x)⟩
end Eigenspace
/-- Base-changed star involution on `R ⊗[ℤ] 𝓜₂(Γ₀(N))` for any commutative ring `R`. -/
@[expose] noncomputable def starInvBaseChange (R : Type*) [CommRing R] (N : ℕ) :
    (R ⊗[ℤ] ModularSymbolQuot (Gamma0 N)) →ₗ[R] (R ⊗[ℤ] ModularSymbolQuot (Gamma0 N)) :=
  LinearMap.baseChange R (starInv N).toIntLinearMap
theorem starInvBaseChange_comp_self (R : Type*) [CommRing R] (N : ℕ) :
    (starInvBaseChange R N).comp (starInvBaseChange R N) = LinearMap.id := by
  rw [starInvBaseChange, ← LinearMap.baseChange_comp,
    show (starInv N).toIntLinearMap.comp (starInv N).toIntLinearMap = LinearMap.id from
      LinearMap.ext fun x ↦ starInv_involutive N x, LinearMap.baseChange_id]
/-- Rational modular symbols `𝓜₂(Γ₀(N); ℚ) = ℚ ⊗[ℤ] 𝓜₂(Γ₀(N))`. -/
abbrev RatModularSymbol (N : ℕ) : Type := ℚ ⊗[ℤ] ModularSymbolQuot (Gamma0 N)
/-- Rational star involution on `RatModularSymbol N`. -/
@[expose] noncomputable def starInvRat (N : ℕ) :
    RatModularSymbol N →ₗ[ℚ] RatModularSymbol N := starInvBaseChange ℚ N
/-- **Rational star-involution eigenspace decomposition `𝓜₂(Γ₀(N); ℚ) = M⁺ ⊕ M⁻`**. -/
theorem isCompl_ratModularSymbol_plus_minus (N : ℕ) :
    IsCompl (plusEigenspace (starInvRat N)) (minusEigenspace (starInvRat N)) :=
  isCompl_plusEigenspace_minusEigenspace (isUnit_iff_ne_zero.mpr (by norm_num : (2 : ℚ) ≠ 0))
    (starInvBaseChange_comp_self ℚ N)
end StarInvolutionAndSplitting

/-! ### 5. Birch–Stevens Twisted Modular-Symbol Period Map and Parity Law -/
section BirchStevensPeriodMap
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
/-- **Birch–Stevens twisted period sum**: `∑_{a mod m} χ(a) • Φ({a/m, ∞}_{Γ₀(N)})`. -/
@[expose] noncomputable def birchStevensSum (N m : ℕ) [NeZero m] (χ : DirichletCharacter R m)
    (Φ : ModularSymbolQuot (Gamma0 N) →+ M) : M :=
  ∑ a : ZMod m, χ a • Φ (modSymQuot (Gamma0 N) (((a.val : ℚ) / (m : ℚ)) : Cusp) ∞)
theorem birchStevensSum_zero (N m : ℕ) [NeZero m] (χ : DirichletCharacter R m) :
    birchStevensSum N m χ (0 : ModularSymbolQuot (Gamma0 N) →+ M) = 0 := by simp [birchStevensSum]
theorem birchStevensSum_add (N m : ℕ) [NeZero m] (χ : DirichletCharacter R m)
    (Φ Ψ : ModularSymbolQuot (Gamma0 N) →+ M) : birchStevensSum N m χ (Φ + Ψ) =
      birchStevensSum N m χ Φ + birchStevensSum N m χ Ψ := by
  simp [birchStevensSum, smul_add, Finset.sum_add_distrib]
theorem birchStevensSum_neg (N m : ℕ) [NeZero m] (χ : DirichletCharacter R m)
    (Φ : ModularSymbolQuot (Gamma0 N) →+ M) :
    birchStevensSum N m χ (-Φ) = -birchStevensSum N m χ Φ := by simp [birchStevensSum]
/-- `T`-periodicity + star symmetry: `{(-a).val/m, ∞}_{Γ₀(N)} = ι({a.val/m, ∞}_{Γ₀(N)})`. -/
theorem modSymQuot_neg_zmod_div_eq_starInv (N m : ℕ) [NeZero m] (a : ZMod m) :
    modSymQuot (Gamma0 N) ((((-a).val : ℚ) / (m : ℚ)) : Cusp) ∞ =
      starInv N (modSymQuot (Gamma0 N) (((a.val : ℚ) / (m : ℚ)) : Cusp) ∞) := by
  rw [starInv_modSymQuot, starGL_smul_coe, starGL_smul_infty]
  by_cases ha : a = 0
  · subst ha; simp
  · have : NeZero a := ⟨ha⟩; have hmQ : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
    have hmZ : (m : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (NeZero.ne m)
    have hq : (((-a).val : ℚ) / (m : ℚ)) = 1 + -((a.val : ℚ) / (m : ℚ)) := by
      rw [ZMod.val_neg_of_ne_zero a, Nat.cast_sub (le_of_lt (ZMod.val_lt a))]; field_simp; ring
    have hTact : sl2CuspAct matT ((-((a.val : ℚ) / (m : ℚ)) : ℚ) : Cusp) =
        (((1 + -((a.val : ℚ) / (m : ℚ)) : ℚ) : Cusp)) := by
      rw [show ((-((a.val : ℚ) / (m : ℚ)) : ℚ) : Cusp) = cuspOfPair (-(a.val : ℤ)) (m : ℤ) by
          rw [cuspOfPair_of_ne_zero hmZ]; push_cast; rw [neg_div],
        sl2CuspAct_cuspOfPair matT (Or.inr hmZ), ModularGroup.coe_T]
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, one_mul, zero_mul, zero_add, cuspOfPair_of_ne_zero hmZ]
      congr 1; push_cast; field_simp; ring
    conv_lhs => rw [hq, ← hTact, ← (show sl2CuspAct matT ∞ = ∞ by
      rw [sl2CuspAct_infty, ModularGroup.coe_T]; exact cuspOfPair_one_zero)]
    exact modSymQuot_smul (Gamma0 N) (by rw [Gamma0_mem]; simp) _ _
/-- **Birch–Stevens star law**: `birchStevensSum (Φ ∘ ι) = χ(-1) • birchStevensSum Φ`. -/
theorem birchStevensSum_starInv (N m : ℕ) [NeZero m] (χ : DirichletCharacter R m)
    (Φ : ModularSymbolQuot (Gamma0 N) →+ M) :
    birchStevensSum N m χ (Φ.comp (starInv N)) = χ (-1) • birchStevensSum N m χ Φ := by
  dsimp only [birchStevensSum]; rw [Finset.smul_sum]
  refine (Fintype.sum_equiv (Equiv.neg (ZMod m)) _ _ fun a ↦ ?_).symm
  simp only [Equiv.neg_apply, AddMonoidHom.comp_apply, modSymQuot_neg_zmod_div_eq_starInv,
    starInv_involutive, ← mul_smul]
  rw [show (-a : ZMod m) = (-1 : ZMod m) * a by ring, map_mul]
/-- **Birch–Stevens parity vanishing (even `χ` kills `M⁻`)**. -/
theorem birchStevensSum_eq_zero_of_even_of_odd (h2 : IsUnit (2 : R)) {N m : ℕ} [NeZero m]
    {χ : DirichletCharacter R m} (hχ : χ.Even) {Φ : ModularSymbolQuot (Gamma0 N) →+ M}
    (hΦ : Φ.comp (starInv N) = -Φ) : birchStevensSum N m χ Φ = 0 := by
  have h1 := birchStevensSum_starInv N m χ Φ; rw [hΦ, birchStevensSum_neg, hχ, one_smul] at h1
  exact eq_zero_of_two_smul_eq_zero h2 (by rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp h1.symm)
/-- **Birch–Stevens parity vanishing (odd `χ` kills `M⁺`)**. -/
theorem birchStevensSum_eq_zero_of_odd_of_even (h2 : IsUnit (2 : R)) {N m : ℕ} [NeZero m]
    {χ : DirichletCharacter R m} (hχ : χ.Odd) {Φ : ModularSymbolQuot (Gamma0 N) →+ M}
    (hΦ : Φ.comp (starInv N) = Φ) : birchStevensSum N m χ Φ = 0 := by
  have h1 := birchStevensSum_starInv N m χ Φ; rw [hΦ, hχ, neg_one_smul] at h1
  exact eq_zero_of_two_smul_eq_zero h2 (by rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp h1)
/-- **Even `χ` pairs exclusively with `Φ⁺ = 2⁻¹ • (Φ + Φ ∘ ι)`**. -/
theorem birchStevensSum_eq_plus_of_even (h2 : IsUnit (2 : R)) {N m : ℕ} [NeZero m]
    {χ : DirichletCharacter R m} (hχ : χ.Even) (Φ : ModularSymbolQuot (Gamma0 N) →+ M) :
    birchStevensSum N m χ Φ =
      (↑(h2.unit⁻¹) : R) • birchStevensSum N m χ (Φ + Φ.comp (starInv N)) := by
  rw [birchStevensSum_add, birchStevensSum_starInv, hχ, one_smul, ← two_smul R, smul_smul,
    inv_two_mul_two h2, one_smul]
/-- **Odd `χ` pairs exclusively with `Φ⁻ = 2⁻¹ • (Φ - Φ ∘ ι)`**. -/
theorem birchStevensSum_eq_minus_of_odd (h2 : IsUnit (2 : R)) {N m : ℕ} [NeZero m]
    {χ : DirichletCharacter R m} (hχ : χ.Odd) (Φ : ModularSymbolQuot (Gamma0 N) →+ M) :
    birchStevensSum N m χ Φ =
      (↑(h2.unit⁻¹) : R) • birchStevensSum N m χ (Φ - Φ.comp (starInv N)) := by
  rw [sub_eq_add_neg, birchStevensSum_add, birchStevensSum_neg, birchStevensSum_starInv, hχ,
    neg_one_smul, neg_neg, ← two_smul R, smul_smul, inv_two_mul_two h2, one_smul]
end BirchStevensPeriodMap

/-! ### 6. Closed 0-Binder Concrete Realizations and Sharp Counterexamples -/
section ConcreteHeckeRealizations
/-- Odd quadratic Dirichlet character `χ₋₄ : DirichletCharacter ℚ 4` (`χ₋₄(1) = 1, χ₋₄(3) = -1`). -/
@[expose] def chiNegFour : DirichletCharacter ℚ 4 where
  toFun a := Int.cast (match a.val with | 1 => (1 : ℤ) | 3 => -1 | _ => 0)
  map_one' := Int.cast_one
  map_mul' a b := by rw [← Int.cast_mul]; exact congrArg Int.cast (by revert a b; decide)
  map_nonunit' a ha := by
    fin_cases a <;> first | exact absurd isUnit_one ha |
      exact absurd (isUnit_iff_exists_inv.mpr ⟨(3 : ZMod 4), rfl⟩) ha | exact Int.cast_zero
/-- Odd quadratic Dirichlet character `χ₋₃ : DirichletCharacter ℚ 3` (`χ₋₃(1) = 1, χ₋₃(2) = -1`). -/
@[expose] def chiNegThree : DirichletCharacter ℚ 3 where
  toFun a := Int.cast (match a.val with | 1 => (1 : ℤ) | 2 => -1 | _ => 0)
  map_one' := Int.cast_one
  map_mul' a b := by rw [← Int.cast_mul]; exact congrArg Int.cast (by revert a b; decide)
  map_nonunit' a ha := by
    fin_cases a <;> first | exact absurd isUnit_one ha |
      exact absurd (isUnit_iff_exists_inv.mpr ⟨(2 : ZMod 3), rfl⟩) ha | exact Int.cast_zero
theorem chiNegFour_odd : chiNegFour.Odd := by change ((-1 : ℤ) : ℚ) = -1; norm_num
theorem chiNegThree_odd : chiNegThree.Odd := by change ((-1 : ℤ) : ℚ) = -1; norm_num
private theorem sl2CuspAct_pair_rep (g : SL(2, ℤ)) (c : Cusp) :
    (cuspNum (sl2CuspAct g c) = g 0 0 * cuspNum c + g 0 1 * cuspDen c ∧
      cuspDen (sl2CuspAct g c) = g 1 0 * cuspNum c + g 1 1 * cuspDen c) ∨
    (cuspNum (sl2CuspAct g c) = -(g 0 0 * cuspNum c + g 0 1 * cuspDen c) ∧
      cuspDen (sl2CuspAct g c) = -(g 1 0 * cuspNum c + g 1 1 * cuspDen c)) := by
  have hcop₀ := isCoprime_cuspNum_cuspDen c
  have hcop₂ : IsCoprime (g 0 0 * cuspNum c + g 0 1 * cuspDen c)
      (g 1 0 * cuspNum c + g 1 1 * cuspDen c) := by
    obtain ⟨u, v, huv⟩ := hcop₀
    exact ⟨u * g 1 1 - v * g 1 0, v * g 0 0 - u * g 0 1, by
      linear_combination (g 0 0 * g 1 1 - g 0 1 * g 1 0) * huv + det_eq_of_sl2 g⟩
  exact (cuspOfPair_eq_iff_of_isCoprime (isCoprime_cuspNum_cuspDen _) hcop₂).mp <| by
    rw [cuspOfPair_cuspNum_cuspDen, ← sl2CuspAct_cuspOfPair g (ne_zero_of_isCoprime hcop₀),
      cuspOfPair_cuspNum_cuspDen]
/-- Indicator of the `Γ₀(5)`-orbit of `∞` on `ℙ¹(ℚ)` (`1` when `5 ∣ cuspDen c`, else `0`). -/
@[expose] def gamma0FiveInftyInd (c : Cusp) : ℚ := if (5 : ℤ) ∣ cuspDen c then 1 else 0
/-- Signed indicator separating the `Γ₀(9)`-orbits `[1/3]` (`+1`) and `[2/3]` (`-1`). -/
@[expose] def gamma0NineSplitInd (c : Cusp) : ℚ :=
  if cuspDen c % 9 = 3 ∨ cuspDen c % 9 = 6 then
    if (cuspNum c * (cuspDen c / 3)) % 3 = 1 then 1 else -1
  else 0
private theorem lift_diff_sl2_invariant {f : Cusp → ℚ} {g : SL(2, ℤ)}
    (hinv : ∀ c : Cusp, f (sl2CuspAct g c) = f c) (x : ModularSymbol) :
    ModularSymbol.lift (fun α β ↦ f β - f α) (fun _ _ _ ↦ by ring) (g • x) =
      ModularSymbol.lift (fun α β ↦ f β - f α) (fun _ _ _ ↦ by ring) x :=
  let φ := ModularSymbol.lift (fun α β ↦ f β - f α) (fun _ _ _ ↦ by ring)
  congrArg (fun ψ : ModularSymbol →+ ℚ ↦ ψ x) <| ModularSymbol.hom_ext (φ := φ.comp (sl2End g))
    (ψ := φ) fun α β ↦ by
      change φ (g • modSym α β) = φ (modSym α β)
      rw [sl2_smul_modSym, ModularSymbol.lift_modSym, ModularSymbol.lift_modSym, hinv, hinv]
/-- Explicit nonzero even functional `Φ₅⁺ : 𝓜₂(Γ₀(5)) →+ ℚ` measuring `[∞]_{Γ₀(5)}`. -/
@[expose] noncomputable def evenFunctionalGamma0Five : ModularSymbolQuot (Gamma0 5) →+ ℚ :=
  ModularSymbolQuot.lift
    (ModularSymbol.lift (fun α β ↦ gamma0FiveInftyInd β - gamma0FiveInftyInd α)
      (fun _ _ _ ↦ by ring))
    (fun g hg x ↦ by
      refine lift_diff_sl2_invariant (fun c ↦ ?_) x
      have h10 : (5 : ℤ) ∣ g 1 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp hg)
      have h5 : (5 : ℤ) ∣ (g 1 0 * cuspNum c + g 1 1 * cuspDen c) ↔ (5 : ℤ) ∣ cuspDen c :=
        ⟨fun h ↦ by
          convert dvd_sub (dvd_mul_of_dvd_right ((dvd_add_right (dvd_mul_of_dvd_left h10 _)).mp h)
            (g 0 0)) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h10 (g 0 1)) (cuspDen c)) using 1
          linear_combination cuspDen c * (det_eq_of_sl2 g).symm,
         fun h ↦ dvd_add (dvd_mul_of_dvd_left h10 _) (dvd_mul_of_dvd_right h _)⟩
      rcases sl2CuspAct_pair_rep g c with ⟨_, hd⟩ | ⟨_, hd⟩ <;>
        simp only [gamma0FiveInftyInd, hd, dvd_neg, h5])
/-- Explicit nonzero odd functional `Φ₉⁻ : 𝓜₂(Γ₀(9)) →+ ℚ` separating `[1/3]` and `[2/3]`. -/
@[expose] noncomputable def oddFunctionalGamma0Nine : ModularSymbolQuot (Gamma0 9) →+ ℚ :=
  ModularSymbolQuot.lift
    (ModularSymbol.lift (fun α β ↦ gamma0NineSplitInd β - gamma0NineSplitInd α)
      (fun _ _ _ ↦ by ring))
    (fun g hg x ↦ by
      refine lift_diff_sl2_invariant (fun c ↦ ?_) x
      obtain ⟨k, hk⟩ : (9 : ℤ) ∣ g 1 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp hg)
      have hdet := det_eq_of_sl2 g
      have hcop (m : ℤ) : m ∣ 9 → IsCoprime m (g 1 1) := fun ⟨q, hq⟩ ↦
        ⟨-q * k * g 0 1, g 0 0, by rw [hk] at hdet; linear_combination hdet + k * g 0 1 * hq⟩
      have hstep (s : ℤ) (hs : s = 1 ∨ s = -1)
          (hu : cuspNum (sl2CuspAct g c) = s * (g 0 0 * cuspNum c + g 0 1 * cuspDen c))
          (hv : cuspDen (sl2CuspAct g c) = s * (g 1 0 * cuspNum c + g 1 1 * cuspDen c)) :
          gamma0NineSplitInd (sl2CuspAct g c) = gamma0NineSplitInd c := by
        set u' := s * (g 0 0 * cuspNum c + g 0 1 * cuspDen c)
        set v' := s * (g 1 0 * cuspNum c + g 1 1 * cuspDen c)
        have hcond (z : ℤ) : (z % 9 = 3 ∨ z % 9 = 6) ↔ ((3 : ℤ) ∣ z ∧ ¬ (9 : ℤ) ∣ z) := by omega
        have hdiv (m : ℤ) (hm : m ∣ 9) : m ∣ v' ↔ m ∣ cuspDen c := by
          rw [show v' = s * g 1 1 * cuspDen c + 9 * (s * k * cuspNum c) by
              dsimp only [v']; rw [hk]; ring, dvd_add_left (dvd_mul_of_dvd_left hm _), mul_assoc]
          rcases hs with rfl | rfl <;> simp only [one_mul, neg_one_mul, dvd_neg] <;>
            exact ⟨IsCoprime.dvd_of_dvd_mul_left (hcop m hm), fun h ↦ dvd_mul_of_dvd_right h _⟩
        have hiff : v' % 9 = 3 ∨ v' % 9 = 6 ↔ cuspDen c % 9 = 3 ∨ cuspDen c % 9 = 6 := by
          rw [hcond, hcond, hdiv 3 (by decide), hdiv 9 (dvd_refl _)]
        dsimp only [gamma0NineSplitInd]; rw [hu, hv]
        by_cases h9 : cuspDen c % 9 = 3 ∨ cuspDen c % 9 = 6
        · obtain ⟨w, hw⟩ : (3 : ℤ) ∣ cuspDen c := ((hcond _).mp h9).1
          have hv'div : v' / 3 = s * (3 * k * cuspNum c + g 1 1 * w) := by
            rw [show v' = 3 * (s * (3 * k * cuspNum c + g 1 1 * w)) by
              dsimp only [v']; rw [hk, hw]; ring]; exact Int.mul_ediv_cancel_left _ (by decide)
          have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
          have hdiff : (3 : ℤ) ∣ u' * (v' / 3) - cuspNum c * (cuspDen c / 3) := by
            rw [hv'div, hw, Int.mul_ediv_cancel_left _ (by decide)]
            exact ⟨k * g 0 0 * cuspNum c ^ 2 + 3 * k * g 0 1 * cuspNum c * w +
              g 0 1 * w * (3 * k * cuspNum c + g 1 1 * w), by
                dsimp only [u']; rw [hw]; rw [hk] at hdet
                linear_combination
                  (g 0 0 * cuspNum c + 3 * g 0 1 * w) * (3 * k * cuspNum c + g 1 1 * w) * hs2 +
                  cuspNum c * w * hdet⟩
          simp only [h9, hiff.mpr h9, ↓reduceIte,
            show (u' * (v' / 3)) % 3 = (cuspNum c * (cuspDen c / 3)) % 3 by omega]
        · simp only [h9, mt hiff.mp h9, ↓reduceIte]
      rcases sl2CuspAct_pair_rep g c with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · exact hstep 1 (Or.inl rfl) (by simpa using hu) (by simpa using hv)
      · exact hstep (-1) (Or.inr rfl) (by simpa using hu) (by simpa using hv))
theorem evenFunctionalGamma0Five_starInv :
    evenFunctionalGamma0Five.comp (starInv 5) = evenFunctionalGamma0Five :=
  ModularSymbolQuot.hom_ext fun _ _ ↦ by
    have hstar : ∀ c : Cusp, gamma0FiveInftyInd (starGL • c) = gamma0FiveInftyInd c := fun c ↦ by
      induction c using OnePoint.rec with
      | infty => simp [gamma0FiveInftyInd]
      | coe q => simp only [starGL_smul_coe, gamma0FiveInftyInd, cuspDen_coe, Rat.neg_den]; congr
    simp [evenFunctionalGamma0Five, hstar]
theorem oddFunctionalGamma0Nine_starInv :
    oddFunctionalGamma0Nine.comp (starInv 9) = -oddFunctionalGamma0Nine :=
  ModularSymbolQuot.hom_ext fun _ _ ↦ by
    have hstar : ∀ c : Cusp, gamma0NineSplitInd (starGL • c) = -gamma0NineSplitInd c := fun c ↦ by
      induction c using OnePoint.rec with
      | infty => simp [gamma0NineSplitInd]
      | coe q =>
        simp only [starGL_smul_coe, gamma0NineSplitInd, cuspNum_coe, cuspDen_coe, Rat.neg_num,
          Rat.neg_den]
        by_cases h9 : (q.den : ℤ) % 9 = 3 ∨ (q.den : ℤ) % 9 = 6
        · simp only [h9, ↓reduceIte]
          have hnd3 : ¬ (3 : ℤ) ∣ q.num := fun h ↦ by
            have := Nat.dvd_gcd (Int.ofNat_dvd_left.mp h)
              (Nat.dvd_of_mod_eq_zero (by omega : q.den % 3 = 0))
            rw [q.reduced] at this; exact absurd this (by decide)
          have hprod : (q.num * ((q.den : ℤ) / 3)) % 3 ≠ 0 := by
            rw [Int.mul_emod]
            rcases (by omega : q.num % 3 = 1 ∨ q.num % 3 = 2) with h | h <;>
              rcases (by omega : ((q.den : ℤ) / 3) % 3 = 1 ∨ ((q.den : ℤ) / 3) % 3 = 2) with
                h' | h' <;> simp [h, h']
          rw [neg_mul]; by_cases hp1 : (q.num * ((q.den : ℤ) / 3)) % 3 = 1
          · simp only [show -(q.num * ((q.den : ℤ) / 3)) % 3 ≠ 1 by omega, hp1, ↓reduceIte]
          · simp only [show -(q.num * ((q.den : ℤ) / 3)) % 3 = 1 by omega, hp1, ↓reduceIte, neg_neg]
        · simp only [h9, ↓reduceIte, neg_zero]
    simp only [AddMonoidHom.comp_apply, starInv_modSymQuot, AddMonoidHom.neg_apply,
      oddFunctionalGamma0Nine, ModularSymbolQuot.lift_modSymQuot, ModularSymbol.lift_modSym, hstar]
    ring
/-- **Concrete realization 1**: `p = 2, 3, 5` Hermite cosets and Heilbronn–Merel matrices. -/
theorem hermite_hecke_cosets_and_heilbronnMerel_p2_p3_p5 :
    ((Finset.univ.image (heckeCosetMatrix 2)).card = 3 ∧ ∀ i, (heckeCosetMatrix 2 i).det = 2) ∧
    ((Finset.univ.image (heckeCosetMatrix 3)).card = 4 ∧ ∀ i, (heckeCosetMatrix 3 i).det = 3) ∧
    ((Finset.univ.image (heckeCosetMatrix 5)).card = 6 ∧ ∀ i, (heckeCosetMatrix 5 i).det = 5) ∧
    IsHeilbronnMerel 2 !![2, 1; 0, 1] ∧ IsHeilbronnMerel 3 !![2, 1; 1, 2] ∧
    IsHeilbronnMerel 5 !![3, 1; 1, 2] :=
  ⟨⟨card_heckeCosetMatrix_image (by decide), det_heckeCosetMatrix 2⟩,
   ⟨card_heckeCosetMatrix_image (by decide), det_heckeCosetMatrix 3⟩,
   ⟨card_heckeCosetMatrix_image (by decide), det_heckeCosetMatrix 5⟩,
   isHM_mk (by decide), isHM_mk (by decide), isHM_mk (by decide)⟩
/-- **Concrete realization 1b (Hermite coset vs. Heilbronn–Merel distinction & duality)**. -/
theorem hermite_coset_ne_heilbronnMerel_p3 :
    heckeCosetMatrix 3 1 = !![1, 1; 0, 3] ∧ ¬ IsHeilbronnMerel 3 (heckeCosetMatrix 3 1) ∧
    IsHeilbronnMerel 3 !![2, 1; 1, 2] ∧ heilbronnDual !![2, 1; 1, 2] = !![2, 1; 1, 2] ∧
    (!![2, 1; 1, 2] : Matrix (Fin 2) (Fin 2) ℤ) =
      ((⟨!![2, -1; 1, 0], by decide⟩ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *
        heckeCosetMatrix 3 2 ∧
    IsHeilbronnMerel 5 !![5, 2; 0, 1] ∧ IsHeilbronnMerel 5 (heilbronnDual !![5, 2; 0, 1]) ∧
    ¬ IsHeilbronnMerel 5 (!![5, 2; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ)ᵀ :=
  ⟨by decide, fun h ↦ absurd h.2.1 (by decide), isHM_mk (by decide), by decide, by decide,
   isHM_mk (by decide), (isHeilbronnMerel_heilbronnDual_iff 5 _).mpr (isHM_mk (by decide)),
   fun h ↦ absurd h.2.2.2.1 (by decide)⟩
/-- **Concrete realization 1c**: non-Hermite `Γ₀(5)` witness for `T_2` (`R 1 = !![1,1;5,7]`). -/
theorem heckeOp_nonHermite_coset_reps_witness_N5_p2 :
    let hp2 : Nat.Prime 2 := by decide
    let R : Fin 3 → Matrix (Fin 2) (Fin 2) ℤ := ![!![1, 0; 0, 2], !![1, 1; 5, 7], !![2, 1; 0, 1]]
    (∀ i : Fin 3, R 1 ≠ heckeCosetMatrix 2 i) ∧ (∀ k : Fin 3, (R k).det = 2) ∧
    (∀ k : Fin 3, (R k 1 0 : ZMod 5) = 0) ∧
    (∀ j k : Fin 3, (∃ g ∈ Gamma0 5, (g : Matrix (Fin 2) (Fin 2) ℤ) * R j = R k) → j = k) ∧
    (∀ x : ModularSymbol,
      heckeOp 5 2 hp2 (by decide) (toModularSymbolQuot (Gamma0 5) x) =
        ∑ k : Fin 3, toModularSymbolQuot (Gamma0 5)
          (gl2IntMatrixToGL (R k) (by fin_cases k <;> decide) • x)) := by
  intro hp2 R
  let γ : Fin 3 → SL(2, ℤ) := ![1, ⟨!![1, 0; 5, 1], by decide⟩, ⟨!![1, 1; 0, 1], by decide⟩]
  have hfac (k : Fin 3) : R k = (γ k).1 * heckeCosetMatrix 2 k := by fin_cases k <;> decide
  have hdet (k : Fin 3) : (R k).det = 2 := by fin_cases k <;> decide
  have h10 (k : Fin 3) : (R k 1 0 : ZMod 5) = 0 := by fin_cases k <;> decide
  have hdisj (j k : Fin 3) : (∃ g ∈ Gamma0 5, g.1 * R j = R k) → j = k := by
    rintro ⟨g, _, h⟩; refine (heckeCoset_disjoint hp2 (g := (γ k)⁻¹ * g * γ j) ?_).1
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc, ← hfac j, h, hfac k]
    rw [← Matrix.mul_assoc ((γ k)⁻¹ : SL(2, ℤ)).1, sl2_inv_mul_coe, Matrix.one_mul]
  exact ⟨fun i hi ↦ by
      have h := congrFun (congrFun hi 1) 0; rw [heckeCosetMatrix_apply_10] at h; revert h; decide,
    hdet, h10, hdisj,
    fun x ↦ heckeOp_eq_sum_of_coset_reps hp2 (by decide) R hdet h10 hdisj x⟩
/-- **Concrete realization 2**: `∂(T_p x) = (p + 1)∂x` and cuspidal `{0, 1/3}_{Γ₀(11)}`. -/
theorem boundary_heckeOp_concrete_evals :
    let hp2 : Nat.Prime 2 := by decide
    let hp3 : Nat.Prime 3 := by decide
    let x5 := modSymQuot (Gamma0 5) ((0 : ℚ) : Cusp) ∞
    let x7 := modSymQuot (Gamma0 7) ((0 : ℚ) : Cusp) ∞
    let x11 := modSymQuot (Gamma0 11) ((0 : ℚ) : Cusp) ∞
    let c11 := modSymQuot (Gamma0 11) ((0 : ℚ) : Cusp) ((1 / 3 : ℚ) : Cusp)
    boundaryMap (Gamma0 5) (heckeOp 5 2 hp2 (by decide) x5) = 3 • boundaryMap (Gamma0 5) x5 ∧
    boundaryMap (Gamma0 7) (heckeOp 7 3 hp3 (by decide) x7) = 4 • boundaryMap (Gamma0 7) x7 ∧
    boundaryMap (Gamma0 11) (heckeOp 11 2 hp2 (by decide) x11) = 3 • boundaryMap (Gamma0 11) x11 ∧
    c11 ∈ cuspidalSubgroup (Gamma0 11) ∧
    heckeOp 11 2 hp2 (by decide) c11 ∈ cuspidalSubgroup (Gamma0 11) := by
  intro hp2 hp3 x5 x7 x11 c11
  have hc11 : c11 ∈ cuspidalSubgroup (Gamma0 11) := by
    let g11 : SL(2, ℤ) := ⟨!![4, 1; 11, 3], by decide⟩
    have hact : sl2CuspAct g11 ((0 : ℚ) : Cusp) = ((1 / 3 : ℚ) : Cusp) := by
      rw [sl2CuspAct_zero]; dsimp only [g11]; rw [cuspOfPair_of_ne_zero (by decide)]; norm_num
    simpa [c11, hact] using modSymQuot_mem_cuspidalSubgroup_of_orbit (Gamma0 11)
      (by rw [Gamma0_mem]; decide : g11 ∈ Gamma0 11) ((0 : ℚ) : Cusp)
  have inv (N p : ℕ) (hp : p.Prime) (hc : Nat.Coprime p N) :=
    boundaryMap_heckeOp_of_invariant hp hc (isHeckeInvariantCusp_zero N p hp hc)
      (isHeckeInvariantCusp_infty N p hp)
  exact ⟨inv 5 2 hp2 (by decide), inv 7 3 hp3 (by decide), inv 11 2 hp2 (by decide),
    hc11, heckeOp_mem_cuspidalSubgroup 11 2 hp2 (by decide) hc11⟩
/-- **Concrete realization 3**: star-involution splitting of `1 ⊗ₜ {1/3, ∞}` at `N = 7, 11`. -/
theorem star_involution_splitting_concrete :
    let h2 : IsUnit (2 : ℚ) := isUnit_iff_ne_zero.mpr (by norm_num)
    let x7 : RatModularSymbol 7 := (1 : ℚ) ⊗ₜ[ℤ] modSymQuot (Gamma0 7) ((1 / 3 : ℚ) : Cusp) ∞
    let x11 : RatModularSymbol 11 := (1 : ℚ) ⊗ₜ[ℤ] modSymQuot (Gamma0 11) ((1 / 3 : ℚ) : Cusp) ∞
    (plusProj h2 (starInvRat 7) x7 ∈ plusEigenspace (starInvRat 7) ∧
      minusProj h2 (starInvRat 7) x7 ∈ minusEigenspace (starInvRat 7) ∧
      plusProj h2 (starInvRat 7) x7 + minusProj h2 (starInvRat 7) x7 = x7) ∧
    (plusProj h2 (starInvRat 11) x11 ∈ plusEigenspace (starInvRat 11) ∧
      minusProj h2 (starInvRat 11) x11 ∈ minusEigenspace (starInvRat 11) ∧
      plusProj h2 (starInvRat 11) x11 + minusProj h2 (starInvRat 11) x11 = x11) := by
  intro h2 x7 x11
  have mk (N : ℕ) (x : RatModularSymbol N) :=
    And.intro (plusProj_mem_plusEigenspace h2 (starInvBaseChange_comp_self ℚ N) x)
      (And.intro (minusProj_mem_minusEigenspace h2 (starInvBaseChange_comp_self ℚ N) x)
        (plusProj_add_minusProj h2 (starInvRat N) x))
  exact ⟨mk 7 x7, mk 11 x11⟩
/-- **Concrete realization 4**: Birch–Stevens parity vanishing and exact nonvanishing. -/
theorem birch_stevens_parity_vanishing_concrete :
    birchStevensSum 5 4 chiNegFour evenFunctionalGamma0Five = 0 ∧
    birchStevensSum 5 4 (1 : DirichletCharacter ℚ 4) evenFunctionalGamma0Five = 2 ∧
    birchStevensSum 9 3 (1 : DirichletCharacter ℚ 3) oddFunctionalGamma0Nine = 0 ∧
    birchStevensSum 9 3 chiNegThree oddFunctionalGamma0Nine = -2 := by
  have h2 : IsUnit (2 : ℚ) := isUnit_iff_ne_zero.mpr (by norm_num)
  refine ⟨birchStevensSum_eq_zero_of_odd_of_even h2 chiNegFour_odd evenFunctionalGamma0Five_starInv,
    ?_, birchStevensSum_eq_zero_of_even_of_odd h2 DirichletCharacter.even_one
      oddFunctionalGamma0Nine_starInv, ?_⟩
  · dsimp only [birchStevensSum, evenFunctionalGamma0Five]
    rw [show ∀ f : ZMod 4 → ℚ, (∑ a : ZMod 4, f a) = f 0 + f 1 + f 2 + f 3 from Fin.sum_univ_four,
      MulChar.map_nonunit _ (by decide : ¬ IsUnit (0 : ZMod 4)), map_one,
      MulChar.map_nonunit _ (by decide : ¬ IsUnit (2 : ZMod 4)),
      MulChar.one_apply (isUnit_iff_exists_inv.mpr ⟨(3 : ZMod 4), rfl⟩)]
    simp only [ModularSymbolQuot.lift_modSymQuot, ModularSymbol.lift_modSym, zero_smul, one_smul,
      zero_add, add_zero, show (1 : ZMod 4).val = 1 from rfl, show (3 : ZMod 4).val = 3 from rfl]
    norm_num [gamma0FiveInftyInd]
  · dsimp only [birchStevensSum, oddFunctionalGamma0Nine]
    rw [show ∀ f : ZMod 3 → ℚ, (∑ a : ZMod 3, f a) = f 0 + f 1 + f 2 from Fin.sum_univ_three,
      show chiNegThree 0 = 0 by change ((0 : ℤ) : ℚ) = 0; norm_num,
      show chiNegThree 1 = 1 by change ((1 : ℤ) : ℚ) = 1; norm_num,
      show chiNegThree 2 = -1 by change ((-1 : ℤ) : ℚ) = -1; norm_num]
    simp only [ModularSymbolQuot.lift_modSymQuot, ModularSymbol.lift_modSym, zero_smul, one_smul,
      neg_one_smul, zero_add, show (1 : ZMod 3).val = 1 from rfl,
      show (2 : ZMod 3).val = 2 from rfl]; norm_num [gamma0NineSplitInd]
/-- **Sharp counterexample 1 (wrong-parity character kills Birch–Stevens sum)**. -/
theorem birch_stevens_wrong_parity_kills_sum :
    birchStevensSum 5 4 (1 : DirichletCharacter ℚ 4) evenFunctionalGamma0Five ≠ 0 ∧
    birchStevensSum 5 4 chiNegFour evenFunctionalGamma0Five = 0 ∧
    birchStevensSum 9 3 chiNegThree oddFunctionalGamma0Nine ≠ 0 ∧
    birchStevensSum 9 3 (1 : DirichletCharacter ℚ 3) oddFunctionalGamma0Nine = 0 :=
  let ⟨h1, h2, h3, h4⟩ := birch_stevens_parity_vanishing_concrete
  ⟨by rw [h2]; norm_num, h1, by rw [h4]; norm_num, h3⟩
/-- **Sharp counterexample 2 (non-cuspidal symbol has nonzero boundary)**. -/
theorem non_cuspidal_symbol_boundary_nonzero :
    let x5 := modSymQuot (Gamma0 5) ((0 : ℚ) : Cusp) ∞
    let x11 := modSymQuot (Gamma0 11) ((0 : ℚ) : Cusp) ∞
    boundaryMap (Gamma0 5) x5 ≠ 0 ∧ x5 ∉ cuspidalSubgroup (Gamma0 5) ∧
    boundaryMap (Gamma0 11) x11 ≠ 0 ∧ x11 ∉ cuspidalSubgroup (Gamma0 11) :=
  let h5 := boundaryMap_baseUnimodular_ne_zero 5 (by decide)
  let h11 := boundaryMap_baseUnimodular_ne_zero 11 (by decide)
  ⟨h5, h5, h11, h11⟩
/-- **Sharp counterexample 3 (`det ≠ p` fails Heilbronn–Merel and Hermite coset conditions)**. -/
theorem det_ne_prime_fails_heilbronn :
    ¬ IsHeilbronnMerel 2 !![2, 0; 0, 2] ∧
    (¬ ∃ (g : SL(2, ℤ)) (i : Fin 3),
      !![2, 0; 0, 2] = (g : Matrix (Fin 2) (Fin 2) ℤ) * heckeCosetMatrix 2 i) ∧
    ¬ IsHeilbronnMerel 3 !![3, 1; 1, 1] ∧
    (¬ ∃ (g : SL(2, ℤ)) (i : Fin 4),
      !![3, 1; 1, 1] = (g : Matrix (Fin 2) (Fin 2) ℤ) * heckeCosetMatrix 3 i) := by
  have hne (p : ℕ) (M : Matrix (Fin 2) (Fin 2) ℤ) (hd : M.det ≠ (p : ℤ)) :
      ¬ IsHeilbronnMerel p M ∧ ¬ ∃ (g : SL(2, ℤ)) (i : Fin (p + 1)),
        M = g.1 * heckeCosetMatrix p i :=
    ⟨fun h ↦ hd h.1, fun ⟨g, i, h⟩ ↦ hd <| by
      simpa [Matrix.det_mul, g.prop, det_heckeCosetMatrix] using congrArg Matrix.det h⟩
  exact ⟨(hne 2 !![2, 0; 0, 2] (by decide)).1, (hne 2 !![2, 0; 0, 2] (by decide)).2,
    (hne 3 !![3, 1; 1, 1] (by decide)).1, (hne 3 !![3, 1; 1, 1] (by decide)).2⟩
end ConcreteHeckeRealizations
end PaperLib.NumberTheory.Automorphic.ModularSymbolManin
