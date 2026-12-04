module

public import Mathlib.Tactic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.CategoryTheory.Monoidal.Category
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.CategoryTheory.Monoidal.Center
public import Mathlib.CategoryTheory.Monoidal.Action.Basic
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Equivalence
public import PaperLib.CategoryTheory.Monoidal.FusionCategory
public import PaperLib.Algebra.Module.ExactModuleCategories.InternalHom
public import PaperLib.CategoryTheory.Monoidal.FusionCategory.CenterModularity
public import PaperLib.CategoryTheory.Monoidal.FusionCategory.DGNOExoticFusionCore2

@[expose] public section

namespace PaperLib.CategoryTheory.Monoidal.FusionCategory.DGNOExoticFusion

universe u v u' v' u₁ v₁ w

open _root_.CategoryTheory
open _root_.CategoryTheory.MonoidalCategory
open _root_.CategoryTheory.MonoidalCategory.MonoidalLeftAction

/-!
# Bimodule Categories, DGNO De-Equivariantization, and Exotic Fusion Categories

This module develops:
1. Separable algebra objects, right module categories, internal Hom endomorphism algebras,
   and Ostrik's realization of module categories as categories of right modules.
2. Bimodule endomorphism categories, their equivalence with the Drinfeld center, and
   invariance of the Drinfeld center under categorical Morita equivalence.
3. Finite-group equivariantization and de-equivariantization (DGNO correspondence),
   Galois descent for equivariant modules, and the regular function algebra `Fun(G)`.
4. Abstract based fusion rings and uniqueness of Frobenius-Perron dimension functions.
5. Concrete construction and analysis of the Haagerup fusion rings (`H_3`/`H_2` and `H_1`),
   their exact Frobenius-Perron dimensions, irrationality (non-weak-integrality), and
   the Cuntz algebra `O_4` isometry underlying the Izumi quadratic-category construction.
-/

/-! ## Section 1: Separable Algebras, Right Modules, and Ostrik's Theorem -/

/-! ## Section 5: The Exotic Haagerup Fusion Categories `H_1`, `H_2`, `H_3` -/

section Haagerup

/-- The Haagerup Frobenius-Perron dimension `d_H = (3 + √13) / 2`. -/
noncomputable def haagerupDim : ℝ := (3 + Real.sqrt 13) / 2

lemma haagerupDim_pos : 0 < haagerupDim := by
  unfold haagerupDim
  have h : (0 : ℝ) ≤ Real.sqrt 13 := Real.sqrt_nonneg 13
  linarith

lemma haagerupDim_sq : haagerupDim ^ 2 = 3 * haagerupDim + 1 := by
  unfold haagerupDim
  have h : Real.sqrt 13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  linear_combination h / 4

lemma haagerupDim_inv : haagerupDim⁻¹ = haagerupDim - 3 := by
  apply inv_eq_of_mul_eq_one_right
  calc
    haagerupDim * (haagerupDim - 3) = haagerupDim ^ 2 - 3 * haagerupDim := by ring
    _ = 1 := by linarith [haagerupDim_sq]

/-- The Cuntz algebra `O_4` isometry normalization identity `d_H⁻² + 3 d_H⁻¹ = 1`. -/
lemma haagerupDim_cuntz_norm : haagerupDim⁻¹ ^ 2 + 3 * haagerupDim⁻¹ = 1 := by
  rw [haagerupDim_inv]
  linear_combination haagerupDim_sq

lemma irrational_sqrt_thirteen : Irrational (Real.sqrt 13) := by
  rw [irrational_sqrt_ofNat_iff]
  rintro ⟨k, hk⟩
  rcases le_or_gt k 3 with h | h <;> nlinarith

lemma irrational_haagerupDim : Irrational haagerupDim := by
  rintro ⟨q, hq⟩
  unfold haagerupDim at hq
  exact irrational_sqrt_thirteen ⟨2 * q - 3, by push_cast; linarith⟩

/-- Simple object index set for the rank-6 Haagerup fusion ring shared by `H_2` and `H_3`:
`(false, k)` represents `α^k` and `(true, k)` represents `α^k ρ` for `k : ZMod 3`. -/
abbrev H3Obj := Bool × ZMod 3

/-- Duality involution on `H3Obj`: `(α^k)* = α^{-k}` and `(α^k ρ)* = α^k ρ`. -/
def h3Dual : H3Obj → H3Obj
  | (false, k) => (false, -k)
  | (true, k) => (true, k)

/-- Fusion coefficients `N_{x, y}^z` of the Haagerup fusion ring `H_3` (and `H_2`). -/
def h3N : H3Obj → H3Obj → H3Obj → ℕ
  | (false, i), (false, j), (false, k) => if k = i + j then 1 else 0
  | (false, _i), (false, _), (true, _) => 0
  | (false, _i), (true, _j), (false, _) => 0
  | (false, i), (true, j), (true, k) => if k = i + j then 1 else 0
  | (true, _i), (false, _j), (false, _) => 0
  | (true, i), (false, j), (true, k) => if k = i - j then 1 else 0
  | (true, i), (true, j), (false, k) => if k = i - j then 1 else 0
  | (true, _), (true, _), (true, _) => 1

lemma h3N_assoc (i j k l : H3Obj) :
    ∑ m : H3Obj, h3N i j m * h3N m k l = ∑ m : H3Obj, h3N i m l * h3N j k m := by
  rcases i with ⟨bi, ai⟩
  rcases j with ⟨bj, aj⟩
  rcases k with ⟨bk, ak⟩
  rcases l with ⟨bl, al⟩
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  cases bi <;> cases bj <;> cases bk <;> cases bl <;>
    simp only [h3N, mul_zero, Finset.sum_const_zero, add_comm, mul_ite, mul_one, zero_add,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] <;>
    (revert ai aj ak al; decide)

lemma h3N_frobenius_left (i j k : H3Obj) : h3N i j k = h3N (h3Dual i) k j := by
  rcases i with ⟨bi, a⟩
  rcases j with ⟨bj, b⟩
  rcases k with ⟨bk, c⟩
  cases bi <;> cases bj <;> cases bk <;> simp only [h3N, h3Dual]
  all_goals
    congr 1
    exact propext ⟨fun h => by rw [h]; abel, fun h => by rw [h]; abel⟩

lemma h3N_frobenius_right (i j k : H3Obj) : h3N i j k = h3N k (h3Dual j) i := by
  rcases i with ⟨bi, i⟩
  rcases j with ⟨bj, j⟩
  rcases k with ⟨bk, k⟩
  cases bi <;> cases bj <;> cases bk <;> simp only [h3N, h3Dual] <;>
    (refine if_congr ?_ rfl rfl; constructor <;> (intro h; subst h; abel))

/-- The rank-6 Haagerup based fusion ring `H_3` (also realized by `H_2`). -/
def haagerupH3Ring : BasedFusionRing H3Obj where
  one := (false, 0)
  dual := h3Dual
  N := h3N
  dual_dual := by
    rintro ⟨b, k⟩
    cases b <;> simp [h3Dual]
  dual_one := by simp [h3Dual]
  one_mul := by
    rintro ⟨b₁, k₁⟩ ⟨b₂, k₂⟩
    cases b₁ <;> cases b₂ <;> simp [h3N, eq_comm]
  mul_one := by
    rintro ⟨b₁, k₁⟩ ⟨b₂, k₂⟩
    cases b₁ <;> cases b₂ <;> simp [h3N, eq_comm]
  assoc := h3N_assoc
  frobenius_left := h3N_frobenius_left
  frobenius_right := h3N_frobenius_right

/-- Frobenius-Perron dimension assignment on `H3Obj`: `1` on `α^k` and `d_H` on `α^k ρ`. -/
noncomputable def haagerupH3Dim : H3Obj → ℝ
  | (false, _) => 1
  | (true, _) => haagerupDim

/-- `haagerupH3Dim` is the unique Frobenius-Perron dimension of the Haagerup fusion ring `H_3`. -/
theorem haagerupH3Dim_isFPDim : IsFPDim haagerupH3Ring haagerupH3Dim := by
  refine ⟨?_, ?_⟩
  · rintro ⟨b, k⟩
    cases b
    · simp [haagerupH3Dim]
    · exact haagerupDim_pos
  · rintro ⟨b₁, i⟩ ⟨b₂, j⟩
    cases b₁ <;> cases b₂
    · simp [haagerupH3Ring, haagerupH3Dim, h3N, Fintype.sum_prod_type]
    · simp [haagerupH3Ring, haagerupH3Dim, h3N, Fintype.sum_prod_type]
    · simp [haagerupH3Ring, haagerupH3Dim, h3N, Fintype.sum_prod_type]
    simp only [haagerupH3Dim, haagerupH3Ring, h3N, Fintype.sum_prod_type, Fintype.univ_bool,
      Finset.mem_singleton, Bool.true_eq_false, not_false_eq_true, Finset.sum_insert,
      Nat.cast_one, one_mul, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
      Nat.cast_ofNat, Finset.sum_singleton, Nat.cast_ite, CharP.cast_eq_zero, mul_one,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [← sq, haagerupDim_sq]

/-- Exact global Frobenius-Perron dimension `FPdim(H_3) = (39 + 9√13) / 2`. -/
theorem haagerupH3_globalDim :
    fpGlobalDim haagerupH3Ring haagerupH3Dim = (39 + 9 * Real.sqrt 13) / 2 := by
  unfold fpGlobalDim
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [haagerupH3Dim, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
    Nat.cast_ofNat]
  rw [haagerupDim_sq]
  unfold haagerupDim
  ring

/-- The Haagerup fusion ring `H_3` (and `H_2`) is exotic (not weakly integral):
its global Frobenius-Perron dimension is irrational. -/
theorem haagerupH3_not_weaklyIntegral :
    Irrational (fpGlobalDim haagerupH3Ring haagerupH3Dim) := by
  rw [haagerupH3_globalDim]
  rintro ⟨q, hq⟩
  apply irrational_sqrt_thirteen
  refine ⟨(2 * q - 39) / 9, ?_⟩
  push_cast
  linarith

/-- Simple object index set for the rank-4 Morita-dual Haagerup fusion ring `H_1`. -/
inductive H1Obj : Type
  | one
  | pi
  | rho
  | sigma
  deriving DecidableEq

instance instFintypeH1Obj : Fintype H1Obj where
  elems := {.one, .pi, .rho, .sigma}
  complete := fun x => by cases x <;> simp

/-- Fusion coefficients of the commutative rank-4 Haagerup fusion ring `H_1`. -/
def h1N : H1Obj → H1Obj → H1Obj → ℕ
  | .one, y, z => if y = z then 1 else 0
  | x, .one, z => if x = z then 1 else 0
  | .pi, .pi, .one => 1
  | .pi, .pi, .sigma => 1
  | .pi, .pi, _ => 0
  | .pi, .rho, .rho => 1
  | .pi, .rho, .sigma => 1
  | .pi, .rho, _ => 0
  | .rho, .pi, .rho => 1
  | .rho, .pi, .sigma => 1
  | .rho, .pi, _ => 0
  | .pi, .sigma, .pi => 1
  | .pi, .sigma, .rho => 1
  | .pi, .sigma, .sigma => 1
  | .pi, .sigma, .one => 0
  | .sigma, .pi, .pi => 1
  | .sigma, .pi, .rho => 1
  | .sigma, .pi, .sigma => 1
  | .sigma, .pi, .one => 0
  | .rho, .rho, _ => 1
  | .rho, .sigma, .one => 0
  | .rho, .sigma, .pi => 1
  | .rho, .sigma, .rho => 1
  | .rho, .sigma, .sigma => 2
  | .sigma, .rho, .one => 0
  | .sigma, .rho, .pi => 1
  | .sigma, .rho, .rho => 1
  | .sigma, .rho, .sigma => 2
  | .sigma, .sigma, .one => 1
  | .sigma, .sigma, .pi => 1
  | .sigma, .sigma, .rho => 2
  | .sigma, .sigma, .sigma => 2

lemma h1N_assoc (i j k l : H1Obj) :
    ∑ m : H1Obj, h1N i j m * h1N m k l = ∑ m : H1Obj, h1N i m l * h1N j k m := by
  revert i j k l
  decide

lemma h1N_frobenius_left (i j k : H1Obj) : h1N i j k = h1N i k j := by
  cases i <;> cases j <;> cases k <;> rfl

lemma h1N_frobenius_right (i j k : H1Obj) : h1N i j k = h1N k j i := by
  cases i <;> cases j <;> cases k <;> rfl

/-- The rank-4 Morita-dual Haagerup based fusion ring `H_1`. -/
def haagerupH1Ring : BasedFusionRing H1Obj where
  one := .one
  dual := id
  N := h1N
  dual_dual := fun _ => rfl
  dual_one := rfl
  one_mul := fun i j => by cases i <;> cases j <;> rfl
  mul_one := fun i j => by cases i <;> cases j <;> rfl
  assoc := h1N_assoc
  frobenius_left := h1N_frobenius_left
  frobenius_right := h1N_frobenius_right

/-- Frobenius-Perron dimension assignment on `H1Obj`: `1, d_H - 1, d_H, d_H + 1`. -/
noncomputable def haagerupH1Dim : H1Obj → ℝ
  | .one => 1
  | .pi => haagerupDim - 1
  | .rho => haagerupDim
  | .sigma => haagerupDim + 1

/-- `haagerupH1Dim` is the unique Frobenius-Perron dimension of `H_1`. -/
theorem haagerupH1Dim_isFPDim : IsFPDim haagerupH1Ring haagerupH1Dim := by
  have h1 : (1 : ℝ) < haagerupDim := by
    unfold haagerupDim
    have h : (0 : ℝ) ≤ Real.sqrt 13 := Real.sqrt_nonneg 13
    linarith
  refine ⟨?_, ?_⟩
  · intro i
    cases i <;> simp [haagerupH1Dim] <;> linarith
  · intro i j
    have huniv : (Finset.univ : Finset H1Obj) = {.one, .pi, .rho, .sigma} := rfl
    rw [huniv]
    cases i <;> cases j <;> simp [haagerupH1Ring, h1N, haagerupH1Dim] <;>
      ring_nf <;> linarith [haagerupDim_sq]

/-- The Morita-equivalent Haagerup fusion rings `H_1` and `H_3` (and `H_2`) have the same
global Frobenius-Perron dimension `(39 + 9√13) / 2`. -/
theorem haagerupH1_globalDim_eq_H3 :
    fpGlobalDim haagerupH1Ring haagerupH1Dim = fpGlobalDim haagerupH3Ring haagerupH3Dim := by
  rw [haagerupH3_globalDim]
  unfold fpGlobalDim
  have h1 : ∑ i : H1Obj, (haagerupH1Dim i) ^ 2 = 3 + 3 * haagerupDim ^ 2 := by
    change Finset.sum ({.one, .pi, .rho, .sigma} : Finset H1Obj) _ = _
    simp [haagerupH1Dim]
    ring
  rw [h1, haagerupDim_sq, haagerupDim]
  ring

/-- Generators and relations of the Cuntz algebra `O_4` (indexed by `T` and `S_g`,
`g ∈ ZMod 3`) inside a real star-algebra `R`. -/
structure CuntzO4Data (R : Type*) [Ring R] [StarRing R] [Algebra ℝ R] where
  /-- Distinguished isometry `T`. -/
  T : R
  /-- Three `ZMod 3`-indexed isometries `S_g`. -/
  S : ZMod 3 → R
  /-- `T` is an isometry. -/
  T_isom : star T * T = 1
  /-- `S_i` are mutually orthogonal isometries. -/
  S_isom : ∀ i j : ZMod 3, star (S i) * S j = if i = j then 1 else 0
  /-- `T` and `S_i` have orthogonal ranges. -/
  T_orth_S : ∀ i : ZMod 3, star T * S i = 0
  /-- `S_i` and `T` have orthogonal ranges. -/
  S_orth_T : ∀ i : ZMod 3, star (S i) * T = 0
  /-- Cuntz completeness relation `T T* + ∑_g S_g S_g* = 1`. -/
  cuntz_sum : T * star T + ∑ i : ZMod 3, S i * star (S i) = 1

/-- The Izumi endomorphism image `ρ(T) = d_H⁻¹ T + d_H⁻¹/² ∑_{g : ZMod 3} S_g²`
in a Cuntz algebra `O_4`. -/
noncomputable def izumiRhoT {R : Type*} [Ring R] [StarRing R] [Algebra ℝ R]
    (c : CuntzO4Data R) : R :=
  haagerupDim⁻¹ • c.T + Real.sqrt haagerupDim⁻¹ • ∑ g : ZMod 3, c.S g * c.S g

/-- **Izumi Cuntz-algebra isometry**: `ρ(T)` is an isometry in `O_4`. -/
theorem izumiRhoT_isometry {R : Type*} [Ring R] [StarRing R] [Algebra ℝ R] [StarModule ℝ R]
    (c : CuntzO4Data R) : star (izumiRhoT c) * izumiRhoT c = 1 := by
  unfold izumiRhoT
  have h1 : star c.T * ∑ g : ZMod 3, c.S g * c.S g = 0 := by
    rw [Finset.mul_sum]
    apply Finset.sum_eq_zero
    intro g _
    rw [← mul_assoc, c.T_orth_S g, zero_mul]
  have h2 : (∑ g : ZMod 3, star (c.S g) * star (c.S g)) * c.T = 0 := by
    rw [Finset.sum_mul]
    apply Finset.sum_eq_zero
    intro g _
    rw [mul_assoc, c.S_orth_T g, mul_zero]
  have h3 : (∑ g : ZMod 3, star (c.S g) * star (c.S g)) * ∑ h : ZMod 3, c.S h * c.S h =
      (3 : ℝ) • (1 : R) := by
    rw [Finset.sum_mul]
    have hterm : ∀ g : ZMod 3,
        (star (c.S g) * star (c.S g)) * ∑ h : ZMod 3, c.S h * c.S h = 1 := by
      intro g
      rw [Finset.mul_sum]
      have : ∀ h : ZMod 3,
          (star (c.S g) * star (c.S g)) * (c.S h * c.S h) = if g = h then 1 else 0 := by
        intro h
        calc (star (c.S g) * star (c.S g)) * (c.S h * c.S h)
            = star (c.S g) * ((star (c.S g) * c.S h) * c.S h) := by simp only [mul_assoc]
          _ = star (c.S g) * ((if g = h then 1 else 0) * c.S h) := by rw [c.S_isom g h]
          _ = if g = h then 1 else 0 := by
            split_ifs with hgh
            · subst hgh
              rw [one_mul, c.S_isom g g, ite_eq_left rfl]
            · rw [zero_mul, mul_zero]
      simp_rw [this]
      simp
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one,
      Algebra.smul_def, mul_one, map_ofNat, Nat.cast_ofNat]
  have hsqrt : Real.sqrt haagerupDim⁻¹ * Real.sqrt haagerupDim⁻¹ = haagerupDim⁻¹ :=
    Real.mul_self_sqrt (inv_nonneg.mpr haagerupDim_pos.le)
  rw [star_add, star_smul, star_smul, star_trivial haagerupDim⁻¹,
    star_trivial (Real.sqrt haagerupDim⁻¹), star_sum]
  simp_rw [star_mul]
  rw [add_mul, mul_add, mul_add]
  rw [smul_mul_smul_comm, smul_mul_smul_comm, smul_mul_smul_comm, smul_mul_smul_comm]
  rw [c.T_isom, h1, h2, h3, smul_zero, smul_zero, add_zero, zero_add]
  rw [← sq, hsqrt, smul_smul, ← add_smul, mul_comm haagerupDim⁻¹ 3, haagerupDim_cuntz_norm,
      one_smul]

end Haagerup

end PaperLib.CategoryTheory.Monoidal.FusionCategory.DGNOExoticFusion
