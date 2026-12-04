/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Data.PNat.Basic
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.JordanChevalley
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.Semisimple
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.RingTheory.Nilpotent.Basic

import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.RingTheory.Nilpotent.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Weil–Deligne Representations, Operations, and Deligne's Monodromy Weight Filtration

Develops the algebraic theory of Weil–Deligne representations `(ρ, N)` over a field `K` for a
group `W` with norm character `ν : W →* Kˣ` (Deligne 1973 §8, Tate 1979 §4.1, Deligne
*Weil II* 1980 §1.6.1, Fontaine–Ouyang):

* **Representations & automatic nilpotency**: `WDRep K ν V`, commutation forms, and unconditional
  automatic nilpotency (`N.charpoly = X ^ dim V`, `N ^ dim V = 0`) when some `ν(w)` is not a root
  of unity of order `≤ dim V` (in particular in char `0` with `ν(w) = q⁻¹`, `q ≥ 2`).
* **Morphisms, subrepresentations, quotients, & operations**: `WDHom`, `WDIso`, `WDSubrep`,
  kernels, images, quotients, first isomorphism theorem, direct sums, tensor products
  `(ρ₁ ⊗ ρ₂, N₁ ⊗ 1 + 1 ⊗ N₂)`, duals `(ρ*, -N*)` with canonical evaluation pairing `V* ⊗ V → 1`,
  and Tate twists `V(n) = (ν^n · ρ, N)`.
* **Frobenius-semisimplification**: Multiplicative Jordan–Chevalley decomposition `φ = φ_s * φ_u`,
  adjoint commutation `φ_s ∘ N = ν(Frob) • (N ∘ φ_s)`, and `WDRep.frobSemisimplify`.
* **Deligne's canonical monodromy weight filtration**: Explicit kernel–image formula `M_k`,
  monotonicity, exhaustiveness, separatedness, `N(M_k) ≤ M_{k-2}`, `ρ(w)(M_k) = M_k`, Hard
  Lefschetz isomorphisms `N^k : gr_k^M(V) ≃ₗ[K] gr_{-k}^M(V)`, and uniqueness.
* **Special representations `Sp(n)`, realizations, & counterexamples**: `specialRep K ν n`,
  `Sp(2) ⊗ Sp(2) ≃ Sp(3) ⊕ Sp(1)(1)`, `Sp(n)* ≃ Sp(n)(-(n - 1))`, closed `0`-binder realizations
  over `ℚ`, and sharp counterexamples.

## References
* P. Deligne, *Les constantes des équations fonctionnelles des fonctions L*, LNM **349** (1973).
* J. Tate, *Number theoretic background*, Proc. Sympos. Pure Math. **33**, Part 2 (1979), 3–26.
* P. Deligne, *La conjecture de Weil : II*, Publ. Math. IHÉS **52** (1980), 137–252.
* J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois representations*, Springer (2008).

## Tags
Weil-Deligne representation, monodromy weight filtration, Steinberg representation,
Frobenius-semisimplification, Galois representation
-/

public noncomputable section
open Polynomial
open scoped TensorProduct

namespace PaperLib.NumberTheory.GaloisRepresentation.WeilDeligneRep

/-! ### 1. Weil–Deligne Representations and Basic Commutation API -/

section Basic
variable {K : Type*} [Field K] {W : Type*} [Group W] {ν : W →* Kˣ}
variable {V : Type*} [AddCommGroup V] [Module K V]

/-- A Weil–Deligne representation `(ρ, N)` of `W` with norm character `ν : W →* Kˣ` on `V`. -/
structure WDRep (K : Type*) [Field K] {W : Type*} [Group W]
    (ν : W →* Kˣ) (V : Type*) [AddCommGroup V] [Module K V] where
  /-- The linear representation `ρ : W →* GL_K(V)`. -/
  rho : W →* (V ≃ₗ[K] V)
  /-- The nilpotent monodromy operator `N ∈ End_K(V)`. -/
  monodromy : Module.End K V
  /-- The Weil–Deligne commutation law `ρ(w) ∘ N = ν(w) • (N ∘ ρ(w))`. -/
  comm_monodromy : ∀ w : W,
    (rho w : Module.End K V) ∘ₗ monodromy = (ν w : K) • (monodromy ∘ₗ (rho w : Module.End K V))
  /-- Nilpotency of `N`. -/
  nilpotent_monodromy : IsNilpotent monodromy

namespace WDRep
/-- Extensionality for Weil–Deligne representations on the same space. -/
@[ext] theorem ext {R₁ R₂ : WDRep K ν V}
    (hrho : R₁.rho = R₂.rho) (hN : R₁.monodromy = R₂.monodromy) : R₁ = R₂ := by
  cases R₁; cases R₂; simp only [mk.injEq]; exact ⟨hrho, hN⟩
/-- Elementwise commutation: `ρ(w) (N v) = ν(w) • N (ρ(w) v)`. -/
theorem rho_apply_monodromy (R : WDRep K ν V) (w : W) (v : V) :
    R.rho w (R.monodromy v) = (ν w : K) • R.monodromy (R.rho w v) := by
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.smul_apply] using
    LinearMap.congr_fun (R.comm_monodromy w) v
/-- Conjugation commutation form: `ρ(w) ∘ N ∘ ρ(w)⁻¹ = ν(w) • N`. -/
theorem conj_monodromy (R : WDRep K ν V) (w : W) :
    (R.rho w).conj R.monodromy = (ν w : K) • R.monodromy := by
  ext v; simp only [LinearEquiv.conj_apply_apply, LinearMap.smul_apply, R.rho_apply_monodromy,
    LinearEquiv.apply_symm_apply]
/-- Inverse commutation: `N ∘ ρ(w⁻¹) = ν(w) • (ρ(w⁻¹) ∘ N)`. -/
theorem monodromy_comp_rho_inv (R : WDRep K ν V) (w : W) :
    R.monodromy ∘ₗ (R.rho w⁻¹ : Module.End K V) =
      (ν w : K) • ((R.rho w⁻¹ : Module.End K V) ∘ₗ R.monodromy) := by
  ext v; have h := R.rho_apply_monodromy w⁻¹ v; simp only [map_inv, Units.val_inv_eq_inv_val] at h
  have h' : (ν w : K) • R.rho w⁻¹ (R.monodromy v) = R.monodromy (R.rho w⁻¹ v) := by
    rw [map_inv, h, smul_inv_smul₀ (ν w).ne_zero]
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.smul_apply] using h'.symm
/-- Iterated commutation: `ρ(w) ∘ N^k = ν(w)^k • (N^k ∘ ρ(w))`. -/
theorem comm_monodromy_pow (R : WDRep K ν V) (w : W) (k : ℕ) :
    (R.rho w : Module.End K V) ∘ₗ (R.monodromy ^ k) =
      ((ν w : K) ^ k) • ((R.monodromy ^ k) ∘ₗ (R.rho w : Module.End K V)) := by
  induction k with | zero => simp [Module.End.one_eq_id] | succ k ih =>
    ext v; have h1 := LinearMap.congr_fun ih (R.monodromy v)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.smul_apply] at h1
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.smul_apply, pow_succ]
    change R.rho w ((R.monodromy ^ k) (R.monodromy v)) =
      ((ν w : K) ^ k * (ν w : K)) • (R.monodromy ^ k) (R.monodromy (R.rho w v))
    rw [h1, R.rho_apply_monodromy, map_smul, smul_smul]
/-- Elementwise iterated commutation: `ρ(w) (N^k v) = ν(w)^k • N^k (ρ(w) v)`. -/
theorem rho_apply_monodromy_pow (R : WDRep K ν V) (w : W) (k : ℕ) (v : V) :
    R.rho w ((R.monodromy ^ k) v) = ((ν w : K) ^ k) • (R.monodromy ^ k) (R.rho w v) := by
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.smul_apply] using
    LinearMap.congr_fun (R.comm_monodromy_pow w k) v
/-- `ρ(w)` preserves `ker (N ^ k)`. -/
theorem ker_monodromy_pow_map_rho (R : WDRep K ν V) (w : W) (k : ℕ) :
    (LinearMap.ker (R.monodromy ^ k)).map (R.rho w : Module.End K V) =
      LinearMap.ker (R.monodromy ^ k) := by
  ext v; simp only [Submodule.mem_map, LinearMap.mem_ker, LinearEquiv.coe_coe]; constructor
  · rintro ⟨u, hu, rfl⟩; have h1 := R.rho_apply_monodromy_pow w k u; rw [hu, map_zero] at h1
    exact (smul_eq_zero.mp h1.symm).resolve_left (pow_ne_zero k (ν w).ne_zero)
  · intro hv; refine ⟨(R.rho w).symm v, ?_, (R.rho w).apply_symm_apply v⟩
    have h1 := R.rho_apply_monodromy_pow w k ((R.rho w).symm v)
    rw [(R.rho w).apply_symm_apply, hv, smul_zero] at h1
    exact (R.rho w).injective (by simpa only [map_zero] using h1)
/-- `ρ(w)` preserves `range (N ^ k)`. -/
theorem range_monodromy_pow_map_rho (R : WDRep K ν V) (w : W) (k : ℕ) :
    (LinearMap.range (R.monodromy ^ k)).map (R.rho w : Module.End K V) =
      LinearMap.range (R.monodromy ^ k) := by
  ext v; simp only [Submodule.mem_map, LinearMap.mem_range, LinearEquiv.coe_coe]; constructor
  · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
    exact ⟨((ν w : K) ^ k) • R.rho w u, by rw [map_smul, ← R.rho_apply_monodromy_pow]⟩
  · rintro ⟨u, rfl⟩; refine ⟨(R.monodromy ^ k) (((ν w : K) ^ k)⁻¹ • (R.rho w).symm u), ⟨_, rfl⟩, ?_⟩
    rw [R.rho_apply_monodromy_pow, map_smul, map_smul, (R.rho w).apply_symm_apply,
      smul_inv_smul₀ (pow_ne_zero k (ν w).ne_zero)]
/-- A 1-dimensional Weil–Deligne representation `(χ, 0)` from a character `χ : W →* Kˣ`. -/
@[expose] def ofChar (K : Type*) [Field K] {W : Type*} [Group W] (ν : W →* Kˣ)
    (χ : W →* Kˣ) : WDRep K ν K :=
  ⟨⟨⟨fun w => LinearEquiv.smulOfUnit (χ w), by ext x; simp [LinearEquiv.smulOfUnit]⟩,
    fun _ _ => by ext x; simp [LinearEquiv.smulOfUnit, Units.smul_def, mul_assoc]⟩,
    0, fun _ => by simp, IsNilpotent.zero⟩
/-- The trivial 1-dimensional Weil–Deligne representation `(1, 0)` on `K`. -/
@[expose] def trivial (K : Type*) [Field K] {W : Type*} [Group W] (ν : W →* Kˣ) : WDRep K ν K :=
  ofChar K ν 1
@[simp] theorem ofChar_rho_apply (χ : W →* Kˣ) (w : W) (x : K) :
    (ofChar K ν χ).rho w x = (χ w : K) * x := rfl
@[simp] theorem ofChar_monodromy (χ : W →* Kˣ) : (ofChar K ν χ).monodromy = 0 := rfl
@[simp] theorem trivial_rho_apply (w : W) (x : K) : (trivial K ν).rho w x = x := by simp [trivial]
@[simp] theorem trivial_monodromy : (trivial K ν).monodromy = 0 := rfl
/-- Constructor from the conjugation commutation law `ρ(w) ∘ N ∘ ρ(w)⁻¹ = ν(w) • N`. -/
@[expose] def ofConj (rho : W →* (V ≃ₗ[K] V)) (N : Module.End K V)
    (hconj : ∀ w : W, (rho w).conj N = (ν w : K) • N) (hnil : IsNilpotent N) : WDRep K ν V :=
  ⟨rho, N, fun w => by
    ext v; simpa only [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply,
      LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.smul_apply] using
      LinearMap.congr_fun (hconj w) (rho w v), hnil⟩
end WDRep
end Basic

/-! ### 2. Automatic Nilpotency via Eigenvalue Scaling and Characteristic Polynomials -/

section AutomaticNilpotency
variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

/-- Scaling a matrix by `c : K` satisfies
`((c • M).charpoly).comp (C c * X) = C (c ^ card n) * M.charpoly`. -/
theorem matrix_charpoly_smul_comp {n : Type*} [DecidableEq n] [Fintype n]
    (M : Matrix n n K) (c : K) :
    (c • M).charpoly.comp (C c * X) = C (c ^ Fintype.card n) * M.charpoly := by
  let φ : K[X] →+* K[X] := Polynomial.eval₂RingHom C (C c * X)
  change φ (Matrix.charmatrix (c • M)).det = C (c ^ Fintype.card n) * (Matrix.charmatrix M).det
  rw [RingHom.map_det]
  have hmap : φ.mapMatrix (Matrix.charmatrix (c • M)) = C c • Matrix.charmatrix M := by
    apply Matrix.ext; intro i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij; simp only [Matrix.charmatrix_apply_eq, Matrix.smul_apply, smul_eq_mul, map_sub,
        Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, Polynomial.eval₂_C, map_mul, φ]; ring
    · simp only [Matrix.charmatrix_apply_ne _ _ _ hij, Matrix.smul_apply, smul_eq_mul,
        map_neg, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, map_mul, φ]; ring
  rw [hmap, Matrix.det_smul, map_pow]

/-- Scaling an endomorphism `N` satisfies
`((c • N).charpoly).comp (C c * X) = C (c ^ dim V) * N.charpoly`. -/
theorem end_charpoly_smul_comp [FiniteDimensional K V] (N : Module.End K V) (c : K) :
    (c • N).charpoly.comp (C c * X) = C (c ^ Module.finrank K V) * N.charpoly := by
  let b := Module.finBasis K V
  rw [← (c • N).charpoly_toMatrix b, ← N.charpoly_toMatrix b, map_smul,
    matrix_charpoly_smul_comp, Fintype.card_fin]
/-- Coefficient extraction: `(p.comp (C c * X)).coeff j = p.coeff j * c ^ j`. -/
theorem coeff_comp_C_mul_X (p : K[X]) (c : K) (j : ℕ) :
    (p.comp (C c * X)).coeff j = p.coeff j * c ^ j := by
  induction p using Polynomial.induction_on' with
  | add _ _ hp hq => simp only [Polynomial.add_comp, Polynomial.coeff_add, hp, hq, add_mul]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.pow_comp, Polynomial.X_comp, mul_pow, ← map_pow, ← mul_assoc, ← map_mul,
      Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow]
    split_ifs with h; · subst h; ring
    · simp
/-- Characteristic-polynomial collapse: if `g ∘ N = c • (N ∘ g)` on finite-dimensional `V` and
`c` is not a root of unity of order `≤ dim V`, then `N.charpoly = X ^ (dim V)`. -/
theorem charpoly_eq_X_pow_of_conj_smul [FiniteDimensional K V]
    (g : V ≃ₗ[K] V) (N : Module.End K V) (c : Kˣ)
    (hcomm : (g : Module.End K V) ∘ₗ N = (c : K) • (N ∘ₗ (g : Module.End K V)))
    (hroot : ∀ k : ℕ, 1 ≤ k → k ≤ Module.finrank K V → (c : K) ^ k ≠ 1) :
    N.charpoly = X ^ Module.finrank K V := by
  have hconj : g.conj N = (c : K) • N := by
    ext v; simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.smul_apply,
      LinearEquiv.apply_symm_apply, LinearEquiv.conj_apply_apply] using
      LinearMap.congr_fun hcomm (g.symm v)
  have hcp : ((c : K) • N).charpoly = N.charpoly := by rw [← hconj, LinearEquiv.charpoly_conj]
  ext j; rw [Polynomial.coeff_X_pow]; split_ifs with hjeq
  · subst hjeq; rw [← LinearMap.charpoly_natDegree N]; exact N.charpoly_monic.leadingCoeff
  · rcases lt_or_gt_of_ne hjeq with hjlt | hjgt
    · have hscale := congr_arg (fun p => p.coeff j) (end_charpoly_smul_comp N (c : K))
      rw [hcp, coeff_comp_C_mul_X, Polynomial.coeff_C_mul,
        show (c : K) ^ Module.finrank K V = (c : K) ^ (Module.finrank K V - j) * (c : K) ^ j by
          rw [← pow_add, Nat.sub_add_cancel (le_of_lt hjlt)]] at hscale
      have hmul :
          (((c : K) ^ (Module.finrank K V - j) - 1) * N.charpoly.coeff j) * (c : K) ^ j = 0 := by
        rw [show (((c : K) ^ (Module.finrank K V - j) - 1) * N.charpoly.coeff j) * (c : K) ^ j =
          (c : K) ^ (Module.finrank K V - j) * (c : K) ^ j * N.charpoly.coeff j -
          N.charpoly.coeff j * (c : K) ^ j by ring]
        exact sub_eq_zero.mpr hscale.symm
      exact (mul_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right (pow_ne_zero j c.ne_zero))
        ).resolve_left (sub_ne_zero.mpr (hroot _ (Nat.sub_pos_of_lt hjlt) (Nat.sub_le _ _)))
    · apply Polynomial.coeff_eq_zero_of_natDegree_lt; rwa [LinearMap.charpoly_natDegree]
/-- Unconditional automatic nilpotency: `N ^ (dim V) = 0` when `g ∘ N = c • (N ∘ g)` and `c` is
not a root of unity of order `≤ dim V`. -/
theorem pow_finrank_eq_zero_of_conj_smul [FiniteDimensional K V]
    (g : V ≃ₗ[K] V) (N : Module.End K V) (c : Kˣ)
    (hcomm : (g : Module.End K V) ∘ₗ N = (c : K) • (N ∘ₗ (g : Module.End K V)))
    (hroot : ∀ k : ℕ, 1 ≤ k → k ≤ Module.finrank K V → (c : K) ^ k ≠ 1) :
    N ^ Module.finrank K V = 0 := by
  have hch := LinearMap.aeval_self_charpoly N
  rwa [charpoly_eq_X_pow_of_conj_smul g N c hcomm hroot, map_pow, Polynomial.aeval_X] at hch
/-- Automatic nilpotency of `N` whenever `g ∘ N = c • (N ∘ g)` with `c` not a root of unity of
order `≤ dim V`. -/
theorem isNilpotent_of_conj_smul [FiniteDimensional K V]
    (g : V ≃ₗ[K] V) (N : Module.End K V) (c : Kˣ)
    (hcomm : (g : Module.End K V) ∘ₗ N = (c : K) • (N ∘ₗ (g : Module.End K V)))
    (hroot : ∀ k : ℕ, 1 ≤ k → k ≤ Module.finrank K V → (c : K) ^ k ≠ 1) :
    IsNilpotent N := ⟨Module.finrank K V, pow_finrank_eq_zero_of_conj_smul g N c hcomm hroot⟩
/-- In characteristic `0`, `(q : K)⁻¹` for `q ≥ 2` is never a root of unity of order `k ≥ 1`. -/
theorem inv_natCast_pow_ne_one [CharZero K] {q k : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k) :
    ((q : K)⁻¹) ^ k ≠ 1 := by
  intro h; have h1 : (q : K) ^ k = 1 := inv_eq_one.mp (by rwa [inv_pow] at h)
  have h3 : q ^ k = 1 := Nat.cast_inj.mp (by rw [Nat.cast_pow, Nat.cast_one, h1] :
    ((q ^ k : ℕ) : K) = ((1 : ℕ) : K))
  have h4 : 2 ≤ q ^ k :=
    le_trans hq (by simpa only [pow_one] using Nat.pow_le_pow_right (by omega) hk)
  omega
/-- Automatic nilpotency in char `0`: `g ∘ N = q⁻¹ • (N ∘ g)` (`q ≥ 2`) implies `IsNilpotent N`. -/
theorem isNilpotent_of_conj_smul_inv_nat [CharZero K] [FiniteDimensional K V]
    (g : V ≃ₗ[K] V) (N : Module.End K V) {q : ℕ} (hq : 2 ≤ q)
    (hcomm : (g : Module.End K V) ∘ₗ N = ((q : K)⁻¹) • (N ∘ₗ (g : Module.End K V))) :
    IsNilpotent N :=
  isNilpotent_of_conj_smul g N (Units.mk0 (q : K)⁻¹ (inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))))
    hcomm (fun _ hk _ => inv_natCast_pow_ne_one hq hk)
/-- Construct a `WDRep` automatically when some `w₀ ∈ W` has `ν(w₀)` not a root of unity of order
`≤ dim V`. -/
@[expose] def WDRep.ofNoRootOfUnity {W : Type*} [Group W] (ν : W →* Kˣ)
    [FiniteDimensional K V] (rho : W →* (V ≃ₗ[K] V)) (N : Module.End K V)
    (hcomm : ∀ w : W, (rho w : Module.End K V) ∘ₗ N = (ν w : K) • (N ∘ₗ (rho w : Module.End K V)))
    (w₀ : W) (hroot : ∀ k : ℕ, 1 ≤ k → k ≤ Module.finrank K V → (ν w₀ : K) ^ k ≠ 1) :
    WDRep K ν V :=
  ⟨rho, N, hcomm, isNilpotent_of_conj_smul (rho w₀) N (ν w₀) (hcomm w₀) hroot⟩
/-- Construct a `WDRep` automatically in char `0` when some `w₀ ∈ W` has `ν(w₀) = q⁻¹` (`q ≥ 2`). -/
@[expose] def WDRep.ofCharZeroNormInvNat [CharZero K] {W : Type*} [Group W] (ν : W →* Kˣ)
    [FiniteDimensional K V] (rho : W →* (V ≃ₗ[K] V)) (N : Module.End K V)
    (hcomm : ∀ w : W, (rho w : Module.End K V) ∘ₗ N = (ν w : K) • (N ∘ₗ (rho w : Module.End K V)))
    (w₀ : W) {q : ℕ} (hq : 2 ≤ q) (hν : (ν w₀ : K) = (q : K)⁻¹) : WDRep K ν V :=
  WDRep.ofNoRootOfUnity ν rho N hcomm w₀ fun _ hk _ => hν ▸ inv_natCast_pow_ne_one hq hk
end AutomaticNilpotency

/-! ### 3. Morphisms, Isomorphisms, Subrepresentations, and Quotients -/

section MorphismsAndSubreps
variable {K : Type*} [Field K] {W : Type*} [Group W] {ν : W →* Kˣ}
variable {V₁ : Type*} [AddCommGroup V₁] [Module K V₁]
variable {V₂ : Type*} [AddCommGroup V₂] [Module K V₂]
variable {V₃ : Type*} [AddCommGroup V₃] [Module K V₃]

/-- A morphism of Weil–Deligne representations `(ρ₁, N₁) → (ρ₂, N₂)`. -/
structure WDHom (R₁ : WDRep K ν V₁) (R₂ : WDRep K ν V₂) where
  /-- The underlying `K`-linear map. -/
  toLinearMap : V₁ →ₗ[K] V₂
  /-- Intertwining with `ρ`. -/
  map_rho : ∀ (w : W) (v : V₁), toLinearMap (R₁.rho w v) = R₂.rho w (toLinearMap v)
  /-- Intertwining with `N`. -/
  map_monodromy : ∀ v : V₁, toLinearMap (R₁.monodromy v) = R₂.monodromy (toLinearMap v)
namespace WDHom
instance instFunLike {R₁ : WDRep K ν V₁} {R₂ : WDRep K ν V₂} : FunLike (WDHom R₁ R₂) V₁ V₂ where
  coe f := f.toLinearMap
  coe_injective f g h := by cases f; cases g; congr; exact DFunLike.coe_injective h
/-- Extensionality for Weil–Deligne morphisms. -/
@[ext] theorem ext {R₁ : WDRep K ν V₁} {R₂ : WDRep K ν V₂}
    {f g : WDHom R₁ R₂} (h : ∀ v : V₁, f v = g v) : f = g := DFunLike.ext f g h
/-- Identity morphism. -/
@[expose] def id (R : WDRep K ν V₁) : WDHom R R := ⟨LinearMap.id, fun _ _ => rfl, fun _ => rfl⟩
/-- Composition of morphisms. -/
@[expose] def comp {R₁ : WDRep K ν V₁} {R₂ : WDRep K ν V₂} {R₃ : WDRep K ν V₃}
    (g : WDHom R₂ R₃) (f : WDHom R₁ R₂) : WDHom R₁ R₃ :=
  ⟨g.toLinearMap.comp f.toLinearMap, fun w v => by simp [f.map_rho, g.map_rho],
    fun v => by simp [f.map_monodromy, g.map_monodromy]⟩
end WDHom
/-- An isomorphism of Weil–Deligne representations `(ρ₁, N₁) ≃ (ρ₂, N₂)`. -/
structure WDIso (R₁ : WDRep K ν V₁) (R₂ : WDRep K ν V₂) where
  /-- The underlying `K`-linear equivalence. -/
  toLinearEquiv : V₁ ≃ₗ[K] V₂
  /-- Intertwining with `ρ`. -/
  map_rho : ∀ (w : W) (v : V₁), toLinearEquiv (R₁.rho w v) = R₂.rho w (toLinearEquiv v)
  /-- Intertwining with `N`. -/
  map_monodromy : ∀ v : V₁, toLinearEquiv (R₁.monodromy v) = R₂.monodromy (toLinearEquiv v)
namespace WDIso
/-- Underlying morphism of an isomorphism. -/
@[expose] def toHom {R₁ : WDRep K ν V₁} {R₂ : WDRep K ν V₂} (e : WDIso R₁ R₂) : WDHom R₁ R₂ :=
  ⟨e.toLinearEquiv, e.map_rho, e.map_monodromy⟩
/-- Reflexivity of isomorphism. -/
@[expose] def refl (R : WDRep K ν V₁) : WDIso R R :=
  ⟨LinearEquiv.refl K V₁, fun _ _ => rfl, fun _ => rfl⟩
/-- Symmetry (inverse) of isomorphism. -/
@[expose] def symm {R₁ : WDRep K ν V₁} {R₂ : WDRep K ν V₂} (e : WDIso R₁ R₂) : WDIso R₂ R₁ :=
  ⟨e.toLinearEquiv.symm,
    fun w v => e.toLinearEquiv.injective <| by
      rw [e.toLinearEquiv.apply_symm_apply, e.map_rho, e.toLinearEquiv.apply_symm_apply],
    fun v => e.toLinearEquiv.injective <| by
      rw [e.toLinearEquiv.apply_symm_apply, e.map_monodromy, e.toLinearEquiv.apply_symm_apply]⟩
/-- Transitivity (composition) of isomorphisms. -/
@[expose] def trans {R₁ : WDRep K ν V₁} {R₂ : WDRep K ν V₂} {R₃ : WDRep K ν V₃}
    (e₁ : WDIso R₁ R₂) (e₂ : WDIso R₂ R₃) : WDIso R₁ R₃ :=
  ⟨e₁.toLinearEquiv.trans e₂.toLinearEquiv, fun w v => by simp [e₁.map_rho, e₂.map_rho],
    fun v => by simp [e₁.map_monodromy, e₂.map_monodromy]⟩
end WDIso
/-- A Weil–Deligne subrepresentation of `R`: a submodule stable under `ρ(w)` and `N`. -/
structure WDSubrep (R : WDRep K ν V₁) where
  /-- The underlying `K`-submodule. -/
  toSubmodule : Submodule K V₁
  /-- Stability under `ρ(w)`. -/
  rho_mem : ∀ (w : W) {v : V₁}, v ∈ toSubmodule → R.rho w v ∈ toSubmodule
  /-- Stability under `N`. -/
  monodromy_mem : ∀ {v : V₁}, v ∈ toSubmodule → R.monodromy v ∈ toSubmodule
namespace WDSubrep
/-- Restricted monodromy endomorphism on a subrepresentation. -/
@[expose] def restrictMonodromy {R : WDRep K ν V₁} (S : WDSubrep R) : Module.End K S.toSubmodule :=
  ⟨⟨fun v => ⟨R.monodromy v.1, S.monodromy_mem v.2⟩, fun _ _ => Subtype.ext (map_add _ _ _)⟩,
    fun _ _ => Subtype.ext (map_smul _ _ _)⟩
/-- Induced Weil–Deligne representation on a subrepresentation `S`. -/
@[expose] def toRep {R : WDRep K ν V₁} (S : WDSubrep R) : WDRep K ν S.toSubmodule where
  rho :=
    { toFun := fun w => ⟨⟨⟨fun v => ⟨R.rho w v.1, S.rho_mem w v.2⟩,
        fun _ _ => Subtype.ext (map_add _ _ _)⟩, fun _ _ => Subtype.ext (map_smul _ _ _)⟩,
        fun v => ⟨R.rho w⁻¹ v.1, S.rho_mem w⁻¹ v.2⟩,
        fun _ => Subtype.ext (by simp), fun _ => Subtype.ext (by simp)⟩
      map_one' := by ext ⟨v, hv⟩; simp
      map_mul' := fun _ _ => by ext ⟨v, hv⟩; simp }
  monodromy := S.restrictMonodromy
  comm_monodromy := fun w => by ext ⟨v, hv⟩; exact R.rho_apply_monodromy w v
  nilpotent_monodromy := by
    obtain ⟨m, hm⟩ := R.nilpotent_monodromy
    have hpow : ∀ (k : ℕ) (v : S.toSubmodule),
        ((S.restrictMonodromy ^ k) v).1 = (R.monodromy ^ k) v.1 := fun k => by
      induction k with | zero => intro _; rfl | succ k ih =>
        intro v; rw [pow_succ, pow_succ]; exact ih (S.restrictMonodromy v)
    exact ⟨m, by ext ⟨v, hv⟩; change ((S.restrictMonodromy ^ m) ⟨v, hv⟩).1 = 0; rw [hpow, hm]; rfl⟩
/-- Induced monodromy operator on the quotient `V₁ ⧸ S`. -/
@[expose] def quotientMonodromy {R : WDRep K ν V₁} (S : WDSubrep R) :
    Module.End K (V₁ ⧸ S.toSubmodule) :=
  Submodule.mapQ S.toSubmodule S.toSubmodule R.monodromy (fun _ hv => S.monodromy_mem hv)
/-- Quotient Weil–Deligne representation `R / S`. -/
@[expose] def quotient {R : WDRep K ν V₁} (S : WDSubrep R) : WDRep K ν (V₁ ⧸ S.toSubmodule) where
  rho :=
    { toFun := fun w => LinearEquiv.ofLinearMap
        (Submodule.mapQ S.toSubmodule S.toSubmodule (R.rho w : Module.End K V₁)
          (fun _ hv => S.rho_mem w hv))
        (Submodule.mapQ S.toSubmodule S.toSubmodule (R.rho w⁻¹ : Module.End K V₁)
          (fun _ hv => S.rho_mem w⁻¹ hv))
        (LinearMap.ext fun x => Submodule.Quotient.induction_on _ x fun _ => by simp)
        (LinearMap.ext fun x => Submodule.Quotient.induction_on _ x fun _ => by simp)
      map_one' := LinearEquiv.ext fun x => Submodule.Quotient.induction_on _ x fun _ => by simp
      map_mul' := fun _ _ =>
        LinearEquiv.ext fun x => Submodule.Quotient.induction_on _ x fun _ => by simp }
  monodromy := S.quotientMonodromy
  comm_monodromy := fun w =>
    LinearMap.ext fun x => Submodule.Quotient.induction_on _ x fun v => by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, MonoidHom.coe_mk, OneHom.coe_mk,
        LinearEquiv.coe_ofLinearMap, WDSubrep.quotientMonodromy, Submodule.mapQ_apply,
        LinearMap.smul_apply, ← Submodule.Quotient.mk_smul, R.rho_apply_monodromy]
  nilpotent_monodromy := by
    obtain ⟨m, hm⟩ := R.nilpotent_monodromy
    have hpow : ∀ (k : ℕ) (v : V₁), (S.quotientMonodromy ^ k) (Submodule.Quotient.mk v) =
        Submodule.Quotient.mk ((R.monodromy ^ k) v) := fun k => by
      induction k with | zero => intro _; rfl | succ k ih =>
        intro v; rw [pow_succ, pow_succ]; exact ih (R.monodromy v)
    exact ⟨m, LinearMap.ext fun x => Submodule.Quotient.induction_on _ x fun v => by
      rw [hpow, hm, LinearMap.zero_apply, Submodule.Quotient.mk_zero, LinearMap.zero_apply]⟩
end WDSubrep

namespace WDHom
/-- Kernel subrepresentation of a Weil–Deligne morphism. -/
@[expose] def ker {R₁ : WDRep K ν V₁} {R₂ : WDRep K ν V₂} (f : WDHom R₁ R₂) : WDSubrep R₁ :=
  ⟨LinearMap.ker f.toLinearMap,
    fun w _ hv => by rw [LinearMap.mem_ker, f.map_rho, LinearMap.mem_ker.mp hv, map_zero],
    fun hv => by rw [LinearMap.mem_ker, f.map_monodromy, LinearMap.mem_ker.mp hv, map_zero]⟩
/-- Image subrepresentation of a Weil–Deligne morphism. -/
@[expose] def range {R₁ : WDRep K ν V₁} {R₂ : WDRep K ν V₂} (f : WDHom R₁ R₂) : WDSubrep R₂ :=
  ⟨LinearMap.range f.toLinearMap, fun w _ ⟨u, hu⟩ => ⟨R₁.rho w u, hu ▸ f.map_rho w u⟩,
    fun ⟨u, hu⟩ => ⟨R₁.monodromy u, hu ▸ f.map_monodromy u⟩⟩
/-- First isomorphism theorem: `R₁ / ker f ≃ range f`. -/
@[expose] def quotKerEquivRange {R₁ : WDRep K ν V₁} {R₂ : WDRep K ν V₂} (f : WDHom R₁ R₂) :
    WDIso f.ker.quotient f.range.toRep :=
  ⟨f.toLinearMap.quotKerEquivRange,
    fun w x => Submodule.Quotient.induction_on _ x fun v => Subtype.ext (f.map_rho w v),
    fun x => Submodule.Quotient.induction_on _ x fun v => Subtype.ext (f.map_monodromy v)⟩
end WDHom
end MorphismsAndSubreps

/-! ### 4. Direct Sums, Tensor Products, Contragredient Duals, and Tate Twists -/

section Operations
variable {K : Type*} [Field K] {W : Type*} [Group W] {ν : W →* Kˣ}
variable {V : Type*} [AddCommGroup V] [Module K V]
variable {V₁ : Type*} [AddCommGroup V₁] [Module K V₁]
variable {V₂ : Type*} [AddCommGroup V₂] [Module K V₂]

namespace WDRep
/-- Direct sum `R₁ ⊕ R₂` on `V₁ × V₂`. -/
@[expose] def directSum (R₁ : WDRep K ν V₁) (R₂ : WDRep K ν V₂) : WDRep K ν (V₁ × V₂) where
  rho := ⟨⟨fun w => LinearEquiv.prodCongr (R₁.rho w) (R₂.rho w), by ext <;> simp⟩,
    fun _ _ => by ext <;> simp⟩
  monodromy := R₁.monodromy.prodMap R₂.monodromy
  comm_monodromy := fun _ => by ext <;> simp [R₁.rho_apply_monodromy, R₂.rho_apply_monodromy]
  nilpotent_monodromy := by
    obtain ⟨m₁, hm₁⟩ := R₁.nilpotent_monodromy; obtain ⟨m₂, hm₂⟩ := R₂.nilpotent_monodromy
    have hpow : ∀ (k : ℕ) (p : V₁ × V₂), ((R₁.monodromy.prodMap R₂.monodromy) ^ k) p =
        ((R₁.monodromy ^ k) p.1, (R₂.monodromy ^ k) p.2) := fun k => by
      induction k with | zero => intro _; rfl | succ k ih =>
        intro p; rw [pow_succ, pow_succ, pow_succ]; exact ih (R₁.monodromy p.1, R₂.monodromy p.2)
    refine ⟨max m₁ m₂, LinearMap.ext fun p => ?_⟩
    rw [hpow, show R₁.monodromy ^ max m₁ m₂ = 0 by
      rw [← Nat.add_sub_of_le (le_max_left m₁ m₂), pow_add, hm₁, zero_mul],
      show R₂.monodromy ^ max m₁ m₂ = 0 by
      rw [← Nat.add_sub_of_le (le_max_right m₁ m₂), pow_add, hm₂, zero_mul]]; rfl
@[simp] theorem directSum_rho_apply (R₁ : WDRep K ν V₁) (R₂ : WDRep K ν V₂)
    (w : W) (p : V₁ × V₂) : (R₁.directSum R₂).rho w p = (R₁.rho w p.1, R₂.rho w p.2) := rfl
@[simp] theorem directSum_monodromy_apply (R₁ : WDRep K ν V₁) (R₂ : WDRep K ν V₂)
    (p : V₁ × V₂) : (R₁.directSum R₂).monodromy p = (R₁.monodromy p.1, R₂.monodromy p.2) := rfl
/-- Tensor product `R₁ ⊗ R₂` on `V₁ ⊗[K] V₂`, with `ρ₁ ⊗ ρ₂` and `N₁ ⊗ 1 + 1 ⊗ N₂`. -/
@[expose] def tensor (R₁ : WDRep K ν V₁) (R₂ : WDRep K ν V₂) : WDRep K ν (V₁ ⊗[K] V₂) where
  rho := ⟨⟨fun w => TensorProduct.congr (R₁.rho w) (R₂.rho w),
    LinearEquiv.toLinearMap_injective <| TensorProduct.ext' fun _ _ => by simp⟩,
    fun _ _ => LinearEquiv.toLinearMap_injective <| TensorProduct.ext' fun _ _ => by simp⟩
  monodromy := R₁.monodromy.rTensor V₂ + R₂.monodromy.lTensor V₁
  comm_monodromy := fun _ => TensorProduct.ext' fun _ _ => by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, MonoidHom.coe_mk, OneHom.coe_mk,
      LinearMap.add_apply, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
      TensorProduct.congr_tmul, map_add, LinearMap.smul_apply, smul_add, R₁.rho_apply_monodromy,
      R₂.rho_apply_monodromy, TensorProduct.smul_tmul', TensorProduct.tmul_smul]
  nilpotent_monodromy := by
    obtain ⟨m₁, hm₁⟩ := R₁.nilpotent_monodromy; obtain ⟨m₂, hm₂⟩ := R₂.nilpotent_monodromy
    have hcomm : Commute (R₁.monodromy.rTensor V₂) (R₂.monodromy.lTensor V₁) :=
      TensorProduct.ext' fun _ _ => rfl
    have hr : ∀ k : ℕ, (R₁.monodromy.rTensor V₂) ^ k = (R₁.monodromy ^ k).rTensor V₂ := fun k => by
      induction k with | zero => exact TensorProduct.ext' fun _ _ => by simp | succ k ih =>
        exact TensorProduct.ext' fun v₁ v₂ => by
          rw [pow_succ, pow_succ]
          change ((R₁.monodromy.rTensor V₂) ^ k) (R₁.monodromy.rTensor V₂ (v₁ ⊗ₜ[K] v₂)) =
            ((R₁.monodromy ^ k) (R₁.monodromy v₁)) ⊗ₜ[K] v₂
          rw [ih, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul]
    have hl : ∀ k : ℕ, (R₂.monodromy.lTensor V₁) ^ k = (R₂.monodromy ^ k).lTensor V₁ := fun k => by
      induction k with | zero => exact TensorProduct.ext' fun _ _ => by simp | succ k ih =>
        exact TensorProduct.ext' fun v₁ v₂ => by
          rw [pow_succ, pow_succ]
          change ((R₂.monodromy.lTensor V₁) ^ k) (R₂.monodromy.lTensor V₁ (v₁ ⊗ₜ[K] v₂)) =
            v₁ ⊗ₜ[K] ((R₂.monodromy ^ k) (R₂.monodromy v₂))
          rw [ih, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul]
    exact hcomm.isNilpotent_add ⟨m₁, by rw [hr, hm₁, LinearMap.rTensor_zero]⟩
      ⟨m₂, by rw [hl, hm₂, LinearMap.lTensor_zero]⟩
@[simp] theorem tensor_rho_tmul (R₁ : WDRep K ν V₁) (R₂ : WDRep K ν V₂)
    (w : W) (v₁ : V₁) (v₂ : V₂) :
    (R₁.tensor R₂).rho w (v₁ ⊗ₜ[K] v₂) = R₁.rho w v₁ ⊗ₜ[K] R₂.rho w v₂ := rfl
@[simp] theorem tensor_monodromy_tmul (R₁ : WDRep K ν V₁) (R₂ : WDRep K ν V₂)
    (v₁ : V₁) (v₂ : V₂) :
    (R₁.tensor R₂).monodromy (v₁ ⊗ₜ[K] v₂) =
      R₁.monodromy v₁ ⊗ₜ[K] v₂ + v₁ ⊗ₜ[K] R₂.monodromy v₂ := rfl
/-- Contragredient dual `R*` on `Module.Dual K V`, with `(ρ*(w) φ)(v) = φ(ρ(w)⁻¹ v)` and `-N*`. -/
@[expose] def dual (R : WDRep K ν V) : WDRep K ν (Module.Dual K V) where
  rho := ⟨⟨fun w => (R.rho w⁻¹).dualMap, by ext φ v; simp⟩,
    fun _ _ => by ext φ v; simp [mul_inv_rev]⟩
  monodromy := -R.monodromy.dualMap
  comm_monodromy := fun w => by
    ext φ v; have h := LinearMap.congr_fun (R.monodromy_comp_rho_inv w) v
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.smul_apply] at h
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, MonoidHom.coe_mk, OneHom.coe_mk,
      LinearEquiv.dualMap_apply, LinearMap.neg_apply, LinearMap.dualMap_apply,
      LinearMap.smul_apply, smul_eq_mul, h, map_smul]; ring
  nilpotent_monodromy := by
    obtain ⟨m, hm⟩ := R.nilpotent_monodromy
    have hpow : ∀ (k : ℕ) (φ : Module.Dual K V) (v : V),
        ((-R.monodromy.dualMap) ^ k) φ v = (-1 : K) ^ k * φ ((R.monodromy ^ k) v) := fun k => by
      induction k with | zero => intro _ _; simp | succ k ih =>
        intro φ v; rw [pow_succ, pow_succ, pow_succ']
        change ((-R.monodromy.dualMap) ^ k) (-R.monodromy.dualMap φ) v =
          (-1 : K) ^ k * (-1 : K) * φ (R.monodromy ((R.monodromy ^ k) v))
        rw [ih]; simp only [LinearMap.neg_apply, LinearMap.dualMap_apply]; ring
    exact ⟨m, by ext φ v; simp only [LinearMap.zero_apply, hpow, hm, map_zero, mul_zero]⟩
@[simp] theorem dual_rho_apply (R : WDRep K ν V) (w : W) (φ : Module.Dual K V) (v : V) :
    R.dual.rho w φ v = φ (R.rho w⁻¹ v) := rfl
@[simp] theorem dual_monodromy_apply (R : WDRep K ν V) (φ : Module.Dual K V) (v : V) :
    R.dual.monodromy φ v = -φ (R.monodromy v) := rfl
/-- Canonical evaluation pairing `V* ⊗ V → 1` (`φ ⊗ v ↦ φ(v)`), a Weil–Deligne morphism precisely
because the dual monodromy carries the minus sign `-N*`. -/
@[expose] def evalPairing (R : WDRep K ν V) : WDHom (R.dual.tensor R) (trivial K ν) where
  toLinearMap := TensorProduct.lift ⟨⟨fun φ => φ, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  map_rho := fun w x => by
    induction x using TensorProduct.inductionOn with
    | tmul φ v =>
      simp only [tensor_rho_tmul, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk,
        dual_rho_apply, trivial_rho_apply]
      change φ ((R.rho w⁻¹ * R.rho w) v) = φ v; rw [← map_mul, inv_mul_cancel, map_one]; rfl
    | add _ _ hx hy => simp [hx, hy]
  map_monodromy := fun x => by
    induction x using TensorProduct.inductionOn with
    | tmul φ v => exact neg_add_cancel (φ (R.monodromy v))
    | add _ _ hx hy => simp [hx, hy]
/-- Tate twist `R(n)` (`n : ℤ`): multiplies `ρ(w)` by `ν(w)^n` and leaves `N` unchanged. -/
@[expose] def tateTwist (R : WDRep K ν V) (n : ℤ) : WDRep K ν V where
  rho := ⟨⟨fun w => R.rho w * LinearEquiv.smulOfUnit ((ν w) ^ n),
    by ext v; simp [LinearEquiv.smulOfUnit]⟩, fun w₁ w₂ => by
      ext v; change R.rho (w₁ * w₂) (((ν (w₁ * w₂)) ^ n : Kˣ) • v) =
        R.rho w₁ (((ν w₁) ^ n : Kˣ) • R.rho w₂ (((ν w₂) ^ n : Kˣ) • v))
      simp only [map_mul, mul_zpow, Units.smul_def, mul_smul, map_smul]; rfl⟩
  monodromy := R.monodromy
  comm_monodromy := fun w => by
    ext v; change R.rho w (((ν w) ^ n : Kˣ) • R.monodromy v) =
      (ν w : K) • R.monodromy (R.rho w (((ν w) ^ n : Kˣ) • v))
    rw [Units.smul_def, Units.smul_def, map_smul, map_smul, map_smul, R.rho_apply_monodromy,
      smul_comm]
  nilpotent_monodromy := R.nilpotent_monodromy
@[simp] theorem tateTwist_rho_apply (R : WDRep K ν V) (n : ℤ) (w : W) (v : V) :
    (R.tateTwist n).rho w v = ((ν w : K) ^ n) • R.rho w v := by
  change R.rho w (((ν w) ^ n : Kˣ) • v) = _; simp [Units.smul_def, map_smul]
@[simp] theorem tateTwist_monodromy (R : WDRep K ν V) (n : ℤ) :
    (R.tateTwist n).monodromy = R.monodromy := rfl
/-- Additivity of Tate twists: `(R(m))(n) ≃ R(m + n)`. -/
@[expose] def tateTwistAddIso (R : WDRep K ν V) (m n : ℤ) :
    WDIso ((R.tateTwist m).tateTwist n) (R.tateTwist (m + n)) :=
  ⟨LinearEquiv.refl K V, fun w v => by
    simp only [LinearEquiv.refl_apply, tateTwist_rho_apply, smul_smul,
      ← zpow_add₀ (ν w).ne_zero, add_comm], fun _ => rfl⟩
/-- Compatibility of Tate twists with duals: `(R(n))* ≃ R*(-n)`. -/
@[expose] def tateTwistDualIso (R : WDRep K ν V) (n : ℤ) :
    WDIso (R.tateTwist n).dual (R.dual.tateTwist (-n)) :=
  ⟨LinearEquiv.refl K (Module.Dual K V), fun w φ => by
    ext v; rw [LinearEquiv.refl_apply, dual_rho_apply, tateTwist_rho_apply, tateTwist_rho_apply,
      LinearMap.smul_apply, dual_rho_apply, map_smul, map_inv, Units.val_inv_eq_inv_val,
      inv_zpow, zpow_neg]; rfl, fun _ => rfl⟩
end WDRep
end Operations

/-! ### 5. Multiplicative Jordan–Chevalley Decomposition and Frobenius-Semisimplification -/

section FrobeniusSemisimplification
variable {K : Type*} [Field K] {W : Type*} [Group W] {ν : W →* Kˣ}
variable {V : Type*} [AddCommGroup V] [Module K V]
private theorem commute_symm_of_commute (e : V ≃ₗ[K] V) (A : Module.End K V)
    (h : Commute (e : Module.End K V) A) : Commute (e.symm : Module.End K V) A := by
  have h1 : (e : Module.End K V) * (e.symm : Module.End K V) = 1 := by ext v; simp
  have h2 : (e.symm : Module.End K V) * (e : Module.End K V) = 1 := by ext v; simp
  calc (e.symm : Module.End K V) * A
      = (e.symm : Module.End K V) * (A * ((e : Module.End K V) * (e.symm : Module.End K V))) := by
          rw [h1, mul_one]
    _ = ((e.symm : Module.End K V) * (e : Module.End K V)) * A * (e.symm : Module.End K V) := by
          rw [← mul_assoc A, ← h.eq, ← mul_assoc, ← mul_assoc]
    _ = A * (e.symm : Module.End K V) := by rw [h2, one_mul]
/-- An invertible endomorphism of a finite-dimensional space has its inverse in `K[f]`. -/
theorem inv_mem_adjoin_of_finiteDimensional [FiniteDimensional K V] (φ : V ≃ₗ[K] V) :
    (φ.symm : Module.End K V) ∈ Algebra.adjoin K {(φ : Module.End K V)} := by
  let f : Module.End K V := φ; let p := minpoly K f
  have hne : p.coeff 0 ≠ 0 := LinearMap.minpoly_coeff_zero_of_injective φ.injective
  have hsplit := congr_arg (Polynomial.aeval f) (Polynomial.X_mul_divX_add p)
  rw [minpoly.aeval K f, map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
    Algebra.algebraMap_eq_smul_one] at hsplit
  have hmul : f * (-(p.coeff 0)⁻¹ • Polynomial.aeval f p.divX) = 1 := by
    rw [mul_smul_comm, eq_neg_of_add_eq_zero_left hsplit, smul_neg, neg_smul, neg_neg, smul_smul,
      inv_mul_cancel₀ hne, one_smul]
  have h1 : (φ.symm : Module.End K V) * f = 1 := by ext v; simp [f]
  rw [show (φ.symm : Module.End K V) = -(p.coeff 0)⁻¹ • Polynomial.aeval f p.divX by
    rw [← mul_one (φ.symm : Module.End K V), ← hmul, ← mul_assoc, h1, one_mul]]
  exact Subalgebra.smul_mem _ ((Algebra.adjoin_singleton_eq_range_aeval K f).symm ▸ ⟨p.divX, rfl⟩) _
/-- Existence of the invertible semisimple component in Jordan–Chevalley decomposition. -/
theorem exists_semisimplePart [PerfectField K] [FiniteDimensional K V] (φ : V ≃ₗ[K] V) :
    ∃ s : V ≃ₗ[K] V, (s : Module.End K V) ∈ Algebra.adjoin K {(φ : Module.End K V)} ∧
      Module.End.IsSemisimple (s : Module.End K V) ∧
      IsNilpotent ((φ : Module.End K V) - (s : Module.End K V)) := by
  obtain ⟨n, hn_mem, s, hs_mem, hn_nil, hs_ss, hphi⟩ :=
    Module.End.exists_isNilpotent_isSemisimple (f := (φ : Module.End K V))
  have hcomm_fn : Commute (φ.symm : Module.End K V) n :=
    (Algebra.commute_of_mem_adjoin_singleton_of_commute (inv_mem_adjoin_of_finiteDimensional φ)
      (Algebra.commute_of_mem_adjoin_singleton_of_commute hn_mem (Commute.refl _)).symm).symm
  have h1 : (φ : Module.End K V) * (φ.symm : Module.End K V) = 1 := by ext v; simp
  have hs_eq : s = (φ : Module.End K V) * (1 - (φ.symm : Module.End K V) * n) := by
    rw [mul_sub, mul_one, ← mul_assoc, h1, one_mul]; exact eq_sub_of_add_eq' hphi.symm
  have hunit_s : IsUnit s := hs_eq ▸
    IsUnit.mul ⟨⟨φ, φ.symm, h1, by ext v; simp⟩, rfl⟩
      (hcomm_fn.isNilpotent_mul_left hn_nil).isUnit_one_sub
  exact ⟨LinearEquiv.ofLinearMap s hunit_s.unit.inv hunit_s.unit.mul_inv hunit_s.unit.inv_mul,
    hs_mem, hs_ss, by change IsNilpotent ((φ : Module.End K V) - s); rwa [sub_eq_of_eq_add hphi]⟩
/-- The invertible semisimple component `φ_s` in `φ = φ_s * φ_u`. -/
def semisimplePart [PerfectField K] [FiniteDimensional K V] (φ : V ≃ₗ[K] V) : V ≃ₗ[K] V :=
  Classical.choose (exists_semisimplePart φ)
/-- The unipotent component `φ_u = φ_s⁻¹ * φ` in `φ = φ_s * φ_u`. -/
@[expose] def unipotentPart [PerfectField K] [FiniteDimensional K V] (φ : V ≃ₗ[K] V) : V ≃ₗ[K] V :=
  (semisimplePart φ)⁻¹ * φ
/-- Fundamental specification of `semisimplePart φ`. -/
theorem semisimplePart_spec [PerfectField K] [FiniteDimensional K V] (φ : V ≃ₗ[K] V) :
    (semisimplePart φ : Module.End K V) ∈ Algebra.adjoin K {(φ : Module.End K V)} ∧
    Module.End.IsSemisimple (semisimplePart φ : Module.End K V) ∧
    IsNilpotent ((φ : Module.End K V) - (semisimplePart φ : Module.End K V)) :=
  Classical.choose_spec (exists_semisimplePart φ)
/-- `semisimplePart φ` is semisimple. -/
theorem semisimplePart_isSemisimple [PerfectField K] [FiniteDimensional K V] (φ : V ≃ₗ[K] V) :
    Module.End.IsSemisimple (semisimplePart φ : Module.End K V) := (semisimplePart_spec φ).2.1
/-- Multiplicative factorization `φ_s * φ_u = φ`. -/
theorem semisimplePart_mul_unipotentPart [PerfectField K] [FiniteDimensional K V] (φ : V ≃ₗ[K] V) :
    semisimplePart φ * unipotentPart φ = φ := by simp [unipotentPart]
/-- `φ_s` and `φ_u` commute. -/
theorem commute_semisimplePart_unipotentPart [PerfectField K] [FiniteDimensional K V]
    (φ : V ≃ₗ[K] V) : Commute (semisimplePart φ) (unipotentPart φ) := by
  apply LinearEquiv.toLinearMap_injective
  have hfs := (Algebra.commute_of_mem_adjoin_singleton_of_commute (semisimplePart_spec φ).1
    (Commute.refl _)).symm
  have h1 : (semisimplePart φ : Module.End K V) * ((semisimplePart φ).symm : Module.End K V) = 1 :=
    by ext v; simp
  have h2 : ((semisimplePart φ).symm : Module.End K V) * (semisimplePart φ : Module.End K V) = 1 :=
    by ext v; simp
  change (semisimplePart φ : Module.End K V) * (((semisimplePart φ).symm : Module.End K V) *
      (φ : Module.End K V)) =
    (((semisimplePart φ).symm : Module.End K V) * (φ : Module.End K V)) *
      (semisimplePart φ : Module.End K V)
  rw [← mul_assoc, h1, one_mul, mul_assoc, ← hfs.eq, ← mul_assoc, h2, one_mul]
/-- `φ_u - 1` is nilpotent (`φ_u` is unipotent). -/
theorem unipotentPart_sub_one_isNilpotent [PerfectField K] [FiniteDimensional K V]
    (φ : V ≃ₗ[K] V) : IsNilpotent ((unipotentPart φ : Module.End K V) - 1) := by
  have hspec := semisimplePart_spec φ
  have h2 : ((semisimplePart φ).symm : Module.End K V) * (semisimplePart φ : Module.End K V) = 1 :=
    by ext v; simp
  have hinv := commute_symm_of_commute (semisimplePart φ) (φ : Module.End K V)
    (Algebra.commute_of_mem_adjoin_singleton_of_commute hspec.1 (Commute.refl _)).symm
  rw [show (unipotentPart φ : Module.End K V) - 1 = ((semisimplePart φ).symm : Module.End K V) *
      ((φ : Module.End K V) - (semisimplePart φ : Module.End K V)) by rw [mul_sub, h2]; rfl]
  exact (hinv.sub_right (h2.trans (by ext v; simp :
    (semisimplePart φ : Module.End K V) * ((semisimplePart φ).symm : Module.End K V) = 1).symm)
    ).isNilpotent_mul_left hspec.2.2

private theorem exists_squarefree_common_multiple {p₁ p₂ : K[X]}
    (hp₁ : Squarefree p₁) (hp₂ : Squarefree p₂) : ∃ q : K[X], Squarefree q ∧ p₁ ∣ q ∧ p₂ ∣ q := by
  classical
  let g := EuclideanDomain.gcd p₁ p₂
  obtain ⟨r, hr⟩ := EuclideanDomain.gcd_dvd_right p₁ p₂
  obtain ⟨u, hu⟩ := EuclideanDomain.gcd_dvd_left p₁ p₂
  refine ⟨p₁ * r, fun x hx => ?_, dvd_mul_right p₁ r,
    ⟨u, by calc p₁ * r = g * u * r := by rw [← hu]
      _ = g * r * u := by ring
      _ = p₂ * u := by rw [← hr]⟩⟩
  by_contra hnu
  have hne : p₁ * r ≠ 0 := mul_ne_zero hp₁.ne_zero fun h => hp₂.ne_zero (by rw [hr, h, mul_zero])
  obtain ⟨q, hq_irr, hqx⟩ := WfDvdMonoid.exists_irreducible_factor hnu
    (fun h => hne (zero_dvd_iff.mp (by rwa [h, zero_mul] at hx)))
  have hqp : Prime q := hq_irr.prime
  have hqq : q * q ∣ p₁ * r := dvd_trans (mul_dvd_mul hqx hqx) hx
  by_cases hqp1 : q ∣ p₁
  · by_cases hqr : q ∣ r
    · exact hqp.not_isUnit (hp₂ q (hr ▸ mul_dvd_mul
        (EuclideanDomain.dvd_gcd hqp1 (hr ▸ dvd_mul_of_dvd_right hqr g)) hqr))
    · obtain ⟨v, rfl⟩ := hqp1
      exact hqp.not_isUnit (hp₁ q (mul_dvd_mul_left q ((hqp.dvd_mul.mp
        ((mul_dvd_mul_iff_left hqp.ne_zero).mp (by rwa [mul_assoc] at hqq))).resolve_right hqr)))
  · obtain ⟨v, rfl⟩ := (hqp.dvd_mul.mp (dvd_trans (dvd_mul_left q q) hqq)).resolve_left hqp1
    exact hqp.not_isUnit (hp₂ q (hr ▸ dvd_mul_of_dvd_right (mul_dvd_mul_left q
      ((hqp.dvd_mul.mp ((mul_dvd_mul_iff_left hqp.ne_zero).mp
        (by rwa [mul_left_comm] at hqq))).resolve_left hqp1)) g))

/-- Adjoint commutation via Jordan–Chevalley on `V × V`: if `φ ∘ N = c • (N ∘ φ)` (`c : Kˣ`),
then `φ_s ∘ N = c • (N ∘ φ_s)`. -/
theorem semisimplePart_conj_smul [PerfectField K] [FiniteDimensional K V]
    (φ : V ≃ₗ[K] V) (N : Module.End K V) (c : Kˣ)
    (hcomm : (φ : Module.End K V) ∘ₗ N = (c : K) • (N ∘ₗ (φ : Module.End K V))) :
    (semisimplePart φ : Module.End K V) ∘ₗ N =
      (c : K) • (N ∘ₗ (semisimplePart φ : Module.End K V)) := by
  have hspec := semisimplePart_spec φ
  let f : Module.End K V := φ; let s : Module.End K V := semisimplePart φ; let n := f - s
  have hcomm_ns : Commute n s :=
    (Algebra.commute_of_mem_adjoin_singleton_of_commute hspec.1 (Commute.refl _)).sub_left
      (Commute.refl s)
  obtain ⟨q, hq_sf, ⟨u₁, rfl⟩, ⟨u₂, hq2⟩⟩ := exists_squarefree_common_multiple
    hspec.2.1.minpoly_squarefree (Module.End.IsSemisimple_smul (c : K) hspec.2.1).minpoly_squarefree
  have hpow_prod : ∀ (A B : Module.End K V) (m : ℕ), (A.prodMap B) ^ m = (A ^ m).prodMap (B ^ m) :=
    fun A B m => by induction m with | zero => ext <;> simp | succ m ihm =>
      rw [pow_succ, pow_succ, pow_succ, ihm]; ext <;> simp [Module.End.mul_eq_comp]
  have haeval_prod : ∀ (A B : Module.End K V) (p : K[X]),
      Polynomial.aeval (A.prodMap B) p = (Polynomial.aeval A p).prodMap (Polynomial.aeval B p) := by
    intro A B p; induction p using Polynomial.induction_on' with
    | add _ _ hp1 hp2 => rw [map_add, map_add, map_add, hp1, hp2]; ext <;> simp
    | monomial k a =>
      simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, hpow_prod]; ext <;> simp
  have hs_prod_ss : Module.End.IsSemisimple (s.prodMap ((c : K) • s)) := by
    refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero hq_sf ?_
    rw [haeval_prod, show Polynomial.aeval s (minpoly K s * u₁) = 0 by
        rw [map_mul, minpoly.aeval, zero_mul],
      show Polynomial.aeval ((c : K) • s) (minpoly K s * u₁) = 0 by
        rw [hq2, map_mul, minpoly.aeval, zero_mul]]; ext <;> simp
  have hn_prod_nil : IsNilpotent (n.prodMap ((c : K) • n)) :=
    let ⟨m, hm⟩ := hspec.2.2; ⟨m, by rw [hpow_prod, hm, smul_pow, hm, smul_zero]; ext <;> simp⟩
  have hprod_eq : f.prodMap ((c : K) • f) = n.prodMap ((c : K) • n) + s.prodMap ((c : K) • s) := by
    apply LinearMap.ext; rintro ⟨v₁, v₂⟩; refine Prod.ext (by simp [n, sub_add_cancel]) ?_
    change (c : K) • f v₂ = (c : K) • (f v₂ - s v₂) + (c : K) • s v₂
    rw [← smul_add, sub_add_cancel]
  have hcomm_prod : Commute (n.prodMap ((c : K) • n)) (s.prodMap ((c : K) • s)) := by
    apply LinearMap.ext; rintro ⟨v₁, v₂⟩
    refine Prod.ext (LinearMap.congr_fun hcomm_ns.eq v₁) ?_
    change (c : K) • n ((c : K) • s v₂) = (c : K) • s ((c : K) • n v₂)
    simp only [map_smul]
    exact congr_arg ((c : K) • ·) (congr_arg ((c : K) • ·) (LinearMap.congr_fun hcomm_ns.eq v₂))
  obtain ⟨n₀, hn₀_mem, s₀, hs₀_mem, hn₀_nil, hs₀_ss, hψ₀⟩ :=
    Module.End.exists_isNilpotent_isSemisimple (f := f.prodMap ((c : K) • f))
  have ⟨_, hs_eq⟩ := Module.End.isNilpotent_isSemisimple_unique hn_prod_nil hs_prod_ss hn₀_nil
    hs₀_ss hcomm_prod (Algebra.commute_of_mem_adjoin_singleton_of_commute hs₀_mem
      (Algebra.commute_of_mem_adjoin_singleton_of_commute hn₀_mem (Commute.refl _)).symm)
    (hprod_eq.symm.trans hψ₀)
  have hs_mem : s.prodMap ((c : K) • s) ∈ Algebra.adjoin K {f.prodMap ((c : K) • f)} :=
    hs_eq ▸ hs₀_mem
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hs_mem; obtain ⟨P, hP⟩ := hs_mem
  change Polynomial.aeval (f.prodMap ((c : K) • f)) P = s.prodMap ((c : K) • s) at hP
  rw [haeval_prod] at hP
  have hP1 : Polynomial.aeval f P = s := LinearMap.ext fun v => congr_arg Prod.fst
    (LinearMap.congr_fun hP (v, 0))
  have hP2 : Polynomial.aeval ((c : K) • f) P = (c : K) • s := LinearMap.ext fun v =>
    congr_arg Prod.snd (LinearMap.congr_fun hP (0, v))
  have haeval_comm : ∀ p : K[X],
      Polynomial.aeval f p ∘ₗ N = N ∘ₗ Polynomial.aeval ((c : K) • f) p := fun p => by
    induction p using Polynomial.induction_on' with
    | add _ _ hp1 hp2 => simp only [map_add, LinearMap.add_comp, LinearMap.comp_add, hp1, hp2]
    | monomial k a =>
      have hfk : (f ^ k) ∘ₗ N = N ∘ₗ ((c : K) • f) ^ k := by
        induction k with | zero => simp [Module.End.one_eq_id] | succ k ihk =>
          rw [pow_succ, pow_succ, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
            LinearMap.comp_assoc, hcomm, LinearMap.comp_smul, ← LinearMap.comp_assoc, ihk,
            LinearMap.comp_assoc, LinearMap.comp_smul, LinearMap.comp_smul]
      rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
        smul_mul_assoc, one_mul, smul_mul_assoc, one_mul, LinearMap.smul_comp, LinearMap.comp_smul,
        hfk]
  have hfinal := haeval_comm P; rwa [hP1, hP2, LinearMap.comp_smul] at hfinal
/-- `unipotentPart φ` commutes with `N` whenever `φ ∘ N = c • (N ∘ φ)`. -/
theorem unipotentPart_commute_of_conj_smul [PerfectField K] [FiniteDimensional K V]
    (φ : V ≃ₗ[K] V) (N : Module.End K V) (c : Kˣ)
    (hcomm : (φ : Module.End K V) ∘ₗ N = (c : K) • (N ∘ₗ (φ : Module.End K V))) :
    Commute (unipotentPart φ : Module.End K V) N := by
  have hs := semisimplePart_conj_smul φ N c hcomm
  ext v; have h1 := LinearMap.congr_fun hcomm v
  have h2 := LinearMap.congr_fun hs (unipotentPart φ v)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.smul_apply] at h1 h2
  apply (semisimplePart φ).injective
  have hm : ∀ u, (semisimplePart φ) ((unipotentPart φ) u) = φ u := fun u => by
    change (semisimplePart φ * unipotentPart φ) u = _; rw [semisimplePart_mul_unipotentPart]
  change (semisimplePart φ) ((unipotentPart φ) (N v)) =
    (semisimplePart φ) (N ((unipotentPart φ) v)); rw [hm, h1, ← hm v, ← h2]
private theorem commute_zpow_of_commute (e : V ≃ₗ[K] V) (N : Module.End K V)
    (h : Commute (e : Module.End K V) N) (z : ℤ) :
    Commute ((e ^ z : V ≃ₗ[K] V) : Module.End K V) N := by
  have hnat : ∀ (g : V ≃ₗ[K] V) (n : ℕ), Commute (g : Module.End K V) N →
      Commute ((g ^ n : V ≃ₗ[K] V) : Module.End K V) N := fun g n hg => by
    induction n with
    | zero => rw [pow_zero, LinearEquiv.coe_toLinearMap_one]; exact Commute.one_left N
    | succ n ih => rw [pow_succ, LinearEquiv.coe_toLinearMap_mul]; exact ih.mul_left hg
  cases z with
  | ofNat k => simpa only [Int.ofNat_eq_natCast, zpow_natCast] using hnat e k h
  | negSucc k =>
    rw [zpow_negSucc, ← inv_pow]; exact hnat e⁻¹ (k + 1) (commute_symm_of_commute e N h)
/-- Frobenius-semisimplification `(ρ^{ss}, N)` of a finite-dimensional Weil–Deligne representation
over a perfect field. -/
@[expose] def WDRep.frobSemisimplify [PerfectField K] [FiniteDimensional K V]
    (R : WDRep K ν V) (deg : W →* Multiplicative ℤ) (frob : W)
    (hcomm : ∀ w : W, Commute (R.rho w) (unipotentPart (R.rho frob))) : WDRep K ν V where
  rho := ⟨⟨fun w => R.rho w * (unipotentPart (R.rho frob)) ^ (-(Multiplicative.toAdd (deg w))),
    by simp⟩, fun w₁ w₂ => by
      simp only [map_mul, toAdd_mul, neg_add, zpow_add]
      have hc := (hcomm w₂).zpow_right (-(Multiplicative.toAdd (deg w₁)))
      rw [mul_assoc, ← mul_assoc (R.rho w₂), hc.eq, mul_assoc, ← mul_assoc (R.rho w₁)]⟩
  monodromy := R.monodromy
  comm_monodromy := fun w => by
    have hzuN := commute_zpow_of_commute (unipotentPart (R.rho frob)) R.monodromy
      (unipotentPart_commute_of_conj_smul (R.rho frob) R.monodromy (ν frob) (R.comm_monodromy frob))
      (-(Multiplicative.toAdd (deg w)))
    let u : Module.End K V :=
      ((unipotentPart (R.rho frob)) ^ (-(Multiplicative.toAdd (deg w))) : V ≃ₗ[K] V)
    change ((R.rho w : Module.End K V) * u) * R.monodromy =
      (ν w : K) • (R.monodromy * ((R.rho w : Module.End K V) * u))
    have hw : (R.rho w : Module.End K V) * R.monodromy =
        (ν w : K) • (R.monodromy * (R.rho w : Module.End K V)) := R.comm_monodromy w
    rw [mul_assoc, hzuN.eq, ← mul_assoc, hw, smul_mul_assoc, mul_assoc]
  nilpotent_monodromy := R.nilpotent_monodromy

@[simp] theorem WDRep.frobSemisimplify_monodromy [PerfectField K] [FiniteDimensional K V]
    (R : WDRep K ν V) (deg : W →* Multiplicative ℤ) (frob : W)
    (hcomm : ∀ w : W, Commute (R.rho w) (unipotentPart (R.rho frob))) :
    (R.frobSemisimplify deg frob hcomm).monodromy = R.monodromy := rfl
/-- Frobenius-semisimplification leaves the inertia action (`deg i = 1`) unchanged. -/
theorem WDRep.frobSemisimplify_rho_of_deg_one [PerfectField K] [FiniteDimensional K V]
    (R : WDRep K ν V) (deg : W →* Multiplicative ℤ) (frob : W)
    (hcomm : ∀ w : W, Commute (R.rho w) (unipotentPart (R.rho frob)))
    {i : W} (hi : deg i = 1) : (R.frobSemisimplify deg frob hcomm).rho i = R.rho i := by
  change R.rho i * (unipotentPart (R.rho frob)) ^ (-(Multiplicative.toAdd (deg i))) = R.rho i
  rw [hi, toAdd_one, neg_zero, zpow_zero, mul_one]
/-- On `frob` (`deg frob = ofAdd 1`), `ρ^{ss}(frob) = semisimplePart (ρ frob)`. -/
theorem WDRep.frobSemisimplify_rho_frob [PerfectField K] [FiniteDimensional K V]
    (R : WDRep K ν V) (deg : W →* Multiplicative ℤ) (frob : W)
    (hfrob : deg frob = Multiplicative.ofAdd 1)
    (hcomm : ∀ w : W, Commute (R.rho w) (unipotentPart (R.rho frob))) :
    (R.frobSemisimplify deg frob hcomm).rho frob = semisimplePart (R.rho frob) := by
  change R.rho frob * (unipotentPart (R.rho frob)) ^ (-(Multiplicative.toAdd (deg frob))) = _
  rw [hfrob, toAdd_ofAdd, zpow_neg_one, unipotentPart, mul_inv_rev, inv_inv, ← mul_assoc,
    mul_inv_cancel, one_mul]
/-- `ρ^{ss}(frob)` is semisimple. -/
theorem WDRep.frobSemisimplify_isSemisimple_frob [PerfectField K] [FiniteDimensional K V]
    (R : WDRep K ν V) (deg : W →* Multiplicative ℤ) (frob : W)
    (hfrob : deg frob = Multiplicative.ofAdd 1)
    (hcomm : ∀ w : W, Commute (R.rho w) (unipotentPart (R.rho frob))) :
    Module.End.IsSemisimple
      (((R.frobSemisimplify deg frob hcomm).rho frob : V ≃ₗ[K] V) : Module.End K V) :=
  (R.frobSemisimplify_rho_frob deg frob hfrob hcomm) ▸ semisimplePart_isSemisimple (R.rho frob)
end FrobeniusSemisimplification

/-! ### 6. Deligne's Canonical Monodromy Weight Filtration (`Weil II` §1.6.1) -/

section MonodromyWeightFiltration
variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

/-- Deligne's canonical monodromy weight filtration `M_k` (`k : ℤ`) of `N : Module.End K V`:
`M_k = ⨆_{a, b ∈ ℕ, a ≤ k + b + 1} (ker N^a ⊓ range N^b)`. -/
@[expose] def monodromyFiltration (N : Module.End K V) (k : ℤ) : Submodule K V :=
  ⨆ (a : ℕ) (b : ℕ) (_ : (a : ℤ) ≤ k + (b : ℤ) + 1),
    LinearMap.ker (N ^ a) ⊓ LinearMap.range (N ^ b)
/-- Monotonicity: `M_k` is increasing in `k : ℤ`. -/
theorem monodromyFiltration_mono (N : Module.End K V) {k₁ k₂ : ℤ} (h : k₁ ≤ k₂) :
    monodromyFiltration N k₁ ≤ monodromyFiltration N k₂ :=
  iSup₂_le fun a b => iSup_le fun _ => le_iSup₂_of_le a b (le_iSup_of_le (by omega) le_rfl)
/-- Exhaustiveness: if `N ^ n = 0`, then `M_k = ⊤` for all `k ≥ n - 1`. -/
theorem monodromyFiltration_eq_top (N : Module.End K V) {n : ℕ} (hn : N ^ n = 0)
    {k : ℤ} (hk : (n : ℤ) - 1 ≤ k) : monodromyFiltration N k = ⊤ :=
  eq_top_iff.mpr (le_trans (by simp [hn, Module.End.one_eq_id])
    (le_iSup₂_of_le n 0 (le_iSup_of_le (by omega) le_rfl)))
/-- Separatedness: if `N ^ n = 0`, then `M_k = ⊥` for all `k ≤ -n`. -/
theorem monodromyFiltration_eq_bot (N : Module.End K V) {n : ℕ} (hn : N ^ n = 0)
    {k : ℤ} (hk : k ≤ -(n : ℤ)) : monodromyFiltration N k = ⊥ := by
  rw [eq_bot_iff]; refine iSup₂_le fun a b => iSup_le fun _ => ?_
  by_cases hbn : n ≤ b
  · rw [show N ^ b = 0 by rw [← Nat.add_sub_of_le hbn, pow_add, hn, zero_mul]]; simp
  · rw [show a = 0 by omega]; simp [Module.End.one_eq_id]
/-- Degree shift: `N(M_k) ≤ M_{k - 2}` for every `k : ℤ`. -/
theorem monodromyFiltration_map_le (N : Module.End K V) (k : ℤ) :
    (monodromyFiltration N k).map N ≤ monodromyFiltration N (k - 2) := by
  simp only [monodromyFiltration, Submodule.map_iSup]
  refine iSup_le fun a => iSup_le fun b => iSup_le fun _ => ?_
  cases a with
  | zero => simp [Module.End.one_eq_id]
  | succ a' =>
    refine le_trans ?_ (le_iSup₂_of_le a' (b + 1) (le_iSup_of_le (by omega) le_rfl))
    rintro _ ⟨_, ⟨hxk, ⟨z, rfl⟩⟩, rfl⟩; refine ⟨?_, ⟨z, by rw [pow_succ']; rfl⟩⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker] at hxk ⊢
    rw [show (N ^ a') (N ((N ^ b) z)) = (N ^ (a' + 1)) ((N ^ b) z) by rw [pow_succ]; rfl, hxk]
/-- Iterated degree shift for any filtration shifted by `-2` under `N`. -/
theorem map_pow_le_of_map_le (N : Module.End K V) (F : ℤ → Submodule K V)
    (hshift : ∀ j : ℤ, (F j).map N ≤ F (j - 2)) (j : ℤ) (m : ℕ) :
    (F j).map (N ^ m) ≤ F (j - 2 * (m : ℤ)) := by
  induction m with
  | zero => simp [Module.End.one_eq_id]
  | succ m ih =>
    rw [pow_succ', Module.End.mul_eq_comp, Submodule.map_comp]
    refine le_trans (Submodule.map_mono ih) ?_
    simpa only [show j - 2 * (m : ℤ) - 2 = j - 2 * ((m + 1 : ℕ) : ℤ) by push_cast; ring]
      using hshift (j - 2 * (m : ℤ))
/-- Iterated degree shift: `N^m(M_k) ≤ M_{k - 2m}`. -/
theorem monodromyFiltration_map_pow_le (N : Module.End K V) (k : ℤ) (m : ℕ) :
    (monodromyFiltration N k).map (N ^ m) ≤ monodromyFiltration N (k - 2 * (m : ℤ)) :=
  map_pow_le_of_map_le N (monodromyFiltration N) (monodromyFiltration_map_le N) k m
/-- `ρ(w)` preserves `M_k` for every `w : W` and `k : ℤ`. -/
theorem WDRep.monodromyFiltration_map_rho {W : Type*} [Group W] {ν : W →* Kˣ}
    (R : WDRep K ν V) (w : W) (k : ℤ) :
    (monodromyFiltration R.monodromy k).map (R.rho w : Module.End K V) =
      monodromyFiltration R.monodromy k := by
  simp only [monodromyFiltration, Submodule.map_iSup]
  refine iSup_congr fun a => iSup_congr fun b => iSup_congr fun _ => ?_
  rw [Submodule.map_inf _ (R.rho w).injective, R.ker_monodromy_pow_map_rho,
    R.range_monodromy_pow_map_rho]
/-- Master lifting lemma: whenever `j ≤ -k`, `M_j ≤ N^k (M_{j + 2k})`. -/
theorem monodromyFiltration_le_map_pow (N : Module.End K V) {j : ℤ} {k : ℕ} (hj : j ≤ -(k : ℤ)) :
    monodromyFiltration N j ≤ (monodromyFiltration N (j + 2 * (k : ℤ))).map (N ^ k) := by
  refine iSup₂_le fun a b => iSup_le fun _ => ?_
  cases a with
  | zero => simp [Module.End.one_eq_id]
  | succ a' =>
    let b' := b - k; have hb : b = k + b' := by omega
    rintro _ ⟨hyk, ⟨z, rfl⟩⟩; refine ⟨(N ^ b') z, ?_, by rw [hb, pow_add]; rfl⟩
    refine Submodule.mem_iSup_of_mem (a' + 1 + k) <|
      Submodule.mem_iSup_of_mem b' <| Submodule.mem_iSup_of_mem (by omega) ⟨?_, ⟨z, rfl⟩⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker] at hyk ⊢
    have hmul : N ^ (a' + 1 + k) * N ^ b' = N ^ (a' + 1) * N ^ (k + b') := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    rw [show (N ^ (a' + 1 + k)) ((N ^ b') z) = (N ^ (a' + 1)) ((N ^ (k + b')) z) from
      LinearMap.congr_fun hmul z, ← hb, hyk]
/-- The `k`-th graded piece `gr_k^F(V) := F k ⧸ (F (k - 1)).comap (F k).subtype`. -/
abbrev gradedPiece (F : ℤ → Submodule K V) (k : ℤ) : Type _ :=
  (F k) ⧸ (F (k - 1)).comap (F k).subtype
/-- Linear map `gr_k^F(V) →ₗ[K] gr_{-k}^F(V)` induced by `N^k` (`k : ℕ`). -/
@[expose] def gradedPowMap (N : Module.End K V) (F : ℤ → Submodule K V)
    (hshift : ∀ j : ℤ, (F j).map N ≤ F (j - 2)) (k : ℕ) :
    gradedPiece F k →ₗ[K] gradedPiece F (-k) := by
  have h1 : ∀ x : F k, (N ^ k) x.1 ∈ F (-k) := fun x => by
    have hle := map_pow_le_of_map_le N F hshift k k
    rw [show (k : ℤ) - 2 * (k : ℤ) = -(k : ℤ) by ring] at hle; exact hle ⟨x.1, x.2, rfl⟩
  let f : F k →ₗ[K] F (-k) := ⟨⟨fun x => ⟨(N ^ k) x.1, h1 x⟩, fun _ _ =>
    Subtype.ext (map_add _ _ _)⟩, fun _ _ => Subtype.ext (map_smul _ _ _)⟩
  refine Submodule.mapQ ((F ((k : ℤ) - 1)).comap (F k).subtype)
    ((F (-(k : ℤ) - 1)).comap (F (-k)).subtype) f fun ⟨x, _⟩ hx' => ?_
  change (N ^ k) x ∈ F (-(k : ℤ) - 1); have hle := map_pow_le_of_map_le N F hshift ((k : ℤ) - 1) k
  rw [show (k : ℤ) - 1 - 2 * (k : ℤ) = -(k : ℤ) - 1 by ring] at hle; exact hle ⟨x, hx', rfl⟩
/-- Deligne's Hard Lefschetz Theorem: `N^k : gr_k^M(V) → gr_{-k}^M(V)` is bijective. -/
theorem monodromyFiltration_gradedPowMap_bijective (N : Module.End K V) (k : ℕ) :
    Function.Bijective (gradedPowMap N (monodromyFiltration N)
      (monodromyFiltration_map_le N) k) := by
  refine ⟨?_, fun q => Submodule.Quotient.induction_on _ q fun y => ?_⟩
  · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro q hq
    induction q using Submodule.Quotient.induction_on with | H x =>
    have hmem : (N ^ k) x.1 ∈ monodromyFiltration N (-(k : ℤ) - 1) := by
      simpa [gradedPowMap, Submodule.Quotient.mk_eq_zero] using LinearMap.mem_ker.mp hq
    have hlift := monodromyFiltration_le_map_pow N (j := -(k : ℤ) - 1) (k := k) (by omega) hmem
    rw [show -(k : ℤ) - 1 + 2 * (k : ℤ) = (k : ℤ) - 1 by ring] at hlift
    rcases hlift with ⟨u, hu, hux⟩
    have hsubM : x.1 - u ∈ monodromyFiltration N ((k : ℤ) - 1) :=
      Submodule.mem_iSup_of_mem k <| Submodule.mem_iSup_of_mem 0 <| Submodule.mem_iSup_of_mem
        (by omega) ⟨by rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, hux, sub_self],
          by simp [Module.End.one_eq_id]⟩
    rw [Submodule.Quotient.mk_eq_zero]; change x.1 ∈ monodromyFiltration N ((k : ℤ) - 1)
    simpa only [sub_add_cancel] using Submodule.add_mem _ hsubM hu
  · have hlift := monodromyFiltration_le_map_pow N (j := -(k : ℤ)) (k := k) (le_refl _) y.2
    rw [show -(k : ℤ) + 2 * (k : ℤ) = (k : ℤ) by ring] at hlift
    rcases hlift with ⟨x, hx, hxy⟩
    exact ⟨Submodule.Quotient.mk ⟨x, hx⟩, congr_arg Submodule.Quotient.mk (Subtype.ext hxy)⟩
/-- Deligne's canonical Hard Lefschetz equivalence `gr_k^M(V) ≃ₗ[K] gr_{-k}^M(V)`. -/
@[expose] def monodromyFiltrationGrEquiv (N : Module.End K V) (k : ℕ) :
    gradedPiece (monodromyFiltration N) k ≃ₗ[K] gradedPiece (monodromyFiltration N) (-k) :=
  LinearEquiv.ofBijective _ (monodromyFiltration_gradedPowMap_bijective N k)

/-- Axiom specification for Deligne's monodromy weight filtration (Deligne, *Weil II*, 1.6.1). -/
structure IsMonodromyWeightFiltration (N : Module.End K V) (F : ℤ → Submodule K V) : Prop where
  /-- The filtration is increasing. -/
  mono : ∀ ⦃k₁ k₂ : ℤ⦄, k₁ ≤ k₂ → F k₁ ≤ F k₂
  /-- The filtration is separated and exhaustive. -/
  bounded : ∃ r : ℕ, F (-(r : ℤ) - 1) = ⊥ ∧ F (r : ℤ) = ⊤
  /-- `N` shifts filtration degree by `-2`. -/
  map_le : ∀ k : ℤ, (F k).map N ≤ F (k - 2)
  /-- `N^k : gr_k^F(V) → gr_{-k}^F(V)` is bijective for every `k : ℕ`. -/
  graded_bijective : ∀ k : ℕ, Function.Bijective (gradedPowMap N F map_le k)
/-- Existence of Deligne's monodromy weight filtration for every nilpotent `N`. -/
theorem isMonodromyWeightFiltration_monodromyFiltration (N : Module.End K V)
    (hN : IsNilpotent N) : IsMonodromyWeightFiltration N (monodromyFiltration N) where
  mono _ _ h := monodromyFiltration_mono N h
  bounded := let ⟨n, hn⟩ := hN; ⟨n, monodromyFiltration_eq_bot N hn (by omega),
    monodromyFiltration_eq_top N hn (by omega)⟩
  map_le := monodromyFiltration_map_le N
  graded_bijective := monodromyFiltration_gradedPowMap_bijective N
private theorem isMonodromyWeightFiltration_endpoints
    {N : Module.End K V} {F : ℤ → Submodule K V} (hF : IsMonodromyWeightFiltration N F)
    {r : ℕ} (hbot : F (-(r : ℤ) - 1) = ⊥) (htop : F (r : ℤ) = ⊤) :
    F (-(r : ℤ)) = LinearMap.range (N ^ r) ∧ F ((r : ℤ) - 1) = LinearMap.ker (N ^ r) := by
  constructor
  · refine le_antisymm (fun y hy => ?_) ?_
    · obtain ⟨q, hq⟩ := (hF.graded_bijective r).2 (Submodule.Quotient.mk ⟨y, hy⟩)
      induction q using Submodule.Quotient.induction_on with | H x =>
      have hq' : (Submodule.Quotient.mk ⟨(N ^ r) x.1, _⟩ : gradedPiece F (-r)) =
          Submodule.Quotient.mk ⟨y, hy⟩ := hq
      rw [Submodule.Quotient.eq] at hq'
      have hdiff : (N ^ r) x.1 - y ∈ F (-(r : ℤ) - 1) := hq'
      rw [hbot, Submodule.mem_bot, sub_eq_zero] at hdiff; exact ⟨x.1, hdiff⟩
    · have hle := map_pow_le_of_map_le N F hF.map_le r r
      rwa [htop, Submodule.map_top, show (r : ℤ) - 2 * (r : ℤ) = -(r : ℤ) by ring] at hle
  · refine le_antisymm (fun x hx => ?_) (fun x hx => ?_)
    · have hle := map_pow_le_of_map_le N F hF.map_le ((r : ℤ) - 1) r
      rw [show (r : ℤ) - 1 - 2 * (r : ℤ) = -(r : ℤ) - 1 by ring, hbot] at hle
      exact LinearMap.mem_ker.mpr ((Submodule.mem_bot K).mp (hle ⟨x, hx, rfl⟩))
    · have h0 : gradedPowMap N F hF.map_le r (Submodule.Quotient.mk ⟨x, htop ▸ trivial⟩) = 0 := by
        change Submodule.Quotient.mk (⟨(N ^ r) x, _⟩ : F (-(r : ℤ))) = 0
        rw [Submodule.Quotient.mk_eq_zero]; change (N ^ r) x ∈ F (-(r : ℤ) - 1)
        rw [LinearMap.mem_ker.mp hx]; exact Submodule.zero_mem _
      have hker : (Submodule.Quotient.mk ⟨x, htop ▸ trivial⟩ : gradedPiece F r) = 0 :=
        (hF.graded_bijective r).1 (h0.trans (map_zero _).symm)
      rw [Submodule.Quotient.mk_eq_zero] at hker; exact hker
private theorem isMonodromyWeightFiltration_unique_aux {K : Type*} [Field K] :
    ∀ (r : ℕ) {V : Type*} [AddCommGroup V] [Module K V]
      (N : Module.End K V) {F₁ F₂ : ℤ → Submodule K V},
      IsMonodromyWeightFiltration N F₁ → IsMonodromyWeightFiltration N F₂ →
      F₁ (-(r : ℤ) - 1) = ⊥ → F₁ (r : ℤ) = ⊤ →
      F₂ (-(r : ℤ) - 1) = ⊥ → F₂ (r : ℤ) = ⊤ → F₁ = F₂ := by
  intro r; induction r with
  | zero =>
    intro V _ _ N F₁ F₂ hF₁ hF₂ hb₁ ht₁ hb₂ ht₂; funext k
    rcases le_or_gt 0 k with hk | hk
    · exact (eq_top_iff.mpr (ht₁ ▸ hF₁.mono hk)).trans (eq_top_iff.mpr (ht₂ ▸ hF₂.mono hk)).symm
    · exact (eq_bot_iff.mpr (hb₁ ▸ hF₁.mono (by omega))).trans
        (eq_bot_iff.mpr (hb₂ ▸ hF₂.mono (by omega))).symm
  | succ r ih =>
    intro V _ _ N F₁ F₂ hF₁ hF₂ hb₁ ht₁ hb₂ ht₂
    have ⟨hlow₁, hhi₁⟩ := isMonodromyWeightFiltration_endpoints hF₁ hb₁ ht₁
    have ⟨hlow₂, hhi₂⟩ := isMonodromyWeightFiltration_endpoints hF₂ hb₂ ht₂
    let A := LinearMap.ker (N ^ (r + 1)); let B := LinearMap.range (N ^ (r + 1))
    let B' : Submodule K A := B.comap A.subtype; let V' := A ⧸ B'
    have hhi1' : F₁ (r : ℤ) = A := by
      simpa only [show ((r + 1 : ℕ) : ℤ) - 1 = (r : ℤ) by push_cast; ring] using hhi₁
    have hhi2' : F₂ (r : ℤ) = A := by
      simpa only [show ((r + 1 : ℕ) : ℤ) - 1 = (r : ℤ) by push_cast; ring] using hhi₂
    let NA : Module.End K A := ⟨⟨fun x => ⟨N x.1, hhi1'.le (hF₁.mono (by omega)
      (hF₁.map_le (r : ℤ) ⟨x.1, hhi1'.ge x.2, rfl⟩))⟩, fun _ _ => Subtype.ext (map_add _ _ _)⟩,
      fun _ _ => Subtype.ext (map_smul _ _ _)⟩
    have hNB : ∀ x ∈ B', NA x ∈ B' := fun x ⟨z, hz⟩ => ⟨N z, by
      change (N ^ (r + 1)) (N z) = N x.1
      have hc : (N ^ (r + 1)) (N z) = N ((N ^ (r + 1)) z) :=
        LinearMap.congr_fun ((Commute.pow_left (Commute.refl N) (r + 1)).eq) z
      rw [hc, hz]; rfl⟩
    let N' : Module.End K V' := Submodule.mapQ B' B' NA hNB
    have hN'pow : ∀ (m : ℕ) (x : A), (N' ^ m) (Submodule.Quotient.mk x) =
        Submodule.Quotient.mk ((NA ^ m) x) := fun m => by
      induction m with | zero => intro _; rfl | succ m ihm =>
        intro x; rw [pow_succ, pow_succ]; exact ihm (NA x)
    have hNApow : ∀ (m : ℕ) (x : A), ((NA ^ m) x).1 = (N ^ m) x.1 := fun m => by
      induction m with | zero => intro _; rfl | succ m ihm =>
        intro x; rw [pow_succ, pow_succ]; exact ihm (NA x)
    let indF : (ℤ → Submodule K V) → ℤ → Submodule K V' :=
      fun F k => ((F k).comap A.subtype).map B'.mkQ
    have hind_wf : ∀ (F : ℤ → Submodule K V), IsMonodromyWeightFiltration N F →
        F (-((r + 1 : ℕ) : ℤ)) = B → F (r : ℤ) = A → IsMonodromyWeightFiltration N' (indF F) ∧
        indF F (-(r : ℤ) - 1) = ⊥ ∧ indF F (r : ℤ) = ⊤ := fun F hF hFlow hFhi => by
      have hbot' : indF F (-(r : ℤ) - 1) = ⊥ := by
        rw [show -(r : ℤ) - 1 = -((r + 1 : ℕ) : ℤ) by push_cast; ring, eq_bot_iff]
        rintro _ ⟨x, hx, rfl⟩; rw [Submodule.mem_bot]
        exact (Submodule.Quotient.mk_eq_zero B').mpr (hFlow.le hx)
      have htop' : indF F (r : ℤ) = ⊤ := eq_top_iff.mpr fun q _ =>
        Submodule.Quotient.induction_on _ q fun x => ⟨x, hFhi.ge x.2, rfl⟩
      have hmono' : ∀ ⦃k₁ k₂ : ℤ⦄, k₁ ≤ k₂ → indF F k₁ ≤ indF F k₂ :=
        fun _ _ h => Submodule.map_mono (Submodule.comap_mono (hF.mono h))
      have hmap' : ∀ k : ℤ, (indF F k).map N' ≤ indF F (k - 2) := fun k _ ⟨q, hq, h⟩ => by
        rcases hq with ⟨x, hx, rfl⟩; exact h ▸ ⟨NA x, hF.map_le k ⟨x.1, hx, rfl⟩, rfl⟩
      have hmem_ind : ∀ (k : ℤ) (x : A), -((r + 1 : ℕ) : ℤ) ≤ k →
          (Submodule.Quotient.mk x ∈ indF F k ↔ x.1 ∈ F k) := fun k x hk =>
        ⟨fun ⟨y, hy, hxy⟩ => sub_sub_cancel y.1 x.1 ▸ Submodule.sub_mem (F k) hy
          ((le_trans hFlow.ge (hF.mono hk)) ((Submodule.Quotient.eq B').mp hxy)),
         fun hx => ⟨x, hx, rfl⟩⟩
      have hbij' : ∀ k : ℕ, Function.Bijective (gradedPowMap N' (indF F) hmap' k) := fun k => by
        by_cases hkr : r < k
        · have : Subsingleton (gradedPiece (indF F) k) := ⟨fun a b =>
            Submodule.Quotient.induction_on _ a fun a =>
              Submodule.Quotient.induction_on _ b fun b => by
                have htop1 : indF F ((k : ℤ) - 1) = ⊤ := eq_top_iff.mpr (htop' ▸ hmono' (by omega))
                rw [Submodule.Quotient.eq]; change a.1 - b.1 ∈ indF F ((k : ℤ) - 1)
                rw [htop1]; trivial⟩
          have : Subsingleton (gradedPiece (indF F) (-k)) := ⟨fun a b =>
            Submodule.Quotient.induction_on _ a fun a =>
              Submodule.Quotient.induction_on _ b fun b => by
                have hbot1 : indF F (-(k : ℤ)) = ⊥ := eq_bot_iff.mpr (hbot' ▸ hmono' (by omega))
                exact congr_arg Submodule.Quotient.mk (Subtype.ext
                  (((Submodule.mem_bot K).mp (hbot1 ▸ a.2)).trans
                    ((Submodule.mem_bot K).mp (hbot1 ▸ b.2)).symm))⟩
          exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩
        · constructor
          · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro q hq
            induction q using Submodule.Quotient.induction_on with | H qx =>
            rcases qx with ⟨qx, hqx⟩
            induction qx using Submodule.Quotient.induction_on with | H x =>
            have hxFk : x.1 ∈ F k := (hmem_ind k x (by omega)).mp hqx
            have hmem1 : (N' ^ k) (Submodule.Quotient.mk x) ∈ indF F (-(k : ℤ) - 1) := by
              simpa [gradedPowMap, Submodule.Quotient.mk_eq_zero] using LinearMap.mem_ker.mp hq
            rw [hN'pow, hmem_ind (-(k : ℤ) - 1) ((NA ^ k) x) (by omega), hNApow] at hmem1
            have h0 : gradedPowMap N F hF.map_le k (Submodule.Quotient.mk ⟨x.1, hxFk⟩) = 0 := by
              change Submodule.Quotient.mk (⟨(N ^ k) x.1, _⟩ : F (-(k : ℤ))) = 0
              rw [Submodule.Quotient.mk_eq_zero]; exact hmem1
            have hker : (Submodule.Quotient.mk ⟨x.1, hxFk⟩ : gradedPiece F k) = 0 :=
              (hF.graded_bijective k).1 (h0.trans (map_zero _).symm)
            rw [Submodule.Quotient.mk_eq_zero] at hker; rw [Submodule.Quotient.mk_eq_zero]
            exact (hmem_ind ((k : ℤ) - 1) x (by omega)).mpr hker
          · intro q; induction q using Submodule.Quotient.induction_on with | H qy =>
            rcases qy with ⟨qy, hqy⟩
            induction qy using Submodule.Quotient.induction_on with | H y =>
            have hyFk : y.1 ∈ F (-(k : ℤ)) := (hmem_ind (-(k : ℤ)) y (by omega)).mp hqy
            obtain ⟨qx, hqx⟩ := (hF.graded_bijective k).2 (Submodule.Quotient.mk ⟨y.1, hyFk⟩)
            induction qx using Submodule.Quotient.induction_on with | H x =>
            let xA : A := ⟨x.1, hFhi.le (hF.mono (by omega : (k : ℤ) ≤ r) x.2)⟩
            refine ⟨Submodule.Quotient.mk ⟨Submodule.Quotient.mk xA,
              (hmem_ind k xA (by omega)).mpr x.2⟩, (Submodule.Quotient.eq _).mpr ?_⟩
            change (N' ^ k) (Submodule.Quotient.mk xA) - Submodule.Quotient.mk y ∈
              indF F (-(k : ℤ) - 1)
            rw [hN'pow, ← Submodule.Quotient.mk_sub,
              hmem_ind (-(k : ℤ) - 1) ((NA ^ k) xA - y) (by omega)]
            change ((NA ^ k) xA).1 - y.1 ∈ F (-(k : ℤ) - 1); rw [hNApow]
            have hqx' : (Submodule.Quotient.mk ⟨(N ^ k) x.1, _⟩ : gradedPiece F (-k)) =
                Submodule.Quotient.mk ⟨y.1, hyFk⟩ := hqx
            rw [Submodule.Quotient.eq] at hqx'; exact hqx'
      exact ⟨⟨hmono', ⟨r, hbot', htop'⟩, hmap', hbij'⟩, hbot', htop'⟩
    have ⟨h1_wf, h1_bot, h1_top⟩ := hind_wf F₁ hF₁ hlow₁ hhi1'
    have ⟨h2_wf, h2_bot, h2_top⟩ := hind_wf F₂ hF₂ hlow₂ hhi2'
    have hind_eq : indF F₁ = indF F₂ := ih N' h1_wf h2_wf h1_bot h1_top h2_bot h2_top
    have hstep : ∀ {G₁ G₂ : ℤ → Submodule K V} {k : ℤ}, indF G₁ = indF G₂ → G₁ k ≤ A → B ≤ G₂ k →
        G₁ k ≤ G₂ k := fun {G₁ G₂} {k} heq hGA hBG v hv => by
      rcases (heq ▸ ⟨⟨v, hGA hv⟩, hv, rfl⟩ : Submodule.Quotient.mk (⟨v, hGA hv⟩ : A) ∈ indF G₂ k)
        with ⟨y, hy, hxy⟩
      exact sub_sub_cancel y.1 v ▸ Submodule.sub_mem (G₂ k) hy
        (hBG ((Submodule.Quotient.eq B').mp hxy))
    funext k
    by_cases hhi : (r : ℤ) + 1 ≤ k
    · exact (eq_top_iff.mpr (ht₁ ▸ hF₁.mono (by push_cast; omega))).trans
        (eq_top_iff.mpr (ht₂ ▸ hF₂.mono (by push_cast; omega))).symm
    · by_cases hlo : k ≤ -((r + 1 : ℕ) : ℤ) - 1
      · exact (eq_bot_iff.mpr (hb₁ ▸ hF₁.mono hlo)).trans
          (eq_bot_iff.mpr (hb₂ ▸ hF₂.mono hlo)).symm
      · exact le_antisymm
          (hstep hind_eq (hhi1' ▸ hF₁.mono (by omega)) (le_trans hlow₂.ge (hF₂.mono (by omega))))
          (hstep hind_eq.symm (hhi2' ▸ hF₂.mono (by omega))
            (le_trans hlow₁.ge (hF₁.mono (by omega))))

/-- **Uniqueness of Deligne's monodromy weight filtration** (Deligne, *Weil II*, Prop. 1.6.1). -/
theorem isMonodromyWeightFiltration_unique (N : Module.End K V) (hN : IsNilpotent N)
    {F : ℤ → Submodule K V} (hF : IsMonodromyWeightFiltration N F) :
    F = monodromyFiltration N := by
  have hM := isMonodromyWeightFiltration_monodromyFiltration N hN
  obtain ⟨r₁, hb₁, ht₁⟩ := hF.bounded; obtain ⟨r₂, hb₂, ht₂⟩ := hM.bounded
  exact isMonodromyWeightFiltration_unique_aux (max r₁ r₂) N hF hM
    (eq_bot_iff.mpr (hb₁ ▸ hF.mono (by omega))) (eq_top_iff.mpr (ht₁ ▸ hF.mono (by omega)))
    (eq_bot_iff.mpr (hb₂ ▸ hM.mono (by omega))) (eq_top_iff.mpr (ht₂ ▸ hM.mono (by omega)))
end MonodromyWeightFiltration

/-! ### 7. Special Representations `Sp(n)`, Concrete Realizations, and Counterexamples -/

section SpecialAndExamples
variable {K : Type*} [Field K] {W : Type*} [Group W] {ν : W →* Kˣ}
/-- Single-Jordan-block monodromy operator on `Fin n → K`: `N(e_i) = e_{i+1}`, `N(e_{n-1}) = 0`. -/
@[expose] def specialMonodromy (K : Type*) [Field K] (n : ℕ+) : Module.End K (Fin n → K) :=
  ⟨⟨fun v i => if _ : (i : ℕ) = 0 then 0 else v ⟨(i : ℕ) - 1, by omega⟩,
    fun _ _ => by ext i; dsimp; split_ifs <;> simp⟩,
    fun _ _ => by ext i; dsimp; split_ifs <;> simp⟩
@[simp] theorem specialMonodromy_apply (n : ℕ+) (v : Fin n → K) (i : Fin n) :
    specialMonodromy K n v i = if _ : (i : ℕ) = 0 then 0 else v ⟨(i : ℕ) - 1, by omega⟩ := rfl
/-- Explicit formula for powers of `specialMonodromy K n`. -/
theorem specialMonodromy_pow_apply (n : ℕ+) (k : ℕ) (v : Fin n → K) (i : Fin n) :
    ((specialMonodromy K n ^ k) v) i =
      if _ : k ≤ (i : ℕ) then v ⟨(i : ℕ) - k, by omega⟩ else 0 := by
  induction k generalizing v i with | zero => simp | succ k ih =>
    rw [pow_succ']; change (if _ : (i : ℕ) = 0 then 0 else
      ((specialMonodromy K n ^ k) v) ⟨(i : ℕ) - 1, by omega⟩) = _
    split_ifs with hi0 hki
    · omega
    · rfl
    · rw [ih]; split_ifs with hk1
      · exact congr_arg v (Fin.ext (by dsimp; omega))
      · dsimp at hk1; omega
    · rw [ih]; split_ifs with hk1; · dsimp at hk1; omega
      · rfl
/-- `(specialMonodromy K n) ^ n = 0`. -/
theorem specialMonodromy_pow_eq_zero (n : ℕ+) : (specialMonodromy K n) ^ (n : ℕ) = 0 :=
  LinearMap.ext fun v => funext fun i => by
    rw [specialMonodromy_pow_apply]; simp [Nat.not_le.mpr i.isLt]
/-- The Steinberg (special) Weil–Deligne representation `Sp(n)` (`n : ℕ+`) on `Fin n → K`, with
`ρ(w)(e_i) = ν(w)^i • e_i` and single Jordan block `N(e_i) = e_{i+1}`. -/
@[expose] def specialRep (K : Type*) [Field K] {W : Type*} [Group W] (ν : W →* Kˣ) (n : ℕ+) :
    WDRep K ν (Fin n → K) where
  rho := ⟨⟨fun w => ⟨⟨⟨fun v i => ((ν w : K) ^ (i : ℕ)) * v i,
      fun _ _ => by ext i; dsimp; ring⟩, fun _ _ => by ext i; dsimp; ring⟩,
      fun v i => (((ν w)⁻¹ : Kˣ) : K) ^ (i : ℕ) * v i,
      fun v => by ext i; dsimp; rw [Units.val_inv_eq_inv_val, inv_pow, ← mul_assoc,
        inv_mul_cancel₀ (pow_ne_zero _ (ν w).ne_zero), one_mul],
      fun v => by ext i; dsimp; rw [Units.val_inv_eq_inv_val, inv_pow, ← mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero _ (ν w).ne_zero), one_mul]⟩,
      LinearEquiv.ext fun _ => funext fun _ => by simp⟩,
      fun w₁ w₂ => LinearEquiv.ext fun v => funext fun i => by
        change ((ν (w₁ * w₂) : K) ^ (i : ℕ)) * v i =
          ((ν w₁ : K) ^ (i : ℕ)) * (((ν w₂ : K) ^ (i : ℕ)) * v i)
        rw [map_mul, Units.val_mul, mul_pow, mul_assoc]⟩
  monodromy := specialMonodromy K n
  comm_monodromy := fun w => LinearMap.ext fun v => funext fun i => by
    change ((ν w : K) ^ (i : ℕ)) * (specialMonodromy K n v i) =
      (ν w : K) * (specialMonodromy K n (fun j => ((ν w : K) ^ (j : ℕ)) * v j) i)
    simp only [specialMonodromy_apply]; split_ifs with hi0
    · ring
    · rw [show (ν w : K) ^ (i : ℕ) = (ν w : K) * (ν w : K) ^ ((i : ℕ) - 1) by
        rw [← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hi0)]]; ring
  nilpotent_monodromy := ⟨n, specialMonodromy_pow_eq_zero n⟩
@[simp] theorem specialRep_rho_apply (n : ℕ+) (w : W) (v : Fin n → K) (i : Fin n) :
    (specialRep K ν n).rho w v i = ((ν w : K) ^ (i : ℕ)) * v i := rfl
@[simp] theorem specialRep_monodromy (n : ℕ+) :
    (specialRep K ν n).monodromy = specialMonodromy K n := rfl
/-- Canonical dual isomorphism `Sp(n)* ≃ Sp(n)(-(n - 1))` for every `n : ℕ+`. -/
@[expose] def specialRepDualIso (n : ℕ+) :
    WDIso (specialRep K ν n).dual ((specialRep K ν n).tateTwist (-((n : ℤ) - 1))) where
  toLinearEquiv :=
    ⟨⟨⟨fun φ i => (-1 : K) ^ (i : ℕ) * φ (Pi.single i.rev 1), fun _ _ => by ext i; dsimp; ring⟩,
      fun _ _ => by ext i; dsimp; ring⟩,
      fun v => ⟨⟨fun u => ∑ j : Fin n, (-1 : K) ^ (j.rev : ℕ) * v j.rev * u j,
        fun _ _ => by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]⟩,
        fun _ _ => by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
                      exact Finset.sum_congr rfl fun _ _ => by ring⟩,
      fun φ => by
        ext j; change ∑ k : Fin n, (-1 : K) ^ (k.rev : ℕ) *
          ((-1 : K) ^ (k.rev : ℕ) * φ (Pi.single k.rev.rev (1 : K))) *
            (Pi.single j (1 : K) : Fin n → K) k = φ (Pi.single j 1)
        rw [Finset.sum_eq_single j]
        · rw [Fin.rev_rev, Pi.single_eq_same, mul_one, ← mul_assoc, ← mul_pow,
            show (-1 : K) * (-1) = 1 by ring, one_pow, one_mul]
        · intro _ _ hne; simp [Pi.single_eq_of_ne hne]
        · intro h; exact absurd (Finset.mem_univ _) h,
      fun v => by
        ext i; change (-1 : K) ^ (i : ℕ) * ∑ j : Fin n, (-1 : K) ^ (j.rev : ℕ) * v j.rev *
          (Pi.single i.rev (1 : K) : Fin n → K) j = v i
        rw [Finset.sum_eq_single i.rev]
        · rw [Fin.rev_rev, Pi.single_eq_same, mul_one, ← mul_assoc, ← mul_pow,
            show (-1 : K) * (-1) = 1 by ring, one_pow, one_mul]
        · intro _ _ hne; simp [Pi.single_eq_of_ne hne]
        · intro h; exact absurd (Finset.mem_univ _) h⟩
  map_rho := fun w φ => by
    ext i; dsimp
    have hsp : (specialRep K ν n).rho w⁻¹ (Pi.single i.rev 1) =
        ((ν w : K) ^ (-((n : ℤ) - 1) + (i : ℤ))) • Pi.single i.rev 1 := by
      ext j; simp only [specialRep_rho_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      split_ifs with hj
      · subst hj; rw [map_inv, Units.val_inv_eq_inv_val, inv_pow, ← zpow_natCast, ← zpow_neg,
          mul_one, mul_one]; congr 1
        rw [Fin.val_rev, Nat.cast_sub (Nat.succ_le_of_lt i.isLt)]; push_cast; ring
      · simp
    rw [hsp, map_smul, smul_eq_mul, WDRep.tateTwist_rho_apply, Pi.smul_apply, smul_eq_mul,
      specialRep_rho_apply, ← zpow_natCast (ν w : K) (i : ℕ), zpow_add₀ (ν w).ne_zero]; ring
  map_monodromy := fun φ => by
    ext i; change (-1 : K) ^ (i : ℕ) * (-φ (specialMonodromy K n (Pi.single i.rev 1))) =
      specialMonodromy K n (fun j => (-1 : K) ^ (j : ℕ) * φ (Pi.single j.rev 1)) i
    simp only [specialMonodromy_apply]; split_ifs with hi0
    · have h0 : specialMonodromy K n (Pi.single i.rev (1 : K)) = 0 := funext fun j => by
        rw [specialMonodromy_apply]; split_ifs with hj0; · rfl
        · exact Pi.single_eq_of_ne (fun h => by
            have := congr_arg Fin.val h; rw [Fin.val_rev] at this; dsimp at this
            have := j.isLt; omega) 1
      rw [h0, map_zero, neg_zero, mul_zero]
    · have hstep : specialMonodromy K n (Pi.single i.rev (1 : K)) =
          Pi.single (Fin.rev ⟨(i : ℕ) - 1, by have := i.isLt; omega⟩) 1 := funext fun j => by
        rw [specialMonodromy_apply]; split_ifs with hj0
        · symm; exact Pi.single_eq_of_ne (fun h => by
            have := congr_arg Fin.val h; rw [Fin.val_rev] at this; dsimp at this
            have := i.isLt; omega) 1
        · simp only [Pi.single_apply]; congr 1; apply propext
          simp only [Fin.ext_iff, Fin.val_rev]; have := i.isLt; have := j.isLt; omega
      rw [hstep, show (-1 : K) ^ (i : ℕ) = (-1 : K) ^ ((i : ℕ) - 1) * (-1) by
        rw [← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hi0)]]; ring
/-- Dual twist form: `Sp(n)*(n - 1) ≃ Sp(n)` for every `n : ℕ+`. -/
@[expose] def specialRepDualTwistIso (n : ℕ+) :
    WDIso ((specialRep K ν n).dual.tateTwist ((n : ℤ) - 1)) (specialRep K ν n) :=
  ⟨(specialRepDualIso (ν := ν) n).toLinearEquiv, fun w φ => by
    have h := (specialRepDualIso (ν := ν) n).map_rho w φ
    ext i; rw [WDRep.tateTwist_rho_apply, map_smul, h, WDRep.tateTwist_rho_apply, Pi.smul_apply,
      Pi.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← zpow_add₀ (ν w).ne_zero,
      add_neg_cancel, zpow_zero, one_mul], (specialRepDualIso (ν := ν) n).map_monodromy⟩
/-- Clebsch–Gordan decomposition `Sp(2) ⊗ Sp(2) ≃ Sp(3) ⊕ Sp(1)(1)` whenever `(2 : K) ≠ 0`. -/
@[expose] def spTwoTensorSpTwoIso (h2 : (2 : K) ≠ 0) :
    WDIso ((specialRep K ν 2).tensor (specialRep K ν 2))
      ((specialRep K ν 3).directSum ((specialRep K ν 1).tateTwist 1)) := by
  let e0 : Fin (2 : ℕ+) := ⟨0, by decide⟩; let e1 : Fin (2 : ℕ+) := ⟨1, by decide⟩
  let f0 : Fin (3 : ℕ+) := ⟨0, by decide⟩; let f1 : Fin (3 : ℕ+) := ⟨1, by decide⟩
  let f2 : Fin (3 : ℕ+) := ⟨2, by decide⟩; let g0 : Fin (1 : ℕ+) := ⟨0, by decide⟩
  let fwd := LinearMap.mk₂ K
    (fun u v : Fin (2 : ℕ+) → K => (fun i : Fin (3 : ℕ+) => match i.1 with
        | 0 => 2 * (u e0 * v e0) | 1 => u e0 * v e1 + u e1 * v e0 | _ => u e1 * v e1,
      fun _ : Fin (1 : ℕ+) => u e0 * v e1 - u e1 * v e0))
    (fun _ _ _ => Prod.ext (funext fun i => by
        fin_cases i <;> (simp only [Prod.fst_add, Pi.add_apply]; ring))
      (funext fun _ => by simp only [Prod.snd_add, Pi.add_apply]; ring))
    (fun _ _ _ => Prod.ext (funext fun i => by
        fin_cases i <;> (simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul]; ring))
      (funext fun _ => by simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul]; ring))
    (fun _ _ _ => Prod.ext (funext fun i => by
        fin_cases i <;> (simp only [Prod.fst_add, Pi.add_apply]; ring))
      (funext fun _ => by simp only [Prod.snd_add, Pi.add_apply]; ring))
    (fun _ _ _ => Prod.ext (funext fun i => by
        fin_cases i <;> (simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul]; ring))
      (funext fun _ => by simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul]; ring))
  let inv : ((Fin (3 : ℕ+) → K) × (Fin (1 : ℕ+) → K)) →ₗ[K]
      (Fin (2 : ℕ+) → K) ⊗[K] (Fin (2 : ℕ+) → K) :=
    ⟨⟨fun p => ((2⁻¹ * p.1 f0) • (Pi.single e0 1 ⊗ₜ[K] Pi.single e0 1) +
        (2⁻¹ * (p.1 f1 + p.2 g0)) • (Pi.single e0 1 ⊗ₜ[K] Pi.single e1 1)) +
       ((2⁻¹ * (p.1 f1 - p.2 g0)) • (Pi.single e1 1 ⊗ₜ[K] Pi.single e0 1) +
        (p.1 f2) • (Pi.single e1 1 ⊗ₜ[K] Pi.single e1 1)),
      fun p q => by
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add,
          show p.1 f1 + q.1 f1 + (p.2 g0 + q.2 g0) = (p.1 f1 + p.2 g0) + (q.1 f1 + q.2 g0) by ring,
          show p.1 f1 + q.1 f1 - (p.2 g0 + q.2 g0) = (p.1 f1 - p.2 g0) + (q.1 f1 - q.2 g0) by ring,
          add_smul]; abel⟩,
      fun c p => by
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          smul_add, smul_smul]; congr 1 <;> (congr 1 <;> (congr 1; ring))⟩
  have h01 : e0 ≠ e1 := by decide
  have h10 : e1 ≠ e0 := by decide
  refine ⟨LinearEquiv.ofLinearMap (TensorProduct.lift fwd) inv
    (LinearMap.ext fun ⟨x, y⟩ => Prod.ext
      (funext fun i => by
        fin_cases i <;>
          (simp only [LinearMap.comp_apply, LinearMap.id_apply, map_add, map_smul,
            TensorProduct.lift.tmul, LinearMap.mk₂_apply, Pi.single_eq_same,
            Pi.single_eq_of_ne h01, Pi.single_eq_of_ne h10, Prod.fst_add, Prod.smul_fst,
            Pi.add_apply, Pi.smul_apply, smul_eq_mul, fwd, inv, LinearMap.coe_mk, AddHom.coe_mk]
           field_simp [h2]; ring))
      (funext fun i => by
        fin_cases i
        simp only [LinearMap.comp_apply, LinearMap.id_apply, map_add, map_smul,
          TensorProduct.lift.tmul, LinearMap.mk₂_apply, Pi.single_eq_same,
          Pi.single_eq_of_ne h01, Pi.single_eq_of_ne h10, Prod.snd_add, Prod.smul_snd,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul, fwd, inv, LinearMap.coe_mk, AddHom.coe_mk]
        field_simp [h2]; ring))
    (TensorProduct.ext' fun u v => by
      have hd : ∀ z : Fin (2 : ℕ+) → K, z = z e0 • Pi.single e0 (1 : K) + z e1 • Pi.single e1 1 :=
        fun z => funext fun i => by
          fin_cases i
          · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            rw [show (⟨0, by decide⟩ : Fin (2 : ℕ+)) = e0 from rfl, Pi.single_eq_same,
              Pi.single_eq_of_ne h01]; ring
          · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            rw [show (⟨1, by decide⟩ : Fin (2 : ℕ+)) = e1 from rfl, Pi.single_eq_same,
              Pi.single_eq_of_ne h10]; ring
      simp only [LinearMap.comp_apply, TensorProduct.lift.tmul, LinearMap.id_apply, fwd, inv,
        LinearMap.mk₂_apply, LinearMap.coe_mk, AddHom.coe_mk, f0, f1, f2]
      conv_rhs => rw [hd u, hd v, TensorProduct.add_tmul, TensorProduct.tmul_add,
        TensorProduct.tmul_add]; simp only [← TensorProduct.smul_tmul', TensorProduct.tmul_smul,
        smul_smul]
      congr 1; · congr 1; · congr 1; field_simp [h2]
                 · congr 1; field_simp [h2]; ring
      · congr 1; · congr 1; field_simp [h2]; ring
        · congr 1; ring),
    fun w x => by
      induction x using TensorProduct.inductionOn with
      | tmul u v =>
        refine Prod.ext (funext fun i => by
          fin_cases i <;>
            (simp only [WDRep.tensor_rho_tmul, LinearEquiv.coe_ofLinearMap, TensorProduct.lift.tmul,
              LinearMap.mk₂_apply, WDRep.directSum_rho_apply, specialRep_rho_apply, fwd, e0, e1]
             ring))
          (funext fun i => by
            fin_cases i
            simp only [WDRep.tensor_rho_tmul, LinearEquiv.coe_ofLinearMap, TensorProduct.lift.tmul,
              LinearMap.mk₂_apply, WDRep.directSum_rho_apply, WDRep.tateTwist_rho_apply,
              Pi.smul_apply, smul_eq_mul, specialRep_rho_apply, zpow_one, fwd, e0, e1]; ring)
      | add _ _ hx hy => simp only [map_add, hx, hy],
    fun x => by
      induction x using TensorProduct.inductionOn with
      | tmul u v =>
        refine Prod.ext (funext fun i => by
          fin_cases i
          all_goals simp only [WDRep.tensor_monodromy_tmul, map_add, LinearEquiv.coe_ofLinearMap,
            TensorProduct.lift.tmul, LinearMap.mk₂_apply, WDRep.directSum_monodromy_apply,
            specialRep_monodromy, specialMonodromy_apply, Prod.fst_add, Pi.add_apply, fwd, e0, e1]
          all_goals dsimp
          all_goals ring)
          (funext fun i => by
            fin_cases i
            simp only [WDRep.tensor_monodromy_tmul, map_add, LinearEquiv.coe_ofLinearMap,
              TensorProduct.lift.tmul, LinearMap.mk₂_apply, WDRep.directSum_monodromy_apply,
              WDRep.tateTwist_monodromy, specialRep_monodromy, specialMonodromy_apply,
              Prod.snd_add, Pi.add_apply, fwd, e0, e1]; dsimp; ring)
      | add _ _ hx hy => simp only [map_add, hx, hy]⟩
/-- Concrete norm character `ν_2 : Multiplicative ℤ →* ℚˣ` sending `ofAdd k ↦ (2⁻¹)^k`. -/
@[expose] def ratNormTwo : Multiplicative ℤ →* ℚˣ :=
  ⟨⟨fun z => (Units.mk0 (2 : ℚ)⁻¹ (by norm_num)) ^ (Multiplicative.toAdd z), by simp⟩,
    fun _ _ => by simp [zpow_add]⟩
/-- Concrete `Sp(1)` over `ℚ` with norm `q = 2`. -/
@[expose] def spOneRatTwo : WDRep ℚ ratNormTwo (Fin (1 : ℕ+) → ℚ) := specialRep ℚ ratNormTwo 1
/-- Concrete `Sp(2)` over `ℚ` with norm `q = 2`. -/
@[expose] def spTwoRatTwo : WDRep ℚ ratNormTwo (Fin (2 : ℕ+) → ℚ) := specialRep ℚ ratNormTwo 2
/-- Concrete `Sp(3)` over `ℚ` with norm `q = 2`. -/
@[expose] def spThreeRatTwo : WDRep ℚ ratNormTwo (Fin (3 : ℕ+) → ℚ) := specialRep ℚ ratNormTwo 3
/-- Closed `0`-binder realization: `Sp(2) ⊗ Sp(2) ≃ Sp(3) ⊕ Sp(1)(1)` over `ℚ`. -/
theorem spTwo_tensor_spTwo_ratTwo :
    Nonempty (WDIso (spTwoRatTwo.tensor spTwoRatTwo)
      (spThreeRatTwo.directSum (spOneRatTwo.tateTwist 1))) := ⟨spTwoTensorSpTwoIso (by norm_num)⟩
/-- Closed `0`-binder realization: `Sp(2)* ≃ Sp(2)(-1)` and `Sp(3)* ≃ Sp(3)(-2)` over `ℚ`. -/
theorem spTwo_and_spThree_dual_ratTwo :
    Nonempty (WDIso spTwoRatTwo.dual (spTwoRatTwo.tateTwist (-1))) ∧
    Nonempty (WDIso spThreeRatTwo.dual (spThreeRatTwo.tateTwist (-2))) :=
  ⟨⟨specialRepDualIso 2⟩, ⟨specialRepDualIso 3⟩⟩
/-- Sharp counterexample: using `+N*` instead of `-N*` for the dual monodromy breaks commutation of
the canonical evaluation pairing `ev : V* ⊗ V → ℚ` on `Sp(2)` over `ℚ`. -/
theorem pos_dual_monodromy_breaks_eval_commutation :
    ∃ x : Module.Dual ℚ (Fin (2 : ℕ+) → ℚ) ⊗[ℚ] (Fin (2 : ℕ+) → ℚ),
      spTwoRatTwo.evalPairing.toLinearMap
        ((spTwoRatTwo.monodromy.dualMap.rTensor (Fin (2 : ℕ+) → ℚ) +
          spTwoRatTwo.monodromy.lTensor (Module.Dual ℚ (Fin (2 : ℕ+) → ℚ))) x) ≠ 0 := by
  let e0 : Fin (2 : ℕ+) := ⟨0, by decide⟩; let e1 : Fin (2 : ℕ+) := ⟨1, by decide⟩
  refine ⟨LinearMap.proj e1 ⊗ₜ[ℚ] Pi.single e0 1, ?_⟩
  rw [LinearMap.add_apply, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, map_add]
  change specialMonodromy ℚ 2 (Pi.single e0 1) e1 + specialMonodromy ℚ 2 (Pi.single e0 1) e1 ≠ 0
  rw [show specialMonodromy ℚ 2 (Pi.single e0 (1 : ℚ)) e1 = 1 by
    rw [specialMonodromy_apply]; exact Pi.single_eq_same (M := fun _ : Fin (2 : ℕ+) => ℚ) e0 1]
  norm_num
/-- Sharp counterexample: omitting the inverse in `ρ*(w)` breaks the commutation relation
`ρ_bad(w) ∘ (-N*) = ν(w) • ((-N*) ∘ ρ_bad(w))` on `Sp(2)` over `ℚ`. -/
theorem non_inv_dual_rho_breaks_commutation :
    (spTwoRatTwo.rho (Multiplicative.ofAdd (1 : ℤ))).toLinearMap.dualMap ∘ₗ
        spTwoRatTwo.dual.monodromy ≠
      (ratNormTwo (Multiplicative.ofAdd (1 : ℤ)) : ℚ) •
        (spTwoRatTwo.dual.monodromy ∘ₗ
          (spTwoRatTwo.rho (Multiplicative.ofAdd (1 : ℤ))).toLinearMap.dualMap) := by
  let e0 : Fin (2 : ℕ+) := ⟨0, by decide⟩; let e1 : Fin (2 : ℕ+) := ⟨1, by decide⟩
  intro h; have h1 := LinearMap.congr_fun (LinearMap.congr_fun h (LinearMap.proj e1))
    (Pi.single e0 1)
  have hr : spTwoRatTwo.rho (Multiplicative.ofAdd 1) (Pi.single e0 (1 : ℚ)) = Pi.single e0 1 := by
    ext i; fin_cases i
    · rw [spTwoRatTwo, specialRep_rho_apply]; simp [e0]
    · rw [spTwoRatTwo, specialRep_rho_apply, Pi.single_eq_of_ne (show e1 ≠ e0 by decide)]; ring
  have hm : specialMonodromy ℚ 2 (Pi.single e0 (1 : ℚ)) e1 = 1 := by
    rw [specialMonodromy_apply]; exact Pi.single_eq_same (M := fun _ : Fin (2 : ℕ+) => ℚ) e0 1
  change -(specialMonodromy ℚ 2 (spTwoRatTwo.rho (Multiplicative.ofAdd 1) (Pi.single e0 1)) e1) =
    (ratNormTwo (Multiplicative.ofAdd 1) : ℚ) *
      -(spTwoRatTwo.rho (Multiplicative.ofAdd 1) (specialMonodromy ℚ 2 (Pi.single e0 1)) e1) at h1
  rw [hr, hm, spTwoRatTwo, specialRep_rho_apply, hm] at h1
  simp only [ratNormTwo, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, zpow_one, Units.val_mk0,
    e1] at h1; norm_num at h1
/-- Sharp counterexample: when `ν(w) = 1` for all `w`, `ρ(w) ∘ N = ν(w) • (N ∘ ρ(w))` allows
non-nilpotent `N = id` on `ℚ`. -/
theorem norm_one_allows_nonnilpotent_id :
    (∀ w : Multiplicative ℤ,
      ((1 : Multiplicative ℤ →* (ℚ ≃ₗ[ℚ] ℚ)) w : Module.End ℚ ℚ) ∘ₗ LinearMap.id =
      ((1 : Multiplicative ℤ →* ℚˣ) w : ℚ) •
        (LinearMap.id ∘ₗ ((1 : Multiplicative ℤ →* (ℚ ≃ₗ[ℚ] ℚ)) w : Module.End ℚ ℚ))) ∧
    ¬ IsNilpotent (LinearMap.id : Module.End ℚ ℚ) := by
  refine ⟨fun _ => by simp, fun ⟨k, hk⟩ => ?_⟩
  have h1 := LinearMap.congr_fun hk (1 : ℚ)
  rw [show (LinearMap.id : Module.End ℚ ℚ) ^ k = 1 from one_pow k] at h1; simp at h1
/-- Sharp counterexample: omitting Hard Lefschetz `N^k : gr_k ≃ gr_{-k}` breaks uniqueness of the
monodromy weight filtration on `Sp(2)` over `ℚ`. -/
theorem shifted_filtration_breaks_uniqueness :
    (∀ ⦃k₁ k₂ : ℤ⦄, k₁ ≤ k₂ → monodromyFiltration spTwoRatTwo.monodromy (k₁ - 2) ≤
      monodromyFiltration spTwoRatTwo.monodromy (k₂ - 2)) ∧
    (∃ r : ℕ, monodromyFiltration spTwoRatTwo.monodromy (-(r : ℤ) - 1 - 2) = ⊥ ∧
      monodromyFiltration spTwoRatTwo.monodromy ((r : ℤ) - 2) = ⊤) ∧
    (∀ k : ℤ, (monodromyFiltration spTwoRatTwo.monodromy (k - 2)).map spTwoRatTwo.monodromy ≤
      monodromyFiltration spTwoRatTwo.monodromy (k - 2 - 2)) ∧
    (∀ (w : Multiplicative ℤ) (k : ℤ), (monodromyFiltration spTwoRatTwo.monodromy (k - 2)).map
      (spTwoRatTwo.rho w : Module.End ℚ _) = monodromyFiltration spTwoRatTwo.monodromy (k - 2)) ∧
    (fun k => monodromyFiltration spTwoRatTwo.monodromy (k - 2)) ≠
      monodromyFiltration spTwoRatTwo.monodromy := by
  let e0 : Fin (2 : ℕ+) := ⟨0, by decide⟩
  have hN2 : spTwoRatTwo.monodromy ^ (2 : ℕ) = 0 := specialMonodromy_pow_eq_zero 2
  refine ⟨fun _ _ h => monodromyFiltration_mono _ (by omega),
    ⟨4, monodromyFiltration_eq_bot _ hN2 (by omega), monodromyFiltration_eq_top _ hN2 (by omega)⟩,
    fun k => monodromyFiltration_map_le _ (k - 2),
    fun w k => spTwoRatTwo.monodromyFiltration_map_rho w (k - 2), fun h => ?_⟩
  have hmem : Pi.single e0 (1 : ℚ) ∈ monodromyFiltration spTwoRatTwo.monodromy (-1) := by
    rw [show (-1 : ℤ) = 1 - 2 by norm_num, congr_fun h 1,
      monodromyFiltration_eq_top _ hN2 (by omega)]; trivial
  have hle := monodromyFiltration_le_map_pow spTwoRatTwo.monodromy (j := -1) (k := 1) (by omega)
  rw [pow_one] at hle; rcases hle hmem with ⟨u, _, hu⟩
  have h0 := congr_fun hu e0
  rw [show spTwoRatTwo.monodromy u e0 = 0 from rfl, Pi.single_eq_same] at h0; norm_num at h0
end SpecialAndExamples
end PaperLib.NumberTheory.GaloisRepresentation.WeilDeligneRep
