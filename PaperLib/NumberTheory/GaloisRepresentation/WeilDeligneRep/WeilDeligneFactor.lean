/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Data.Rat.Defs
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.RingTheory.TensorProduct.Finite
public import PaperLib.NumberTheory.GaloisRepresentation.WeilDeligneRep.WeilDeligneModule

import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Local Euler Factors, Steinberg Representations, and Conductors of Weil–Deligne Representations

Develops local L-factors, Steinberg representations `Sp(n)`, monodromy weight filtrations of
`Sp(n)`, and Swan/Artin conductors for Weil–Deligne representations (Deligne 1973 §8.12, Tate
1979 §4.1.6, Deligne *Weil II* 1980 §1.6, Fontaine–Ouyang):

* **Invariant subspaces**: `V^{N=0} = ker N`, `V^I`, `V^{I, N=0}`, `W`-invariance via `I ◁ W` and
  `ρ(w) N = ν(w) N ρ(w)`, `N`-invariance of `V^I` when `I ≤ ker ν`, and functoriality under
  isomorphisms, direct sums, Tate twists, character twists, and Frobenius-semisimplification.
* **Local Euler polynomial `P_V(X)`**: `det(1 - X · ρ(Frob) | V^{I, N=0}) ∈ K[X]`, constant term
  `1`, exact degree `dim V^{I, N=0}`, invariance under isomorphism, Frobenius lift mod `I`,
  conjugation, and Frobenius-semisimplification, plus direct-sum multiplicativity and Tate twists.
* **Steinberg `Sp(n)` (`n : ℕ+`) & twists `Sp(n) ⊗ χ`**: `dim(ker N) = 1`, eigenvalue
  `ν(Frob)^{n - 1}` on `ker N`, `P_{Sp(n)}(X) = 1 - ν(Frob)^{n - 1} X`, and exact monodromy weight
  filtration `M_k(Sp(n))` with `dim gr_k^M(Sp(n)) ∈ {0, 1}`.
* **Conductors**: `a(V) = a_I(V) + dim(V^I / V^{I, N=0})`, additivity on direct sums, unramified
  vanishing `a(V) = 0 ↔ (I acts trivially ∧ N = 0)`, and `a(Sp(n)) = n - 1`.
* **Realizations & counterexamples**: Closed `0`-binder evaluations over `ℚ` (`q = 2, 3, 5`),
  principal series, ramified quadratic characters, wild filtrations, and four sharp counterexamples.

## References
* P. Deligne, *Les constantes des équations fonctionnelles des fonctions L*, LNM **349** (1973).
* J. Tate, *Number theoretic background*, Proc. Sympos. Pure Math. **33**, Part 2 (1979), 3–26.
* P. Deligne, *La conjecture de Weil : II*, Publ. Math. IHÉS **52** (1980), 137–252.
* J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois representations*, Springer (2008).

## Tags
Weil-Deligne representation, local Euler factor, Steinberg representation, Artin conductor,
Swan conductor, monodromy weight filtration
-/

public noncomputable section
open Polynomial
open scoped TensorProduct

namespace PaperLib.NumberTheory.GaloisRepresentation.WeilDeligneRep

/-! ### 1. Inertia-Fixed and Monodromy-Invariant Subspaces (`V^{N=0}`, `V^I`, `V^{I, N=0}`) -/
section InvariantSubspaces
variable {K : Type*} [Field K] {W : Type*} [Group W] {ν : W →* Kˣ}
variable {V : Type*} [AddCommGroup V] [Module K V]
variable {V₁ : Type*} [AddCommGroup V₁] [Module K V₁]
variable {V₂ : Type*} [AddCommGroup V₂] [Module K V₂]
namespace WDRep
/-- `V^{N=0} := ker N`. -/
@[expose] def monodromyFixed (R : WDRep K ν V) : Submodule K V := LinearMap.ker R.monodromy
@[simp] theorem mem_monodromyFixed (R : WDRep K ν V) {v : V} :
    v ∈ R.monodromyFixed ↔ R.monodromy v = 0 := Iff.rfl
/-- `ρ(w)` maps `V^{N=0}` onto `V^{N=0}`. -/
theorem monodromyFixed_map_rho (R : WDRep K ν V) (w : W) :
    R.monodromyFixed.map (R.rho w : Module.End K V) = R.monodromyFixed := by
  simpa only [monodromyFixed, pow_one] using R.ker_monodromy_pow_map_rho w 1
/-- `ρ(w)` preserves membership in `V^{N=0}`. -/
theorem monodromyFixed_rho_mem (R : WDRep K ν V) (w : W) {v : V} (hv : v ∈ R.monodromyFixed) :
    R.rho w v ∈ R.monodromyFixed := by rw [← R.monodromyFixed_map_rho w]; exact ⟨v, hv, rfl⟩
/-- `V^{N=0}` as a Weil–Deligne subrepresentation of `R` (with zero monodromy). -/
@[expose] def monodromyFixedSubrep (R : WDRep K ν V) : WDSubrep R :=
  ⟨R.monodromyFixed, fun w _ hv => R.monodromyFixed_rho_mem w hv,
    fun hv => by rw [mem_monodromyFixed] at hv ⊢; rw [hv, map_zero]⟩
/-- The restricted monodromy on `V^{N=0}` vanishes. -/
theorem monodromyFixedSubrep_monodromy_eq_zero (R : WDRep K ν V) :
    R.monodromyFixedSubrep.toRep.monodromy = 0 := by ext ⟨_, hv⟩; exact R.mem_monodromyFixed.mp hv
/-- The `I`-fixed subspace `V^I := {v ∈ V | ∀ i ∈ I, ρ(i) v = v}`. -/
@[expose] def inertiaFixed (R : WDRep K ν V) (I : Subgroup W) : Submodule K V :=
  ⟨⟨⟨{v | ∀ i ∈ I, R.rho i v = v}, fun hu hv i hi => by rw [map_add, hu i hi, hv i hi]⟩,
    fun _ _ => map_zero _⟩, fun _ _ hv i hi => by rw [map_smul, hv i hi]⟩
@[simp] theorem mem_inertiaFixed (R : WDRep K ν V) (I : Subgroup W) {v : V} :
    v ∈ R.inertiaFixed I ↔ ∀ i ∈ I, R.rho i v = v := Iff.rfl
/-- Trivial inertia fixes the whole space: `V^{⊥} = ⊤`. -/
@[simp] theorem inertiaFixed_bot (R : WDRep K ν V) : R.inertiaFixed ⊥ = ⊤ :=
  eq_top_iff.mpr fun _ _ _ hi => by rw [Subgroup.mem_bot.mp hi, map_one]; rfl
/-- `V^H = ⊤` if and only if `H` acts trivially on `V`. -/
theorem inertiaFixed_eq_top_iff (R : WDRep K ν V) (H : Subgroup W) :
    R.inertiaFixed H = ⊤ ↔ ∀ h ∈ H, R.rho h = 1 :=
  ⟨fun htop h hh => by ext v; exact (htop ▸ Submodule.mem_top : v ∈ R.inertiaFixed H) h hh,
   fun htriv => eq_top_iff.mpr fun _ _ h hh => by rw [htriv h hh]; rfl⟩
/-- If `I ◁ W`, then `ρ(w)` preserves `V^I`. -/
theorem inertiaFixed_rho_mem (R : WDRep K ν V) (I : Subgroup W) [I.Normal] (w : W)
    {v : V} (hv : v ∈ R.inertiaFixed I) : R.rho w v ∈ R.inertiaFixed I := fun i hi => by
  have hconj : w⁻¹ * i * w ∈ I := by
    simpa only [inv_inv, mul_assoc] using Subgroup.Normal.conj_mem' ‹I.Normal› i hi w
  have h1 : R.rho i (R.rho w v) = R.rho w (R.rho (w⁻¹ * i * w) v) := by
    rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul]
    exact congr_arg (fun g => R.rho g v) (by group)
  rw [h1, hv _ hconj]
/-- If `I ◁ W`, then `ρ(w)` maps `V^I` onto `V^I`. -/
theorem inertiaFixed_map_rho (R : WDRep K ν V) (I : Subgroup W) [I.Normal] (w : W) :
    (R.inertiaFixed I).map (R.rho w : Module.End K V) = R.inertiaFixed I := by
  ext v; simp only [Submodule.mem_map, LinearEquiv.coe_coe]
  exact ⟨fun ⟨_, hu, h⟩ => h ▸ R.inertiaFixed_rho_mem I w hu,
    fun hv => ⟨R.rho w⁻¹ v, R.inertiaFixed_rho_mem I w⁻¹ hv, by
      rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one]; rfl⟩⟩
/-- If `I ≤ ker ν` (i.e. `ν(i) = 1` for all `i ∈ I`), then `N` preserves `V^I`. -/
theorem inertiaFixed_monodromy_mem (R : WDRep K ν V) (I : Subgroup W) (hI : I ≤ ν.ker)
    {v : V} (hv : v ∈ R.inertiaFixed I) : R.monodromy v ∈ R.inertiaFixed I := fun i hi => by
  rw [R.rho_apply_monodromy, congr_arg Units.val (hI hi), Units.val_one, one_smul, hv i hi]
/-- `V^I` as a Weil–Deligne subrepresentation whenever `I ◁ W` and `I ≤ ker ν`. -/
@[expose] def inertiaFixedSubrep (R : WDRep K ν V) (I : Subgroup W) [I.Normal]
    (hI : I ≤ ν.ker) : WDSubrep R :=
  ⟨R.inertiaFixed I, fun w _ hv => R.inertiaFixed_rho_mem I w hv,
    fun hv => R.inertiaFixed_monodromy_mem I hI hv⟩
/-- The inertia-and-monodromy invariant subspace `V^{I, N=0} := V^I ∩ ker N`. -/
@[expose] def inertiaMonodromyFixed (R : WDRep K ν V) (I : Subgroup W) : Submodule K V :=
  R.inertiaFixed I ⊓ R.monodromyFixed
@[simp] theorem mem_inertiaMonodromyFixed (R : WDRep K ν V) (I : Subgroup W) {v : V} :
    v ∈ R.inertiaMonodromyFixed I ↔ (∀ i ∈ I, R.rho i v = v) ∧ R.monodromy v = 0 := Iff.rfl
theorem inertiaMonodromyFixed_le_inertiaFixed (R : WDRep K ν V) (I : Subgroup W) :
    R.inertiaMonodromyFixed I ≤ R.inertiaFixed I := inf_le_left
@[simp] theorem inertiaMonodromyFixed_bot (R : WDRep K ν V) :
    R.inertiaMonodromyFixed ⊥ = R.monodromyFixed := by simp [inertiaMonodromyFixed]
/-- If `I ◁ W`, then `ρ(w)` preserves `V^{I, N=0}`. -/
theorem inertiaMonodromyFixed_rho_mem (R : WDRep K ν V) (I : Subgroup W) [I.Normal] (w : W)
    {v : V} (hv : v ∈ R.inertiaMonodromyFixed I) : R.rho w v ∈ R.inertiaMonodromyFixed I :=
  ⟨R.inertiaFixed_rho_mem I w hv.1, R.monodromyFixed_rho_mem w hv.2⟩
/-- If `I ◁ W`, then `ρ(w)` maps `V^{I, N=0}` onto `V^{I, N=0}`. -/
theorem inertiaMonodromyFixed_map_rho (R : WDRep K ν V) (I : Subgroup W) [I.Normal] (w : W) :
    (R.inertiaMonodromyFixed I).map (R.rho w : Module.End K V) = R.inertiaMonodromyFixed I := by
  rw [inertiaMonodromyFixed, Submodule.map_inf _ (R.rho w).injective,
    R.inertiaFixed_map_rho I w, R.monodromyFixed_map_rho w]
/-- `V^{I, N=0}` as a Weil–Deligne subrepresentation whenever `I ◁ W` (with zero monodromy). -/
@[expose] def inertiaMonodromySubrep (R : WDRep K ν V) (I : Subgroup W) [I.Normal] : WDSubrep R :=
  ⟨R.inertiaMonodromyFixed I, fun w _ hv => R.inertiaMonodromyFixed_rho_mem I w hv,
    fun hv => by rw [R.mem_monodromyFixed.mp hv.2]; exact Submodule.zero_mem _⟩
/-- Induced linear representation of `W` on `V^I` when `I ◁ W`. -/
@[expose] def inertiaAction (R : WDRep K ν V) (I : Subgroup W) [I.Normal] :
    W →* (R.inertiaFixed I ≃ₗ[K] R.inertiaFixed I) :=
  ⟨⟨fun w => ⟨⟨⟨fun v => ⟨R.rho w v.1, R.inertiaFixed_rho_mem I w v.2⟩,
      fun _ _ => Subtype.ext (map_add _ _ _)⟩, fun _ _ => Subtype.ext (map_smul _ _ _)⟩,
      fun v => ⟨R.rho w⁻¹ v.1, R.inertiaFixed_rho_mem I w⁻¹ v.2⟩,
      fun _ => Subtype.ext (by simp), fun _ => Subtype.ext (by simp)⟩,
    by ext ⟨v, hv⟩; simp⟩, fun _ _ => by ext ⟨v, hv⟩; simp⟩
/-- `I` acts trivially via `inertiaAction I`. -/
theorem inertiaAction_of_mem (R : WDRep K ν V) (I : Subgroup W) [I.Normal]
    {i : W} (hi : i ∈ I) : R.inertiaAction I i = 1 := by ext ⟨v, hv⟩; exact hv i hi
/-- Induced linear representation of `W` on `V^{I, N=0}` when `I ◁ W`. -/
@[expose] def inertiaMonodromyAction (R : WDRep K ν V) (I : Subgroup W) [I.Normal] :
    W →* (R.inertiaMonodromyFixed I ≃ₗ[K] R.inertiaMonodromyFixed I) :=
  ⟨⟨fun w => ⟨⟨⟨fun v => ⟨R.rho w v.1, R.inertiaMonodromyFixed_rho_mem I w v.2⟩,
      fun _ _ => Subtype.ext (map_add _ _ _)⟩, fun _ _ => Subtype.ext (map_smul _ _ _)⟩,
      fun v => ⟨R.rho w⁻¹ v.1, R.inertiaMonodromyFixed_rho_mem I w⁻¹ v.2⟩,
      fun _ => Subtype.ext (by simp), fun _ => Subtype.ext (by simp)⟩,
    by ext ⟨v, hv⟩; simp⟩, fun _ _ => by ext ⟨v, hv⟩; simp⟩
/-- `I` acts trivially via `inertiaMonodromyAction I`. -/
theorem inertiaMonodromyAction_of_mem (R : WDRep K ν V) (I : Subgroup W) [I.Normal]
    {i : W} (hi : i ∈ I) : R.inertiaMonodromyAction I i = 1 := by ext ⟨v, hv⟩; exact hv.1 i hi
/-- `inertiaMonodromyAction I` depends only on the coset modulo `I`. -/
theorem inertiaMonodromyAction_eq_of_leftCoset (R : WDRep K ν V) (I : Subgroup W) [I.Normal]
    {w₁ w₂ : W} (h : w₁⁻¹ * w₂ ∈ I) :
    R.inertiaMonodromyAction I w₁ = R.inertiaMonodromyAction I w₂ := by
  rw [show w₂ = w₁ * (w₁⁻¹ * w₂) by group, map_mul, R.inertiaMonodromyAction_of_mem I h, mul_one]
/-- Direct-sum compatibility for `V^I`: `(R₁ ⊕ R₂)^I ≃ₗ[K] R₁^I × R₂^I`. -/
@[expose] def directSumInertiaFixedEquiv (R₁ : WDRep K ν V₁) (R₂ : WDRep K ν V₂)
    (I : Subgroup W) :
    (R₁.directSum R₂).inertiaFixed I ≃ₗ[K] R₁.inertiaFixed I × R₂.inertiaFixed I :=
  ⟨⟨⟨fun v => (⟨v.1.1, fun i hi => congr_arg Prod.fst (v.2 i hi)⟩,
      ⟨v.1.2, fun i hi => congr_arg Prod.snd (v.2 i hi)⟩), fun _ _ => rfl⟩, fun _ _ => rfl⟩,
    fun p => ⟨(p.1.1, p.2.1), fun i hi => Prod.ext (p.1.2 i hi) (p.2.2 i hi)⟩,
    fun _ => rfl, fun _ => rfl⟩
/-- Direct-sum compatibility for `V^{I, N=0}`:
`(R₁ ⊕ R₂)^{I, N=0} ≃ₗ[K] R₁^{I, N=0} × R₂^{I, N=0}`. -/
@[expose] def directSumInertiaMonodromyEquiv (R₁ : WDRep K ν V₁) (R₂ : WDRep K ν V₂)
    (I : Subgroup W) :
    (R₁.directSum R₂).inertiaMonodromyFixed I ≃ₗ[K]
      R₁.inertiaMonodromyFixed I × R₂.inertiaMonodromyFixed I :=
  ⟨⟨⟨fun v => (⟨v.1.1, fun i hi => congr_arg Prod.fst (v.2.1 i hi), congr_arg Prod.fst v.2.2⟩,
      ⟨v.1.2, fun i hi => congr_arg Prod.snd (v.2.1 i hi), congr_arg Prod.snd v.2.2⟩),
      fun _ _ => rfl⟩, fun _ _ => rfl⟩,
    fun p => ⟨(p.1.1, p.2.1), fun i hi => Prod.ext (p.1.2.1 i hi) (p.2.2.1 i hi),
      Prod.ext p.1.2.2 p.2.2.2⟩, fun _ => rfl, fun _ => rfl⟩
/-- Conjugation intertwining of `directSumInertiaMonodromyEquiv` with the `W`-action. -/
theorem directSumInertiaMonodromyEquiv_conj (R₁ : WDRep K ν V₁) (R₂ : WDRep K ν V₂)
    (I : Subgroup W) [I.Normal] (w : W) :
    (R₁.directSumInertiaMonodromyEquiv R₂ I).conj
        ((R₁.directSum R₂).inertiaMonodromyAction I w).toLinearMap =
      (R₁.inertiaMonodromyAction I w).toLinearMap.prodMap
        (R₂.inertiaMonodromyAction I w).toLinearMap := by
  apply LinearMap.ext; rintro ⟨⟨v₁, hv₁⟩, ⟨v₂, hv₂⟩⟩; rfl
/-- If `I ≤ ker ν`, Tate twist leaves `V^I` unchanged. -/
theorem inertiaFixed_tateTwist (R : WDRep K ν V) (I : Subgroup W) (hI : I ≤ ν.ker) (n : ℤ) :
    (R.tateTwist n).inertiaFixed I = R.inertiaFixed I := by
  ext v; simp only [mem_inertiaFixed, tateTwist_rho_apply]
  exact forall₂_congr fun i hi => by
    rw [congr_arg Units.val (hI hi), Units.val_one, one_zpow, one_smul]
/-- If `I ≤ ker ν`, Tate twist leaves `V^{I, N=0}` unchanged. -/
theorem inertiaMonodromyFixed_tateTwist (R : WDRep K ν V) (I : Subgroup W)
    (hI : I ≤ ν.ker) (n : ℤ) :
    (R.tateTwist n).inertiaMonodromyFixed I = R.inertiaMonodromyFixed I := by
  rw [inertiaMonodromyFixed, inertiaMonodromyFixed, R.inertiaFixed_tateTwist I hI n]; rfl
/-- Under `LinearEquiv.ofEq`, Tate twist scales `inertiaMonodromyAction I w` by `ν(w)^n`. -/
theorem inertiaMonodromyAction_tateTwist (R : WDRep K ν V) (I : Subgroup W) [I.Normal]
    (hI : I ≤ ν.ker) (n : ℤ) (w : W) :
    (LinearEquiv.ofEq _ _ (R.inertiaMonodromyFixed_tateTwist I hI n)).conj
        ((R.tateTwist n).inertiaMonodromyAction I w).toLinearMap =
      ((ν w : K) ^ n) • (R.inertiaMonodromyAction I w).toLinearMap := by
  ext ⟨v, _⟩; exact R.tateTwist_rho_apply n w v
/-- Frobenius-semisimplification leaves `V^I` unchanged when `I ≤ ker deg`. -/
theorem inertiaFixed_frobSemisimplify [PerfectField K] [FiniteDimensional K V]
    (R : WDRep K ν V) (deg : W →* Multiplicative ℤ) (frob : W)
    (hcomm : ∀ w : W, Commute (R.rho w) (unipotentPart (R.rho frob)))
    (I : Subgroup W) (hI : ∀ i ∈ I, deg i = 1) :
    (R.frobSemisimplify deg frob hcomm).inertiaFixed I = R.inertiaFixed I := by
  ext v; simp only [mem_inertiaFixed]
  exact forall₂_congr fun i hi => by rw [R.frobSemisimplify_rho_of_deg_one deg frob hcomm (hI i hi)]
/-- Frobenius-semisimplification leaves `V^{I, N=0}` unchanged when `I ≤ ker deg`. -/
theorem inertiaMonodromyFixed_frobSemisimplify [PerfectField K] [FiniteDimensional K V]
    (R : WDRep K ν V) (deg : W →* Multiplicative ℤ) (frob : W)
    (hcomm : ∀ w : W, Commute (R.rho w) (unipotentPart (R.rho frob)))
    (I : Subgroup W) (hI : ∀ i ∈ I, deg i = 1) :
    (R.frobSemisimplify deg frob hcomm).inertiaMonodromyFixed I = R.inertiaMonodromyFixed I := by
  rw [inertiaMonodromyFixed, inertiaMonodromyFixed,
    R.inertiaFixed_frobSemisimplify deg frob hcomm I hI]; rfl
/-- `V^I` for a 1-dimensional character `(χ, 0)` with `I ≤ ker χ` is `⊤`. -/
theorem inertiaFixed_ofChar_of_le (χ : W →* Kˣ) {I : Subgroup W} (hI : I ≤ χ.ker) :
    (ofChar K ν χ).inertiaFixed I = ⊤ :=
  eq_top_iff.mpr fun _ _ i hi => by
    rw [ofChar_rho_apply, congr_arg Units.val (hI hi), Units.val_one, one_mul]
/-- `V^I` for a 1-dimensional character `(χ, 0)` that is nontrivial on `I` is `⊥`. -/
theorem inertiaFixed_ofChar_of_not_le (χ : W →* Kˣ) {I : Subgroup W} (hI : ¬ I ≤ χ.ker) :
    (ofChar K ν χ).inertiaFixed I = ⊥ := by
  rw [eq_bot_iff]; intro x hx; rw [Submodule.mem_bot]
  have ⟨i, hi, hne⟩ : ∃ i ∈ I, (χ i : K) ≠ 1 := by
    by_contra hall; push Not at hall; exact hI fun i hi => Units.ext (hall i hi)
  have h1 : ((χ i : K) - 1) * x = 0 := by rw [sub_mul, one_mul, sub_eq_zero]; exact hx i hi
  exact (mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr hne)
/-- For a 1-dimensional character `(χ, 0)`, `V^{I, N=0} = V^I`. -/
@[simp] theorem inertiaMonodromyFixed_ofChar (χ : W →* Kˣ) (I : Subgroup W) :
    (ofChar K ν χ).inertiaMonodromyFixed I = (ofChar K ν χ).inertiaFixed I := by
  rw [inertiaMonodromyFixed, monodromyFixed, ofChar_monodromy, LinearMap.ker_zero, inf_top_eq]
/-- Character twist `R_χ` on `V` scaling `ρ(w)` by `χ(w)` and preserving `N`. -/
@[expose] def twistByChar (R : WDRep K ν V) (χ : W →* Kˣ) : WDRep K ν V where
  rho := ⟨⟨fun w => R.rho w * LinearEquiv.smulOfUnit (χ w),
    by ext v; simp [LinearEquiv.smulOfUnit]⟩, fun w₁ w₂ => by
      ext v; change R.rho (w₁ * w₂) ((χ (w₁ * w₂) : Kˣ) • v) =
        R.rho w₁ ((χ w₁ : Kˣ) • R.rho w₂ ((χ w₂ : Kˣ) • v))
      simp only [map_mul, Units.smul_def, mul_smul, map_smul]; rfl⟩
  monodromy := R.monodromy
  comm_monodromy := fun w => by
    ext v; change R.rho w ((χ w : Kˣ) • R.monodromy v) =
      (ν w : K) • R.monodromy (R.rho w ((χ w : Kˣ) • v))
    rw [Units.smul_def, Units.smul_def, map_smul, map_smul, map_smul, R.rho_apply_monodromy,
      smul_comm]
  nilpotent_monodromy := R.nilpotent_monodromy
@[simp] theorem twistByChar_rho_apply (R : WDRep K ν V) (χ : W →* Kˣ) (w : W) (v : V) :
    (R.twistByChar χ).rho w v = (χ w : K) • R.rho w v := by
  change R.rho w ((χ w : Kˣ) • v) = _; simp [Units.smul_def, map_smul]
@[simp] theorem twistByChar_monodromy (R : WDRep K ν V) (χ : W →* Kˣ) :
    (R.twistByChar χ).monodromy = R.monodromy := rfl
/-- Canonical Weil–Deligne isomorphism `R ⊗ (χ, 0) ≃ R.twistByChar χ`. -/
@[expose] def tensorOfCharIso (R : WDRep K ν V) (χ : W →* Kˣ) :
    WDIso (R.tensor (ofChar K ν χ)) (R.twistByChar χ) :=
  ⟨TensorProduct.rid K V, fun w x => by
    induction x using TensorProduct.inductionOn with
    | tmul _ _ => simp only [tensor_rho_tmul, TensorProduct.rid_tmul, ofChar_rho_apply,
        twistByChar_rho_apply, map_smul, smul_smul]; rw [mul_comm]
    | add _ _ hx hy => simp [hx, hy], fun x => by
    induction x using TensorProduct.inductionOn with
    | tmul _ _ => simp only [tensor_monodromy_tmul, ofChar_monodromy, LinearMap.zero_apply,
        TensorProduct.tmul_zero, add_zero, TensorProduct.rid_tmul, twistByChar_monodromy, map_smul]
    | add _ _ hx hy => simp [hx, hy]⟩
/-- Twisting by an unramified character (`I ≤ ker χ`) preserves `V^I`. -/
theorem inertiaFixed_twistByChar (R : WDRep K ν V) (χ : W →* Kˣ) {I : Subgroup W}
    (hI : I ≤ χ.ker) : (R.twistByChar χ).inertiaFixed I = R.inertiaFixed I := by
  ext v; simp only [mem_inertiaFixed, twistByChar_rho_apply]
  exact forall₂_congr fun i hi => by rw [congr_arg Units.val (hI hi), Units.val_one, one_smul]
/-- Twisting by an unramified character (`I ≤ ker χ`) preserves `V^{I, N=0}`. -/
theorem inertiaMonodromyFixed_twistByChar (R : WDRep K ν V) (χ : W →* Kˣ) {I : Subgroup W}
    (hI : I ≤ χ.ker) : (R.twistByChar χ).inertiaMonodromyFixed I = R.inertiaMonodromyFixed I := by
  rw [inertiaMonodromyFixed, inertiaMonodromyFixed, R.inertiaFixed_twistByChar χ hI]; rfl
/-- Under `LinearEquiv.ofEq`, twisting by an unramified character `χ` scales
`inertiaMonodromyAction I w` by `χ(w)`. -/
theorem inertiaMonodromyAction_twistByChar (R : WDRep K ν V) (χ : W →* Kˣ) {I : Subgroup W}
    [I.Normal] (hI : I ≤ χ.ker) (w : W) :
    (LinearEquiv.ofEq _ _ (R.inertiaMonodromyFixed_twistByChar χ hI)).conj
        ((R.twistByChar χ).inertiaMonodromyAction I w).toLinearMap =
      (χ w : K) • (R.inertiaMonodromyAction I w).toLinearMap := by
  ext ⟨v, _⟩; exact R.twistByChar_rho_apply χ w v
end WDRep

namespace WDIso
/-- A Weil–Deligne isomorphism restricts to `V₁^I ≃ₗ[K] V₂^I`. -/
@[expose] def inertiaFixedEquiv {R₁ : WDRep K ν V₁} {R₂ : WDRep K ν V₂}
    (e : WDIso R₁ R₂) (I : Subgroup W) : R₁.inertiaFixed I ≃ₗ[K] R₂.inertiaFixed I :=
  ⟨⟨⟨fun v => ⟨e.toLinearEquiv v.1, fun i hi => by rw [← e.map_rho, v.2 i hi]⟩,
    fun _ _ => Subtype.ext (map_add _ _ _)⟩, fun _ _ => Subtype.ext (map_smul _ _ _)⟩,
    fun v => ⟨e.symm.toLinearEquiv v.1, fun i hi => by rw [← e.symm.map_rho, v.2 i hi]⟩,
    fun _ => Subtype.ext (e.toLinearEquiv.symm_apply_apply _),
    fun _ => Subtype.ext (e.toLinearEquiv.apply_symm_apply _)⟩
/-- A Weil–Deligne isomorphism restricts to `V₁^{I, N=0} ≃ₗ[K] V₂^{I, N=0}`. -/
@[expose] def inertiaMonodromyEquiv {R₁ : WDRep K ν V₁} {R₂ : WDRep K ν V₂}
    (e : WDIso R₁ R₂) (I : Subgroup W) :
    R₁.inertiaMonodromyFixed I ≃ₗ[K] R₂.inertiaMonodromyFixed I :=
  ⟨⟨⟨fun v => ⟨e.toLinearEquiv v.1, fun i hi => by rw [← e.map_rho, v.2.1 i hi],
      by change R₂.monodromy (e.toLinearEquiv v.1) = 0; rw [← e.map_monodromy, v.2.2, map_zero]⟩,
    fun _ _ => Subtype.ext (map_add _ _ _)⟩, fun _ _ => Subtype.ext (map_smul _ _ _)⟩,
    fun v => ⟨e.symm.toLinearEquiv v.1, fun i hi => by rw [← e.symm.map_rho, v.2.1 i hi],
      by change R₁.monodromy (e.symm.toLinearEquiv v.1) = 0
         rw [← e.symm.map_monodromy, v.2.2, map_zero]⟩,
    fun _ => Subtype.ext (e.toLinearEquiv.symm_apply_apply _),
    fun _ => Subtype.ext (e.toLinearEquiv.apply_symm_apply _)⟩
/-- Conjugation intertwining of `inertiaMonodromyEquiv` with the `W`-action. -/
theorem inertiaMonodromyEquiv_conj {R₁ : WDRep K ν V₁} {R₂ : WDRep K ν V₂}
    (e : WDIso R₁ R₂) (I : Subgroup W) [I.Normal] (w : W) :
    (e.inertiaMonodromyEquiv I).conj (R₁.inertiaMonodromyAction I w).toLinearMap =
      (R₂.inertiaMonodromyAction I w).toLinearMap := by
  apply LinearMap.ext; rintro ⟨v, hv⟩; apply Subtype.ext
  change e.toLinearEquiv (R₁.rho w (e.toLinearEquiv.symm v)) = R₂.rho w v
  rw [e.map_rho, e.toLinearEquiv.apply_symm_apply]
end WDIso
end InvariantSubspaces

/-! ### 2. Reverse Characteristic Polynomials and Local Euler Factors `P_V(X)` -/
section LocalEulerPoly
variable {K : Type*} [Field K] {M : Type*} [AddCommGroup M] [Module K M]
variable {M₁ : Type*} [AddCommGroup M₁] [Module K M₁]
variable {M₂ : Type*} [AddCommGroup M₂] [Module K M₂]
/-- The reverse characteristic polynomial `det(1 - X · f) ∈ K[X]` of an endomorphism `f`. -/
@[expose] def endCharpolyRev [FiniteDimensional K M] (f : Module.End K M) : K[X] :=
  f.charpoly.reverse
/-- Bridge to `Matrix.charpolyRev`: `endCharpolyRev f = (toMatrix b b f).charpolyRev`. -/
theorem endCharpolyRev_eq_matrix_charpolyRev [FiniteDimensional K M] {ι : Type*}
    [DecidableEq ι] [Fintype ι] (b : Module.Basis ι K M) (f : Module.End K M) :
    endCharpolyRev f = (LinearMap.toMatrix b b f).charpolyRev := by
  rw [endCharpolyRev, ← f.charpoly_toMatrix b, Matrix.reverse_charpoly]
/-- Constant coefficient of `endCharpolyRev f` is `1`. -/
@[simp] theorem coeff_zero_endCharpolyRev [FiniteDimensional K M] (f : Module.End K M) :
    (endCharpolyRev f).coeff 0 = 1 := by
  rw [endCharpolyRev, Polynomial.coeff_zero_reverse, f.charpoly_monic.leadingCoeff]
/-- Evaluation at `0`: `(endCharpolyRev f).eval 0 = 1`. -/
@[simp] theorem eval_zero_endCharpolyRev [FiniteDimensional K M] (f : Module.End K M) :
    (endCharpolyRev f).eval 0 = 1 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_zero_endCharpolyRev]
/-- Degree upper bound: `deg (det(1 - X · f)) ≤ dim M`. -/
theorem natDegree_endCharpolyRev_le [FiniteDimensional K M] (f : Module.End K M) :
    (endCharpolyRev f).natDegree ≤ Module.finrank K M := by
  rw [endCharpolyRev, Polynomial.reverse_natDegree, ← LinearMap.charpoly_natDegree f]
  exact Nat.sub_le _ _
/-- Exact degree for automorphisms: `deg (det(1 - X · e)) = dim M` for `e : M ≃ₗ[K] M`. -/
theorem natDegree_endCharpolyRev_of_equiv [FiniteDimensional K M] (e : M ≃ₗ[K] M) :
    (endCharpolyRev e.toLinearMap).natDegree = Module.finrank K M := by
  let b := Module.finBasis K M
  have hAB : LinearMap.toMatrix b b e.toLinearMap * LinearMap.toMatrix b b e.symm.toLinearMap = 1 :=
    by rw [← LinearMap.toMatrix_mul, show e.toLinearMap * e.symm.toLinearMap = LinearMap.id by
      ext v; simp, LinearMap.toMatrix_id]
  have hdet_ne : (LinearMap.toMatrix b b e.toLinearMap).det ≠ 0 := fun h0 => by
    have := congr_arg Matrix.det hAB
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this; exact zero_ne_one this
  have hc0 : e.toLinearMap.charpoly.coeff 0 ≠ 0 := by
    rw [← e.toLinearMap.charpoly_toMatrix b]; intro h0
    have hd := Matrix.det_eq_sign_charpoly_coeff (LinearMap.toMatrix b b e.toLinearMap)
    rw [h0, mul_zero] at hd; exact hdet_ne hd
  rw [endCharpolyRev, Polynomial.reverse_natDegree,
    Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr hc0), Nat.sub_zero,
    LinearMap.charpoly_natDegree]
/-- Invariance of `endCharpolyRev` under conjugation by a linear equivalence. -/
theorem endCharpolyRev_conj [FiniteDimensional K M₁] [FiniteDimensional K M₂]
    (e : M₁ ≃ₗ[K] M₂) (f : Module.End K M₁) : endCharpolyRev (e.conj f) = endCharpolyRev f := by
  rw [endCharpolyRev, endCharpolyRev, LinearEquiv.charpoly_conj]
/-- Multiplicativity of `endCharpolyRev` on direct sums (`prodMap`). -/
theorem endCharpolyRev_prodMap [FiniteDimensional K M₁] [FiniteDimensional K M₂]
    (f₁ : Module.End K M₁) (f₂ : Module.End K M₂) :
    endCharpolyRev (f₁.prodMap f₂) = endCharpolyRev f₁ * endCharpolyRev f₂ := by
  let b₁ := Module.finBasis K M₁; let b₂ := Module.finBasis K M₂
  let A₁ := LinearMap.toMatrix b₁ b₁ f₁; let A₂ := LinearMap.toMatrix b₂ b₂ f₂
  rw [endCharpolyRev_eq_matrix_charpolyRev (b₁.prod b₂), endCharpolyRev_eq_matrix_charpolyRev b₁,
    endCharpolyRev_eq_matrix_charpolyRev b₂, LinearMap.toMatrix_prodMap]
  change (1 - (X : K[X]) • (Matrix.fromBlocks A₁ 0 0 A₂).map C).det =
    (1 - (X : K[X]) • A₁.map C).det * (1 - (X : K[X]) • A₂.map C).det
  have hblk : (1 - (X : K[X]) • (Matrix.fromBlocks A₁ 0 0 A₂).map C) =
      Matrix.fromBlocks (1 - (X : K[X]) • A₁.map C) 0 0 (1 - (X : K[X]) • A₂.map C) := by
    simp only [Matrix.fromBlocks_map, Matrix.map_zero (f := (C : K → K[X])) (map_zero C),
      Matrix.fromBlocks_smul, smul_zero, sub_eq_add_neg, ← Matrix.fromBlocks_one,
      Matrix.fromBlocks_neg, neg_zero, Matrix.fromBlocks_add, add_zero]
  rw [hblk, Matrix.det_fromBlocks_zero₂₁]
/-- Scaling an endomorphism scales `X`: `det(1 - X · (c • f)) = det(1 - (c X) · f)`. -/
theorem endCharpolyRev_smul [FiniteDimensional K M] (c : K) (f : Module.End K M) :
    endCharpolyRev (c • f) = (endCharpolyRev f).comp (C c * X) := by
  let b := Module.finBasis K M; let A := LinearMap.toMatrix b b f
  rw [endCharpolyRev_eq_matrix_charpolyRev b, endCharpolyRev_eq_matrix_charpolyRev b, map_smul]
  change (1 - (X : K[X]) • (c • A).map C).det =
    (Polynomial.eval₂RingHom C (C c * X)) (1 - (X : K[X]) • A.map C).det
  rw [RingHom.map_det]; congr 1
  apply Matrix.ext; intro i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.one_apply,
    Matrix.smul_apply, smul_eq_mul, map_sub, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_mul,
    Polynomial.eval₂_X, Polynomial.eval₂_C]
  by_cases hij : i = j
  · subst hij; simp only [ite_true, Polynomial.eval₂_one, map_mul]; ring
  · simp only [hij, ite_false, Polynomial.eval₂_zero, map_mul]; ring
/-- Scalar multiplication by `c • id` has `endCharpolyRev (c • id) = (1 - C c * X) ^ dim M`. -/
theorem endCharpolyRev_smul_id [FiniteDimensional K M] (c : K) :
    endCharpolyRev (c • (LinearMap.id : Module.End K M)) =
      (1 - C c * X) ^ Module.finrank K M := by
  let b := Module.finBasis K M; let d := Module.finrank K M
  rw [endCharpolyRev_eq_matrix_charpolyRev b, map_smul, LinearMap.toMatrix_id]
  change ((1 : Matrix (Fin d) (Fin d) K[X]) -
    (X : K[X]) • (c • (1 : Matrix (Fin d) (Fin d) K)).map C).det = (1 - C c * X) ^ d
  have hdiag : ((1 : Matrix (Fin d) (Fin d) K[X]) -
      (X : K[X]) • (c • (1 : Matrix (Fin d) (Fin d) K)).map C) =
      Matrix.diagonal (fun _ : Fin d => 1 - C c * X) := by
    apply Matrix.ext; intro i j
    simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.map_apply,
      smul_eq_mul, Matrix.diagonal_apply]
    split_ifs
    · simp only [mul_one]; ring
    · simp
  rw [hdiag, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
/-- On a 1-dimensional space, `endCharpolyRev (c • id) = 1 - C c * X`. -/
theorem endCharpolyRev_smul_id_of_finrank_one [FiniteDimensional K M]
    (h1 : Module.finrank K M = 1) (c : K) :
    endCharpolyRev (c • (LinearMap.id : Module.End K M)) = 1 - C c * X := by
  rw [endCharpolyRev_smul_id, h1, pow_one]
/-- `endCharpolyRev 0 = 1`. -/
@[simp] theorem endCharpolyRev_zero [FiniteDimensional K M] :
    endCharpolyRev (0 : Module.End K M) = 1 := by
  rw [show (0 : Module.End K M) = (0 : K) • LinearMap.id by simp, endCharpolyRev_smul_id]; simp
/-- On a trivial (subsingleton) space, `endCharpolyRev f = 1`. -/
theorem endCharpolyRev_of_subsingleton [FiniteDimensional K M] [Subsingleton M]
    (f : Module.End K M) : endCharpolyRev f = 1 := by
  rw [Subsingleton.elim f 0, endCharpolyRev_zero]
/-- For any nilpotent matrix `T` over a field `F`, `det (1 + T) = 1`. -/
theorem matrix_det_one_add_of_isNilpotent {F : Type*} [Field F] {n : Type*} [DecidableEq n]
    [Fintype n] {T : Matrix n n F} (hT : IsNilpotent T) : (1 + T).det = 1 := by
  obtain ⟨r, _, hr⟩ := Polynomial.isUnit_iff.mp (Matrix.isUnit_charpolyRev_of_isNilpotent hT)
  have hr1 : r = 1 := by
    have := Matrix.eval_charpolyRev (M := T); rw [← hr, Polynomial.eval_C] at this; exact this
  have hrev1 : T.charpolyRev = 1 := by rw [← hr, hr1, map_one]
  have hev := congr_arg (Polynomial.eval (-1 : F)) hrev1
  change Polynomial.evalRingHom (-1 : F)
    ((1 : Matrix n n F[X]) - (X : F[X]) • T.map C).det = Polynomial.eval (-1 : F) 1 at hev
  rw [RingHom.map_det, Polynomial.eval_one] at hev
  have hmap : (Polynomial.evalRingHom (-1 : F)).mapMatrix
      ((1 : Matrix n n F[X]) - (X : F[X]) • T.map C) = 1 + T := by
    apply Matrix.ext; intro i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.add_apply,
      Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, map_sub, Polynomial.coe_evalRingHom,
      Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
    split_ifs <;> simp
  rwa [hmap] at hev
/-- Commuting nilpotent perturbation invariance: `(A + N).charpoly = A.charpoly`. -/
theorem end_charpoly_add_nilpotent_of_commute [FiniteDimensional K M]
    (A N : Module.End K M) (hcomm : Commute A N) (hN : IsNilpotent N) :
    (A + N).charpoly = A.charpoly := by
  let b := Module.finBasis K M; let d := Module.finrank K M
  let MA := LinearMap.toMatrix b b A; let MN := LinearMap.toMatrix b b N
  have hcommM : Commute MA MN := by
    change LinearMap.toMatrix b b A * LinearMap.toMatrix b b N =
      LinearMap.toMatrix b b N * LinearMap.toMatrix b b A
    rw [← LinearMap.toMatrix_mul, ← LinearMap.toMatrix_mul, hcomm.eq]
  have hnilM : IsNilpotent MN := let ⟨m, hm⟩ := hN; ⟨m, by
    change (LinearMap.toMatrixAlgEquiv b N) ^ m = 0; rw [← map_pow, hm, map_zero]⟩
  rw [← (A + N).charpoly_toMatrix b, ← A.charpoly_toMatrix b, map_add]
  let F := FractionRing K[X]; let ι : K[X] →+* F := algebraMap K[X] F
  apply IsFractionRing.injective K[X] F
  change ι (Matrix.charmatrix (MA + MN)).det = ι (Matrix.charmatrix MA).det
  rw [RingHom.map_det, RingHom.map_det]
  let P : Matrix (Fin d) (Fin d) F := ι.mapMatrix (Matrix.charmatrix MA)
  let Q : Matrix (Fin d) (Fin d) F := -(ι.mapMatrix (C.mapMatrix MN))
  have hPQ_add : ι.mapMatrix (Matrix.charmatrix (MA + MN)) = P + Q := by
    apply Matrix.ext; intro i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.neg_apply,
      P, Q, Matrix.charmatrix, Matrix.sub_apply, map_add, map_sub]; ring
  have hP_unit : IsUnit P := (Matrix.isUnit_iff_isUnit_det P).mpr <| by
    rw [show P.det = ι MA.charpoly by rw [← RingHom.map_det]; rfl, isUnit_iff_ne_zero]; intro h0
    exact MA.charpoly_monic.ne_zero (IsFractionRing.injective K[X] F (by rwa [map_zero]))
  obtain ⟨uP, huP⟩ := hP_unit
  have hcomm_PQ : Commute P Q := by
    have h1 : Commute (Matrix.charmatrix MA) (C.mapMatrix MN) :=
      (show Commute (Matrix.diagonal (fun _ : Fin d => (X : K[X]))) (C.mapMatrix MN) by
        apply Matrix.ext; intro i j
        simp only [Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul, mul_ite, mul_zero,
          Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]; ring).sub_left
        (by change C.mapMatrix MA * C.mapMatrix MN = C.mapMatrix MN * C.mapMatrix MA
            rw [← map_mul C.mapMatrix, ← map_mul C.mapMatrix, hcommM.eq])
    exact (show Commute P (ι.mapMatrix (C.mapMatrix MN)) by
      change ι.mapMatrix (Matrix.charmatrix MA) * ι.mapMatrix (C.mapMatrix MN) =
        ι.mapMatrix (C.mapMatrix MN) * ι.mapMatrix (Matrix.charmatrix MA)
      rw [← map_mul ι.mapMatrix, ← map_mul ι.mapMatrix, h1.eq]).neg_right
  have hcomm_invQ : Commute (uP.inv : Matrix (Fin d) (Fin d) F) Q := by
    change uP.inv * Q = Q * uP.inv
    calc uP.inv * Q = uP.inv * (Q * (P * uP.inv)) := by rw [← huP, uP.val_inv, mul_one]
      _ = (uP.inv * P) * Q * uP.inv := by
        rw [← mul_assoc Q, ← hcomm_PQ.eq, ← mul_assoc, ← mul_assoc]
      _ = Q * uP.inv := by rw [← huP, uP.inv_val, one_mul]
  have hQ_nil : IsNilpotent Q := let ⟨m, hm⟩ := hnilM; ⟨m, by
    rw [show Q = (-1 : F) • ι.mapMatrix (C.mapMatrix MN) by apply Matrix.ext; intro i j; simp [Q],
      smul_pow, ← map_pow ι.mapMatrix, ← map_pow C.mapMatrix, hm, map_zero, map_zero, smul_zero]⟩
  rw [hPQ_add, show P + Q = P * (1 + uP.inv * Q) by
      rw [mul_add, mul_one, ← mul_assoc, ← huP, uP.val_inv, one_mul],
    Matrix.det_mul, matrix_det_one_add_of_isNilpotent (hcomm_invQ.isNilpotent_mul_left hQ_nil),
    mul_one]
/-- Unipotent invariance of `endCharpolyRev`: if `Commute s u` and `IsNilpotent (u - 1)`, then
`endCharpolyRev (s * u) = endCharpolyRev s`. -/
theorem endCharpolyRev_mul_unipotent [FiniteDimensional K M]
    (s u : Module.End K M) (hcomm : Commute s u) (hunip : IsNilpotent (u - 1)) :
    endCharpolyRev (s * u) = endCharpolyRev s := by
  have hsu : s * u = s + s * (u - 1) := by rw [mul_sub, mul_one, add_sub_cancel]
  have hcomm' : Commute s (s * (u - 1)) :=
    (Commute.refl s).mul_right (hcomm.sub_right (Commute.one_right s))
  have hnil : IsNilpotent (s * (u - 1)) :=
    (hcomm.sub_right (Commute.one_right s)).isNilpotent_mul_left hunip
  rw [endCharpolyRev, endCharpolyRev, hsu, end_charpoly_add_nilpotent_of_commute s _ hcomm' hnil]

variable {W : Type*} [Group W] {ν : W →* Kˣ}
variable {V : Type*} [AddCommGroup V] [Module K V]
variable {V₁ : Type*} [AddCommGroup V₁] [Module K V₁]
variable {V₂ : Type*} [AddCommGroup V₂] [Module K V₂]

namespace WDRep
/-- The local Euler polynomial `P_V(X) = det(1 - X · ρ(frob) | V^{I, N=0}) ∈ K[X]`
(Deligne 1973 §8.12, Tate 1979 §4.1.6). -/
@[expose] def localEulerPoly [FiniteDimensional K V] (R : WDRep K ν V) (I : Subgroup W)
    [I.Normal] (frob : W) : K[X] :=
  endCharpolyRev (R.inertiaMonodromyAction I frob).toLinearMap
/-- Constant term of `P_V(X)` is `1`. -/
@[simp] theorem localEulerPoly_coeff_zero [FiniteDimensional K V] (R : WDRep K ν V)
    (I : Subgroup W) [I.Normal] (frob : W) : (R.localEulerPoly I frob).coeff 0 = 1 :=
  coeff_zero_endCharpolyRev _
/-- Evaluation at `0`: `P_V(0) = 1`. -/
@[simp] theorem localEulerPoly_eval_zero [FiniteDimensional K V] (R : WDRep K ν V)
    (I : Subgroup W) [I.Normal] (frob : W) : (R.localEulerPoly I frob).eval 0 = 1 :=
  eval_zero_endCharpolyRev _
/-- Degree bound: `deg P_V(X) ≤ dim V^{I, N=0}`. -/
theorem localEulerPoly_natDegree_le [FiniteDimensional K V] (R : WDRep K ν V)
    (I : Subgroup W) [I.Normal] (frob : W) :
    (R.localEulerPoly I frob).natDegree ≤ Module.finrank K (R.inertiaMonodromyFixed I) :=
  natDegree_endCharpolyRev_le _
/-- Exact degree: `deg P_V(X) = dim V^{I, N=0}` because `ρ(frob)` is invertible. -/
theorem localEulerPoly_natDegree_eq [FiniteDimensional K V] (R : WDRep K ν V)
    (I : Subgroup W) [I.Normal] (frob : W) :
    (R.localEulerPoly I frob).natDegree = Module.finrank K (R.inertiaMonodromyFixed I) :=
  natDegree_endCharpolyRev_of_equiv (R.inertiaMonodromyAction I frob)
/-- `P_V(X) = 1` if and only if `V^{I, N=0} = ⊥`. -/
theorem localEulerPoly_eq_one_iff [FiniteDimensional K V] (R : WDRep K ν V)
    (I : Subgroup W) [I.Normal] (frob : W) :
    R.localEulerPoly I frob = 1 ↔ R.inertiaMonodromyFixed I = ⊥ :=
  ⟨fun h1 =>
    Submodule.finrank_eq_zero.mp (by rw [← R.localEulerPoly_natDegree_eq I frob, h1]; simp),
   fun hbot => by
    have : Subsingleton (R.inertiaMonodromyFixed I) := ⟨fun a b => Subtype.ext <|
      ((Submodule.mem_bot K).mp (hbot ▸ a.2)).trans ((Submodule.mem_bot K).mp (hbot ▸ b.2)).symm⟩
    exact endCharpolyRev_of_subsingleton _⟩
/-- Independence of the lift of Frobenius modulo `I`. -/
theorem localEulerPoly_eq_of_leftCoset [FiniteDimensional K V] (R : WDRep K ν V)
    (I : Subgroup W) [I.Normal] {frob₁ frob₂ : W} (h : frob₁⁻¹ * frob₂ ∈ I) :
    R.localEulerPoly I frob₁ = R.localEulerPoly I frob₂ := by
  rw [localEulerPoly, localEulerPoly, R.inertiaMonodromyAction_eq_of_leftCoset I h]
/-- Conjugation invariance: `P_V(X)` is unchanged by replacing `frob` with `w * frob * w⁻¹`. -/
theorem localEulerPoly_conj [FiniteDimensional K V] (R : WDRep K ν V)
    (I : Subgroup W) [I.Normal] (w frob : W) :
    R.localEulerPoly I (w * frob * w⁻¹) = R.localEulerPoly I frob := by
  rw [localEulerPoly, localEulerPoly,
    show (R.inertiaMonodromyAction I (w * frob * w⁻¹)).toLinearMap =
      (R.inertiaMonodromyAction I w).conj (R.inertiaMonodromyAction I frob).toLinearMap by
      ext v; simp [LinearEquiv.conj_apply], endCharpolyRev_conj]
/-- Exact multiplicativity on direct sums: `P_{R₁ ⊕ R₂}(X) = P_{R₁}(X) * P_{R₂}(X)`. -/
theorem localEulerPoly_directSum [FiniteDimensional K V₁] [FiniteDimensional K V₂]
    (R₁ : WDRep K ν V₁) (R₂ : WDRep K ν V₂) (I : Subgroup W) [I.Normal] (frob : W) :
    (R₁.directSum R₂).localEulerPoly I frob =
      R₁.localEulerPoly I frob * R₂.localEulerPoly I frob := by
  rw [localEulerPoly, localEulerPoly, localEulerPoly,
    ← endCharpolyRev_conj (R₁.directSumInertiaMonodromyEquiv R₂ I),
    R₁.directSumInertiaMonodromyEquiv_conj R₂ I frob, endCharpolyRev_prodMap]
/-- Exact Tate-twist scaling: when `I ≤ ker ν`, `P_{R(n)}(X) = P_R(ν(frob)^n · X)`. -/
theorem localEulerPoly_tateTwist [FiniteDimensional K V] (R : WDRep K ν V)
    (I : Subgroup W) [I.Normal] (hI : I ≤ ν.ker) (n : ℤ) (frob : W) :
    (R.tateTwist n).localEulerPoly I frob =
      (R.localEulerPoly I frob).comp (C ((ν frob : K) ^ n) * X) := by
  rw [localEulerPoly, localEulerPoly,
    ← endCharpolyRev_conj (LinearEquiv.ofEq _ _ (R.inertiaMonodromyFixed_tateTwist I hI n)),
    R.inertiaMonodromyAction_tateTwist I hI n frob, endCharpolyRev_smul]
/-- Explicit `q^{-n} X` form of Tate-twist scaling when `ν(frob) = q⁻¹`. -/
theorem localEulerPoly_tateTwist_inv_nat [FiniteDimensional K V] (R : WDRep K ν V)
    (I : Subgroup W) [I.Normal] (hI : I ≤ ν.ker) (n : ℤ) (frob : W) {q : ℕ}
    (hν : (ν frob : K) = (q : K)⁻¹) :
    (R.tateTwist n).localEulerPoly I frob =
      (R.localEulerPoly I frob).comp (C (((q : K)⁻¹) ^ n) * X) := by
  rw [R.localEulerPoly_tateTwist I hI n frob, hν]
/-- Invariance of the local Euler polynomial under Frobenius-semisimplification over any
perfect field `K`: `P_{R^{ss}}(X) = P_R(X)`. -/
theorem localEulerPoly_frobSemisimplify [PerfectField K] [FiniteDimensional K V]
    (R : WDRep K ν V) (deg : W →* Multiplicative ℤ) (frob : W)
    (hfrob : deg frob = Multiplicative.ofAdd 1)
    (hcomm : ∀ w : W, Commute (R.rho w) (unipotentPart (R.rho frob)))
    (I : Subgroup W) [I.Normal] (hI : ∀ i ∈ I, deg i = 1) :
    (R.frobSemisimplify deg frob hcomm).localEulerPoly I frob = R.localEulerPoly I frob := by
  let S := R.inertiaMonodromyFixed I
  let eEq : (R.frobSemisimplify deg frob hcomm).inertiaMonodromyFixed I ≃ₗ[K] S :=
    LinearEquiv.ofEq _ _ (R.inertiaMonodromyFixed_frobSemisimplify deg frob hcomm I hI)
  let sS : Module.End K S :=
    eEq.conj ((R.frobSemisimplify deg frob hcomm).inertiaMonodromyAction I frob).toLinearMap
  have hu_mem : ∀ v ∈ S, unipotentPart (R.rho frob) v ∈ S := fun v hv =>
    ⟨fun w hw => by
      have hc := LinearEquiv.congr_fun (hcomm w).eq v
      change R.rho w (unipotentPart (R.rho frob) v) = unipotentPart (R.rho frob) (R.rho w v) at hc
      rw [hc, hv.1 w hw],
     by have hc := LinearMap.congr_fun (unipotentPart_commute_of_conj_smul (R.rho frob) R.monodromy
          (ν frob) (R.comm_monodromy frob)).eq v
        change unipotentPart (R.rho frob) (R.monodromy v) =
          R.monodromy (unipotentPart (R.rho frob) v) at hc
        change R.monodromy (unipotentPart (R.rho frob) v) = 0
        rw [← hc, hv.2, map_zero]⟩
  let uS : Module.End K S :=
    ⟨⟨fun v => ⟨unipotentPart (R.rho frob) v.1, hu_mem v.1 v.2⟩,
      fun _ _ => Subtype.ext (map_add _ _ _)⟩, fun _ _ => Subtype.ext (map_smul _ _ _)⟩
  have hprod : (R.inertiaMonodromyAction I frob).toLinearMap = sS * uS := by
    ext ⟨v, _⟩
    change R.rho frob v =
      (R.frobSemisimplify deg frob hcomm).rho frob (unipotentPart (R.rho frob) v)
    rw [R.frobSemisimplify_rho_frob deg frob hfrob hcomm]
    exact (LinearEquiv.congr_fun (semisimplePart_mul_unipotentPart (R.rho frob)) v).symm
  have hcomm_su : Commute sS uS := by
    ext ⟨v, _⟩
    change (R.frobSemisimplify deg frob hcomm).rho frob (unipotentPart (R.rho frob) v) =
      unipotentPart (R.rho frob) ((R.frobSemisimplify deg frob hcomm).rho frob v)
    rw [R.frobSemisimplify_rho_frob deg frob hfrob hcomm]
    exact LinearEquiv.congr_fun (commute_semisimplePart_unipotentPart (R.rho frob)).eq v
  have hunip : IsNilpotent (uS - 1) := by
    obtain ⟨m, hm⟩ := unipotentPart_sub_one_isNilpotent (R.rho frob)
    have hpow : ∀ (k : ℕ) (v : S), (((uS - 1) ^ k) v).1 =
        (((unipotentPart (R.rho frob) : Module.End K V) - 1) ^ k) v.1 := fun k => by
      induction k with | zero => intro _; rfl | succ k ih =>
        intro v; rw [pow_succ, pow_succ]; exact ih ((uS - 1) v)
    exact ⟨m, by ext ⟨v, hv⟩; change (((uS - 1) ^ m) ⟨v, hv⟩).1 = 0; rw [hpow, hm]; rfl⟩
  rw [localEulerPoly, localEulerPoly, ← endCharpolyRev_conj eEq]
  change endCharpolyRev sS = endCharpolyRev (R.inertiaMonodromyAction I frob).toLinearMap
  rw [hprod, endCharpolyRev_mul_unipotent sS uS hcomm_su hunip]
/-- Unramified 1-dimensional character `(χ, 0)` has `P_χ(X) = 1 - χ(frob) X`. -/
theorem localEulerPoly_ofChar_of_le (χ : W →* Kˣ) (I : Subgroup W) [I.Normal]
    (hI : I ≤ χ.ker) (frob : W) :
    (ofChar K ν χ).localEulerPoly I frob = 1 - C (χ frob : K) * X := by
  rw [localEulerPoly, show ((ofChar K ν χ).inertiaMonodromyAction I frob).toLinearMap =
      (χ frob : K) • LinearMap.id by ext ⟨_, _⟩; rfl,
    endCharpolyRev_smul_id_of_finrank_one (by
      rw [inertiaMonodromyFixed_ofChar, inertiaFixed_ofChar_of_le χ hI, finrank_top,
        Module.finrank_self])]
/-- Ramified 1-dimensional character `(χ, 0)` has `P_χ(X) = 1`. -/
theorem localEulerPoly_ofChar_of_not_le (χ : W →* Kˣ) (I : Subgroup W) [I.Normal]
    (hI : ¬ I ≤ χ.ker) (frob : W) : (ofChar K ν χ).localEulerPoly I frob = 1 :=
  (ofChar K ν χ).localEulerPoly_eq_one_iff I frob |>.mpr <| by
    rw [inertiaMonodromyFixed_ofChar, inertiaFixed_ofChar_of_not_le χ hI]
/-- Local Euler polynomial of the trivial representation is `1 - X`. -/
theorem localEulerPoly_trivial (I : Subgroup W) [I.Normal] (frob : W) :
    (trivial K ν).localEulerPoly I frob = 1 - X := by
  simpa only [trivial, MonoidHom.one_apply, Units.val_one, map_one, one_mul] using
    localEulerPoly_ofChar_of_le (ν := ν) (1 : W →* Kˣ) I (fun _ _ => rfl) frob
/-- Twisting by an unramified character `χ` (`I ≤ ker χ`) scales `X ↦ χ(frob) · X`. -/
theorem localEulerPoly_twistByChar [FiniteDimensional K V] (R : WDRep K ν V) (χ : W →* Kˣ)
    (I : Subgroup W) [I.Normal] (hI : I ≤ χ.ker) (frob : W) :
    (R.twistByChar χ).localEulerPoly I frob =
      (R.localEulerPoly I frob).comp (C (χ frob : K) * X) := by
  rw [localEulerPoly, localEulerPoly,
    ← endCharpolyRev_conj (LinearEquiv.ofEq _ _ (R.inertiaMonodromyFixed_twistByChar χ hI)),
    R.inertiaMonodromyAction_twistByChar χ hI frob, endCharpolyRev_smul]
end WDRep

/-- Invariance of the local Euler polynomial under Weil–Deligne isomorphism. -/
theorem WDIso.localEulerPoly_eq [FiniteDimensional K V₁] [FiniteDimensional K V₂]
    {R₁ : WDRep K ν V₁} {R₂ : WDRep K ν V₂} (e : WDIso R₁ R₂)
    (I : Subgroup W) [I.Normal] (frob : W) :
    R₁.localEulerPoly I frob = R₂.localEulerPoly I frob := by
  rw [WDRep.localEulerPoly, WDRep.localEulerPoly,
    ← endCharpolyRev_conj (e.inertiaMonodromyEquiv I), e.inertiaMonodromyEquiv_conj I frob]
/-- Tensoring with an unramified character `(χ, 0)` scales `X ↦ χ(frob) · X`. -/
theorem WDRep.localEulerPoly_tensor_ofChar [FiniteDimensional K V] (R : WDRep K ν V)
    (χ : W →* Kˣ) (I : Subgroup W) [I.Normal] (hI : I ≤ χ.ker) (frob : W) :
    (R.tensor (WDRep.ofChar K ν χ)).localEulerPoly I frob =
      (R.localEulerPoly I frob).comp (C (χ frob : K) * X) :=
  (R.tensorOfCharIso χ).localEulerPoly_eq I frob |>.trans (R.localEulerPoly_twistByChar χ I hI frob)
end LocalEulerPoly

/-! ### 3. Steinberg Representations `Sp(n)`, Twists `Sp(n) ⊗ χ`, and Monodromy Weight Filtration -/
section Steinberg
variable {K : Type*} [Field K] {W : Type*} [Group W] {ν : W →* Kˣ}
/-- Exact characterization of `ker (specialMonodromy K n)`: coordinates `< n - 1` vanish. -/
theorem mem_ker_specialMonodromy_iff (n : ℕ+) (v : Fin n → K) :
    v ∈ LinearMap.ker (specialMonodromy K n) ↔ ∀ i : Fin n, (i : ℕ) + 1 < (n : ℕ) → v i = 0 := by
  rw [LinearMap.mem_ker]; constructor
  · intro hv i hi
    have h := congr_fun hv ⟨(i : ℕ) + 1, hi⟩; rw [specialMonodromy_apply] at h
    simpa only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
      Nat.add_sub_cancel, LinearMap.zero_apply, Pi.zero_apply] using h
  · intro hv; funext j; rw [specialMonodromy_apply]; split_ifs with hj0
    · rfl
    · exact hv ⟨(j : ℕ) - 1, by have := j.isLt; omega⟩ (by dsimp; have := j.isLt; omega)
/-- Canonical 1D equivalence `ker (specialMonodromy K n) ≃ₗ[K] K` via the last coordinate. -/
@[expose] def specialMonodromyKerEquiv (K : Type*) [Field K] (n : ℕ+) :
    LinearMap.ker (specialMonodromy K n) ≃ₗ[K] K :=
  ⟨⟨⟨fun v => v.1 ⟨(n : ℕ) - 1, by have := n.pos; omega⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩,
    fun c => ⟨Pi.single (M := fun _ : Fin n => K) ⟨(n : ℕ) - 1, by have := n.pos; omega⟩ c,
      (mem_ker_specialMonodromy_iff n _).mpr fun i hi => Pi.single_eq_of_ne
        (M := fun _ : Fin n => K)
        (fun h => by have := congr_arg Fin.val h; dsimp at this; omega) c⟩,
    fun v => Subtype.ext <| funext fun i => by
      by_cases hi : i = ⟨(n : ℕ) - 1, by have := n.pos; omega⟩
      · subst hi; exact Pi.single_eq_same (M := fun _ : Fin n => K) _ _
      · dsimp; rw [Pi.single_eq_of_ne (M := fun _ : Fin n => K) hi]
        have hlt : (i : ℕ) + 1 < (n : ℕ) := by
          have := i.isLt; have hne : (i : ℕ) ≠ (n : ℕ) - 1 := fun h => hi (Fin.ext h); omega
        exact ((mem_ker_specialMonodromy_iff n v.1).mp v.2 i hlt).symm,
    fun c => Pi.single_eq_same (M := fun _ : Fin n => K) _ c⟩
/-- Exact kernel dimension of `Sp(n)`: `dim (ker N) = 1` for every `n : ℕ+`. -/
theorem finrank_ker_specialMonodromy (n : ℕ+) :
    Module.finrank K (LinearMap.ker (specialMonodromy K n)) = 1 := by
  rw [(specialMonodromyKerEquiv K n).finrank_eq, Module.finrank_self]
/-- Exact rank of `Sp(n)`: `dim (range N) = n - 1` for every `n : ℕ+`. -/
theorem finrank_range_specialMonodromy (n : ℕ+) :
    Module.finrank K (LinearMap.range (specialMonodromy K n)) = (n : ℕ) - 1 := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (specialMonodromy K n)
  rw [Module.finrank_fin_fun, finrank_ker_specialMonodromy] at hrn; omega
/-- Exact `W`-eigenvalue on `ker N` of `Sp(n)`: `ρ(w)` acts by `ν(w)^{n - 1}`. -/
theorem specialRep_rho_of_mem_ker (n : ℕ+) (w : W) {v : Fin n → K}
    (hv : v ∈ LinearMap.ker (specialMonodromy K n)) :
    (specialRep K ν n).rho w v = ((ν w : K) ^ ((n : ℕ) - 1)) • v := by
  funext i; rw [specialRep_rho_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hi : (i : ℕ) + 1 < (n : ℕ)
  · rw [(mem_ker_specialMonodromy_iff n v).mp hv i hi, mul_zero, mul_zero]
  · rw [show (i : ℕ) = (n : ℕ) - 1 by have := i.isLt; omega]
/-- When `I ≤ ker ν`, inertia acts trivially on `Sp(n)`: `Sp(n)^I = ⊤`. -/
theorem specialRep_inertiaFixed_eq_top (n : ℕ+) {I : Subgroup W} (hI : I ≤ ν.ker) :
    (specialRep K ν n).inertiaFixed I = ⊤ :=
  eq_top_iff.mpr fun _ _ i hi => funext fun _ => by
    rw [specialRep_rho_apply, congr_arg Units.val (hI hi), Units.val_one, one_pow, one_mul]
/-- When `I ≤ ker ν`, `Sp(n)^{I, N=0} = ker N`. -/
theorem specialRep_inertiaMonodromyFixed_eq_ker (n : ℕ+) {I : Subgroup W} (hI : I ≤ ν.ker) :
    (specialRep K ν n).inertiaMonodromyFixed I = LinearMap.ker (specialMonodromy K n) := by
  rw [WDRep.inertiaMonodromyFixed, specialRep_inertiaFixed_eq_top n hI, top_inf_eq]; rfl
/-- When `I ≤ ker ν`, `dim Sp(n)^{I, N=0} = 1`. -/
theorem finrank_specialRep_inertiaMonodromyFixed (n : ℕ+) {I : Subgroup W} (hI : I ≤ ν.ker) :
    Module.finrank K ((specialRep K ν n).inertiaMonodromyFixed I) = 1 := by
  rw [specialRep_inertiaMonodromyFixed_eq_ker n hI, finrank_ker_specialMonodromy]
/-- Local Euler polynomial of `Sp(n)`: `P_{Sp(n)}(X) = 1 - ν(frob)^{n - 1} X`. -/
theorem localEulerPoly_specialRep (n : ℕ+) (I : Subgroup W) [I.Normal]
    (hI : I ≤ ν.ker) (frob : W) :
    (specialRep K ν n).localEulerPoly I frob = 1 - C ((ν frob : K) ^ ((n : ℕ) - 1)) * X := by
  rw [WDRep.localEulerPoly,
    show ((specialRep K ν n).inertiaMonodromyAction I frob).toLinearMap =
      ((ν frob : K) ^ ((n : ℕ) - 1)) • LinearMap.id by
      ext ⟨v, hv⟩; exact congr_fun (specialRep_rho_of_mem_ker (ν := ν) n frob hv.2) _,
    endCharpolyRev_smul_id_of_finrank_one (finrank_specialRep_inertiaMonodromyFixed (ν := ν) n hI)]
/-- Explicit `q^{-(n - 1)} X` Euler factor for `Sp(n)` when `ν(frob) = q⁻¹`. -/
theorem localEulerPoly_specialRep_inv_nat (n : ℕ+) (I : Subgroup W) [I.Normal]
    (hI : I ≤ ν.ker) (frob : W) {q : ℕ} (hν : (ν frob : K) = (q : K)⁻¹) :
    (specialRep K ν n).localEulerPoly I frob = 1 - C (((q : K)⁻¹) ^ ((n : ℕ) - 1)) * X := by
  rw [localEulerPoly_specialRep n I hI frob, hν]
/-- Twisted Steinberg representation `Sp(n) ⊗ χ` realized directly on `Fin n → K`. -/
@[expose] def twistedSpecialRep (K : Type*) [Field K] {W : Type*} [Group W]
    (ν χ : W →* Kˣ) (n : ℕ+) : WDRep K ν (Fin n → K) := (specialRep K ν n).twistByChar χ
/-- Canonical Weil–Deligne isomorphism `Sp(n) ⊗ χ ≃ (specialRep K ν n).tensor (ofChar K ν χ)`. -/
@[expose] def twistedSpecialRepIsoTensor (χ : W →* Kˣ) (n : ℕ+) :
    WDIso (twistedSpecialRep K ν χ n) ((specialRep K ν n).tensor (WDRep.ofChar K ν χ)) :=
  ((specialRep K ν n).tensorOfCharIso χ).symm
/-- Local Euler factor of unramified `Sp(n) ⊗ χ`: `1 - χ(frob) ν(frob)^{n - 1} X`. -/
theorem localEulerPoly_twistedSpecialRep_of_le (χ : W →* Kˣ) (n : ℕ+) (I : Subgroup W)
    [I.Normal] (hνI : I ≤ ν.ker) (hχI : I ≤ χ.ker) (frob : W) :
    (twistedSpecialRep K ν χ n).localEulerPoly I frob =
      1 - C ((χ frob : K) * (ν frob : K) ^ ((n : ℕ) - 1)) * X := by
  rw [twistedSpecialRep, WDRep.localEulerPoly_twistByChar _ χ I hχI frob,
    localEulerPoly_specialRep n I hνI frob]
  simp only [Polynomial.sub_comp, Polynomial.one_comp, Polynomial.mul_comp, Polynomial.C_comp,
    Polynomial.X_comp, map_mul]; ring
/-- When `I ≤ ker ν` and `χ` is nontrivial on `I`, `(Sp(n) ⊗ χ)^I = ⊥`. -/
theorem twistedSpecialRep_inertiaFixed_of_not_le (χ : W →* Kˣ) (n : ℕ+) {I : Subgroup W}
    (hνI : I ≤ ν.ker) (hχI : ¬ I ≤ χ.ker) :
    (twistedSpecialRep K ν χ n).inertiaFixed I = ⊥ := by
  rw [eq_bot_iff]; intro v hv; rw [Submodule.mem_bot]
  have ⟨i, hi, hne⟩ : ∃ i ∈ I, (χ i : K) ≠ 1 := by
    by_contra hall; push Not at hall; exact hχI fun i hi => Units.ext (hall i hi)
  funext j; have h1 := congr_fun (hv i hi) j
  rw [twistedSpecialRep, WDRep.twistByChar_rho_apply, Pi.smul_apply, smul_eq_mul,
    specialRep_rho_apply, congr_arg Units.val (hνI hi), Units.val_one, one_pow, one_mul] at h1
  exact (mul_eq_zero.mp (by rw [sub_mul, one_mul, sub_eq_zero]; exact h1 :
    ((χ i : K) - 1) * v j = 0)).resolve_left (sub_ne_zero.mpr hne)
/-- Local Euler polynomial of a ramified twisted Steinberg representation `Sp(n) ⊗ χ` is `1`. -/
theorem localEulerPoly_twistedSpecialRep_of_not_le (χ : W →* Kˣ) (n : ℕ+) (I : Subgroup W)
    [I.Normal] (hνI : I ≤ ν.ker) (hχI : ¬ I ≤ χ.ker) (frob : W) :
    (twistedSpecialRep K ν χ n).localEulerPoly I frob = 1 :=
  (twistedSpecialRep K ν χ n).localEulerPoly_eq_one_iff I frob |>.mpr <| by
    rw [WDRep.inertiaMonodromyFixed, twistedSpecialRep_inertiaFixed_of_not_le χ n hνI hχI,
      bot_inf_eq]
/-- Explicit weight filtration of `Sp(n)`: `M_k = {v | ∀ j, k < n - 1 - 2j → v j = 0}`. -/
@[expose] def specialWeightSubmodule (K : Type*) [Field K] (n : ℕ+) (k : ℤ) :
    Submodule K (Fin n → K) :=
  ⟨⟨⟨{v | ∀ j : Fin n, k < (n : ℤ) - 1 - 2 * (j : ℤ) → v j = 0},
    fun ha hb j hj => by simp [ha j hj, hb j hj]⟩, fun _ _ => rfl⟩,
    fun _ _ ha j hj => by simp [ha j hj]⟩
@[simp] theorem mem_specialWeightSubmodule (n : ℕ+) (k : ℤ) (v : Fin n → K) :
    v ∈ specialWeightSubmodule K n k ↔ ∀ j : Fin n, k < (n : ℤ) - 1 - 2 * (j : ℤ) → v j = 0 :=
  Iff.rfl
private theorem specialWeightSubmodule_map_le (n : ℕ+) (k : ℤ) :
    (specialWeightSubmodule K n k).map (specialMonodromy K n) ≤
      specialWeightSubmodule K n (k - 2) := by
  rintro _ ⟨v, hv, rfl⟩ i hi; rw [specialMonodromy_apply]; split_ifs with hi0
  · rfl
  · refine hv ⟨(i : ℕ) - 1, by have := i.isLt; omega⟩ ?_
    have : 1 ≤ (i : ℕ) := Nat.pos_of_ne_zero hi0
    have hcast : ((⟨(i : ℕ) - 1, by have := i.isLt; omega⟩ : Fin n) : ℤ) = (i : ℤ) - 1 := by
      dsimp; omega
    rw [hcast]; omega
/-- Evaluating the `j`-th coordinate induces `gr_{n - 1 - 2j}(specialWeightSubmodule) ≃ₗ[K] K`. -/
@[expose] def specialWeightGrEquiv (K : Type*) [Field K] (n : ℕ+) (j : Fin n) :
    gradedPiece (specialWeightSubmodule K n) ((n : ℤ) - 1 - 2 * (j : ℤ)) ≃ₗ[K] K := by
  let k : ℤ := (n : ℤ) - 1 - 2 * (j : ℤ)
  let ev : specialWeightSubmodule K n k →ₗ[K] K :=
    ⟨⟨fun v => v.1 j, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have hker : (specialWeightSubmodule K n (k - 1)).comap
      (specialWeightSubmodule K n k).subtype ≤ LinearMap.ker ev := fun v hv => hv j (by omega)
  refine LinearEquiv.ofBijective (Submodule.liftQ _ ev hker) ⟨?_, ?_⟩
  · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro q hq
    induction q using Submodule.Quotient.induction_on with | H v =>
    have hvj : v.1 j = 0 := LinearMap.mem_ker.mp hq
    rw [Submodule.Quotient.mk_eq_zero]; intro i hi
    rcases eq_or_ne i j with rfl | hne
    · exact hvj
    · refine v.2 i ?_
      have hne_val : (i : ℤ) ≠ (j : ℤ) := fun h => hne (Fin.ext (Int.ofNat.inj h))
      omega
  · intro c
    have hmem : Pi.single (M := fun _ : Fin n => K) j c ∈ specialWeightSubmodule K n k :=
      fun i hi => Pi.single_eq_of_ne (M := fun _ : Fin n => K) (fun h => by subst h; omega) c
    exact ⟨Submodule.Quotient.mk ⟨Pi.single (M := fun _ : Fin n => K) j c, hmem⟩,
      Pi.single_eq_same (M := fun _ : Fin n => K) j c⟩
/-- `specialWeightSubmodule K n` satisfies Deligne's monodromy weight filtration axioms. -/
theorem specialWeightSubmodule_isMonodromyWeightFiltration (n : ℕ+) :
    IsMonodromyWeightFiltration (specialMonodromy K n) (specialWeightSubmodule K n) where
  mono _ _ h _ hv j hj := hv j (lt_of_le_of_lt h hj)
  bounded := ⟨n, eq_bot_iff.mpr fun _ hv => (Submodule.mem_bot K).mpr <| funext fun j =>
      hv j (by have := j.isLt; omega),
    eq_top_iff.mpr fun _ _ j hj => by have := j.isLt; omega⟩
  map_le := specialWeightSubmodule_map_le n
  graded_bijective := fun k => by
    by_cases hpar : ∃ j₀ : Fin n, (k : ℤ) = (n : ℤ) - 1 - 2 * (j₀ : ℤ)
    · obtain ⟨j₀, hj₀⟩ := hpar
      let j₁ : Fin n := ⟨(j₀ : ℕ) + k, by omega⟩
      have hj₁ : -(k : ℤ) = (n : ℤ) - 1 - 2 * (j₁ : ℤ) := by dsimp [j₁]; omega
      let eL : gradedPiece (specialWeightSubmodule K n) (k : ℤ) ≃ₗ[K] K :=
        hj₀.symm ▸ specialWeightGrEquiv K n j₀
      let eR : gradedPiece (specialWeightSubmodule K n) (-(k : ℤ)) ≃ₗ[K] K :=
        hj₁.symm ▸ specialWeightGrEquiv K n j₁
      have hcomp : ∀ q : gradedPiece (specialWeightSubmodule K n) (k : ℤ),
          eR (gradedPowMap (specialMonodromy K n) (specialWeightSubmodule K n)
            (specialWeightSubmodule_map_le n) k q) = eL q := fun q => by
        induction q using Submodule.Quotient.induction_on with | H v =>
        have hEv : ∀ (j : Fin n) (m : ℤ) (hm : m = (n : ℤ) - 1 - 2 * (j : ℤ))
            (u : specialWeightSubmodule K n m),
            (hm.symm ▸ specialWeightGrEquiv K n j) (Submodule.Quotient.mk u) = u.1 j := by
          intro j m hm u; subst hm; rfl
        rw [show gradedPowMap (specialMonodromy K n) (specialWeightSubmodule K n)
            (specialWeightSubmodule_map_le n) k (Submodule.Quotient.mk v) =
            Submodule.Quotient.mk ⟨(specialMonodromy K n ^ k) v.1, _⟩ from rfl,
          hEv j₁ _ hj₁, hEv j₀ _ hj₀]
        dsimp only; rw [specialMonodromy_pow_apply]
        split_ifs with hle
        · exact congr_arg v.1 (Fin.ext (by dsimp [j₁]; omega))
        · dsimp [j₁] at hle; omega
      have hbi : Function.Bijective (eR ∘ gradedPowMap (specialMonodromy K n)
          (specialWeightSubmodule K n) (specialWeightSubmodule_map_le n) k) := by
        simpa only [Function.comp_def, hcomp] using eL.bijective
      exact (Function.Bijective.of_comp_iff' eR.bijective _).mp hbi
    · have hno_neg : ¬ ∃ j₁ : Fin n, -(k : ℤ) = (n : ℤ) - 1 - 2 * (j₁ : ℤ) := fun ⟨j₁, hj₁⟩ =>
        hpar ⟨j₁.rev, by
          rw [Fin.val_rev, Nat.cast_sub (Nat.succ_le_of_lt j₁.isLt)]; push_cast; omega⟩
      have hsub_of : ∀ m : ℤ, (¬ ∃ j : Fin n, m = (n : ℤ) - 1 - 2 * (j : ℤ)) →
          Subsingleton (gradedPiece (specialWeightSubmodule K n) m) := fun m hm =>
        ⟨fun a b => Submodule.Quotient.induction_on _ a fun a =>
          Submodule.Quotient.induction_on _ b fun b => by
            rw [Submodule.Quotient.eq]; intro j hj
            have hne : m ≠ (n : ℤ) - 1 - 2 * (j : ℤ) := fun heq => hm ⟨j, heq⟩
            simp [a.2 j (by omega), b.2 j (by omega)]⟩
      have := hsub_of (k : ℤ) hpar
      have := hsub_of (-(k : ℤ)) hno_neg
      exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩
/-- **Exact monodromy weight filtration of `Sp(n)`**: by uniqueness of Deligne's filtration,
`monodromyFiltration (specialMonodromy K n) = specialWeightSubmodule K n`. -/
theorem monodromyFiltration_specialMonodromy (n : ℕ+) :
    monodromyFiltration (specialMonodromy K n) = specialWeightSubmodule K n :=
  (isMonodromyWeightFiltration_unique (specialMonodromy K n)
    ⟨n, specialMonodromy_pow_eq_zero n⟩
    (specialWeightSubmodule_isMonodromyWeightFiltration n)).symm
/-- Canonical transport of graded pieces along an equality of filtrations. -/
@[expose] def gradedPieceOfEq {V : Type*} [AddCommGroup V] [Module K V]
    {F₁ F₂ : ℤ → Submodule K V} (h : F₁ = F₂) (k : ℤ) :
    gradedPiece F₁ k ≃ₗ[K] gradedPiece F₂ k :=
  LinearEquiv.ofLinearMap
    (Submodule.mapQ _ _ (LinearEquiv.ofEq _ _ (congr_fun h k) : F₁ k →ₗ[K] F₂ k)
      (fun _ hx => by subst h; exact hx))
    (Submodule.mapQ _ _ (LinearEquiv.ofEq _ _ (congr_fun h.symm k) : F₂ k →ₗ[K] F₁ k)
      (fun _ hx => by subst h; exact hx))
    (LinearMap.ext fun q => Submodule.Quotient.induction_on _ q fun _ => by subst h; rfl)
    (LinearMap.ext fun q => Submodule.Quotient.induction_on _ q fun _ => by subst h; rfl)
/-- Nonzero graded pieces of `Sp(n)`: `gr_{n - 1 - 2j}^M(Sp(n)) ≃ₗ[K] K`. -/
@[expose] def gradedPieceSpecialMonodromyEquiv (K : Type*) [Field K] (n : ℕ+) (j : Fin n) :
    gradedPiece (monodromyFiltration (specialMonodromy K n))
      ((n : ℤ) - 1 - 2 * (j : ℤ)) ≃ₗ[K] K :=
  (gradedPieceOfEq (monodromyFiltration_specialMonodromy (K := K) n) _).trans
    (specialWeightGrEquiv K n j)
@[simp] theorem gradedPieceSpecialMonodromyEquiv_mk (n : ℕ+) (j : Fin n)
    (v : monodromyFiltration (specialMonodromy K n) ((n : ℤ) - 1 - 2 * (j : ℤ))) :
    gradedPieceSpecialMonodromyEquiv K n j (Submodule.Quotient.mk v) = v.1 j := rfl
/-- Vanishing graded pieces of `Sp(n)` outside `{n - 1 - 2j | j : Fin n}`. -/
theorem gradedPiece_specialMonodromy_subsingleton (n : ℕ+) {k : ℤ}
    (hk : ¬ ∃ j : Fin n, k = (n : ℤ) - 1 - 2 * (j : ℤ)) :
    Subsingleton (gradedPiece (monodromyFiltration (specialMonodromy K n)) k) := by
  rw [monodromyFiltration_specialMonodromy]
  exact ⟨fun a b => Submodule.Quotient.induction_on _ a fun a =>
    Submodule.Quotient.induction_on _ b fun b => by
      rw [Submodule.Quotient.eq]; intro j hj
      have hne : k ≠ (n : ℤ) - 1 - 2 * (j : ℤ) := fun heq => hk ⟨j, heq⟩
      simp [a.2 j (by omega), b.2 j (by omega)]⟩
/-- Exact graded dimensions of `Sp(n)`: `1` when `k = n - 1 - 2j`, else `0`. -/
theorem finrank_gradedPiece_specialMonodromy (n : ℕ+) (k : ℤ) :
    Module.finrank K (gradedPiece (monodromyFiltration (specialMonodromy K n)) k) =
      if ∃ j : Fin n, k = (n : ℤ) - 1 - 2 * (j : ℤ) then 1 else 0 := by
  classical
  split_ifs with h
  · obtain ⟨j, rfl⟩ := h
    rw [(gradedPieceSpecialMonodromyEquiv K n j).finrank_eq, Module.finrank_self]
  · have := gradedPiece_specialMonodromy_subsingleton (K := K) n h
    exact Module.finrank_zero_of_subsingleton
/-- On `gr_{n - 1 - 2j}^M(Sp(n))`, `ρ(w)` acts by the scalar `ν(w)^j`. -/
theorem specialRep_graded_eigenvalue (n : ℕ+) (j : Fin n) (w : W)
    (v : monodromyFiltration (specialMonodromy K n) ((n : ℤ) - 1 - 2 * (j : ℤ))) :
    gradedPieceSpecialMonodromyEquiv K n j
      (Submodule.Quotient.mk ⟨(specialRep K ν n).rho w v.1,
        ((specialRep K ν n).monodromyFiltration_map_rho w _).le ⟨v.1, v.2, rfl⟩⟩) =
      ((ν w : K) ^ (j : ℕ)) * gradedPieceSpecialMonodromyEquiv K n j (Submodule.Quotient.mk v) :=
  rfl
end Steinberg

/-! ### 4. Swan and Artin Conductor Invariants (`a(V) = a_I(V) + dim(V^I / V^{I, N=0})`) -/
section Conductors
variable {K : Type*} [Field K] {W : Type*} [Group W] {ν : W →* Kˣ}
variable {V : Type*} [AddCommGroup V] [Module K V]
variable {V₁ : Type*} [AddCommGroup V₁] [Module K V₁]
variable {V₂ : Type*} [AddCommGroup V₂] [Module K V₂]
/-- A finite weighted higher-ramification filtration inside an inertia subgroup `I ≤ W`,
storing pairs `(G_i, w_i)` with `G_i ≤ I` and `w_i : ℚ`, `0 ≤ w_i`. -/
structure RamificationFiltration {W : Type*} [Group W] (I : Subgroup W) where
  /-- Weighted higher-ramification steps `(G_i, w_i)`. -/
  steps : List (Subgroup W × ℚ)
  /-- Every higher-ramification subgroup lies inside `I`. -/
  le_inertia : ∀ p ∈ steps, p.1 ≤ I
  /-- All ramification weights are nonnegative. -/
  weight_nonneg : ∀ p ∈ steps, 0 ≤ p.2
namespace RamificationFiltration
/-- The trivial (tame) ramification filtration with no wild ramification steps (`sw = 0`). -/
@[expose] def tame (I : Subgroup W) : RamificationFiltration I :=
  ⟨[], fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil⟩
end RamificationFiltration
namespace WDRep
/-- Codimension of the `H`-fixed subspace: `dim(V / V^H) = dim V - dim V^H`. -/
@[expose] def inertiaCodim (R : WDRep K ν V) (H : Subgroup W) : ℕ :=
  Module.finrank K V - Module.finrank K (R.inertiaFixed H)
/-- Monodromy term of the Artin conductor: `dim(V^I / V^{I, N=0}) = dim V^I - dim V^{I, N=0}`. -/
@[expose] def monodromyConductor (R : WDRep K ν V) (I : Subgroup W) : ℕ :=
  Module.finrank K (R.inertiaFixed I) - Module.finrank K (R.inertiaMonodromyFixed I)
/-- Swan conductor `sw(V) = ∑_i w_i · dim(V / V^{G_i}) ∈ ℚ`. -/
@[expose] def swanConductor (R : WDRep K ν V) {I : Subgroup W}
    (F : RamificationFiltration I) : ℚ :=
  (F.steps.map fun p => p.2 * (R.inertiaCodim p.1 : ℚ)).sum
/-- Inertia Artin conductor `a_I(V) = dim(V / V^I) + sw(V) ∈ ℚ`. -/
@[expose] def inertiaArtinConductor (R : WDRep K ν V) {I : Subgroup W}
    (F : RamificationFiltration I) : ℚ := (R.inertiaCodim I : ℚ) + R.swanConductor F
/-- Full Weil–Deligne Artin conductor `a(V) = a_I(V) + dim(V^I / V^{I, N=0}) ∈ ℚ`. -/
@[expose] def wdArtinConductor (R : WDRep K ν V) {I : Subgroup W}
    (F : RamificationFiltration I) : ℚ := R.inertiaArtinConductor F + (R.monodromyConductor I : ℚ)
/-- Exact quotient-dimension formula: `inertiaCodim H = dim (V / V^H)`. -/
theorem inertiaCodim_eq_finrank_quotient [FiniteDimensional K V] (R : WDRep K ν V)
    (H : Subgroup W) : R.inertiaCodim H = Module.finrank K (V ⧸ R.inertiaFixed H) := by
  have h := Submodule.finrank_quotient_add_finrank (R.inertiaFixed H); rw [inertiaCodim]; omega
/-- Exact quotient-dimension formula: `monodromyConductor I = dim (V^I / V^{I, N=0})`. -/
theorem monodromyConductor_eq_finrank_quotient [FiniteDimensional K V] (R : WDRep K ν V)
    (I : Subgroup W) :
    R.monodromyConductor I = Module.finrank K (R.inertiaFixed I ⧸
        (R.inertiaMonodromyFixed I).comap (R.inertiaFixed I).subtype) := by
  let S : Submodule K (R.inertiaFixed I) :=
    (R.inertiaMonodromyFixed I).comap (R.inertiaFixed I).subtype
  have heq : S ≃ₗ[K] R.inertiaMonodromyFixed I :=
    ⟨⟨⟨fun x => ⟨x.1.1, x.2⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩,
      fun y => ⟨⟨y.1, y.2.1⟩, y.2⟩, fun _ => rfl, fun _ => rfl⟩
  have h := Submodule.finrank_quotient_add_finrank S
  rw [heq.finrank_eq] at h; dsimp only [S] at h; rw [monodromyConductor]; omega
/-- Quotient-dimension identity `a(V) = a_I(V) + dim(V^I / V^{I, N=0})`. -/
theorem wdArtinConductor_eq_add_quotient [FiniteDimensional K V] (R : WDRep K ν V)
    {I : Subgroup W} (F : RamificationFiltration I) :
    R.wdArtinConductor F = R.inertiaArtinConductor F + (Module.finrank K (R.inertiaFixed I ⧸
        (R.inertiaMonodromyFixed I).comap (R.inertiaFixed I).subtype) : ℚ) := by
  rw [wdArtinConductor, monodromyConductor_eq_finrank_quotient]
/-- Nonnegativity of `swanConductor`. -/
theorem swanConductor_nonneg (R : WDRep K ν V) {I : Subgroup W}
    (F : RamificationFiltration I) : 0 ≤ R.swanConductor F := by
  rw [swanConductor]
  have haux : ∀ (l : List (Subgroup W × ℚ)), (∀ p ∈ l, 0 ≤ p.2) →
      0 ≤ (l.map fun p => p.2 * (R.inertiaCodim p.1 : ℚ)).sum := fun l => by
    induction l with | nil => intro _; simp | cons p ps ih =>
      intro h; rw [List.map_cons, List.sum_cons]
      exact add_nonneg (mul_nonneg (h p List.mem_cons_self) (Nat.cast_nonneg _))
        (ih fun q hq => h q (List.mem_cons_of_mem p hq))
  exact haux F.steps F.weight_nonneg
/-- Nonnegativity of `wdArtinConductor`. -/
theorem wdArtinConductor_nonneg (R : WDRep K ν V) {I : Subgroup W}
    (F : RamificationFiltration I) : 0 ≤ R.wdArtinConductor F :=
  add_nonneg (add_nonneg (Nat.cast_nonneg _) (R.swanConductor_nonneg F)) (Nat.cast_nonneg _)
/-- `swanConductor` vanishes on the tame filtration. -/
@[simp] theorem swanConductor_tame (R : WDRep K ν V) (I : Subgroup W) :
    R.swanConductor (RamificationFiltration.tame I) = 0 := rfl
/-- `inertiaCodim H = 0` iff `H` acts trivially on `V`. -/
theorem inertiaCodim_eq_zero_iff [FiniteDimensional K V] (R : WDRep K ν V) (H : Subgroup W) :
    R.inertiaCodim H = 0 ↔ ∀ h ∈ H, R.rho h = 1 := by
  rw [← R.inertiaFixed_eq_top_iff H, inertiaCodim]
  have hle := Submodule.finrank_le (R.inertiaFixed H)
  exact ⟨fun h0 => Submodule.eq_top_of_finrank_eq (by omega),
    fun htop => by rw [htop, finrank_top, Nat.sub_self]⟩
/-- `monodromyConductor I = 0` iff `V^I ≤ ker N`. -/
theorem monodromyConductor_eq_zero_iff [FiniteDimensional K V] (R : WDRep K ν V)
    (I : Subgroup W) :
    R.monodromyConductor I = 0 ↔ R.inertiaFixed I ≤ R.monodromyFixed := by
  have hle : Module.finrank K (R.inertiaMonodromyFixed I) ≤ Module.finrank K (R.inertiaFixed I) :=
    Submodule.finrank_mono (R.inertiaMonodromyFixed_le_inertiaFixed I)
  constructor
  · intro h0
    have heq_fr : Module.finrank K (R.inertiaMonodromyFixed I) =
        Module.finrank K (R.inertiaFixed I) := by rw [monodromyConductor] at h0; omega
    let S : Submodule K (R.inertiaFixed I) :=
      (R.inertiaMonodromyFixed I).comap (R.inertiaFixed I).subtype
    have heqS : S ≃ₗ[K] R.inertiaMonodromyFixed I :=
      ⟨⟨⟨fun x => ⟨x.1.1, x.2⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩,
        fun y => ⟨⟨y.1, y.2.1⟩, y.2⟩, fun _ => rfl, fun _ => rfl⟩
    have htopS : S = ⊤ := Submodule.eq_top_of_finrank_eq (heqS.finrank_eq.trans heq_fr)
    intro v hv; exact (htopS ▸ Submodule.mem_top : (⟨v, hv⟩ : R.inertiaFixed I) ∈ S).2
  · intro hsub
    rw [monodromyConductor, inertiaMonodromyFixed, inf_eq_left.mpr hsub, Nat.sub_self]
/-- If `I` acts trivially on `V`, then `swanConductor F = 0` for any filtration `F`. -/
theorem swanConductor_eq_zero_of_trivial_inertia [FiniteDimensional K V] (R : WDRep K ν V)
    {I : Subgroup W} (F : RamificationFiltration I) (htriv : ∀ i ∈ I, R.rho i = 1) :
    R.swanConductor F = 0 := by
  rw [swanConductor]
  have haux : ∀ (l : List (Subgroup W × ℚ)), (∀ p ∈ l, p.1 ≤ I) →
      (l.map fun p => p.2 * (R.inertiaCodim p.1 : ℚ)).sum = 0 := fun l => by
    induction l with | nil => intro _; simp | cons p ps ih =>
      intro h; rw [List.map_cons, List.sum_cons,
        (R.inertiaCodim_eq_zero_iff p.1).mpr fun g hg => htriv g (h p List.mem_cons_self hg),
        Nat.cast_zero, mul_zero, zero_add, ih fun q hq => h q (List.mem_cons_of_mem p hq)]
  exact haux F.steps F.le_inertia
/-- **Exact unramified vanishing**: `a(V) = 0 ↔ (∀ i ∈ I, ρ(i) = 1) ∧ N = 0`. -/
theorem wdArtinConductor_eq_zero_iff [FiniteDimensional K V] (R : WDRep K ν V)
    {I : Subgroup W} (F : RamificationFiltration I) :
    R.wdArtinConductor F = 0 ↔ (∀ i ∈ I, R.rho i = 1) ∧ R.monodromy = 0 := by
  constructor
  · intro h0
    have h1 : 0 ≤ (R.inertiaCodim I : ℚ) := Nat.cast_nonneg _
    have h2 : 0 ≤ R.swanConductor F := R.swanConductor_nonneg F
    have h3 : 0 ≤ (R.monodromyConductor I : ℚ) := Nat.cast_nonneg _
    rw [wdArtinConductor, inertiaArtinConductor] at h0
    have hcod0 : R.inertiaCodim I = 0 :=
      Nat.cast_eq_zero.mp (by linarith : (R.inertiaCodim I : ℚ) = 0)
    have hmon0 : R.monodromyConductor I = 0 :=
      Nat.cast_eq_zero.mp (by linarith : (R.monodromyConductor I : ℚ) = 0)
    have htriv : ∀ i ∈ I, R.rho i = 1 := (R.inertiaCodim_eq_zero_iff I).mp hcod0
    have htop : R.inertiaFixed I = ⊤ := (R.inertiaFixed_eq_top_iff I).mpr htriv
    have hker_top : R.monodromyFixed = ⊤ :=
      top_le_iff.mp (htop ▸ (R.monodromyConductor_eq_zero_iff I).mp hmon0)
    exact ⟨htriv, LinearMap.ext fun _ => R.mem_monodromyFixed.mp (hker_top ▸ Submodule.mem_top)⟩
  · rintro ⟨htriv, hN0⟩
    rw [wdArtinConductor, inertiaArtinConductor, (R.inertiaCodim_eq_zero_iff I).mpr htriv,
      R.swanConductor_eq_zero_of_trivial_inertia F htriv,
      (R.monodromyConductor_eq_zero_iff I).mpr (fun _ _ => by simp [hN0])]; simp
/-- Additivity of `inertiaCodim` on direct sums. -/
theorem inertiaCodim_directSum [FiniteDimensional K V₁] [FiniteDimensional K V₂]
    (R₁ : WDRep K ν V₁) (R₂ : WDRep K ν V₂) (H : Subgroup W) :
    (R₁.directSum R₂).inertiaCodim H = R₁.inertiaCodim H + R₂.inertiaCodim H := by
  rw [inertiaCodim, inertiaCodim, inertiaCodim, Module.finrank_prod,
    (R₁.directSumInertiaFixedEquiv R₂ H).finrank_eq, Module.finrank_prod]
  have := Submodule.finrank_le (R₁.inertiaFixed H)
  have := Submodule.finrank_le (R₂.inertiaFixed H); omega
/-- Additivity of `monodromyConductor` on direct sums. -/
theorem monodromyConductor_directSum [FiniteDimensional K V₁] [FiniteDimensional K V₂]
    (R₁ : WDRep K ν V₁) (R₂ : WDRep K ν V₂) (I : Subgroup W) :
    (R₁.directSum R₂).monodromyConductor I =
      R₁.monodromyConductor I + R₂.monodromyConductor I := by
  rw [monodromyConductor, monodromyConductor, monodromyConductor,
    (R₁.directSumInertiaFixedEquiv R₂ I).finrank_eq, Module.finrank_prod,
    (R₁.directSumInertiaMonodromyEquiv R₂ I).finrank_eq, Module.finrank_prod]
  have := Submodule.finrank_mono (R₁.inertiaMonodromyFixed_le_inertiaFixed I)
  have := Submodule.finrank_mono (R₂.inertiaMonodromyFixed_le_inertiaFixed I); omega
/-- Additivity of `swanConductor` on direct sums. -/
theorem swanConductor_directSum [FiniteDimensional K V₁] [FiniteDimensional K V₂]
    (R₁ : WDRep K ν V₁) (R₂ : WDRep K ν V₂) {I : Subgroup W} (F : RamificationFiltration I) :
    (R₁.directSum R₂).swanConductor F = R₁.swanConductor F + R₂.swanConductor F := by
  rw [swanConductor, swanConductor, swanConductor]
  induction F.steps with | nil => simp | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons, R₁.inertiaCodim_directSum R₂ p.1, Nat.cast_add,
      mul_add, ih]; ring
/-- Additivity of `inertiaArtinConductor` on direct sums. -/
theorem inertiaArtinConductor_directSum [FiniteDimensional K V₁] [FiniteDimensional K V₂]
    (R₁ : WDRep K ν V₁) (R₂ : WDRep K ν V₂) {I : Subgroup W} (F : RamificationFiltration I) :
    (R₁.directSum R₂).inertiaArtinConductor F =
      R₁.inertiaArtinConductor F + R₂.inertiaArtinConductor F := by
  rw [inertiaArtinConductor, inertiaArtinConductor, inertiaArtinConductor,
    R₁.inertiaCodim_directSum R₂ I, R₁.swanConductor_directSum R₂ F, Nat.cast_add]; ring
/-- **Exact additivity of `wdArtinConductor`**: `a(R₁ ⊕ R₂) = a(R₁) + a(R₂)`. -/
theorem wdArtinConductor_directSum [FiniteDimensional K V₁] [FiniteDimensional K V₂]
    (R₁ : WDRep K ν V₁) (R₂ : WDRep K ν V₂) {I : Subgroup W} (F : RamificationFiltration I) :
    (R₁.directSum R₂).wdArtinConductor F = R₁.wdArtinConductor F + R₂.wdArtinConductor F := by
  rw [wdArtinConductor, wdArtinConductor, wdArtinConductor,
    R₁.inertiaArtinConductor_directSum R₂ F, R₁.monodromyConductor_directSum R₂ I, Nat.cast_add]
  ring
private theorem wdArtinConductor_eq_of_fixed_eq {R₁ R₂ : WDRep K ν V}
    {I : Subgroup W} (F : RamificationFiltration I)
    (hfix : ∀ {H : Subgroup W}, H ≤ I → R₁.inertiaFixed H = R₂.inertiaFixed H)
    (hmon : R₁.inertiaMonodromyFixed I = R₂.inertiaMonodromyFixed I) :
    R₁.wdArtinConductor F = R₂.wdArtinConductor F := by
  have hcod : ∀ {H : Subgroup W}, H ≤ I → R₁.inertiaCodim H = R₂.inertiaCodim H :=
    fun hHI => by rw [inertiaCodim, inertiaCodim, hfix hHI]
  rw [wdArtinConductor, wdArtinConductor, inertiaArtinConductor, inertiaArtinConductor,
    hcod le_rfl, swanConductor, swanConductor,
    List.map_congr_left fun p hp => by rw [hcod (F.le_inertia p hp)],
    monodromyConductor, monodromyConductor, hfix le_rfl, hmon]
/-- Tate twist preserves `wdArtinConductor` whenever `I ≤ ker ν`. -/
theorem wdArtinConductor_tateTwist (R : WDRep K ν V)
    {I : Subgroup W} (F : RamificationFiltration I) (hI : I ≤ ν.ker) (n : ℤ) :
    (R.tateTwist n).wdArtinConductor F = R.wdArtinConductor F :=
  wdArtinConductor_eq_of_fixed_eq F (fun hHI => R.inertiaFixed_tateTwist _ (le_trans hHI hI) n)
    (R.inertiaMonodromyFixed_tateTwist I hI n)
/-- Frobenius-semisimplification preserves `wdArtinConductor` whenever `I ≤ ker deg`. -/
theorem wdArtinConductor_frobSemisimplify [PerfectField K] [FiniteDimensional K V]
    (R : WDRep K ν V) (deg : W →* Multiplicative ℤ) (frob : W)
    (hcomm : ∀ w : W, Commute (R.rho w) (unipotentPart (R.rho frob)))
    {I : Subgroup W} (F : RamificationFiltration I) (hI : ∀ i ∈ I, deg i = 1) :
    (R.frobSemisimplify deg frob hcomm).wdArtinConductor F = R.wdArtinConductor F :=
  wdArtinConductor_eq_of_fixed_eq F
    (fun hHI => R.inertiaFixed_frobSemisimplify deg frob hcomm _ fun g hg => hI g (hHI hg))
    (R.inertiaMonodromyFixed_frobSemisimplify deg frob hcomm I hI)
/-- An unramified character `(χ, 0)` has Artin conductor `0`. -/
theorem wdArtinConductor_ofChar_of_le (χ : W →* Kˣ) {I : Subgroup W}
    (F : RamificationFiltration I) (hI : I ≤ χ.ker) :
    (ofChar K ν χ).wdArtinConductor F = 0 :=
  ((ofChar K ν χ).wdArtinConductor_eq_zero_iff F).mpr
    ⟨fun i hi => by
      ext x; rw [ofChar_rho_apply, congr_arg Units.val (hI hi), Units.val_one, one_mul]; rfl, rfl⟩
/-- A tamely ramified 1-dimensional character `(χ, 0)` (`¬ I ≤ ker χ`) has Artin conductor `1`. -/
theorem wdArtinConductor_ofChar_tame_of_not_le (χ : W →* Kˣ) {I : Subgroup W}
    (hI : ¬ I ≤ χ.ker) :
    (ofChar K ν χ).wdArtinConductor (RamificationFiltration.tame I) = 1 := by
  rw [wdArtinConductor, inertiaArtinConductor, swanConductor_tame, add_zero,
    inertiaCodim, monodromyConductor, inertiaMonodromyFixed_ofChar,
    inertiaFixed_ofChar_of_not_le χ hI, finrank_bot, Module.finrank_self]; norm_num
end WDRep

namespace WDIso
/-- Invariance of `inertiaCodim` under Weil–Deligne isomorphism. -/
theorem inertiaCodim_eq {R₁ : WDRep K ν V₁} {R₂ : WDRep K ν V₂} (e : WDIso R₁ R₂) (H : Subgroup W) :
    R₁.inertiaCodim H = R₂.inertiaCodim H := by
  rw [WDRep.inertiaCodim, WDRep.inertiaCodim, e.toLinearEquiv.finrank_eq,
    (e.inertiaFixedEquiv H).finrank_eq]
/-- Invariance of `monodromyConductor` under Weil–Deligne isomorphism. -/
theorem monodromyConductor_eq {R₁ : WDRep K ν V₁} {R₂ : WDRep K ν V₂} (e : WDIso R₁ R₂)
    (I : Subgroup W) : R₁.monodromyConductor I = R₂.monodromyConductor I := by
  rw [WDRep.monodromyConductor, WDRep.monodromyConductor,
    (e.inertiaFixedEquiv I).finrank_eq, (e.inertiaMonodromyEquiv I).finrank_eq]
/-- Invariance of `wdArtinConductor` under Weil–Deligne isomorphism. -/
theorem wdArtinConductor_eq {R₁ : WDRep K ν V₁} {R₂ : WDRep K ν V₂} (e : WDIso R₁ R₂)
    {I : Subgroup W} (F : RamificationFiltration I) :
    R₁.wdArtinConductor F = R₂.wdArtinConductor F := by
  have hsw : R₁.swanConductor F = R₂.swanConductor F := by
    rw [WDRep.swanConductor, WDRep.swanConductor]
    congr 1; exact List.map_congr_left fun p _ => by rw [e.inertiaCodim_eq p.1]
  rw [WDRep.wdArtinConductor, WDRep.wdArtinConductor, WDRep.inertiaArtinConductor,
    WDRep.inertiaArtinConductor, e.inertiaCodim_eq I, hsw, e.monodromyConductor_eq I]
end WDIso

/-- **Exact Artin conductor of the Steinberg representation**: `a(Sp(n)) = n - 1` for every
`n : ℕ+` and every ramification filtration `F` inside `I ≤ ker ν`. -/
theorem wdArtinConductor_specialRep (n : ℕ+) {I : Subgroup W}
    (F : RamificationFiltration I) (hI : I ≤ ν.ker) :
    (specialRep K ν n).wdArtinConductor F = ((n : ℕ) - 1 : ℚ) := by
  have htriv : ∀ i ∈ I, (specialRep K ν n).rho i = 1 :=
    ((specialRep K ν n).inertiaFixed_eq_top_iff I).mp (specialRep_inertiaFixed_eq_top n hI)
  rw [WDRep.wdArtinConductor, WDRep.inertiaArtinConductor,
    ((specialRep K ν n).inertiaCodim_eq_zero_iff I).mpr htriv,
    (specialRep K ν n).swanConductor_eq_zero_of_trivial_inertia F htriv,
    WDRep.monodromyConductor, specialRep_inertiaFixed_eq_top n hI, finrank_top,
    Module.finrank_fin_fun, finrank_specialRep_inertiaMonodromyFixed n hI,
    Nat.cast_zero, zero_add, zero_add, Nat.cast_sub (Nat.succ_le_of_lt n.pos), Nat.cast_one]
/-- Exact Artin conductor of an unramified twisted Steinberg representation:
`a(Sp(n) ⊗ χ) = n - 1`. -/
theorem wdArtinConductor_twistedSpecialRep_of_le (χ : W →* Kˣ) (n : ℕ+) {I : Subgroup W}
    (F : RamificationFiltration I) (hνI : I ≤ ν.ker) (hχI : I ≤ χ.ker) :
    (twistedSpecialRep K ν χ n).wdArtinConductor F = ((n : ℕ) - 1 : ℚ) :=
  (WDRep.wdArtinConductor_eq_of_fixed_eq F
    (fun hHI => (specialRep K ν n).inertiaFixed_twistByChar χ (le_trans hHI hχI))
    ((specialRep K ν n).inertiaMonodromyFixed_twistByChar χ hχI)).trans
    (wdArtinConductor_specialRep (ν := ν) n F hνI)
/-- Exact tame Artin conductor of a ramified twisted Steinberg representation:
`a(Sp(n) ⊗ χ) = n` when `I ≤ ker ν` and `χ` is nontrivial on `I`. -/
theorem wdArtinConductor_twistedSpecialRep_tame_of_not_le (χ : W →* Kˣ) (n : ℕ+)
    {I : Subgroup W} (hνI : I ≤ ν.ker) (hχI : ¬ I ≤ χ.ker) :
    (twistedSpecialRep K ν χ n).wdArtinConductor (RamificationFiltration.tame I) = (n : ℚ) := by
  have hbot := twistedSpecialRep_inertiaFixed_of_not_le (K := K) (ν := ν) χ n hνI hχI
  have hbotM : (twistedSpecialRep K ν χ n).inertiaMonodromyFixed I = ⊥ := by
    rw [WDRep.inertiaMonodromyFixed, hbot, bot_inf_eq]
  rw [WDRep.wdArtinConductor, WDRep.inertiaArtinConductor, WDRep.swanConductor_tame, add_zero,
    WDRep.inertiaCodim, WDRep.monodromyConductor, hbot, hbotM, finrank_bot, Module.finrank_fin_fun,
    Nat.sub_zero, Nat.sub_self, Nat.cast_zero, add_zero]
end Conductors

/-! ### 5. Closed `0`-Binder Concrete Realizations and Sharp Counterexamples -/
section ConcreteAndCounterexamples
/-- Concrete norm character `ν_q : Multiplicative ℤ →* ℚˣ` (`ofAdd k ↦ (q⁻¹)^k`, `q : ℕ+`). -/
@[expose] def ratNormNat (q : ℕ+) : Multiplicative ℤ →* ℚˣ :=
  ⟨⟨fun z => (Units.mk0 ((q : ℚ)⁻¹) (inv_ne_zero (Nat.cast_ne_zero.mpr q.ne_zero))) ^
      (Multiplicative.toAdd z), by simp⟩, fun _ _ => by simp [zpow_add]⟩
/-- Concrete geometric Frobenius `Multiplicative.ofAdd 1` in `Multiplicative ℤ`. -/
@[expose] def ratFrob : Multiplicative ℤ := Multiplicative.ofAdd 1
theorem ratNormNat_ratFrob (q : ℕ+) : (ratNormNat q ratFrob : ℚ) = (q : ℚ)⁻¹ := by
  simp [ratNormNat, ratFrob]
/-- Concrete character `Multiplicative ℤ →* ℚˣ` sending `ofAdd k ↦ u^k`. -/
@[expose] def ratZChar (u : ℚˣ) : Multiplicative ℤ →* ℚˣ :=
  ⟨⟨fun z => u ^ (Multiplicative.toAdd z), by simp⟩, fun _ _ => by simp [zpow_add]⟩
theorem ratZChar_ratFrob (u : ℚˣ) : (ratZChar u ratFrob : ℚ) = (u : ℚ) := by
  simp [ratZChar, ratFrob]
/-- Concrete unramified principal series `χ_3 ⊕ χ_{5⁻¹}` over `ℚ` with norm `q = 2`. -/
@[expose] def principalSeriesRat : WDRep ℚ (ratNormNat 2) (ℚ × ℚ) :=
  (WDRep.ofChar ℚ (ratNormNat 2) (ratZChar (Units.mk0 (3 : ℚ) (by norm_num)))).directSum
    (WDRep.ofChar ℚ (ratNormNat 2) (ratZChar (Units.mk0 (5 : ℚ)⁻¹ (by norm_num))))
/-- Concrete Weil group `Multiplicative ℤ × ℤˣ` with normal inertia subgroup `{1} × ℤˣ`. -/
@[expose] def ramifiedInertiaSubgroup : Subgroup (Multiplicative ℤ × ℤˣ) := Subgroup.prod ⊥ ⊤
instance instNormalRamifiedInertiaSubgroup : ramifiedInertiaSubgroup.Normal where
  conj_mem _ hn _ := ⟨by simp [Subgroup.mem_bot.mp hn.1], trivial⟩
/-- Norm character on `Multiplicative ℤ × ℤˣ` factoring through `Multiplicative ℤ` (`q = 2`). -/
@[expose] def ramifiedNormTwo : (Multiplicative ℤ × ℤˣ) →* ℚˣ :=
  (ratNormNat 2).comp (MonoidHom.fst _ _)
/-- Inertia-ramified quadratic character on `Multiplicative ℤ × ℤˣ`: `(z, ε) ↦ ε`. -/
@[expose] def ramifiedQuadChar : (Multiplicative ℤ × ℤˣ) →* ℚˣ :=
  (Units.map (Int.castRingHom ℚ)).comp (MonoidHom.snd _ _)
/-- Concrete Frobenius element `(ofAdd 1, 1)` in `Multiplicative ℤ × ℤˣ`. -/
@[expose] def ramifiedFrob : Multiplicative ℤ × ℤˣ := (ratFrob, 1)
/-- Concrete wildly-weighted ramification filtration `[(I, 1/2)]` on `ramifiedInertiaSubgroup`. -/
@[expose] def wildFiltrationExample : RamificationFiltration ramifiedInertiaSubgroup :=
  ⟨[(ramifiedInertiaSubgroup, (1 : ℚ) / 2)],
    fun _ hp => by simp only [List.mem_singleton] at hp; rw [hp],
    fun _ hp => by simp only [List.mem_singleton] at hp; rw [hp]; norm_num⟩

/-- Closed `0`-binder realization: local Euler factors of `Sp(1), Sp(2), Sp(3)` over `ℚ`
with `q = 2, 3, 5`. -/
theorem sp_localEulerPoly_rat_q2_q3_q5 :
    (specialRep ℚ (ratNormNat 2) 1).localEulerPoly ⊥ ratFrob = 1 - X ∧
    (specialRep ℚ (ratNormNat 2) 2).localEulerPoly ⊥ ratFrob = 1 - C (2⁻¹ : ℚ) * X ∧
    (specialRep ℚ (ratNormNat 2) 3).localEulerPoly ⊥ ratFrob = 1 - C (4⁻¹ : ℚ) * X ∧
    (specialRep ℚ (ratNormNat 3) 1).localEulerPoly ⊥ ratFrob = 1 - X ∧
    (specialRep ℚ (ratNormNat 3) 2).localEulerPoly ⊥ ratFrob = 1 - C (3⁻¹ : ℚ) * X ∧
    (specialRep ℚ (ratNormNat 3) 3).localEulerPoly ⊥ ratFrob = 1 - C (9⁻¹ : ℚ) * X ∧
    (specialRep ℚ (ratNormNat 5) 1).localEulerPoly ⊥ ratFrob = 1 - X ∧
    (specialRep ℚ (ratNormNat 5) 2).localEulerPoly ⊥ ratFrob = 1 - C (5⁻¹ : ℚ) * X ∧
    (specialRep ℚ (ratNormNat 5) 3).localEulerPoly ⊥ ratFrob = 1 - C (25⁻¹ : ℚ) * X := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [localEulerPoly_specialRep _ ⊥ bot_le ratFrob, ratNormNat_ratFrob]; norm_num)
/-- Closed `0`-binder realization: exact Artin conductors `a(Sp(n)) = n - 1` (`n = 1, 2, 3`). -/
theorem sp_conductor_rat :
    (specialRep ℚ (ratNormNat 2) 1).wdArtinConductor (RamificationFiltration.tame ⊥) = 0 ∧
    (specialRep ℚ (ratNormNat 2) 2).wdArtinConductor (RamificationFiltration.tame ⊥) = 1 ∧
    (specialRep ℚ (ratNormNat 2) 3).wdArtinConductor (RamificationFiltration.tame ⊥) = 2 ∧
    (specialRep ℚ (ratNormNat 3) 2).wdArtinConductor (RamificationFiltration.tame ⊥) = 1 ∧
    (specialRep ℚ (ratNormNat 5) 3).wdArtinConductor (RamificationFiltration.tame ⊥) = 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (rw [wdArtinConductor_specialRep _ _ bot_le]; norm_num)
/-- Closed `0`-binder realization: graded weight dimensions of `Sp(2)` and `Sp(3)` over `ℚ`. -/
theorem spTwo_and_spThree_graded_finrank_rat :
    Module.finrank ℚ (gradedPiece (monodromyFiltration (specialMonodromy ℚ 2)) 1) = 1 ∧
    Module.finrank ℚ (gradedPiece (monodromyFiltration (specialMonodromy ℚ 2)) 0) = 0 ∧
    Module.finrank ℚ (gradedPiece (monodromyFiltration (specialMonodromy ℚ 2)) (-1)) = 1 ∧
    Module.finrank ℚ (gradedPiece (monodromyFiltration (specialMonodromy ℚ 3)) 2) = 1 ∧
    Module.finrank ℚ (gradedPiece (monodromyFiltration (specialMonodromy ℚ 3)) 1) = 0 ∧
    Module.finrank ℚ (gradedPiece (monodromyFiltration (specialMonodromy ℚ 3)) 0) = 1 ∧
    Module.finrank ℚ (gradedPiece (monodromyFiltration (specialMonodromy ℚ 3)) (-2)) = 1 := by
  have h1 : ∀ (n : ℕ+) (k : ℤ) (j : Fin n), k = (n : ℤ) - 1 - 2 * (j : ℤ) →
      Module.finrank ℚ (gradedPiece (monodromyFiltration (specialMonodromy ℚ n)) k) = 1 :=
    fun _ _ j hj => by
      rw [finrank_gradedPiece_specialMonodromy]; split_ifs with h
      · rfl
      · exact absurd ⟨j, hj⟩ h
  have h0 : ∀ (n : ℕ+) (k : ℤ), (∀ j : Fin n, k ≠ (n : ℤ) - 1 - 2 * (j : ℤ)) →
      Module.finrank ℚ (gradedPiece (monodromyFiltration (specialMonodromy ℚ n)) k) = 0 :=
    fun _ _ hk => by
      rw [finrank_gradedPiece_specialMonodromy]; split_ifs with h
      · exact absurd h.choose_spec (hk h.choose)
      · rfl
  exact ⟨h1 2 1 ⟨0, by decide⟩ (by norm_num), h0 2 0 fun j => by fin_cases j <;> norm_num,
    h1 2 (-1) ⟨1, by decide⟩ (by norm_num), h1 3 2 ⟨0, by decide⟩ (by norm_num),
    h0 3 1 fun j => by fin_cases j <;> norm_num,
    h1 3 0 ⟨1, by decide⟩ (by norm_num), h1 3 (-2) ⟨2, by decide⟩ (by norm_num)⟩
/-- Closed `0`-binder realization: unramified principal series `χ_3 ⊕ χ_{5⁻¹}` over `ℚ`. -/
theorem principalSeriesRat_eulerPoly_and_conductor :
    principalSeriesRat.localEulerPoly ⊥ ratFrob =
      (1 - C (3 : ℚ) * X) * (1 - C (5⁻¹ : ℚ) * X) ∧
    principalSeriesRat.wdArtinConductor (RamificationFiltration.tame ⊥) = 0 :=
  ⟨by rw [principalSeriesRat, WDRep.localEulerPoly_directSum,
        WDRep.localEulerPoly_ofChar_of_le _ ⊥ bot_le ratFrob,
        WDRep.localEulerPoly_ofChar_of_le _ ⊥ bot_le ratFrob,
        ratZChar_ratFrob, ratZChar_ratFrob]; norm_num,
   by rw [principalSeriesRat, WDRep.wdArtinConductor_directSum,
        WDRep.wdArtinConductor_ofChar_of_le _ _ bot_le,
        WDRep.wdArtinConductor_ofChar_of_le _ _ bot_le, add_zero]⟩
private theorem not_le_ramifiedQuadChar_ker : ¬ ramifiedInertiaSubgroup ≤ ramifiedQuadChar.ker :=
  fun h => by
    have h1 := congr_arg Units.val (h (⟨Subgroup.mem_bot.mpr rfl, trivial⟩ :
      ((1 : Multiplicative ℤ), (-1 : ℤˣ)) ∈ ramifiedInertiaSubgroup))
    simp [ramifiedQuadChar] at h1; norm_num at h1
/-- Closed `0`-binder realization: inertia-ramified quadratic character over `ℚ`. -/
theorem ramifiedQuad_localEulerPoly_and_conductor :
    (WDRep.ofChar ℚ ramifiedNormTwo ramifiedQuadChar).inertiaMonodromyFixed
        ramifiedInertiaSubgroup = ⊥ ∧
    (WDRep.ofChar ℚ ramifiedNormTwo ramifiedQuadChar).localEulerPoly
        ramifiedInertiaSubgroup ramifiedFrob = 1 ∧
    (WDRep.ofChar ℚ ramifiedNormTwo ramifiedQuadChar).wdArtinConductor
        (RamificationFiltration.tame ramifiedInertiaSubgroup) = 1 ∧
    (WDRep.ofChar ℚ ramifiedNormTwo ramifiedQuadChar).wdArtinConductor
        wildFiltrationExample = 3 / 2 :=
  ⟨by rw [WDRep.inertiaMonodromyFixed_ofChar,
        WDRep.inertiaFixed_ofChar_of_not_le _ not_le_ramifiedQuadChar_ker],
   WDRep.localEulerPoly_ofChar_of_not_le _ _ not_le_ramifiedQuadChar_ker _,
   WDRep.wdArtinConductor_ofChar_tame_of_not_le _ not_le_ramifiedQuadChar_ker,
   by rw [WDRep.wdArtinConductor, WDRep.inertiaArtinConductor, WDRep.swanConductor,
        wildFiltrationExample, List.map_singleton, List.sum_singleton, WDRep.inertiaCodim,
        WDRep.monodromyConductor, WDRep.inertiaMonodromyFixed_ofChar,
        WDRep.inertiaFixed_ofChar_of_not_le _ not_le_ramifiedQuadChar_ker, finrank_bot,
        Module.finrank_self]; norm_num⟩
/-- Closed `0`-binder realization: ramified twisted Steinberg `Sp(2) ⊗ χ_quad` over `ℚ`. -/
theorem ramifiedTwistedSpTwo_eulerPoly_and_conductor :
    (twistedSpecialRep ℚ ramifiedNormTwo ramifiedQuadChar 2).localEulerPoly
        ramifiedInertiaSubgroup ramifiedFrob = 1 ∧
    (twistedSpecialRep ℚ ramifiedNormTwo ramifiedQuadChar 2).wdArtinConductor
        (RamificationFiltration.tame ramifiedInertiaSubgroup) = 2 := by
  have hν : ramifiedInertiaSubgroup ≤ ramifiedNormTwo.ker := fun p hp => by
    change ramifiedNormTwo p = 1; simp [ramifiedNormTwo, Subgroup.mem_bot.mp hp.1]
  exact ⟨localEulerPoly_twistedSpecialRep_of_not_le ramifiedQuadChar 2
      ramifiedInertiaSubgroup hν not_le_ramifiedQuadChar_ker ramifiedFrob,
    by rw [wdArtinConductor_twistedSpecialRep_tame_of_not_le ramifiedQuadChar 2 hν
      not_le_ramifiedQuadChar_ker]; norm_num⟩
/-- Sharp counterexample: computing `det(1 - X · ρ(Frob) | V^I)` instead of on `V^{I, N=0}`
yields `(1 - X)(1 - 2⁻¹ X) ≠ 1 - 2⁻¹ X` on `Sp(2)` over `ℚ` (`q = 2`). -/
theorem inertiaFixed_eulerPoly_ne_localEulerPoly_spTwo :
    endCharpolyRev ((specialRep ℚ (ratNormNat 2) 2).inertiaAction ⊥ ratFrob).toLinearMap =
      (1 - X) * (1 - C (2⁻¹ : ℚ) * X) ∧
    endCharpolyRev ((specialRep ℚ (ratNormNat 2) 2).inertiaAction ⊥ ratFrob).toLinearMap ≠
      (specialRep ℚ (ratNormNat 2) 2).localEulerPoly ⊥ ratFrob := by
  let R := specialRep ℚ (ratNormNat 2) 2
  let eTop : R.inertiaFixed ⊥ ≃ₗ[ℚ] (Fin (2 : ℕ+) → ℚ) :=
    (LinearEquiv.ofEq _ _ R.inertiaFixed_bot).trans Submodule.topEquiv
  let b := Pi.basisFun ℚ (Fin (2 : ℕ+))
  have hmat : LinearMap.toMatrix b b (R.rho ratFrob).toLinearMap =
      Matrix.diagonal (fun i : Fin (2 : ℕ+) => ((2 : ℚ)⁻¹) ^ (i : ℕ)) := by
    apply Matrix.ext; intro i j
    rw [LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply]
    change ((ratNormNat 2 ratFrob : ℚ) ^ (i : ℕ)) *
        Pi.single (M := fun _ : Fin (2 : ℕ+) => ℚ) j (1 : ℚ) i = _
    rw [ratNormNat_ratFrob]
    by_cases hij : i = j
    · subst hij
      rw [Matrix.diagonal_apply_eq, Pi.single_eq_same (M := fun _ : Fin (2 : ℕ+) => ℚ)]
      simp only [mul_one, PNat.val_ofNat, Nat.cast_ofNat]
    · rw [Matrix.diagonal_apply_ne _ hij, Pi.single_eq_of_ne (M := fun _ : Fin (2 : ℕ+) => ℚ) hij,
        mul_zero]
  have heq : endCharpolyRev (R.inertiaAction ⊥ ratFrob).toLinearMap =
      (1 - X) * (1 - C (2⁻¹ : ℚ) * X) := by
    rw [← endCharpolyRev_conj eTop,
      show eTop.conj (R.inertiaAction ⊥ ratFrob).toLinearMap = (R.rho ratFrob).toLinearMap by
        ext v i; rfl, endCharpolyRev_eq_matrix_charpolyRev b, hmat]
    change ((1 : Matrix (Fin (2 : ℕ+)) (Fin (2 : ℕ+)) ℚ[X]) -
      (X : ℚ[X]) • (Matrix.diagonal (fun i : Fin (2 : ℕ+) => ((2 : ℚ)⁻¹) ^ (i : ℕ))).map C).det
      = _
    rw [show ((1 : Matrix (Fin (2 : ℕ+)) (Fin (2 : ℕ+)) ℚ[X]) -
        (X : ℚ[X]) • (Matrix.diagonal (fun i : Fin (2 : ℕ+) => ((2 : ℚ)⁻¹) ^ (i : ℕ))).map C) =
        Matrix.diagonal (fun i : Fin (2 : ℕ+) => 1 - C (((2 : ℚ)⁻¹) ^ (i : ℕ)) * X) by
        apply Matrix.ext; intro i j
        simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.map_apply,
          smul_eq_mul, Matrix.diagonal_apply]
        split_ifs
        · ring
        · simp,
      Matrix.det_diagonal,
      show (Finset.univ : Finset (Fin (2 : ℕ+))) = {⟨0, by decide⟩, ⟨1, by decide⟩} by decide,
      Finset.prod_pair (by decide)]; simp
  refine ⟨heq, fun hbad => ?_⟩
  rw [heq, sp_localEulerPoly_rat_q2_q3_q5.2.1] at hbad
  have hev := congr_arg (Polynomial.eval (1 : ℚ)) hbad; simp at hev; norm_num at hev
/-- Sharp counterexample: omitting the monodromy term `dim(V^I / V^{I, N=0})` gives
`a_I(Sp(2)) = 0 ≠ 1 = a(Sp(2))`. -/
theorem inertiaArtinConductor_ne_wdArtinConductor_spTwo :
    (specialRep ℚ (ratNormNat 2) 2).inertiaArtinConductor (RamificationFiltration.tame ⊥) = 0 ∧
    (specialRep ℚ (ratNormNat 2) 2).wdArtinConductor (RamificationFiltration.tame ⊥) = 1 ∧
    (specialRep ℚ (ratNormNat 2) 2).inertiaArtinConductor (RamificationFiltration.tame ⊥) ≠
      (specialRep ℚ (ratNormNat 2) 2).wdArtinConductor (RamificationFiltration.tame ⊥) := by
  have haI : (specialRep ℚ (ratNormNat 2) 2).inertiaArtinConductor
      (RamificationFiltration.tame ⊥) = 0 := by
    rw [WDRep.inertiaArtinConductor, WDRep.swanConductor_tame, add_zero, WDRep.inertiaCodim,
      WDRep.inertiaFixed_bot, finrank_top, Nat.sub_self, Nat.cast_zero]
  exact ⟨haI, sp_conductor_rat.2.1, by rw [haI, sp_conductor_rat.2.1]; norm_num⟩
/-- Sharp counterexample: dropping `I ≤ ker ν` breaks `N`-invariance of `V^I` on `Sp(2)`. -/
theorem monodromy_does_not_preserve_inertiaFixed_without_norm_ker :
    ∃ v : Fin (2 : ℕ+) → ℚ, v ∈ (specialRep ℚ (ratNormNat 2) 2).inertiaFixed ⊤ ∧
      (specialRep ℚ (ratNormNat 2) 2).monodromy v ∉
        (specialRep ℚ (ratNormNat 2) 2).inertiaFixed ⊤ := by
  let e0 : Fin (2 : ℕ+) := ⟨0, by decide⟩; let e1 : Fin (2 : ℕ+) := ⟨1, by decide⟩
  refine ⟨Pi.single (M := fun _ : Fin (2 : ℕ+) => ℚ) e0 1, fun w _ => funext fun i => ?_,
    fun hmem => ?_⟩
  · fin_cases i
    · rw [specialRep_rho_apply]; simp
    · rw [specialRep_rho_apply, Pi.single_eq_of_ne (M := fun _ : Fin (2 : ℕ+) => ℚ)
        (show e1 ≠ e0 by decide)]; ring
  · have hm : specialMonodromy ℚ 2 (Pi.single (M := fun _ : Fin (2 : ℕ+) => ℚ) e0 1) e1 = 1 := by
      rw [specialMonodromy_apply]; exact Pi.single_eq_same (M := fun _ : Fin (2 : ℕ+) => ℚ) e0 1
    have h1 := congr_fun (hmem ratFrob trivial) e1
    rw [specialRep_rho_apply, specialRep_monodromy, hm, ratNormNat_ratFrob] at h1
    change ((2 : ℚ)⁻¹) ^ (1 : ℕ) * 1 = 1 at h1; norm_num at h1
/-- Permutation representation of `Equiv.Perm (Fin 3)` on `Fin 3 → ℚ` (`ν = 1`, `N = 0`). -/
@[expose] def permRepThree : WDRep ℚ (1 : Equiv.Perm (Fin 3) →* ℚˣ) (Fin 3 → ℚ) :=
  ⟨⟨⟨fun σ => ⟨⟨⟨fun v i => v (σ⁻¹ i), fun _ _ => rfl⟩, fun _ _ => rfl⟩,
      fun v i => v (σ i), fun _ => funext fun _ => by simp, fun _ => funext fun _ => by simp⟩,
    by ext _ _; rfl⟩, fun _ _ => by ext _ _; simp [mul_inv_rev]⟩, 0, fun _ => by simp,
    IsNilpotent.zero⟩
/-- Sharp counterexample: dropping normality of `I` breaks `ρ(w)`-invariance of `V^I`. -/
theorem non_normal_subgroup_breaks_inertiaFixed_invariance :
    let H : Subgroup (Equiv.Perm (Fin 3)) :=
      ⟨⟨⟨{σ | σ 2 = 2}, fun {a b} ha hb => by change a (b 2) = 2; rw [hb, ha]⟩, rfl⟩,
        fun {a} ha => by change a⁻¹ 2 = 2; exact Equiv.Perm.inv_eq_iff_eq.mpr ha.symm⟩
    ∃ (w : Equiv.Perm (Fin 3)) (v : Fin 3 → ℚ),
      v ∈ permRepThree.inertiaFixed H ∧ permRepThree.rho w v ∉ permRepThree.inertiaFixed H := by
  intro H; let e2 : Fin 3 → ℚ := Pi.single (M := fun _ : Fin 3 => ℚ) (2 : Fin 3) (1 : ℚ)
  refine ⟨Equiv.swap 0 2, e2, fun σ hσ => funext fun i => ?_, fun hbad => ?_⟩
  · change e2 (σ⁻¹ i) = e2 i
    by_cases hi : i = 2
    · subst hi; rw [Equiv.Perm.inv_eq_iff_eq.mpr hσ.symm]
    · have hne : σ⁻¹ i ≠ 2 := fun h => hi <| by
        have := congr_arg σ h
        rw [show σ (σ⁻¹ i) = i from Equiv.apply_symm_apply σ i, hσ] at this; exact this
      simp only [e2, Pi.single_eq_of_ne (M := fun _ : Fin 3 => ℚ) hne,
        Pi.single_eq_of_ne (M := fun _ : Fin 3 => ℚ) hi]
  · have hswap01 : Equiv.swap (0 : Fin 3) 1 ∈ H := by change Equiv.swap (0 : Fin 3) 1 2 = 2; decide
    have h1 := congr_fun (hbad (Equiv.swap 0 1) hswap01) 1
    change e2 ((Equiv.swap 0 2)⁻¹ ((Equiv.swap 0 1)⁻¹ 1)) = e2 ((Equiv.swap 0 2)⁻¹ 1) at h1
    rw [show (Equiv.swap (0 : Fin 3) 2)⁻¹ ((Equiv.swap (0 : Fin 3) 1)⁻¹ 1) = 2 by decide,
      show (Equiv.swap (0 : Fin 3) 2)⁻¹ 1 = 1 by decide] at h1
    simp only [e2, Pi.single_eq_same (M := fun _ : Fin 3 => ℚ),
      Pi.single_eq_of_ne (M := fun _ : Fin 3 => ℚ) (by decide : (1 : Fin 3) ≠ 2)] at h1
    norm_num at h1
end ConcreteAndCounterexamples

end PaperLib.NumberTheory.GaloisRepresentation.WeilDeligneRep
