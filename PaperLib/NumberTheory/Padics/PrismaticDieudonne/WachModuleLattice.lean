/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Module.Submodule.Lattice
public import Mathlib.Algebra.Module.Submodule.Map
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Substitution

import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Wach Modules for Finite-Height Crystalline Lattices

Algebraic theory of Wach modules for crystalline lattices inside finite-height
$(\varphi, \Gamma)$-modules over a Wach coefficient ring $(A, \Gamma, \pi, q, \varphi, \chi)$
(prototypically $\mathbb{Z}_p\llbracket \pi \rrbracket$ and $\mathbb{Q}_p\llbracket \pi \rrbracket$)
under standard Lean axioms: Berger--Wach rigidity and uniqueness (`wachModule_unique`), the Wach
refinement operator (`wachStep`, `wachStepIter`, `wachMaxSubmodule`), existence and uniqueness
(`wachModule_exists_unique_of_finiteHeight`, `wachModule_exists_unique_of_artinian`), functoriality
and exactness (`wachModule_functorial`, `wachModule_left_exact`, `wachModule_exact_functor`),
explicit cyclotomic realizations (`cyclotomicWachRing`, `cyclotomicTwistDatum`), closed ground
witnesses, and drop-one sharpness counterexamples.

## References

* L. Berger, *Limites de représentations cristallines*, Compositio Math. **140** (2004),
  no. 6, 1473--1498, MR2098398, DOI `10.1112/S0010437X04000879`.
* N. Wach, *Représentations $p$-adiques potentiellement cristallines*, Bull. Soc. Math. France
  **124** (1996), no. 3, 375--400, MR1415732, DOI `10.24033/bsmf.2285`.
* J.-M. Fontaine and G. Laffaille, *Construction de représentations $p$-adiques*, Ann. Sci. École
  Norm. Sup. (4) **15** (1982), no. 4, 547--608, MR0684652, DOI `10.24033/asens.1437`.
-/

public section

namespace PaperLib.PrismaticDieudonne

/-! ### 1. Wach coefficient rings and $(\varphi, \Gamma)$-module data -/

section CoreDefs

/-- Pure data of a Wach coefficient ring on a commutative ring `A` and a group `Γ`. -/
structure WachRing (A Γ : Type*) [CommRing A] [Group Γ] where
  /-- The uniformizing variable `π ∈ A` (e.g. `π = [ε] - 1` in `ℤ_p⟦π⟧`). -/
  pi : A
  /-- The cyclotomic element `q ∈ A` (classically `q = ((1 + π)^p - 1) / π`). -/
  q : A
  /-- The ring Frobenius endomorphism `φ : A →+* A`. -/
  frobenius : A →+* A
  /-- The group action of `Γ` on `A` by ring endomorphisms. -/
  gammaAction : Γ →* (A →+* A)
  /-- The cyclotomic multiplier `χ : Γ → A` governing `γ(π) ≡ χ(γ) π (mod π²)`. -/
  cyclotomic : Γ → A

/-- Wach ring axioms: commutation of `φ` and `Γ`, `φ(π) = π * q`, trivial `Γ`-action modulo `π`,
and `γ(π) - χ(γ) * π ∈ π² A`. -/
@[expose] def IsWachRing {A Γ : Type*} [CommRing A] [Group Γ] (W : WachRing A Γ) : Prop :=
  (∀ (γ : Γ) (a : A), W.frobenius (W.gammaAction γ a) = W.gammaAction γ (W.frobenius a)) ∧
  (W.frobenius W.pi = W.pi * W.q) ∧
  (∀ (γ : Γ) (a : A), ∃ b : A, W.gammaAction γ a - a = W.pi * b) ∧
  (∀ γ : Γ, ∃ u : A, W.gammaAction γ W.pi - W.cyclotomic γ * W.pi = W.pi ^ 2 * u)

/-- An `A`-module `M` is `π`-torsion-free if multiplication by `W.pi` is injective on `M`. -/
@[expose] def IsPiTorsionFree {A Γ : Type*} [CommRing A] [Group Γ] (W : WachRing A Γ)
    (M : Type*) [AddCommGroup M] [Module A M] : Prop := ∀ x : M, W.pi • x = 0 → x = 0

/-- Pure data of a $(\varphi, \Gamma)$-module over a Wach ring `(A, Γ, W)`. -/
structure WachModule {A Γ : Type*} [CommRing A] [Group Γ] (W : WachRing A Γ)
    (M : Type*) [AddCommGroup M] [Module A M] where
  /-- Semilinear Frobenius endomorphism `φ_M : M →_{φ} M`. -/
  frobenius : M →ₛₗ[W.frobenius] M
  /-- Group action of `Γ` on `M` by additive endomorphisms. -/
  gammaAct : Γ →* AddMonoid.End M
  /-- Finite-height bound parameter `h ∈ ℕ` controlling `q^h`-divisibility. -/
  height : ℕ

/-- Public alias for `WachModule`. -/
abbrev WachModuleDatum {A Γ : Type*} [CommRing A] [Group Γ] (W : WachRing A Γ)
    (M : Type*) [AddCommGroup M] [Module A M] : Type _ := WachModule W M

section Predicates

variable {A Γ M M₁ M₂ : Type*} [CommRing A] [Group Γ] [AddCommGroup M] [Module A M]
  [AddCommGroup M₁] [Module A M₁] [AddCommGroup M₂] [Module A M₂]

/-- Semilinearity of `D.gammaAct` and commutation with `D.frobenius`. -/
@[expose] def IsPhiGammaDatum {W : WachRing A Γ} (D : WachModuleDatum W M) : Prop :=
  (∀ (γ : Γ) (a : A) (x : M), D.gammaAct γ (a • x) = W.gammaAction γ a • D.gammaAct γ x) ∧
  (∀ (γ : Γ) (x : M), D.frobenius (D.gammaAct γ x) = D.gammaAct γ (D.frobenius x))

/-- Stability of `N ≤ M` under both `D.frobenius` and `D.gammaAct`. -/
@[expose] def IsPhiGammaStable {W : WachRing A Γ} (D : WachModuleDatum W M)
    (N : Submodule A M) : Prop :=
  (∀ x ∈ N, D.frobenius x ∈ N) ∧ (∀ (γ : Γ) {x : M}, x ∈ N → D.gammaAct γ x ∈ N)

/-- Finite-height condition of level `h` on `N ≤ M`: `q^h • N ≤ A • φ_M(N)`. -/
@[expose] def HasFiniteHeightSubmodule {W : WachRing A Γ} (D : WachModuleDatum W M)
    (N : Submodule A M) (h : ℕ) : Prop :=
  ∀ x ∈ N, W.q ^ h • x ∈ Submodule.span A (D.frobenius '' (N : Set M))

/-- Triviality of the `Γ`-action on `N / π N`: `γ(x) - x ∈ π N` for all `γ ∈ Γ`, `x ∈ N`. -/
@[expose] def IsGammaTrivialModPi {W : WachRing A Γ} (D : WachModuleDatum W M)
    (N : Submodule A M) : Prop :=
  ∀ (γ : Γ) {x : M}, x ∈ N → ∃ y ∈ N, D.gammaAct γ x - x = W.pi • y

/-- Two submodules `N₁, N₂ ≤ M` are `π`-commensurable if each contains a `π`-power multiple
of the other. -/
@[expose] def IsPiCommensurable (W : WachRing A Γ) (N₁ N₂ : Submodule A M) : Prop :=
  (∃ k : ℕ, ∀ x ∈ N₁, W.pi ^ k • x ∈ N₂) ∧ (∃ m : ℕ, ∀ x ∈ N₂, W.pi ^ m • x ∈ N₁)

/-- Regularity of `χ(γ)^k - 1` modulo `π` on `N` for all `k ≥ 1`. -/
@[expose] def IsChiRegularModPi (W : WachRing A Γ) (N : Submodule A M) (γ : Γ) : Prop :=
  ∀ (k : ℕ), 0 < k → ∀ x ∈ N,
    (∃ y ∈ N, (W.cyclotomic γ ^ k - 1) • x = W.pi • y) → ∃ z ∈ N, x = W.pi • z

/-- Predicate characterizing a Wach submodule `N ≤ M` relative to `(L, γ)`. -/
@[expose] def IsWachSubmodule {W : WachRing A Γ} (D : WachModuleDatum W M) (L : Submodule A M)
    (γ : Γ) (N : Submodule A M) : Prop :=
  IsPhiGammaStable D N ∧ IsPiCommensurable W N L ∧ IsGammaTrivialModPi D N ∧
  HasFiniteHeightSubmodule D N D.height ∧ IsChiRegularModPi W N γ

/-- Predicate asserting that `f : M₁ →ₗ[A] M₂` intertwines both Frobenius and `Γ`-actions. -/
@[expose] def IsPhiGammaHom {W : WachRing A Γ} (D₁ : WachModuleDatum W M₁)
    (D₂ : WachModuleDatum W M₂) (f : M₁ →ₗ[A] M₂) : Prop :=
  (∀ x : M₁, f (D₁.frobenius x) = D₂.frobenius (f x)) ∧
  (∀ (γ : Γ) (x : M₁), f (D₁.gammaAct γ x) = D₂.gammaAct γ (f x))

end Predicates

end CoreDefs

/-! ### 2. Cyclotomic $\pi^k$-congruence, Berger--Wach rigidity, and uniqueness -/

section Rigidity

variable {A Γ M M₁ M₂ : Type*} [CommRing A] [Group Γ]
  [AddCommGroup M] [Module A M] [AddCommGroup M₁] [Module A M₁] [AddCommGroup M₂] [Module A M₂]

/-- For every `k : ℕ` and `γ : Γ` in a Wach ring `W`, `γ(π^k) ≡ χ(γ)^k π^k (mod π^{k+1})`. -/
theorem gammaAction_pi_pow_congr {W : WachRing A Γ} (hW : IsWachRing W) (γ : Γ) (k : ℕ) :
    ∃ w : A, W.gammaAction γ (W.pi ^ k) - W.cyclotomic γ ^ k * W.pi ^ k =
      W.pi ^ (k + 1) * w := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨w, hw⟩ := ih; obtain ⟨u, hu⟩ := hW.2.2.2 γ
    refine ⟨W.cyclotomic γ ^ k * u + W.cyclotomic γ * w + W.pi * u * w, ?_⟩
    rw [pow_succ, map_mul, eq_add_of_sub_eq' hw, eq_add_of_sub_eq' hu]; ring

/-- If `χ(γ)^k - 1` is a unit in `A` for all `k > 0`, then every `N ≤ M` is `χ`-regular mod `π`. -/
theorem isChiRegularModPi_of_isUnit {W : WachRing A Γ} {γ : Γ}
    (hu : ∀ k : ℕ, 0 < k → IsUnit (W.cyclotomic γ ^ k - 1)) (N : Submodule A M) :
    IsChiRegularModPi W N γ := fun k hk x _ ⟨y, hy, hxy⟩ ↦ by
  obtain ⟨u, hu_eq⟩ := hu k hk
  refine ⟨(u⁻¹ : Aˣ) • y, N.smul_mem _ hy, ?_⟩
  have h1 := congrArg ((u⁻¹ : Aˣ) • ·) hxy
  rw [← hu_eq, Units.smul_def, Units.smul_def, smul_smul, Units.inv_mul, one_smul] at h1
  rw [h1, Units.smul_def, smul_comm]

private lemma pi_pow_descent_elem {W : WachRing A Γ} (hW : IsWachRing W)
    {D : WachModuleDatum W M} (hD : IsPhiGammaDatum D) (htf : IsPiTorsionFree W M)
    {N : Submodule A M} {γ : Γ} (hN : IsGammaTrivialModPi D N) (hreg : IsChiRegularModPi W N γ)
    {m : ℕ} {x y : M} (hmem : W.pi ^ (m + 1) • x ∈ N) (hy : W.pi ^ (m + 1) • y ∈ N)
    (hgx : D.gammaAct γ x - x = W.pi • y) : W.pi ^ m • x ∈ N := by
  obtain ⟨w, hw⟩ := gammaAction_pi_pow_congr hW γ (m + 1)
  obtain ⟨z₂, hz₂N, hgn⟩ := hN γ hmem
  have hpow : W.pi ^ (m + 2) = W.pi * W.pi ^ (m + 1) := pow_succ' W.pi (m + 1)
  have h1 : (W.cyclotomic γ ^ (m + 1) * W.pi ^ (m + 1)) • (W.pi • y) =
      W.pi • (W.cyclotomic γ ^ (m + 1) • (W.pi ^ (m + 1) • y)) := by
    rw [smul_smul, smul_smul, smul_smul]; congr 1; ring
  have h2 : (W.pi ^ (m + 2) * w) • x = W.pi • (w • (W.pi ^ (m + 1) • x)) := by
    rw [hpow, smul_smul, smul_smul]; congr 1; ring
  have h3 : (W.pi ^ (m + 2) * w) • (W.pi • y) =
      W.pi • ((W.pi * w) • (W.pi ^ (m + 1) • y)) := by
    rw [hpow, smul_smul, smul_smul, smul_smul]; congr 1; ring
  have hact : D.gammaAct γ (W.pi ^ (m + 1) • x) =
      W.cyclotomic γ ^ (m + 1) • (W.pi ^ (m + 1) • x) +
        W.pi • (W.cyclotomic γ ^ (m + 1) • (W.pi ^ (m + 1) • y) +
          w • (W.pi ^ (m + 1) • x) + (W.pi * w) • (W.pi ^ (m + 1) • y)) := by
    rw [hD.1, eq_add_of_sub_eq' hgx, eq_add_of_sub_eq' hw, add_smul, smul_add, smul_add, mul_smul,
      h1, h2, h3]; simp only [smul_add, add_assoc]
  have hcomb : (W.cyclotomic γ ^ (m + 1) - 1) • (W.pi ^ (m + 1) • x) =
      W.pi • (z₂ - (W.cyclotomic γ ^ (m + 1) • (W.pi ^ (m + 1) • y) +
        w • (W.pi ^ (m + 1) • x) + (W.pi * w) • (W.pi ^ (m + 1) • y))) := by
    rw [sub_smul, one_smul, smul_sub, ← hgn, hact]; abel
  obtain ⟨z, hzN, hxz⟩ := hreg (m + 1) (Nat.succ_pos m) _ hmem
    ⟨_, N.sub_mem hz₂N (N.add_mem (N.add_mem (N.smul_mem _ hy) (N.smul_mem _ hmem))
      (N.smul_mem _ hy)), hcomb⟩
  have hEq : W.pi ^ m • x = z :=
    sub_eq_zero.mp (htf _ (by rw [smul_sub, ← mul_smul, ← pow_succ', hxz, sub_self]))
  exact hEq ▸ hzN

/-- **Berger--Wach rigidity lemma**: if a $(\varphi, \Gamma)$-homomorphism into a `π`-torsion-free
module sends `π^k • N₁` into `N₂`, with `N₁, N₂` `Γ`-trivial and `N₂` `χ`-regular mod `π`, then
`f(N₁) ≤ N₂`. -/
theorem wachModule_map_le_of_pi_bounded {W : WachRing A Γ} (hW : IsWachRing W)
    {D₁ : WachModuleDatum W M₁} {D₂ : WachModuleDatum W M₂}
    (_hD₁ : IsPhiGammaDatum D₁) (hD₂ : IsPhiGammaDatum D₂) (htf : IsPiTorsionFree W M₂)
    {f : M₁ →ₗ[A] M₂} (hf : IsPhiGammaHom D₁ D₂ f)
    {N₁ : Submodule A M₁} {N₂ : Submodule A M₂} {γ : Γ}
    (hN₁ : IsGammaTrivialModPi D₁ N₁) (hN₂ : IsGammaTrivialModPi D₂ N₂)
    (hreg : IsChiRegularModPi W N₂ γ) {k : ℕ}
    (hbdd : ∀ x ∈ N₁, W.pi ^ k • f x ∈ N₂) : N₁.map f ≤ N₂ := by
  have hmain : ∀ n : ℕ, (∀ x ∈ N₁, W.pi ^ n • f x ∈ N₂) → ∀ x ∈ N₁, f x ∈ N₂ := fun n ↦ by
    induction n with
    | zero => intro h x hx; simpa using h x hx
    | succ m ih =>
      refine fun h ↦ ih fun x hx ↦ ?_
      obtain ⟨y, hy, hgx⟩ := hN₁ γ hx
      exact pi_pow_descent_elem hW hD₂ htf hN₂ hreg (h x hx) (h y hy)
        (by rw [← hf.2, ← map_sub, hgx, map_smul])
  rintro _ ⟨x, hx, rfl⟩; exact hmain k hbdd x hx

/-- **Uniqueness of Wach submodules** for `π`-commensurable `Γ`-trivial, `χ`-regular submodules. -/
theorem wachModule_unique {W : WachRing A Γ} (hW : IsWachRing W)
    {D : WachModuleDatum W M} (hD : IsPhiGammaDatum D) (htf : IsPiTorsionFree W M)
    {N₁ N₂ : Submodule A M} {γ : Γ} (hcomm : IsPiCommensurable W N₁ N₂)
    (hN₁ : IsGammaTrivialModPi D N₁) (hN₂ : IsGammaTrivialModPi D N₂)
    (hreg₁ : IsChiRegularModPi W N₁ γ) (hreg₂ : IsChiRegularModPi W N₂ γ) : N₁ = N₂ := by
  have hid : IsPhiGammaHom D D LinearMap.id := ⟨fun _ ↦ rfl, fun _ _ ↦ rfl⟩
  obtain ⟨⟨k, hk⟩, ⟨m, hm⟩⟩ := hcomm
  exact le_antisymm
    (by simpa using wachModule_map_le_of_pi_bounded hW hD hD htf hid hN₁ hN₂ hreg₂ hk)
    (by simpa using wachModule_map_le_of_pi_bounded hW hD hD htf hid hN₂ hN₁ hreg₁ hm)

end Rigidity

/-! ### 3. Wach refinement operator $\mathcal{W}$, maximal submodule, height, and existence -/

section RefinementAndExistence

variable {A Γ M : Type*} [CommRing A] [Group Γ] [AddCommGroup M] [Module A M]

private lemma smul_gamma_sub_mem {W : WachRing A Γ} (hW : IsWachRing W)
    {D : WachModuleDatum W M} (hD : IsPhiGammaDatum D) (γ : Γ) (a : A) {x y : M}
    (hxy : D.gammaAct γ x - x = W.pi • y) :
    ∃ b : A, D.gammaAct γ (a • x) - a • x = W.pi • (b • D.gammaAct γ x + a • y) := by
  obtain ⟨b, hb⟩ := hW.2.2.1 γ a
  refine ⟨b, ?_⟩
  rw [hD.1, eq_add_of_sub_eq' hb, add_smul, mul_smul, smul_add, smul_comm W.pi a,
    eq_add_of_sub_eq' hxy, smul_add]; abel

/-- The **Wach refinement operator** `𝒲(N) = {x ∈ N | ∀ γ ∈ Γ, γ(x) - x ∈ π N}`. -/
@[expose]
def wachStep {W : WachRing A Γ} (hW : IsWachRing W)
    {D : WachModuleDatum W M} (hD : IsPhiGammaDatum D) (N : Submodule A M) : Submodule A M where
  carrier := {x : M | x ∈ N ∧ ∀ γ : Γ, ∃ y ∈ N, D.gammaAct γ x - x = W.pi • y}
  zero_mem' := ⟨N.zero_mem, fun _ ↦ ⟨0, N.zero_mem, by simp⟩⟩
  add_mem' := by
    rintro x₁ x₂ ⟨hx₁, hg₁⟩ ⟨hx₂, hg₂⟩
    refine ⟨N.add_mem hx₁ hx₂, fun γ ↦ ?_⟩
    obtain ⟨y₁, hy₁, h₁⟩ := hg₁ γ; obtain ⟨y₂, hy₂, h₂⟩ := hg₂ γ
    exact ⟨y₁ + y₂, N.add_mem hy₁ hy₂, by rw [map_add, smul_add, ← h₁, ← h₂]; abel⟩
  smul_mem' := by
    rintro a x ⟨hx, hgx⟩
    refine ⟨N.smul_mem a hx, fun γ ↦ ?_⟩
    obtain ⟨y, hy, hxy⟩ := hgx γ; obtain ⟨b, hb⟩ := smul_gamma_sub_mem hW hD γ a hxy
    have hgamx : D.gammaAct γ x ∈ N := (eq_add_of_sub_eq' hxy) ▸ N.add_mem hx (N.smul_mem W.pi hy)
    exact ⟨b • D.gammaAct γ x + a • y, N.add_mem (N.smul_mem b hgamx) (N.smul_mem a hy), hb⟩

/-- `wachStep` shrinks a submodule: `𝒲(N) ≤ N`. -/
theorem wachStep_le {W : WachRing A Γ} (hW : IsWachRing W)
    {D : WachModuleDatum W M} (hD : IsPhiGammaDatum D) (N : Submodule A M) :
    wachStep hW hD N ≤ N := fun _ hx ↦ hx.1

/-- `π • N ≤ 𝒲(N)` for every $(\varphi, \Gamma)$-stable submodule `N`. -/
theorem pi_smul_le_wachStep {W : WachRing A Γ} (hW : IsWachRing W)
    {D : WachModuleDatum W M} (hD : IsPhiGammaDatum D)
    {N : Submodule A M} (hN : IsPhiGammaStable D N) :
    ∀ x ∈ N, W.pi • x ∈ wachStep hW hD N := fun x hx ↦ by
  refine ⟨N.smul_mem W.pi hx, fun γ ↦ ?_⟩
  obtain ⟨u, hu⟩ := hW.2.2.2 γ
  have hgpi : W.gammaAction γ W.pi = W.pi * (W.cyclotomic γ + W.pi * u) := by
    rw [eq_add_of_sub_eq' hu]; ring
  exact ⟨(W.cyclotomic γ + W.pi * u) • D.gammaAct γ x - x,
    N.sub_mem (N.smul_mem _ (hN.2 γ hx)) hx, by rw [hD.1, hgpi, mul_smul, smul_sub]⟩

/-- `𝒲(N)` preserves $(\varphi, \Gamma)$-stability. -/
theorem wachStep_isPhiGammaStable {W : WachRing A Γ} (hW : IsWachRing W)
    {D : WachModuleDatum W M} (hD : IsPhiGammaDatum D)
    {N : Submodule A M} (hN : IsPhiGammaStable D N) :
    IsPhiGammaStable D (wachStep hW hD N) := by
  refine ⟨fun x ⟨hx, hgx⟩ ↦ ⟨hN.1 x hx, fun γ ↦ ?_⟩, fun δ x ⟨hx, hgx⟩ ↦ ⟨hN.2 δ hx, fun γ ↦ ?_⟩⟩
  · obtain ⟨y, hy, hxy⟩ := hgx γ
    exact ⟨W.q • D.frobenius y, N.smul_mem W.q (hN.1 y hy),
      by rw [← hD.2, ← map_sub, hxy, map_smulₛₗ, hW.2.1, mul_smul]⟩
  · obtain ⟨y, hy, hxy⟩ := hgx (δ⁻¹ * γ * δ); obtain ⟨u, hu⟩ := hW.2.2.2 δ
    have hgpi : W.gammaAction δ W.pi = W.pi * (W.cyclotomic δ + W.pi * u) := by
      rw [eq_add_of_sub_eq' hu]; ring
    have hconj : D.gammaAct γ (D.gammaAct δ x) - D.gammaAct δ x =
        D.gammaAct δ (D.gammaAct (δ⁻¹ * γ * δ) x - x) := by
      rw [map_sub]; change (D.gammaAct γ * D.gammaAct δ) x - _ = (D.gammaAct δ * _) x - _
      rw [← map_mul, ← map_mul, show δ * (δ⁻¹ * γ * δ) = γ * δ by group]
    exact ⟨(W.cyclotomic δ + W.pi * u) • D.gammaAct δ y, N.smul_mem _ (hN.2 δ hy),
      by rw [hconj, hxy, hD.1, hgpi, mul_smul]⟩

/-- `𝒲(N) = N` holds if and only if `N` is `Γ`-trivial modulo `π`. -/
@[simp] theorem wachStep_eq_self_iff {W : WachRing A Γ} (hW : IsWachRing W)
    {D : WachModuleDatum W M} (hD : IsPhiGammaDatum D) (N : Submodule A M) :
    wachStep hW hD N = N ↔ IsGammaTrivialModPi D N :=
  ⟨fun heq γ _ hx ↦ (heq.symm ▸ hx : _ ∈ wachStep hW hD N).2 γ,
   fun htriv ↦ le_antisymm (wachStep_le hW hD N) fun _ hx ↦ ⟨hx, fun γ ↦ htriv γ hx⟩⟩

/-- The `k`-fold iterate `𝒲^k(L)` of the Wach refinement operator. -/
@[expose]
def wachStepIter {W : WachRing A Γ} (hW : IsWachRing W)
    {D : WachModuleDatum W M} (hD : IsPhiGammaDatum D) (L : Submodule A M) : ℕ → Submodule A M
  | 0 => L
  | n + 1 => wachStep hW hD (wachStepIter hW hD L n)

/-- Each iterate `𝒲^k(L)` of a $(\varphi, \Gamma)$-stable submodule `L` is
$(\varphi, \Gamma)$-stable. -/
theorem wachStepIter_isPhiGammaStable {W : WachRing A Γ} (hW : IsWachRing W)
    {D : WachModuleDatum W M} (hD : IsPhiGammaDatum D)
    {L : Submodule A M} (hL : IsPhiGammaStable D L) (k : ℕ) :
    IsPhiGammaStable D (wachStepIter hW hD L k) := by
  induction k with
  | zero => exact hL
  | succ n ih => exact wachStep_isPhiGammaStable hW hD ih

/-- The sequence `k ↦ 𝒲^k(L)` is antitone. -/
theorem wachStepIter_antitone {W : WachRing A Γ} (hW : IsWachRing W)
    {D : WachModuleDatum W M} (hD : IsPhiGammaDatum D) (L : Submodule A M) :
    Antitone (wachStepIter hW hD L) :=
  antitone_nat_of_succ_le fun n ↦ wachStep_le hW hD (wachStepIter hW hD L n)

/-- For every `k : ℕ` and $(\varphi, \Gamma)$-stable `L`, `π^k • L ≤ 𝒲^k(L)`. -/
theorem pi_pow_smul_le_wachStepIter {W : WachRing A Γ} (hW : IsWachRing W)
    {D : WachModuleDatum W M} (hD : IsPhiGammaDatum D)
    {L : Submodule A M} (hL : IsPhiGammaStable D L) (k : ℕ) :
    ∀ x ∈ L, W.pi ^ k • x ∈ wachStepIter hW hD L k := by
  induction k with
  | zero => intro x hx; simpa [wachStepIter] using hx
  | succ n ih =>
    intro x hx; rw [pow_succ', mul_smul]
    exact pi_smul_le_wachStep hW hD (wachStepIter_isPhiGammaStable hW hD hL n) _ (ih x hx)

/-- The maximal `Γ`-stable, `Γ`-trivial-modulo-`π` submodule `N_max(L) ≤ L`. -/
@[expose]
def wachMaxSubmodule {W : WachRing A Γ} (D : WachModuleDatum W M)
    (L : Submodule A M) : Submodule A M :=
  sSup {S : Submodule A M |
    S ≤ L ∧ (∀ (γ : Γ) {x : M}, x ∈ S → D.gammaAct γ x ∈ S) ∧ IsGammaTrivialModPi D S}

/-- `N_max(L) ≤ L`. -/
theorem wachMaxSubmodule_le {W : WachRing A Γ} (D : WachModuleDatum W M)
    (L : Submodule A M) : wachMaxSubmodule D L ≤ L := sSup_le fun _ hS ↦ hS.1

/-- `N_max(L)` is `Γ`-trivial modulo `π`. -/
theorem wachMaxSubmodule_isGammaTrivialModPi {W : WachRing A Γ} (hW : IsWachRing W)
    {D : WachModuleDatum W M} (hD : IsPhiGammaDatum D) (L : Submodule A M) :
    IsGammaTrivialModPi D (wachMaxSubmodule D L) := fun γ x hx ↦
  (sSup_le (fun S hS z hz ↦ ⟨le_sSup hS hz, fun γ' ↦ by
    obtain ⟨y, hy, hzy⟩ := hS.2.2 γ' hz; exact ⟨y, le_sSup hS hy, hzy⟩⟩) :
      wachMaxSubmodule D L ≤ wachStep hW hD (wachMaxSubmodule D L)) hx |>.2 γ

/-- **Automatic `φ`-stability** of `N_max(L)` for $(\varphi, \Gamma)$-stable `L`. -/
theorem wachMaxSubmodule_isPhiGammaStable {W : WachRing A Γ} (hW : IsWachRing W)
    {D : WachModuleDatum W M} (hD : IsPhiGammaDatum D)
    {L : Submodule A M} (hL : IsPhiGammaStable D L) :
    IsPhiGammaStable D (wachMaxSubmodule D L) := by
  refine ⟨?_, fun γ x hx ↦ by
    obtain ⟨y, hy, hxy⟩ := wachMaxSubmodule_isGammaTrivialModPi hW hD L γ hx
    exact (eq_add_of_sub_eq' hxy) ▸ Submodule.add_mem _ hx (Submodule.smul_mem _ W.pi hy)⟩
  let Tphi : Submodule A M :=
    { carrier := {z : M | D.frobenius z ∈ wachMaxSubmodule D L}
      zero_mem' := by simp
      add_mem' := fun ha hb ↦ by
        change D.frobenius _ ∈ wachMaxSubmodule D L; rw [map_add]; exact Submodule.add_mem _ ha hb
      smul_mem' := fun a z hz ↦ by
        change D.frobenius (a • z) ∈ wachMaxSubmodule D L
        rw [map_smulₛₗ]; exact Submodule.smul_mem _ _ hz }
  have hle : wachMaxSubmodule D L ≤ Tphi := sSup_le fun S hS z hz ↦ by
    have htriv : IsGammaTrivialModPi D (Submodule.span A (D.frobenius '' (S : Set M))) := by
      intro γ u hu
      refine Submodule.span_induction (p := fun u _ ↦
          ∃ y ∈ Submodule.span A (D.frobenius '' (S : Set M)), D.gammaAct γ u - u = W.pi • y)
        ?_ ⟨0, Submodule.zero_mem _, by simp⟩ ?_ ?_ hu
      · rintro _ ⟨s, hs, rfl⟩
        obtain ⟨y, hyS, hsy⟩ := hS.2.2 γ hs
        exact ⟨W.q • D.frobenius y, Submodule.smul_mem _ W.q (Submodule.subset_span ⟨y, hyS, rfl⟩),
          by rw [← hD.2, ← map_sub, hsy, map_smulₛₗ, hW.2.1, mul_smul]⟩
      · rintro u₁ u₂ _ _ ⟨y₁, hy₁, h₁⟩ ⟨y₂, hy₂, h₂⟩
        exact ⟨y₁ + y₂, Submodule.add_mem _ hy₁ hy₂, by rw [map_add, smul_add, ← h₁, ← h₂]; abel⟩
      · rintro a u hu_mem ⟨y, hy, huy⟩
        obtain ⟨b, hb⟩ := smul_gamma_sub_mem hW hD γ a huy
        have hgu : D.gammaAct γ u ∈ Submodule.span A (D.frobenius '' (S : Set M)) :=
          (eq_add_of_sub_eq' huy) ▸ Submodule.add_mem _ hu_mem (Submodule.smul_mem _ W.pi hy)
        exact ⟨b • D.gammaAct γ u + a • y,
          Submodule.add_mem _ (Submodule.smul_mem _ b hgu) (Submodule.smul_mem _ a hy), hb⟩
    have hS_phi : Submodule.span A (D.frobenius '' (S : Set M)) ≤ wachMaxSubmodule D L :=
      le_sSup ⟨Submodule.span_le.mpr fun _ ⟨s, hs, h⟩ ↦ h ▸ hL.1 s (hS.1 hs),
        fun γ u hu ↦ by
          obtain ⟨y, hy, huy⟩ := htriv γ hu
          exact (eq_add_of_sub_eq' huy) ▸ Submodule.add_mem _ hu (Submodule.smul_mem _ W.pi hy),
        htriv⟩
    exact hS_phi (Submodule.subset_span ⟨z, hz, rfl⟩)
  exact fun x hx ↦ hle hx

private lemma le_wachStepIter_of_isGammaTrivial {W : WachRing A Γ} (hW : IsWachRing W)
    {D : WachModuleDatum W M} (hD : IsPhiGammaDatum D)
    {L N : Submodule A M} (hNL : N ≤ L) (hNtriv : IsGammaTrivialModPi D N) (k : ℕ) :
    N ≤ wachStepIter hW hD L k := by
  induction k with
  | zero => exact hNL
  | succ n ih =>
    intro x hx; refine ⟨ih hx, fun γ ↦ ?_⟩
    obtain ⟨y, hyN, hxy⟩ := hNtriv γ hx; exact ⟨y, ih hyN, hxy⟩

private lemma wachStepIter_succ_eq {W : WachRing A Γ} (hW : IsWachRing W)
    {D : WachModuleDatum W M} (hD : IsPhiGammaDatum D) (L : Submodule A M) (j : ℕ) :
    wachStepIter hW hD L (j + 1) = wachStepIter hW hD (wachStep hW hD L) j := by
  induction j with
  | zero => rfl
  | succ r ih => change wachStep hW hD _ = wachStep hW hD _; rw [ih]

private lemma wachStepIter_le_of_pi_pow {W : WachRing A Γ} (hW : IsWachRing W)
    {D : WachModuleDatum W M} (hD : IsPhiGammaDatum D) (htf : IsPiTorsionFree W M)
    {N : Submodule A M} {γ : Γ} (hNtriv : IsGammaTrivialModPi D N)
    (hNreg : IsChiRegularModPi W N γ) (k : ℕ) :
    ∀ {L : Submodule A M}, (∀ x ∈ L, W.pi ^ k • x ∈ N) → wachStepIter hW hD L k ≤ N := by
  induction k with
  | zero => intro L hbdd x hx; simpa [wachStepIter] using hbdd x hx
  | succ m ih =>
    intro L hbdd; rw [wachStepIter_succ_eq]
    refine ih fun x hx ↦ ?_
    obtain ⟨y, hyL, hgx⟩ := hx.2 γ
    exact pi_pow_descent_elem hW hD htf hNtriv hNreg (hbdd x hx.1) (hbdd y hyL) hgx

/-- **Finite-step convergence**: `𝒲^k(L) = N = N_max(L)` under `π^k L ≤ N ≤ L`. -/
theorem wachStepIter_eq_wachMaxSubmodule {W : WachRing A Γ} (hW : IsWachRing W)
    {D : WachModuleDatum W M} (hD : IsPhiGammaDatum D) (htf : IsPiTorsionFree W M)
    {L N : Submodule A M} (hNL : N ≤ L) {γ : Γ}
    (hNtriv : IsGammaTrivialModPi D N) (hNreg : IsChiRegularModPi W N γ) {k : ℕ}
    (hbdd : ∀ x ∈ L, W.pi ^ k • x ∈ N) :
    wachStepIter hW hD L k = N ∧ N = wachMaxSubmodule D L := by
  have h1 : N ≤ wachMaxSubmodule D L := le_sSup ⟨hNL, fun γ' _ hx ↦ by
    obtain ⟨y, hy, hxy⟩ := hNtriv γ' hx
    exact (eq_add_of_sub_eq' hxy) ▸ N.add_mem hx (N.smul_mem W.pi hy), hNtriv⟩
  have h2 := le_wachStepIter_of_isGammaTrivial hW hD (wachMaxSubmodule_le D L)
    (wachMaxSubmodule_isGammaTrivialModPi hW hD L) k
  have h3 := wachStepIter_le_of_pi_pow hW hD htf hNtriv hNreg k hbdd
  exact ⟨le_antisymm h3 (h1.trans h2), le_antisymm h1 (h2.trans h3)⟩

/-- **Height propagation, step 1**: `π^k q^{h+k} • N ≤ A • φ_M(N)` when `π^k L ≤ N ≤ L`. -/
theorem pi_pow_q_pow_smul_mem_frobeniusSpan {W : WachRing A Γ} (hW : IsWachRing W)
    {D : WachModuleDatum W M} {L N : Submodule A M} {h k : ℕ}
    (hNL : N ≤ L) (hLht : HasFiniteHeightSubmodule D L h)
    (hbdd : ∀ x ∈ L, W.pi ^ k • x ∈ N) :
    ∀ x ∈ N, (W.pi ^ k * W.q ^ (h + k)) • x ∈ Submodule.span A (D.frobenius '' (N : Set M)) := by
  intro x hx
  have hfpi : W.frobenius (W.pi ^ k) = W.pi ^ k * W.q ^ k := by rw [map_pow, hW.2.1, mul_pow]
  have hscaled : (W.pi ^ k * W.q ^ k) • (W.q ^ h • x) ∈
      Submodule.span A (D.frobenius '' (N : Set M)) :=
    Submodule.span_induction (p := fun z _ ↦
        (W.pi ^ k * W.q ^ k) • z ∈ Submodule.span A (D.frobenius '' (N : Set M)))
      (by rintro _ ⟨l, hl, rfl⟩; rw [← hfpi, ← map_smulₛₗ]
          exact Submodule.subset_span ⟨W.pi ^ k • l, hbdd l hl, rfl⟩)
      (by simp) (fun _ _ _ _ h₁ h₂ ↦ by rw [smul_add]; exact Submodule.add_mem _ h₁ h₂)
      (fun a _ _ hz ↦ by rw [smul_comm]; exact Submodule.smul_mem _ a hz) (hLht x (hNL hx))
  convert hscaled using 1; rw [smul_smul]; congr 1; ring

/-- **Height propagation, step 2**: `π`-saturation of `A • φ_M(N)` yields height `≤ h + k`. -/
theorem hasFiniteHeightSubmodule_of_pi_saturated {W : WachRing A Γ} (hW : IsWachRing W)
    {D : WachModuleDatum W M} {L N : Submodule A M} {h k : ℕ}
    (hNL : N ≤ L) (hLht : HasFiniteHeightSubmodule D L h)
    (hbdd : ∀ x ∈ L, W.pi ^ k • x ∈ N)
    (hsat : ∀ y ∈ N, W.pi • y ∈ Submodule.span A (D.frobenius '' (N : Set M)) →
      y ∈ Submodule.span A (D.frobenius '' (N : Set M))) :
    HasFiniteHeightSubmodule D N (h + k) := fun x hx ↦ by
  have hcancel : ∀ j : ℕ, ∀ y ∈ N,
      W.pi ^ j • y ∈ Submodule.span A (D.frobenius '' (N : Set M)) →
      y ∈ Submodule.span A (D.frobenius '' (N : Set M)) := fun j ↦ by
    induction j with
    | zero => intro y _ hy; simpa using hy
    | succ r ih => intro y hy hpi; rw [pow_succ', mul_smul] at hpi
                   exact ih y hy (hsat _ (N.smul_mem _ hy) hpi)
  refine hcancel k (W.q ^ (h + k) • x) (N.smul_mem _ hx) ?_
  rw [← mul_smul]; exact pi_pow_q_pow_smul_mem_frobeniusSpan hW hNL hLht hbdd x hx

/-- **Artinian stabilization** of `n ↦ 𝒲^n(L)` when `L / π^k L` is Artinian. -/
theorem wachStepIter_stabilizes_of_artinian {W : WachRing A Γ} (hW : IsWachRing W)
    {D : WachModuleDatum W M} (hD : IsPhiGammaDatum D) (L : Submodule A M) {k : ℕ}
    (hart : IsArtinian A (L ⧸ LinearMap.range (LinearMap.lsmul A L (W.pi ^ k))))
    (hnoncoll : ∀ n : ℕ, ∀ x ∈ L, W.pi ^ k • x ∈ wachStepIter hW hD L n) :
    ∃ n₀ : ℕ, wachStepIter hW hD L (n₀ + 1) = wachStepIter hW hD L n₀ := by
  let P : Submodule A L := LinearMap.range (LinearMap.lsmul A L (W.pi ^ k))
  let chain : ℕ → Submodule A (L ⧸ P) :=
    fun n ↦ ((wachStepIter hW hD L n).comap L.subtype).map P.mkQ
  let f : ℕ →o (Submodule A (L ⧸ P))ᵒᵈ :=
    ⟨fun n ↦ OrderDual.toDual (chain n), fun _ _ hab ↦
      Submodule.map_mono (Submodule.comap_mono (wachStepIter_antitone hW hD L hab))⟩
  obtain ⟨n₀, hn₀⟩ := IsArtinian.monotone_stabilizes (M := L ⧸ P) f
  refine ⟨n₀, le_antisymm (wachStepIter_antitone hW hD L (Nat.le_succ n₀)) fun x hx ↦ ?_⟩
  have hxL : x ∈ L := wachStepIter_antitone hW hD L (Nat.zero_le n₀) hx
  have heq : chain n₀ = chain (n₀ + 1) := OrderDual.ofDual_inj.mpr (hn₀ (n₀ + 1) (Nat.le_succ n₀))
  rcases (heq ▸ ⟨⟨x, hxL⟩, hx, rfl⟩ : P.mkQ ⟨x, hxL⟩ ∈ chain (n₀ + 1)) with ⟨⟨y, _⟩, hy, hqeq⟩
  rcases (Submodule.Quotient.eq P).mp hqeq with ⟨⟨z, hzL⟩, hz⟩
  have hval : W.pi ^ k • z = y - x := congrArg Subtype.val hz
  have hxz : x = y - W.pi ^ k • z := eq_sub_of_add_eq (by rw [hval]; abel)
  rw [hxz]; exact (wachStepIter hW hD L (n₀ + 1)).sub_mem hy (hnoncoll (n₀ + 1) z hzL)

/-- **Existence and uniqueness of Wach submodules (general finite-height lattice case)**. -/
theorem wachModule_exists_unique_of_finiteHeight {W : WachRing A Γ} (hW : IsWachRing W)
    {D : WachModuleDatum W M} (hD : IsPhiGammaDatum D) (htf : IsPiTorsionFree W M)
    {L : Submodule A M} (hL : IsPhiGammaStable D L) {h k : ℕ}
    (hht_eq : D.height = h + k) (hLht : HasFiniteHeightSubmodule D L h) {γ : Γ}
    (hnoncoll : ∀ x ∈ L, W.pi ^ k • x ∈ wachMaxSubmodule D L)
    (hreg : IsChiRegularModPi W (wachMaxSubmodule D L) γ)
    (hsat : ∀ y ∈ wachMaxSubmodule D L,
      W.pi • y ∈ Submodule.span A (D.frobenius '' (wachMaxSubmodule D L : Set M)) →
      y ∈ Submodule.span A (D.frobenius '' (wachMaxSubmodule D L : Set M))) :
    (∃! N : Submodule A M, IsWachSubmodule D L γ N) ∧
      IsWachSubmodule D L γ (wachMaxSubmodule D L) ∧
      wachStepIter hW hD L k = wachMaxSubmodule D L := by
  have hmax_le := wachMaxSubmodule_le D L
  have hmax_triv := wachMaxSubmodule_isGammaTrivialModPi hW hD L
  have hmax_wach : IsWachSubmodule D L γ (wachMaxSubmodule D L) :=
    ⟨wachMaxSubmodule_isPhiGammaStable hW hD hL,
     ⟨⟨0, fun x hx ↦ by simpa using hmax_le hx⟩, ⟨k, hnoncoll⟩⟩, hmax_triv,
     hht_eq ▸ hasFiniteHeightSubmodule_of_pi_saturated hW hmax_le hLht hnoncoll hsat, hreg⟩
  refine ⟨⟨wachMaxSubmodule D L, hmax_wach, fun N hN ↦ ?_⟩, hmax_wach,
    (wachStepIter_eq_wachMaxSubmodule hW hD htf hmax_le hmax_triv hreg hnoncoll).1⟩
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hN.2.1
  exact wachModule_unique hW hD htf
    ⟨⟨a + k, fun x hx ↦ by rw [add_comm, pow_add, mul_smul]; exact hnoncoll _ (ha x hx)⟩,
     ⟨b, fun x hx ↦ hb x (hmax_le hx)⟩⟩ hN.2.2.1 hmax_triv hN.2.2.2.2 hreg

/-- **Existence and uniqueness of Wach submodules (Artinian rational case)**. -/
theorem wachModule_exists_unique_of_artinian {W : WachRing A Γ} (hW : IsWachRing W)
    {D : WachModuleDatum W M} (hD : IsPhiGammaDatum D) (htf : IsPiTorsionFree W M)
    {L : Submodule A M} (hL : IsPhiGammaStable D L) {h k : ℕ}
    (hht_eq : D.height = h + k) (hLht : HasFiniteHeightSubmodule D L h) {γ : Γ}
    (hu : ∀ j : ℕ, 0 < j → IsUnit (W.cyclotomic γ ^ j - 1))
    (hart : IsArtinian A (L ⧸ LinearMap.range (LinearMap.lsmul A L (W.pi ^ k))))
    (hnoncoll : ∀ n : ℕ, ∀ x ∈ L, W.pi ^ k • x ∈ wachStepIter hW hD L n)
    (hsat : ∀ y ∈ wachStepIter hW hD L k,
      W.pi • y ∈ Submodule.span A (D.frobenius '' (wachStepIter hW hD L k : Set M)) →
      y ∈ Submodule.span A (D.frobenius '' (wachStepIter hW hD L k : Set M))) :
    (∃! N : Submodule A M, IsWachSubmodule D L γ N) ∧
      IsWachSubmodule D L γ (wachMaxSubmodule D L) ∧
      wachStepIter hW hD L k = wachMaxSubmodule D L := by
  obtain ⟨n₀, hn₀⟩ := wachStepIter_stabilizes_of_artinian hW hD L hart hnoncoll
  have hconv := wachStepIter_eq_wachMaxSubmodule hW hD htf
    (wachStepIter_antitone hW hD L (Nat.zero_le n₀)) ((wachStep_eq_self_iff hW hD _).mp hn₀)
    (isChiRegularModPi_of_isUnit hu _) (hnoncoll n₀)
  have hmax_eq : wachStepIter hW hD L k = wachMaxSubmodule D L := hconv.1.trans hconv.2
  exact wachModule_exists_unique_of_finiteHeight hW hD htf hL hht_eq hLht
    (fun x hx ↦ hmax_eq ▸ hnoncoll k x hx) (isChiRegularModPi_of_isUnit hu _) (hmax_eq ▸ hsat)

end RefinementAndExistence

/-! ### 4. Functoriality and exactness of $V \mapsto N(V)$ -/

section Exactness

variable {A Γ M₁ M₂ M₃ : Type*} [CommRing A] [Group Γ]
  [AddCommGroup M₁] [Module A M₁] [AddCommGroup M₂] [Module A M₂] [AddCommGroup M₃] [Module A M₃]

/-- **Functoriality of Wach modules**. -/
theorem wachModule_functorial {W : WachRing A Γ} (hW : IsWachRing W)
    {D₁ : WachModuleDatum W M₁} {D₂ : WachModuleDatum W M₂}
    (hD₁ : IsPhiGammaDatum D₁) (hD₂ : IsPhiGammaDatum D₂) (htf₂ : IsPiTorsionFree W M₂)
    {L₁ N₁ : Submodule A M₁} {L₂ N₂ : Submodule A M₂} {γ : Γ}
    (hN₁ : IsWachSubmodule D₁ L₁ γ N₁) (hN₂ : IsWachSubmodule D₂ L₂ γ N₂)
    {u : M₁ →ₗ[A] M₂} (hu : IsPhiGammaHom D₁ D₂ u) (hL : L₁.map u ≤ L₂) : N₁.map u ≤ N₂ := by
  obtain ⟨⟨k₁, hk₁⟩, _⟩ := hN₁.2.1; obtain ⟨_, ⟨k₂, hk₂⟩⟩ := hN₂.2.1
  refine wachModule_map_le_of_pi_bounded hW hD₁ hD₂ htf₂ hu hN₁.2.2.1 hN₂.2.2.1 hN₂.2.2.2.2
    (k := k₂ + k₁) fun x hx ↦ ?_
  rw [pow_add, mul_smul, ← map_smul]; exact hk₂ _ (hL ⟨W.pi ^ k₁ • x, hk₁ x hx, rfl⟩)

/-- **Integral left exactness** of Wach modules on a short exact sequence with bounded pullback. -/
theorem wachModule_left_exact {W : WachRing A Γ} (hW : IsWachRing W)
    {D₁ : WachModuleDatum W M₁} {D₂ : WachModuleDatum W M₂} {D₃ : WachModuleDatum W M₃}
    (hD₁ : IsPhiGammaDatum D₁) (hD₂ : IsPhiGammaDatum D₂) (hD₃ : IsPhiGammaDatum D₃)
    (htf₁ : IsPiTorsionFree W M₁) (htf₂ : IsPiTorsionFree W M₂) (htf₃ : IsPiTorsionFree W M₃)
    {L₁ N₁ : Submodule A M₁} {L₂ N₂ : Submodule A M₂} {L₃ N₃ : Submodule A M₃} {γ : Γ}
    (hN₁ : IsWachSubmodule D₁ L₁ γ N₁) (hN₂ : IsWachSubmodule D₂ L₂ γ N₂)
    (hN₃ : IsWachSubmodule D₃ L₃ γ N₃) {f : M₁ →ₗ[A] M₂} {g : M₂ →ₗ[A] M₃}
    (hf_hom : IsPhiGammaHom D₁ D₂ f) (hg_hom : IsPhiGammaHom D₂ D₃ g)
    (hf_inj : Function.Injective f) (hfg : Function.Exact f g)
    (hfL : L₁.map f ≤ L₂) (hgL : L₂.map g ≤ L₃)
    {k : ℕ} (hpull : ∀ x : M₁, f x ∈ N₂ → W.pi ^ k • x ∈ N₁) :
    let fN : N₁ →ₗ[A] N₂ :=
      f.restrict (fun x hx ↦ wachModule_functorial hW hD₁ hD₂ htf₂ hN₁ hN₂ hf_hom hfL ⟨x, hx, rfl⟩)
    let gN : N₂ →ₗ[A] N₃ :=
      g.restrict (fun x hx ↦ wachModule_functorial hW hD₂ hD₃ htf₃ hN₂ hN₃ hg_hom hgL ⟨x, hx, rfl⟩)
    Function.Injective fN ∧ Function.Exact fN gN := by
  intro fN gN
  refine ⟨fun x y hxy ↦ Subtype.ext (hf_inj (congrArg Subtype.val hxy)), fun y ↦ ?_⟩
  have hS_triv : IsGammaTrivialModPi D₁ (N₂.comap f) := fun δ x hx ↦ by
    obtain ⟨z, hzN₂, hgz⟩ := hN₂.2.2.1 δ hx
    have hgz' : f (D₁.gammaAct δ x - x) = W.pi • z := by rw [map_sub, hf_hom.2, hgz]
    obtain ⟨w, hw⟩ := (hfg z).mp (htf₃ _ (by rw [← map_smul, ← hgz', hfg.apply_apply_eq_zero]))
    exact ⟨w, by simpa [hw] using hzN₂, hf_inj (by rw [hgz', map_smul, hw])⟩
  have hS_le : N₂.comap f ≤ N₁ := by
    simpa using wachModule_map_le_of_pi_bounded hW hD₁ hD₁ htf₁ (f := LinearMap.id)
      ⟨fun _ ↦ rfl, fun _ _ ↦ rfl⟩ hS_triv hN₁.2.2.1 hN₁.2.2.2.2 hpull
  exact ⟨fun hgy ↦ let ⟨x, hx⟩ := (hfg y.1).mp (congrArg Subtype.val hgy)
      ⟨⟨x, hS_le (by simp [hx])⟩, Subtype.ext hx⟩,
    fun ⟨x, hx⟩ ↦ Subtype.ext (hx ▸ hfg.apply_apply_eq_zero x.1)⟩

/-- **Exactness of the Wach module functor `V ↦ N(V)`** when `χ(γ)^j - 1 ∈ Aˣ` for all `j > 0`. -/
theorem wachModule_exact_functor {W : WachRing A Γ} (hW : IsWachRing W)
    {D₁ : WachModuleDatum W M₁} {D₂ : WachModuleDatum W M₂} {D₃ : WachModuleDatum W M₃}
    (hD₁ : IsPhiGammaDatum D₁) (hD₂ : IsPhiGammaDatum D₂) (hD₃ : IsPhiGammaDatum D₃)
    (htf₁ : IsPiTorsionFree W M₁) (htf₂ : IsPiTorsionFree W M₂) (htf₃ : IsPiTorsionFree W M₃)
    {L₁ N₁ : Submodule A M₁} {L₂ N₂ : Submodule A M₂} {L₃ N₃ : Submodule A M₃} {γ : Γ}
    (hu : ∀ j : ℕ, 0 < j → IsUnit (W.cyclotomic γ ^ j - 1))
    (hN₁ : IsWachSubmodule D₁ L₁ γ N₁) (hN₂ : IsWachSubmodule D₂ L₂ γ N₂)
    (hN₃ : IsWachSubmodule D₃ L₃ γ N₃) {f : M₁ →ₗ[A] M₂} {g : M₂ →ₗ[A] M₃}
    (hf_hom : IsPhiGammaHom D₁ D₂ f) (hg_hom : IsPhiGammaHom D₂ D₃ g)
    (hf_inj : Function.Injective f) (hfg : Function.Exact f g)
    (hfL : L₁.map f ≤ L₂) (hgL : L₂.map g ≤ L₃)
    {k m : ℕ} (hpull : ∀ x : M₁, f x ∈ N₂ → W.pi ^ k • x ∈ N₁)
    (hpush : ∀ z ∈ N₃, W.pi ^ m • z ∈ N₂.map g) :
    let fN : N₁ →ₗ[A] N₂ :=
      f.restrict (fun x hx ↦ wachModule_functorial hW hD₁ hD₂ htf₂ hN₁ hN₂ hf_hom hfL ⟨x, hx, rfl⟩)
    let gN : N₂ →ₗ[A] N₃ :=
      g.restrict (fun x hx ↦ wachModule_functorial hW hD₂ hD₃ htf₃ hN₂ hN₃ hg_hom hgL ⟨x, hx, rfl⟩)
    Function.Injective fN ∧ Function.Surjective gN ∧ Function.Exact fN gN := by
  intro fN gN
  obtain ⟨hinj, hex⟩ := wachModule_left_exact hW hD₁ hD₂ hD₃ htf₁ htf₂ htf₃ hN₁ hN₂ hN₃
    hf_hom hg_hom hf_inj hfg hfL hgL hpull
  refine ⟨hinj, fun ⟨z, hzN₃⟩ ↦ ?_, hex⟩
  have hQ_triv : IsGammaTrivialModPi D₃ (N₂.map g) := by
    rintro δ _ ⟨x, hxN₂, rfl⟩
    obtain ⟨y, hyN₂, hgx⟩ := hN₂.2.2.1 δ hxN₂
    exact ⟨g y, ⟨y, hyN₂, rfl⟩, by rw [← hg_hom.2, ← map_sub, hgx, map_smul]⟩
  have hN₃_le : N₃ ≤ N₂.map g := by
    simpa using wachModule_map_le_of_pi_bounded hW hD₃ hD₃ htf₃ (f := LinearMap.id)
      ⟨fun _ ↦ rfl, fun _ _ ↦ rfl⟩ hN₃.2.2.1 hQ_triv
      (isChiRegularModPi_of_isUnit hu (N₂.map g)) hpush
  obtain ⟨x, hxN₂, hgx⟩ := hN₃_le hzN₃; exact ⟨⟨x, hxN₂⟩, Subtype.ext hgx⟩

end Exactness

/-! ### 5. Cyclotomic power-series realizations, ground witnesses, and sharpness -/

section CyclotomicRealization

private lemma coeff_zero_one_add_X_pow_sub_one {R : Type*} [CommRing R] (n : ℕ) :
    PowerSeries.constantCoeff ((1 + PowerSeries.X : PowerSeries R) ^ n - 1) = 0 := by simp

private lemma coeff_one_one_add_X_pow_sub_one {R : Type*} [CommRing R] (n : ℕ) :
    PowerSeries.coeff 1 ((1 + PowerSeries.X : PowerSeries R) ^ n - 1) = (n : R) := by
  have h1 : PowerSeries.coeff 1 ((1 + PowerSeries.X : PowerSeries R) ^ n) = (n : R) := by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, mul_add, mul_one, map_add, ih, mul_comm _ PowerSeries.X,
        PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply]; simp
  rw [map_sub, h1, PowerSeries.coeff_one]; simp

private lemma hasSubst_one_add_X_pow_sub_one {R : Type*} [CommRing R] (n : ℕ) :
    PowerSeries.HasSubst ((1 + PowerSeries.X : PowerSeries R) ^ n - 1) :=
  PowerSeries.HasSubst.of_constantCoeff_zero' (coeff_zero_one_add_X_pow_sub_one n)

private lemma exists_X_sq_mul_of_coeff_zero_one {R : Type*} [CommRing R] {f : PowerSeries R}
    (h0 : PowerSeries.constantCoeff f = 0) (h1 : PowerSeries.coeff 1 f = 0) :
    ∃ u : PowerSeries R, f = PowerSeries.X ^ 2 * u := by
  obtain ⟨g, hg⟩ := PowerSeries.X_dvd_iff.mpr h0
  obtain ⟨u, hu⟩ := PowerSeries.X_dvd_iff.mpr (show PowerSeries.constantCoeff g = 0 by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← PowerSeries.coeff_succ_X_mul (n := 0),
      ← hg, h1])
  exact ⟨u, by rw [hg, hu, sq, mul_assoc]⟩

private lemma coeff_lt_X_pow_mul {R : Type*} [CommRing R] {m n : ℕ} (h : m < n)
    (f : PowerSeries R) : PowerSeries.coeff m (PowerSeries.X ^ n * f) = 0 := by
  rw [PowerSeries.coeff_mul]; refine Finset.sum_eq_zero fun p hp ↦ ?_
  rw [Finset.mem_antidiagonal] at hp
  rw [PowerSeries.coeff_X_pow, ite_eq_right_iff.mpr fun he ↦ by omega, zero_mul]

private lemma ringAut_apply_inv {A : Type*} [CommRing A] (e : RingAut A) (x : A) :
    e (e⁻¹ x) = x := e.apply_symm_apply x

private lemma zpow_ringAut_comm {A : Type*} [CommRing A] (e : RingAut A) (φ : A → A)
    (h1 : ∀ x, φ (e x) = e (φ x)) (n : ℤ) (x : A) : φ ((e ^ n) x) = (e ^ n) (φ x) := by
  have hinv : ∀ y, φ (e⁻¹ y) = e⁻¹ (φ y) := fun y ↦
    e.injective (by rw [← h1, ringAut_apply_inv, ringAut_apply_inv])
  induction n using Int.induction_on generalizing x with
  | zero => rfl
  | succ k ih => rw [zpow_add, zpow_one]; exact (ih (e x)).trans (congrArg _ (h1 x))
  | pred k ih => rw [zpow_sub, zpow_one]; exact (ih (e⁻¹ x)).trans (congrArg _ (hinv x))

private lemma zpow_ringAut_inv_prop {A B : Type*} [CommRing A] (e : RingAut A) (ψ : A → B)
    (h1 : ∀ x, ψ (e x) = ψ x) (n : ℤ) (x : A) : ψ ((e ^ n) x) = ψ x := by
  have hinv : ∀ y, ψ (e⁻¹ y) = ψ y := fun y ↦ by rw [← h1, ringAut_apply_inv]
  induction n using Int.induction_on generalizing x with
  | zero => rfl
  | succ k ih => rw [zpow_add, zpow_one]; exact (ih (e x)).trans (h1 x)
  | pred k ih => rw [zpow_sub, zpow_one]; exact (ih (e⁻¹ x)).trans (hinv x)

private lemma zpow_ringAut_fix {A : Type*} [CommRing A] (e : RingAut A) {x : A}
    (h1 : e x = x) (n : ℤ) : (e ^ n) x = x := by
  have hinv : e⁻¹ x = x := e.injective (by rw [ringAut_apply_inv, h1])
  induction n using Int.induction_on with
  | zero => rfl
  | succ k ih => rw [zpow_add, zpow_one]; change (e ^ (k : ℤ)) (e x) = x; rw [h1, ih]
  | pred k ih => rw [zpow_sub, zpow_one]; change (e ^ (-(k : ℤ))) (e⁻¹ x) = x; rw [hinv, ih]

private lemma geom_sum_one_add_X {R : Type*} [CommRing R] (p : ℕ) :
    PowerSeries.substAlgHom (hasSubst_one_add_X_pow_sub_one (R := R) p)
      (PowerSeries.X : PowerSeries R) =
      PowerSeries.X * ∑ k ∈ Finset.range p, (1 + PowerSeries.X : PowerSeries R) ^ k := by
  rw [PowerSeries.substAlgHom_X]
  have h := geom_sum_mul (1 + PowerSeries.X : PowerSeries R) p
  rw [show (1 + PowerSeries.X : PowerSeries R) - 1 = PowerSeries.X by ring, mul_comm] at h
  exact h.symm

/-- Cyclotomic substitution automorphism `f(π) ↦ f((1 + π)^c - 1)` on `PowerSeries R`
when `c ∈ Rˣ`. -/
@[expose] noncomputable def cyclotomicGammaEquiv (R : Type*) [CommRing R] (c : ℕ)
    (hc : IsUnit (c : R)) : RingAut (PowerSeries R) :=
  let P : PowerSeries R := (1 + PowerSeries.X) ^ c - 1
  let hP0 : P.constantCoeff = 0 := by exact coeff_zero_one_add_X_pow_sub_one c
  let hP1 : IsUnit (P.coeff 1) := by simpa [P, coeff_one_one_add_X_pow_sub_one] using hc
  let hP : PowerSeries.HasSubst P := by exact PowerSeries.HasSubst.of_constantCoeff_zero' hP0
  let hQ : PowerSeries.HasSubst (PowerSeries.substInvOfIsUnit P hP1) := by
    exact PowerSeries.HasSubst.substInvOfIsUnit P hP1
  { toFun := PowerSeries.substAlgHom hP, invFun := PowerSeries.substAlgHom hQ
    left_inv := fun f ↦ by
      rw [PowerSeries.coe_substAlgHom hP, PowerSeries.coe_substAlgHom hQ,
        PowerSeries.subst_comp_subst_apply hP hQ]
      exact (congrArg (fun g ↦ PowerSeries.subst g f)
        (PowerSeries.subst_substInvOfIsUnit_right P hP0 hP1)).trans (PowerSeries.X_subst f)
    right_inv := fun f ↦ by
      rw [PowerSeries.coe_substAlgHom hP, PowerSeries.coe_substAlgHom hQ,
        PowerSeries.subst_comp_subst_apply hQ hP]
      exact (congrArg (fun g ↦ PowerSeries.subst g f)
        (PowerSeries.subst_substInvOfIsUnit_left P hP0 hP1)).trans (PowerSeries.X_subst f)
    map_mul' := map_mul (PowerSeries.substAlgHom hP)
    map_add' := map_add (PowerSeries.substAlgHom hP) }

/-- Explicit **cyclotomic Wach ring** on `PowerSeries R` (`R⟦π⟧`) for any commutative ring `R`,
integer `p`, and cyclotomic multiplier `c ∈ ℕ` with `IsUnit (c : R)`. -/
@[expose] noncomputable def cyclotomicWachRing (R : Type*) [CommRing R] (p c : ℕ)
    (hc : IsUnit (c : R)) : WachRing (PowerSeries R) (Multiplicative ℤ) where
  pi := PowerSeries.X
  q := ∑ k ∈ Finset.range p, (1 + PowerSeries.X : PowerSeries R) ^ k
  frobenius :=
    (PowerSeries.substAlgHom (a := (1 + PowerSeries.X : PowerSeries R) ^ p - 1)
      (by exact hasSubst_one_add_X_pow_sub_one (R := R) p)).toRingHom
  gammaAction :=
    { toFun := fun g ↦ ((cyclotomicGammaEquiv R c hc) ^ (Multiplicative.toAdd g)).toRingHom
      map_one' := by simp; rfl
      map_mul' := fun a b ↦ by simp only [toAdd_mul, zpow_add]; rfl }
  cyclotomic := fun g ↦ PowerSeries.C ((hc.unit ^ (Multiplicative.toAdd g) : Rˣ) : R)

private lemma cyclotomicGammaEquiv_C {R : Type*} [CommRing R] (c : ℕ)
    (hc : IsUnit (c : R)) (n : ℤ) (r : R) :
    ((cyclotomicGammaEquiv R c hc) ^ n) (PowerSeries.C r) = PowerSeries.C r :=
  zpow_ringAut_fix (cyclotomicGammaEquiv R c hc)
    (AlgHom.commutes (PowerSeries.substAlgHom (hasSubst_one_add_X_pow_sub_one (R := R) c)) r) n

private lemma cyclotomicGammaEquiv_constantCoeff {R : Type*} [CommRing R] (c : ℕ)
    (hc : IsUnit (c : R)) (n : ℤ) (f : PowerSeries R) :
    PowerSeries.constantCoeff (((cyclotomicGammaEquiv R c hc) ^ n) f) =
      PowerSeries.constantCoeff f :=
  zpow_ringAut_inv_prop (cyclotomicGammaEquiv R c hc) PowerSeries.constantCoeff (fun g ↦ by
    change PowerSeries.constantCoeff
      (PowerSeries.substAlgHom (hasSubst_one_add_X_pow_sub_one (R := R) c) g) = _
    rw [PowerSeries.coe_substAlgHom]; change MvPowerSeries.constantCoeff (PowerSeries.subst _ g) = _
    simpa only [Algebra.algebraMap_self, RingHom.id_apply] using
      PowerSeries.constantCoeff_subst_of_constantCoeff_zero
        (coeff_zero_one_add_X_pow_sub_one (R := R) c) g) n f

private lemma cyclotomicGammaEquiv_coeff_one_X {R : Type*} [CommRing R] (c : ℕ)
    (hc : IsUnit (c : R)) (n : ℤ) :
    PowerSeries.coeff 1 (((cyclotomicGammaEquiv R c hc) ^ n) PowerSeries.X) =
      ((hc.unit ^ n : Rˣ) : R) := by
  let e := cyclotomicGammaEquiv R c hc
  have hstep : ∀ (a : R) (g : PowerSeries R), PowerSeries.constantCoeff g = 0 →
      PowerSeries.coeff 1 g = a → PowerSeries.coeff 1 (e g) = (c : R) * a := by
    intro a g hg0 hg1
    obtain ⟨u, hu⟩ := exists_X_sq_mul_of_coeff_zero_one (f := g - PowerSeries.C a * PowerSeries.X)
      (by simp [hg0]) (by simp [hg1])
    obtain ⟨v, hv⟩ := PowerSeries.X_dvd_iff.mpr (coeff_zero_one_add_X_pow_sub_one (R := R) c)
    have hX : e PowerSeries.X = (1 + PowerSeries.X : PowerSeries R) ^ c - 1 :=
      PowerSeries.substAlgHom_X (hasSubst_one_add_X_pow_sub_one (R := R) c)
    have hC : e (PowerSeries.C a) = PowerSeries.C a := by
      simpa using cyclotomicGammaEquiv_C c hc 1 a
    have hsq : PowerSeries.coeff 1 (e PowerSeries.X ^ 2 * e u) = 0 := by
      rw [hX, hv, mul_pow, mul_assoc]; exact coeff_lt_X_pow_mul (by norm_num) _
    rw [eq_add_of_sub_eq' hu, map_add, map_mul, map_mul, map_pow, hC, map_add, hsq, add_zero, hX,
      PowerSeries.coeff_C_mul, coeff_one_one_add_X_pow_sub_one, mul_comm]
  have hinv : ∀ (a : R) (g : PowerSeries R), PowerSeries.constantCoeff g = 0 →
      PowerSeries.coeff 1 g = a → PowerSeries.coeff 1 (e⁻¹ g) = ((hc.unit⁻¹ : Rˣ) : R) * a := by
    intro a g hg0 hg1
    have h0 : PowerSeries.constantCoeff (e⁻¹ g) = 0 := by
      simpa [hg0] using cyclotomicGammaEquiv_constantCoeff c hc (-1) g
    have hb := hstep _ (e⁻¹ g) h0 rfl; rw [ringAut_apply_inv, hg1] at hb
    simpa [← mul_assoc] using congrArg (((hc.unit⁻¹ : Rˣ) : R) * ·) hb.symm
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have h0 : PowerSeries.constantCoeff ((e ^ (k : ℤ)) PowerSeries.X) = 0 := by
      simpa using cyclotomicGammaEquiv_constantCoeff c hc k PowerSeries.X
    rw [add_comm (k : ℤ) 1, zpow_add, zpow_one]
    change PowerSeries.coeff 1 (e ((e ^ (k : ℤ)) PowerSeries.X)) = _
    rw [hstep _ _ h0 ih, zpow_add, zpow_one, Units.val_mul, hc.unit_spec]
  | pred k ih =>
    have h0 : PowerSeries.constantCoeff ((e ^ (-(k : ℤ))) PowerSeries.X) = 0 := by
      simpa using cyclotomicGammaEquiv_constantCoeff c hc (-k) PowerSeries.X
    rw [show (-(k : ℤ) - 1) = (-1 : ℤ) + (-(k : ℤ)) by ring, zpow_add, zpow_neg_one]
    change PowerSeries.coeff 1 (e⁻¹ ((e ^ (-(k : ℤ))) PowerSeries.X)) = _
    rw [hinv _ _ h0 ih, zpow_add, zpow_neg_one, Units.val_mul]

/-- The cyclotomic power-series datum `cyclotomicWachRing R p c hc` satisfies `IsWachRing`. -/
theorem isWachRing_cyclotomicWachRing (R : Type*) [CommRing R] (p c : ℕ) (hc : IsUnit (c : R)) :
    IsWachRing (cyclotomicWachRing R p c hc) := by
  have hF := hasSubst_one_add_X_pow_sub_one (R := R) p
  have hP := hasSubst_one_add_X_pow_sub_one (R := R) c
  have hcomm1 : ∀ f : PowerSeries R,
      (cyclotomicWachRing R p c hc).frobenius ((cyclotomicGammaEquiv R c hc) f) =
        (cyclotomicGammaEquiv R c hc) ((cyclotomicWachRing R p c hc).frobenius f) := fun f ↦ by
    change PowerSeries.substAlgHom hF (PowerSeries.substAlgHom hP f) =
      PowerSeries.substAlgHom hP (PowerSeries.substAlgHom hF f)
    rw [PowerSeries.coe_substAlgHom hF, PowerSeries.coe_substAlgHom hP,
      PowerSeries.subst_comp_subst_apply hP hF, PowerSeries.subst_comp_subst_apply hF hP]; congr 1
    have hsub : ∀ {m n : ℕ}
        (hm : PowerSeries.HasSubst ((1 + PowerSeries.X : PowerSeries R) ^ m - 1)),
        PowerSeries.subst ((1 + PowerSeries.X : PowerSeries R) ^ m - 1)
          ((1 + PowerSeries.X : PowerSeries R) ^ n - 1) =
        (1 + PowerSeries.X : PowerSeries R) ^ (m * n) - 1 := fun hm ↦ by
      rw [← PowerSeries.coe_substAlgHom hm, map_sub, map_pow, map_add, map_one,
        PowerSeries.substAlgHom_X, show 1 + ((1 + PowerSeries.X : PowerSeries R) ^ _ - 1) =
          (1 + PowerSeries.X : PowerSeries R) ^ _ by ring, ← pow_mul]
    rw [hsub hF, hsub hP, mul_comm]
  refine ⟨fun γ f ↦ zpow_ringAut_comm (cyclotomicGammaEquiv R c hc) _ hcomm1 _ f,
    geom_sum_one_add_X p, fun γ f ↦ PowerSeries.X_dvd_iff.mpr (by
      rw [map_sub, sub_eq_zero]; exact cyclotomicGammaEquiv_constantCoeff c hc _ f), fun γ ↦ ?_⟩
  refine exists_X_sq_mul_of_coeff_zero_one ?_ ?_
  · dsimp only [cyclotomicWachRing]
    rw [map_sub, map_mul, PowerSeries.constantCoeff_X, mul_zero, sub_zero]
    simpa using cyclotomicGammaEquiv_constantCoeff c hc (Multiplicative.toAdd γ) PowerSeries.X
  · rw [map_sub]
    change PowerSeries.coeff 1
        (((cyclotomicGammaEquiv R c hc) ^ (Multiplicative.toAdd γ)) PowerSeries.X) -
      PowerSeries.coeff 1 (PowerSeries.C _ * PowerSeries.X) = 0
    rw [cyclotomicGammaEquiv_coeff_one_X, PowerSeries.coeff_C_mul, PowerSeries.coeff_one_X,
      mul_one, sub_self]

/-- Rank-one twisted $(\varphi, \Gamma)$-module datum on `R⟦π⟧` over `cyclotomicWachRing`,
with standard Frobenius and `Γ`-action twisted by `n ↦ u^n` for `u ∈ Rˣ`. -/
@[expose] noncomputable def cyclotomicTwistDatum (R : Type*) [CommRing R] (p c : ℕ)
    (hc : IsUnit (c : R)) (u : Rˣ) (h : ℕ) :
    WachModuleDatum (cyclotomicWachRing R p c hc) (PowerSeries R) where
  frobenius :=
    { toFun := (cyclotomicWachRing R p c hc).frobenius, map_add' := map_add _,
      map_smul' := fun a x ↦ map_mul _ a x }
  gammaAct :=
    { toFun := fun g ↦
        { toFun := fun x ↦ PowerSeries.C ((u ^ (Multiplicative.toAdd g) : Rˣ) : R) *
            (cyclotomicWachRing R p c hc).gammaAction g x
          map_zero' := by simp
          map_add' := fun x y ↦ by rw [map_add, mul_add] }
      map_one' := AddMonoidHom.ext fun x ↦ by
        change PowerSeries.C ((u ^ (0 : ℤ) : Rˣ) : R) *
          (cyclotomicWachRing R p c hc).gammaAction 1 x = x; simp
      map_mul' := fun a b ↦ AddMonoidHom.ext fun x ↦ by
        change PowerSeries.C ((u ^ (Multiplicative.toAdd (a * b)) : Rˣ) : R) *
            (cyclotomicWachRing R p c hc).gammaAction (a * b) x =
          PowerSeries.C ((u ^ (Multiplicative.toAdd a) : Rˣ) : R) *
            (cyclotomicWachRing R p c hc).gammaAction a
              (PowerSeries.C ((u ^ (Multiplicative.toAdd b) : Rˣ) : R) *
                (cyclotomicWachRing R p c hc).gammaAction b x)
        rw [toAdd_mul, zpow_add, Units.val_mul, map_mul, map_mul, map_mul,
          show (cyclotomicWachRing R p c hc).gammaAction a (PowerSeries.C _) = PowerSeries.C _ from
            cyclotomicGammaEquiv_C c hc (Multiplicative.toAdd a) _]
        change _ * _ * ((cyclotomicWachRing R p c hc).gammaAction a
            ((cyclotomicWachRing R p c hc).gammaAction b x)) = _; ring }
  height := h

private lemma cyclotomicTwistDatum_one_gammaAct (R : Type*) [CommRing R] (p c : ℕ)
    (hc : IsUnit (c : R)) (h : ℕ) (g : Multiplicative ℤ) (x : PowerSeries R) :
    (cyclotomicTwistDatum R p c hc 1 h).gammaAct g x =
      (cyclotomicWachRing R p c hc).gammaAction g x := by
  change PowerSeries.C ((1 ^ (Multiplicative.toAdd g) : Rˣ) : R) * _ = _; simp

/-- `PowerSeries R` is `π`-torsion-free over `cyclotomicWachRing R p c hc`. -/
theorem isPiTorsionFree_cyclotomicWachRing (R : Type*) [CommRing R] (p c : ℕ)
    (hc : IsUnit (c : R)) :
    IsPiTorsionFree (cyclotomicWachRing R p c hc) (PowerSeries R) := fun f hf ↦ by
  ext n; simpa [cyclotomicWachRing, PowerSeries.coeff_succ_X_mul] using
    congrArg (PowerSeries.coeff (n + 1)) hf

/-- `cyclotomicTwistDatum R p c hc u h` satisfies `IsPhiGammaDatum`. -/
theorem isPhiGammaDatum_cyclotomicTwist (R : Type*) [CommRing R] (p c : ℕ)
    (hc : IsUnit (c : R)) (u : Rˣ) (h : ℕ) :
    IsPhiGammaDatum (cyclotomicTwistDatum R p c hc u h) := by
  have hW := isWachRing_cyclotomicWachRing R p c hc
  refine ⟨fun g a x ↦ ?_, fun g x ↦ ?_⟩
  · change PowerSeries.C _ * (cyclotomicWachRing R p c hc).gammaAction g (a * x) =
      (cyclotomicWachRing R p c hc).gammaAction g a * (PowerSeries.C _ * _)
    rw [map_mul]; ring
  · change (cyclotomicWachRing R p c hc).frobenius (PowerSeries.C _ * _) = PowerSeries.C _ * _
    have hFC : (cyclotomicWachRing R p c hc).frobenius
        (PowerSeries.C ((u ^ (Multiplicative.toAdd g) : Rˣ) : R)) = PowerSeries.C _ :=
      AlgHom.commutes (PowerSeries.substAlgHom (hasSubst_one_add_X_pow_sub_one (R := R) p)) _
    rw [map_mul, hFC, hW.1]; rfl

/-- The full lattice `⊤` in `cyclotomicTwistDatum R p c hc u h` has finite height `0`. -/
theorem hasFiniteHeight_cyclotomicTwist_top (R : Type*) [CommRing R] (p c : ℕ)
    (hc : IsUnit (c : R)) (u : Rˣ) (h : ℕ) :
    HasFiniteHeightSubmodule (cyclotomicTwistDatum R p c hc u h) ⊤ 0 := fun x _ ↦ by
  rw [pow_zero, one_smul]
  have h1 : (1 : PowerSeries R) ∈ (cyclotomicTwistDatum R p c hc u h).frobenius ''
      ((⊤ : Submodule (PowerSeries R) (PowerSeries R)) : Set _) :=
    ⟨1, Submodule.mem_top, map_one (cyclotomicWachRing R p c hc).frobenius⟩
  simpa [smul_eq_mul] using Submodule.smul_mem _ x (Submodule.subset_span h1)

private lemma isUnit_two_pow_sub_one_rat (h2 : IsUnit ((2 : ℕ) : ℚ)) (p j : ℕ) (hj : 0 < j) :
    IsUnit ((cyclotomicWachRing ℚ p 2 h2).cyclotomic (Multiplicative.ofAdd 1) ^ j - 1) := by
  rw [show (cyclotomicWachRing ℚ p 2 h2).cyclotomic (Multiplicative.ofAdd 1) =
      PowerSeries.C (2 : ℚ) by change PowerSeries.C ((h2.unit ^ (1 : ℤ) : ℚˣ) : ℚ) = _; simp,
    show (PowerSeries.C (2 : ℚ) : PowerSeries ℚ) ^ j - 1 = PowerSeries.C ((2 : ℚ) ^ j - 1) by simp]
  have h2ne : (2 : ℚ) ^ j - 1 ≠ 0 := by
    have := one_lt_pow₀ (a := (2 : ℚ)) (by norm_num) (Nat.pos_iff_ne_zero.mp hj); linarith
  exact (Ne.isUnit h2ne).map PowerSeries.C

private lemma isUnit_two_padicThree : IsUnit ((2 : ℕ) : ℤ_[3]) := by
  rw [PadicInt.isUnit_iff]
  have hlt : ‖((2 : ℕ) : ℤ_[3]) + 1‖ < ‖(1 : ℤ_[3])‖ := by
    rw [show ((2 : ℕ) : ℤ_[3]) + 1 = ((3 : ℕ) : ℤ_[3]) by norm_num, norm_one, PadicInt.norm_p]
    norm_num
  simpa using PadicInt.norm_eq_of_norm_add_lt_right hlt

private lemma not_isUnit_three_padicThree : ¬ IsUnit (3 : ℤ_[3]) := by
  rw [PadicInt.isUnit_iff, show (3 : ℤ_[3]) = ((3 : ℕ) : ℤ_[3]) from rfl, PadicInt.norm_p]; norm_num

private lemma isChiRegularModPi_top_domain {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    (p c : ℕ) (hc : IsUnit (c : R)) (hc_gt : 1 < c) :
    IsChiRegularModPi (cyclotomicWachRing R p c hc)
      (⊤ : Submodule (PowerSeries R) (PowerSeries R)) (Multiplicative.ofAdd 1) := by
  intro k hk f _ ⟨g, _, hfg⟩
  rw [show (cyclotomicWachRing R p c hc).cyclotomic (Multiplicative.ofAdd 1) =
    PowerSeries.C (c : R) by change PowerSeries.C ((hc.unit ^ (1 : ℤ) : Rˣ) : R) = _; simp] at hfg
  have h0 := congrArg PowerSeries.constantCoeff hfg
  simp only [smul_eq_mul, map_mul, map_sub, map_pow, map_one, PowerSeries.constantCoeff_C,
    cyclotomicWachRing, PowerSeries.constantCoeff_X, zero_mul] at h0
  have hne : (c : R) ^ k - 1 ≠ 0 := fun hzero ↦
    (by exact_mod_cast (ne_of_lt (one_lt_pow₀ hc_gt (Nat.pos_iff_ne_zero.mp hk))) :
      ((1 : ℕ) : R) ≠ ((c ^ k : ℕ) : R))
      (by rw [Nat.cast_one, Nat.cast_pow]; exact (sub_eq_zero.mp hzero).symm)
  obtain ⟨z, hz⟩ := PowerSeries.X_dvd_iff.mpr ((mul_eq_zero.mp h0).resolve_left hne)
  exact ⟨z, trivial, hz⟩

/-- **Closed ground witness 1** (`p = 3` over `ℚ⟦π⟧`): twisting by `χ⁻¹` yields a height-`0`
lattice `L = ⊤` whose unique Wach submodule of height `1` is `π • ⊤ = 𝒲^1(⊤)`. -/
theorem cyclotomicWach_rat_rankOne_exists_unique :
    let h2 : IsUnit ((2 : ℕ) : ℚ) := by norm_num
    let W := cyclotomicWachRing ℚ 3 2 h2
    let D := cyclotomicTwistDatum ℚ 3 2 h2 h2.unit⁻¹ 1
    let N₀ : Submodule (PowerSeries ℚ) (PowerSeries ℚ) := Ideal.span {W.pi}
    (∃! N : Submodule (PowerSeries ℚ) (PowerSeries ℚ),
      IsWachSubmodule D ⊤ (Multiplicative.ofAdd 1) N) ∧
      IsWachSubmodule D ⊤ (Multiplicative.ofAdd 1) N₀ ∧
      wachStepIter (isWachRing_cyclotomicWachRing ℚ 3 2 h2)
        (isPhiGammaDatum_cyclotomicTwist ℚ 3 2 h2 h2.unit⁻¹ 1) ⊤ 1 = N₀ := by
  intro h2 W D N₀
  have hW := isWachRing_cyclotomicWachRing ℚ 3 2 h2
  have htf := isPiTorsionFree_cyclotomicWachRing ℚ 3 2 h2
  have hD := isPhiGammaDatum_cyclotomicTwist ℚ 3 2 h2 h2.unit⁻¹ 1
  have hu := isUnit_two_pow_sub_one_rat h2 3
  have hN₀_triv : IsGammaTrivialModPi D N₀ := by
    rintro g _ hx; rcases Ideal.mem_span_singleton.mp hx with ⟨f, rfl⟩
    obtain ⟨u, hu_pi⟩ := hW.2.2.2 g; obtain ⟨b, hb⟩ := hW.2.2.1 g f
    let cg : PowerSeries ℚ := PowerSeries.C ((h2.unit⁻¹ ^ (Multiplicative.toAdd g) : ℚˣ) : ℚ)
    have hinv : cg * W.cyclotomic g = 1 := by
      change PowerSeries.C _ * PowerSeries.C _ = 1
      rw [← map_mul, ← Units.val_mul, inv_zpow, ← zpow_neg, ← zpow_add, neg_add_cancel,
        zpow_zero, Units.val_one, map_one]
    refine ⟨cg * (W.cyclotomic g * (W.pi * b) + W.pi * u * (f + W.pi * b)),
      Ideal.mem_span_singleton.mpr ⟨cg * (W.cyclotomic g * b + u * (f + W.pi * b)), by ring⟩, ?_⟩
    change cg * W.gammaAction g (W.pi * f) - W.pi * f = _
    rw [map_mul, eq_add_of_sub_eq' hu_pi, eq_add_of_sub_eq' hb]
    calc _ = (cg * W.cyclotomic g) * (W.pi * f) - W.pi * f +
          W.pi * (cg * (W.cyclotomic g * (W.pi * b) + W.pi * u * (f + W.pi * b))) := by ring
      _ = _ := by rw [hinv, one_mul, sub_self, zero_add]; rfl
  have hN₀_bdd : ∀ x ∈ (⊤ : Submodule (PowerSeries ℚ) (PowerSeries ℚ)), W.pi ^ 1 • x ∈ N₀ :=
    fun x _ ↦ Ideal.mem_span_singleton.mpr ⟨x, by simp⟩
  have hmax_eq : wachMaxSubmodule D ⊤ = N₀ :=
    (wachStepIter_eq_wachMaxSubmodule hW hD htf le_top hN₀_triv
      (isChiRegularModPi_of_isUnit hu N₀) hN₀_bdd).2.symm
  have hsat : ∀ y ∈ wachMaxSubmodule D ⊤,
      W.pi • y ∈ Submodule.span (PowerSeries ℚ) (D.frobenius '' (wachMaxSubmodule D ⊤ : Set _)) →
      y ∈ Submodule.span (PowerSeries ℚ) (D.frobenius '' (wachMaxSubmodule D ⊤ : Set _)) := by
    rw [hmax_eq]; intro y hy _; rcases Ideal.mem_span_singleton.mp hy with ⟨y₀, rfl⟩
    obtain ⟨u, huq⟩ : IsUnit W.q := by
      rw [PowerSeries.isUnit_iff_constantCoeff,
        show PowerSeries.constantCoeff W.q = (3 : ℚ) by simp [W, cyclotomicWachRing]]; norm_num
    rw [show W.pi * y₀ = ((u⁻¹ : (PowerSeries ℚ)ˣ) * y₀) • (W.pi * W.q) by
      rw [← huq, smul_eq_mul]; calc W.pi * y₀ = W.pi * ((u : PowerSeries ℚ) *
          (u⁻¹ : (PowerSeries ℚ)ˣ) * y₀) := by simp
        _ = _ := by ring]
    exact Submodule.smul_mem _ _
      (Submodule.subset_span ⟨W.pi, Ideal.mem_span_singleton.mpr ⟨1, by ring⟩, hW.2.1⟩)
  have hres := wachModule_exists_unique_of_finiteHeight hW hD htf
    ⟨fun _ _ ↦ trivial, fun _ _ _ ↦ trivial⟩ (h := 0) (k := 1) rfl
    (hasFiniteHeight_cyclotomicTwist_top ℚ 3 2 h2 h2.unit⁻¹ 1)
    (hmax_eq.symm ▸ hN₀_bdd) (isChiRegularModPi_of_isUnit hu _) hsat
  exact ⟨hres.1, hmax_eq ▸ hres.2.1, hres.2.2.trans hmax_eq⟩

/-- **Closed ground witness 2** (`p = 3` over `ℤ_[3]⟦π⟧`): the integral rank-one crystalline
module (where `2^2 - 1 = 3` is non-invertible in `ℤ_[3]`) has unique Wach submodule `⊤`. -/
theorem cyclotomicWach_padic_three_exists_unique :
    ∃ (h2 : IsUnit ((2 : ℕ) : ℤ_[3])),
      (∃! N : Submodule (PowerSeries ℤ_[3]) (PowerSeries ℤ_[3]),
        IsWachSubmodule (cyclotomicTwistDatum ℤ_[3] 3 2 h2 1 0) ⊤ (Multiplicative.ofAdd 1) N) ∧
      IsWachSubmodule (cyclotomicTwistDatum ℤ_[3] 3 2 h2 1 0) ⊤ (Multiplicative.ofAdd 1) ⊤ := by
  refine ⟨isUnit_two_padicThree, ?_⟩
  let h2 := isUnit_two_padicThree
  let D := cyclotomicTwistDatum ℤ_[3] 3 2 h2 1 0
  have hW := isWachRing_cyclotomicWachRing ℤ_[3] 3 2 h2
  have hht := hasFiniteHeight_cyclotomicTwist_top ℤ_[3] 3 2 h2 1 0
  have htop_triv : IsGammaTrivialModPi D ⊤ := fun g x _ ↦
    let ⟨b, hb⟩ := hW.2.2.1 g x; ⟨b, trivial, by rw [cyclotomicTwistDatum_one_gammaAct]; exact hb⟩
  have hmax_top : wachMaxSubmodule D ⊤ = ⊤ :=
    le_antisymm le_top (le_sSup ⟨le_top, fun _ _ _ ↦ trivial, htop_triv⟩)
  have hres := wachModule_exists_unique_of_finiteHeight hW
    (isPhiGammaDatum_cyclotomicTwist ℤ_[3] 3 2 h2 1 0)
    (isPiTorsionFree_cyclotomicWachRing ℤ_[3] 3 2 h2) ⟨fun _ _ ↦ trivial, fun _ _ _ ↦ trivial⟩
    (h := 0) (k := 0) rfl hht (fun _ _ ↦ by rw [pow_zero, one_smul, hmax_top]; trivial)
    (hmax_top.symm ▸ isChiRegularModPi_top_domain 3 2 h2 (by norm_num))
    (by rw [hmax_top]; intro y _ _; simpa using hht y trivial)
  exact ⟨hres.1, by have h := hres.2.1; rwa [hmax_top] at h⟩

/-- **Closed ground witness 3** (`p = 3` over `ℚ⟦π⟧`): the split rank-two short exact sequence
`0 → ℚ⟦π⟧ → ℚ⟦π⟧ × ℚ⟦π⟧ → ℚ⟦π⟧ → 0` of $(\varphi, \Gamma)$-homomorphisms has unique Wach
submodules `⊤` and exact restricted maps via `wachModule_exact_functor`. -/
theorem cyclotomicWach_rat_exact_rankTwo :
    let h2 : IsUnit ((2 : ℕ) : ℚ) := by norm_num
    let W := cyclotomicWachRing ℚ 3 2 h2
    let γ₁ : Multiplicative ℤ := Multiplicative.ofAdd 1
    let D₁ := cyclotomicTwistDatum ℚ 3 2 h2 1 0
    let D₂ : WachModuleDatum W (PowerSeries ℚ × PowerSeries ℚ) :=
      { frobenius :=
          { toFun := fun p ↦ (W.frobenius p.1, W.frobenius p.2),
            map_add' := fun _ _ ↦ Prod.ext (map_add _ _ _) (map_add _ _ _),
            map_smul' := fun _ _ ↦ Prod.ext (map_mul _ _ _) (map_mul _ _ _) }
        gammaAct :=
          { toFun := fun g ↦
              { toFun := fun p ↦ (W.gammaAction g p.1, W.gammaAction g p.2),
                map_zero' := Prod.ext (map_zero _) (map_zero _),
                map_add' := fun _ _ ↦ Prod.ext (map_add _ _ _) (map_add _ _ _) }
            map_one' := AddMonoidHom.ext fun x ↦ Prod.ext (by simp; rfl) (by simp; rfl)
            map_mul' := fun a b ↦ AddMonoidHom.ext fun x ↦ Prod.ext
              (by change W.gammaAction (a * b) x.1 = W.gammaAction a (W.gammaAction b x.1); simp)
              (by change W.gammaAction (a * b) x.2 = W.gammaAction a (W.gammaAction b x.2); simp) }
        height := 0 }
    let f := LinearMap.inl (PowerSeries ℚ) (PowerSeries ℚ) (PowerSeries ℚ)
    let g := LinearMap.snd (PowerSeries ℚ) (PowerSeries ℚ) (PowerSeries ℚ)
    (∃! N, IsWachSubmodule D₁ ⊤ γ₁ N) ∧ (∃! N, IsWachSubmodule D₂ ⊤ γ₁ N) ∧
      IsWachSubmodule D₁ ⊤ γ₁ ⊤ ∧ IsWachSubmodule D₂ ⊤ γ₁ ⊤ ∧
      IsPhiGammaHom D₁ D₂ f ∧ IsPhiGammaHom D₂ D₁ g ∧
      Function.Injective f ∧ Function.Surjective g ∧ Function.Exact f g := by
  intro h2 W γ₁ D₁ D₂ f g
  have hW := isWachRing_cyclotomicWachRing ℚ 3 2 h2
  have hu := isUnit_two_pow_sub_one_rat h2 3
  have hD₁ := isPhiGammaDatum_cyclotomicTwist ℚ 3 2 h2 1 0
  have hD₂ : IsPhiGammaDatum D₂ :=
    ⟨fun _ _ _ ↦ Prod.ext (map_mul _ _ _) (map_mul _ _ _),
     fun δ x ↦ Prod.ext (hW.1 δ x.1) (hW.1 δ x.2)⟩
  have htf₁ := isPiTorsionFree_cyclotomicWachRing ℚ 3 2 h2
  have htf₂ : IsPiTorsionFree W (PowerSeries ℚ × PowerSeries ℚ) := fun p hp ↦
    Prod.ext (htf₁ p.1 (congrArg Prod.fst hp)) (htf₁ p.2 (congrArg Prod.snd hp))
  have hN₁ : IsWachSubmodule D₁ ⊤ γ₁ ⊤ :=
    ⟨⟨fun _ _ ↦ trivial, fun _ _ _ ↦ trivial⟩, ⟨⟨0, fun _ _ ↦ trivial⟩, ⟨0, fun _ _ ↦ trivial⟩⟩,
     fun δ x _ ↦ let ⟨b, hb⟩ := hW.2.2.1 δ x
       ⟨b, trivial, by rw [cyclotomicTwistDatum_one_gammaAct]; exact hb⟩,
     hasFiniteHeight_cyclotomicTwist_top ℚ 3 2 h2 1 0, isChiRegularModPi_of_isUnit hu _⟩
  have hN₂ : IsWachSubmodule D₂ ⊤ γ₁ ⊤ := by
    refine ⟨⟨fun _ _ ↦ trivial, fun _ _ _ ↦ trivial⟩,
      ⟨⟨0, fun _ _ ↦ trivial⟩, ⟨0, fun _ _ ↦ trivial⟩⟩,
      fun δ p _ ↦ let ⟨b₁, hb₁⟩ := hW.2.2.1 δ p.1; let ⟨b₂, hb₂⟩ := hW.2.2.1 δ p.2
        ⟨(b₁, b₂), trivial, Prod.ext hb₁ hb₂⟩, fun p _ ↦ ?_, isChiRegularModPi_of_isUnit hu _⟩
    rw [pow_zero, one_smul, show p = p.1 • ((1 : PowerSeries ℚ), (0 : PowerSeries ℚ)) +
        p.2 • ((0 : PowerSeries ℚ), (1 : PowerSeries ℚ)) by ext <;> simp]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ p.1 (Submodule.subset_span
        ⟨(1, 0), Submodule.mem_top, Prod.ext (map_one W.frobenius) (map_zero W.frobenius)⟩))
      (Submodule.smul_mem _ p.2 (Submodule.subset_span
        ⟨(0, 1), Submodule.mem_top, Prod.ext (map_zero W.frobenius) (map_one W.frobenius)⟩))
  have hf_hom : IsPhiGammaHom D₁ D₂ f :=
    ⟨fun _ ↦ Prod.ext rfl (map_zero W.frobenius).symm,
     fun δ x ↦ Prod.ext (cyclotomicTwistDatum_one_gammaAct ℚ 3 2 h2 0 δ x)
       (map_zero (W.gammaAction δ)).symm⟩
  have hg_hom : IsPhiGammaHom D₂ D₁ g :=
    ⟨fun _ ↦ rfl, fun δ x ↦ (cyclotomicTwistDatum_one_gammaAct ℚ 3 2 h2 0 δ x.2).symm⟩
  have hfg : Function.Exact f g := fun p ↦
    ⟨fun hp ↦ ⟨p.1, Prod.ext rfl hp.symm⟩, fun ⟨_, hx⟩ ↦ by rw [← hx]; rfl⟩
  have huniq₁ : ∃! N, IsWachSubmodule D₁ ⊤ γ₁ N := ⟨⊤, hN₁, fun N hN ↦
    wachModule_unique hW hD₁ htf₁ hN.2.1 hN.2.2.1 hN₁.2.2.1 hN.2.2.2.2 hN₁.2.2.2.2⟩
  have huniq₂ : ∃! N, IsWachSubmodule D₂ ⊤ γ₁ N := ⟨⊤, hN₂, fun N hN ↦
    wachModule_unique hW hD₂ htf₂ hN.2.1 hN.2.2.1 hN₂.2.2.1 hN.2.2.2.2 hN₂.2.2.2.2⟩
  exact ⟨huniq₁, huniq₂, hN₁, hN₂, hf_hom, hg_hom,
    fun _ _ h ↦ congrArg Prod.fst h, fun y ↦ ⟨(0, y), rfl⟩, hfg⟩

/-- **Drop-one sharpness counterexample 1**: dropping nontriviality of `χ` (`χ ≡ 1`, `γ = 1` on
`ℚ⟦π⟧` with `W.pi = PowerSeries.X`, `π`-torsion-free) produces two distinct `π`-commensurable,
`Γ`-trivial, $(\varphi, \Gamma)$-stable submodules `⊤ ≠ Ideal.span {W.pi}`. -/
theorem wachModule_not_unique_of_trivial_cyclotomic :
    let N₁ : Submodule (PowerSeries ℚ) (PowerSeries ℚ) := ⊤
    let N₂ : Submodule (PowerSeries ℚ) (PowerSeries ℚ) := Ideal.span {PowerSeries.X}
    ∃ (W : WachRing (PowerSeries ℚ) (Multiplicative ℤ))
      (D : WachModuleDatum W (PowerSeries ℚ)),
      W.pi = PowerSeries.X ∧ W.gammaAction = 1 ∧ W.cyclotomic = (fun _ ↦ 1) ∧
      IsWachRing W ∧ IsPiTorsionFree W (PowerSeries ℚ) ∧ IsPhiGammaDatum D ∧
      N₁ ≠ N₂ ∧ IsPhiGammaStable D N₁ ∧ IsPhiGammaStable D N₂ ∧
      IsPiCommensurable W N₁ N₂ ∧ IsGammaTrivialModPi D N₁ ∧ IsGammaTrivialModPi D N₂ := by
  intro N₁ N₂
  let W : WachRing (PowerSeries ℚ) (Multiplicative ℤ) :=
    { pi := PowerSeries.X, q := ∑ k ∈ Finset.range 3, (1 + PowerSeries.X : PowerSeries ℚ) ^ k
      frobenius :=
        (PowerSeries.substAlgHom (hasSubst_one_add_X_pow_sub_one (R := ℚ) 3)).toRingHom
      gammaAction := 1, cyclotomic := fun _ ↦ 1 }
  let D : WachModuleDatum W (PowerSeries ℚ) :=
    { frobenius := { toFun := W.frobenius, map_add' := map_add _, map_smul' := map_mul _ }
      gammaAct := 1, height := 1 }
  have hW : IsWachRing W :=
    ⟨fun _ _ ↦ rfl, geom_sum_one_add_X 3, fun _ _ ↦ ⟨0, by simp [W]⟩, fun _ ↦ ⟨0, by simp [W]⟩⟩
  have htf : IsPiTorsionFree W (PowerSeries ℚ) := fun f hf ↦ by
    ext n; simpa [W, PowerSeries.coeff_succ_X_mul] using congrArg (PowerSeries.coeff (n + 1)) hf
  refine ⟨W, D, rfl, rfl, rfl, hW, htf, ⟨fun _ _ _ ↦ rfl, fun _ _ ↦ rfl⟩, fun heq ↦ ?_,
    ⟨fun _ _ ↦ trivial, fun _ _ _ ↦ trivial⟩, ⟨fun x hx ↦ ?_, fun _ x hx ↦ by simpa [D] using hx⟩,
    ⟨⟨1, fun x _ ↦ Ideal.mem_span_singleton.mpr ⟨x, by simp [W]⟩⟩, ⟨0, fun _ _ ↦ trivial⟩⟩,
    fun _ _ _ ↦ ⟨0, trivial, by simp [D]⟩, fun _ _ _ ↦ ⟨0, Submodule.zero_mem _, by simp [D]⟩⟩
  · rcases Ideal.mem_span_singleton.mp (show (1 : PowerSeries ℚ) ∈ N₂ by rw [← heq]; trivial)
      with ⟨g, hg⟩
    have h0 := congrArg PowerSeries.constantCoeff hg; simp at h0
  · rcases Ideal.mem_span_singleton.mp hx with ⟨a, rfl⟩
    exact Ideal.mem_span_singleton.mpr ⟨W.q * W.frobenius a, by
      change W.frobenius (W.pi * a) = _; rw [map_mul, hW.2.1, mul_assoc]⟩

/-- **Drop-one sharpness counterexample 2**: dropping `IsChiRegularModPi` over `ℤ_[3]⟦π⟧` with
`χ(γ₁) = 4 ≡ 1 (mod 3)` allows `N' = π A + 3 A ≠ A`. -/
theorem wachModule_not_unique_without_chiRegular :
    ∃ (h4 : IsUnit ((4 : ℕ) : ℤ_[3])),
      let W := cyclotomicWachRing ℤ_[3] 3 4 h4
      let D := cyclotomicTwistDatum ℤ_[3] 3 4 h4 1 1
      let N' : Submodule (PowerSeries ℤ_[3]) (PowerSeries ℤ_[3]) :=
        Ideal.span {W.pi, (3 : PowerSeries ℤ_[3])}
      N' ≠ ⊤ ∧ IsPhiGammaStable D N' ∧ IsPiCommensurable W N' ⊤ ∧
        IsGammaTrivialModPi D N' ∧ HasFiniteHeightSubmodule D N' 1 := by
  have h4 : IsUnit ((4 : ℕ) : ℤ_[3]) := by
    rw [show ((4 : ℕ) : ℤ_[3]) = ((2 : ℕ) : ℤ_[3]) * ((2 : ℕ) : ℤ_[3]) by norm_num]
    exact isUnit_two_padicThree.mul isUnit_two_padicThree
  refine ⟨h4, ?_⟩
  let W := cyclotomicWachRing ℤ_[3] 3 4 h4; let D := cyclotomicTwistDatum ℤ_[3] 3 4 h4 1 1
  let N' : Submodule (PowerSeries ℤ_[3]) (PowerSeries ℤ_[3]) :=
    Ideal.span {W.pi, (3 : PowerSeries ℤ_[3])}
  have hW := isWachRing_cyclotomicWachRing ℤ_[3] 3 4 h4
  have hmem_pi : W.pi ∈ N' := Ideal.subset_span (by simp)
  have hmem_3 : (3 : PowerSeries ℤ_[3]) ∈ N' := Ideal.subset_span (by simp)
  have hne : N' ≠ ⊤ := fun heq ↦ by
    rcases Ideal.mem_span_pair.mp (heq ▸ (trivial : (1 : PowerSeries ℤ_[3]) ∈ ⊤)) with ⟨a, b, hab⟩
    have h0 := congrArg PowerSeries.constantCoeff hab
    simp only [map_add, map_mul, map_one, map_ofNat, W, cyclotomicWachRing,
      PowerSeries.constantCoeff_X, mul_zero, zero_add] at h0
    exact not_isUnit_three_padicThree (isUnit_iff_exists_inv'.mpr ⟨PowerSeries.constantCoeff b, h0⟩)
  have h3_div_chi : ∀ n : ℤ, ∃ r : ℤ_[3], ((h4.unit ^ n : ℤ_[3]ˣ) : ℤ_[3]) - 1 = 3 * r := fun n ↦ by
    induction n using Int.induction_on with
    | zero => exact ⟨0, by simp⟩
    | succ k ih =>
      obtain ⟨r, hr⟩ := ih
      exact ⟨4 * r + 1, by rw [zpow_add, zpow_one, Units.val_mul, h4.unit_spec,
        eq_add_of_sub_eq' hr]; norm_num; ring⟩
    | pred k ih =>
      obtain ⟨r, hr⟩ := ih
      refine ⟨((h4.unit⁻¹ : ℤ_[3]ˣ) : ℤ_[3]) * (r - 1), ?_⟩
      rw [zpow_sub, zpow_one, Units.val_mul, eq_add_of_sub_eq' hr]
      calc (1 + 3 * r) * ((h4.unit⁻¹ : ℤ_[3]ˣ) : ℤ_[3]) - 1
          = (1 + 3 * r) * ((h4.unit⁻¹ : ℤ_[3]ˣ) : ℤ_[3]) - ((h4.unit⁻¹ : ℤ_[3]ˣ) : ℤ_[3]) * 4 := by
            rw [show ((h4.unit⁻¹ : ℤ_[3]ˣ) : ℤ_[3]) * 4 = 1 by simp]
        _ = _ := by ring
  have htriv : IsGammaTrivialModPi D N' := by
    intro g x hx; rcases Ideal.mem_span_pair.mp hx with ⟨a, b, rfl⟩
    obtain ⟨u, hu⟩ := hW.2.2.2 g; obtain ⟨da, hda⟩ := hW.2.2.1 g a
    obtain ⟨db, hdb⟩ := hW.2.2.1 g b; obtain ⟨r, hr⟩ := h3_div_chi (Multiplicative.toAdd g)
    have hchi_eq : W.cyclotomic g - 1 = (3 : PowerSeries ℤ_[3]) * PowerSeries.C r := by
      change PowerSeries.C _ - PowerSeries.C 1 = PowerSeries.C 3 * PowerSeries.C r
      rw [← map_sub, ← map_mul, hr]
    have hgpi : W.gammaAction g W.pi =
        W.pi + W.pi * ((3 : PowerSeries ℤ_[3]) * PowerSeries.C r + W.pi * u) := by
      calc W.gammaAction g W.pi = W.pi + (W.cyclotomic g - 1) * W.pi + W.pi ^ 2 * u := by
            rw [eq_add_of_sub_eq' hu]; ring
        _ = _ := by rw [hchi_eq]; ring
    refine ⟨W.gammaAction g a * ((3 : PowerSeries ℤ_[3]) * PowerSeries.C r + W.pi * u) +
        W.pi * da + (3 : PowerSeries ℤ_[3]) * db,
      Ideal.mem_span_pair.mpr ⟨W.gammaAction g a * u + da, W.gammaAction g a * PowerSeries.C r + db,
        by ring⟩, ?_⟩
    rw [cyclotomicTwistDatum_one_gammaAct, map_add, map_mul, map_mul, map_ofNat, hgpi,
      eq_add_of_sub_eq' hdb]
    calc _ = (W.gammaAction g a - a) * W.pi +
          W.pi * (W.gammaAction g a * (3 * PowerSeries.C r + W.pi * u) + 3 * db) := by ring
      _ = _ := by rw [hda]; ring
  have hstab : IsPhiGammaStable D N' :=
    ⟨fun x hx ↦ by
      rcases Ideal.mem_span_pair.mp hx with ⟨a, b, rfl⟩
      change W.frobenius (a * W.pi + b * 3) ∈ N'; rw [map_add, map_mul, map_mul, hW.2.1, map_ofNat]
      exact Ideal.mem_span_pair.mpr ⟨W.frobenius a * W.q, W.frobenius b, by ring⟩,
     fun g x hx ↦ let ⟨y, hy, hxy⟩ := htriv g hx
       (eq_add_of_sub_eq' hxy) ▸ N'.add_mem hx (N'.smul_mem W.pi hy)⟩
  have hht : HasFiniteHeightSubmodule D N' 1 := fun x hx ↦ by
    rw [pow_one, smul_eq_mul]; rcases Ideal.mem_span_pair.mp hx with ⟨a, b, rfl⟩
    rw [show W.q * (a * W.pi + b * 3) =
      a • (W.q * W.pi) + (W.q * b) • (3 : PowerSeries ℤ_[3]) by simp only [smul_eq_mul]; ring]
    have hqpi : W.q * W.pi ∈ Submodule.span (PowerSeries ℤ_[3]) (D.frobenius '' (N' : Set _)) := by
      rw [mul_comm, ← hW.2.1]; exact Submodule.subset_span ⟨W.pi, hmem_pi, rfl⟩
    exact Submodule.add_mem _ (Submodule.smul_mem _ a hqpi)
      (Submodule.smul_mem _ (W.q * b) (Submodule.subset_span ⟨3, hmem_3, map_ofNat W.frobenius 3⟩))
  exact ⟨hne, hstab, ⟨⟨0, fun _ _ ↦ trivial⟩,
    ⟨1, fun x _ ↦ by simpa [smul_eq_mul, mul_comm] using N'.smul_mem x hmem_pi⟩⟩, htriv, hht⟩

/-- **Drop-one sharpness counterexample 3**: dropping `IsPiCommensurable` over `ℤ_[3]⟦π⟧`
allows `3 • ⊤ ≠ ⊤`, satisfying all remaining Wach axioms of height `0`. -/
theorem wachModule_not_unique_without_piCommensurable :
    ∃ (h2 : IsUnit ((2 : ℕ) : ℤ_[3])),
      let W := cyclotomicWachRing ℤ_[3] 3 2 h2
      let D := cyclotomicTwistDatum ℤ_[3] 3 2 h2 1 0
      let N₃ : Submodule (PowerSeries ℤ_[3]) (PowerSeries ℤ_[3]) :=
        Ideal.span {(3 : PowerSeries ℤ_[3])}
      N₃ ≠ ⊤ ∧ IsPhiGammaStable D N₃ ∧ IsGammaTrivialModPi D N₃ ∧
        IsChiRegularModPi W N₃ (Multiplicative.ofAdd 1) ∧ HasFiniteHeightSubmodule D N₃ 0 := by
  refine ⟨isUnit_two_padicThree, ?_⟩
  let h2 := isUnit_two_padicThree; let W := cyclotomicWachRing ℤ_[3] 3 2 h2
  let D := cyclotomicTwistDatum ℤ_[3] 3 2 h2 1 0
  let N₃ : Submodule (PowerSeries ℤ_[3]) (PowerSeries ℤ_[3]) := Ideal.span {(3 : PowerSeries ℤ_[3])}
  have hW := isWachRing_cyclotomicWachRing ℤ_[3] 3 2 h2
  have hne : N₃ ≠ ⊤ := fun heq ↦ by
    rcases Ideal.mem_span_singleton.mp (heq ▸ (trivial : (1 : PowerSeries ℤ_[3]) ∈ ⊤)) with ⟨b, hb⟩
    have h0 := congrArg PowerSeries.constantCoeff hb; simp only [map_mul, map_one, map_ofNat] at h0
    exact not_isUnit_three_padicThree
      (isUnit_iff_exists_inv.mpr ⟨PowerSeries.constantCoeff b, h0.symm⟩)
  have hstab : IsPhiGammaStable D N₃ :=
    ⟨fun x hx ↦ let ⟨a, ha⟩ := Ideal.mem_span_singleton.mp hx
      ha ▸ Ideal.mem_span_singleton.mpr ⟨W.frobenius a, by
        change W.frobenius (3 * a) = _; rw [map_mul, map_ofNat]⟩,
     fun g x hx ↦ let ⟨a, ha⟩ := Ideal.mem_span_singleton.mp hx
      ha ▸ Ideal.mem_span_singleton.mpr ⟨W.gammaAction g a, by
        rw [cyclotomicTwistDatum_one_gammaAct, map_mul, map_ofNat]⟩⟩
  have htriv : IsGammaTrivialModPi D N₃ := fun g x hx ↦ by
    rcases Ideal.mem_span_singleton.mp hx with ⟨a, rfl⟩; obtain ⟨b, hb⟩ := hW.2.2.1 g a
    exact ⟨3 * b, Ideal.mem_span_singleton.mpr ⟨b, rfl⟩, by
      rw [cyclotomicTwistDatum_one_gammaAct, map_mul, map_ofNat, ← mul_sub, hb]
      change _ = W.pi * _; ring⟩
  have hreg : IsChiRegularModPi W N₃ (Multiplicative.ofAdd 1) := by
    intro k hk x hx ⟨y, hy, hxy⟩
    rcases Ideal.mem_span_singleton.mp hx with ⟨a, rfl⟩
    rcases Ideal.mem_span_singleton.mp hy with ⟨b, rfl⟩
    have h3ne : (3 : PowerSeries ℤ_[3]) ≠ 0 := fun h0 ↦ by
      have h := congrArg PowerSeries.constantCoeff h0; rw [map_ofNat, map_zero] at h
      exact (by norm_num : (3 : ℤ_[3]) ≠ 0) h
    have hab : (W.cyclotomic (Multiplicative.ofAdd 1) ^ k - 1) • a = W.pi • b :=
      mul_left_cancel₀ h3ne (by
        calc (3 : PowerSeries ℤ_[3]) * ((W.cyclotomic (Multiplicative.ofAdd 1) ^ k - 1) * a)
            = (W.cyclotomic (Multiplicative.ofAdd 1) ^ k - 1) * (3 * a) := by ring
          _ = W.pi * (3 * b) := hxy
          _ = _ := by ring)
    obtain ⟨z, _, hz⟩ := isChiRegularModPi_top_domain (R := ℤ_[3]) 3 2 h2 (by norm_num) k hk a
      trivial ⟨b, trivial, hab⟩
    exact ⟨3 * z, Ideal.mem_span_singleton.mpr ⟨z, rfl⟩, by
      change 3 * a = W.pi * (3 * z); rw [hz]; change 3 * (W.pi * z) = _; ring⟩
  have hht : HasFiniteHeightSubmodule D N₃ 0 := fun x hx ↦ by
    rw [pow_zero, one_smul]; rcases Ideal.mem_span_singleton.mp hx with ⟨a, rfl⟩
    have h3 : (3 : PowerSeries ℤ_[3]) ∈ D.frobenius '' (N₃ : Set _) :=
      ⟨3, Ideal.mem_span_singleton.mpr ⟨1, by ring⟩, map_ofNat W.frobenius 3⟩
    simpa [smul_eq_mul, mul_comm] using Submodule.smul_mem _ a (Submodule.subset_span h3)
  exact ⟨hne, hstab, htriv, hreg, hht⟩

/-- **Drop-one sharpness counterexample 4 (non-crystalline collapse)**: twisting `ℚ⟦π⟧` by the
non-cyclotomic character `η(γ_n) = 3^n` forces `𝒲^n(⊤) = Ideal.span {X^n}` and `⨅ n, 𝒲^n(⊤) = ⊥`. -/
theorem wachStepIter_collapses_noncrystalline :
    let h2 : IsUnit ((2 : ℕ) : ℚ) := by norm_num
    let h3 : IsUnit ((3 : ℕ) : ℚ) := by norm_num
    let W := cyclotomicWachRing ℚ 3 2 h2
    let D := cyclotomicTwistDatum ℚ 3 2 h2 h3.unit 0
    ∃ (hW : IsWachRing W) (hD : IsPhiGammaDatum D),
      (∀ n : ℕ, wachStepIter hW hD ⊤ n = Ideal.span {W.pi ^ n}) ∧
      (⨅ n : ℕ, wachStepIter hW hD ⊤ n) = ⊥ := by
  intro h2 h3 W D
  have hW := isWachRing_cyclotomicWachRing ℚ 3 2 h2
  have hD := isPhiGammaDatum_cyclotomicTwist ℚ 3 2 h2 h3.unit 0
  have hiter : ∀ n : ℕ, wachStepIter hW hD ⊤ n = Ideal.span {W.pi ^ n} := fun n ↦ by
    induction n with
    | zero => simp [wachStepIter]
    | succ k ih =>
      refine le_antisymm (fun f hf ↦ ?_) (by
        rw [Ideal.span_singleton_le_iff_mem]
        simpa [smul_eq_mul] using pi_pow_smul_le_wachStepIter hW hD
          ⟨fun _ _ ↦ trivial, fun _ _ _ ↦ trivial⟩ (k + 1) 1 trivial)
      rcases Ideal.mem_span_singleton.mp (ih ▸ hf.1) with ⟨a, rfl⟩
      obtain ⟨y, hy, hgy⟩ := hf.2 (Multiplicative.ofAdd 1)
      rcases Ideal.mem_span_singleton.mp (ih ▸ hy) with ⟨b, rfl⟩
      obtain ⟨w, hw⟩ := gammaAction_pi_pow_congr hW (Multiplicative.ofAdd 1) k
      obtain ⟨da, hda⟩ := hW.2.2.1 (Multiplicative.ofAdd 1) a
      have hchi1 : W.cyclotomic (Multiplicative.ofAdd 1) = PowerSeries.C (2 : ℚ) := by
        change PowerSeries.C ((h2.unit ^ (1 : ℤ) : ℚˣ) : ℚ) = _; simp
      have hgy' : PowerSeries.C (3 : ℚ) *
          W.gammaAction (Multiplicative.ofAdd 1) (W.pi ^ k * a) - W.pi ^ k * a =
          W.pi * (W.pi ^ k * b) := by
        change PowerSeries.C ((h3.unit ^ (1 : ℤ) : ℚˣ) : ℚ) *
          W.gammaAction (Multiplicative.ofAdd 1) (W.pi ^ k * a) - W.pi ^ k * a = _ at hgy
        simpa using hgy
      rw [map_mul, eq_add_of_sub_eq' hw, hchi1, eq_add_of_sub_eq' hda] at hgy'
      have hdiv : W.pi ^ k * ((PowerSeries.C (3 : ℚ) * PowerSeries.C (2 : ℚ) ^ k - 1) * a) =
          W.pi ^ k * (W.pi * (b - PowerSeries.C (3 : ℚ) *
            (PowerSeries.C (2 : ℚ) ^ k * da + w * (a + W.pi * da)))) := by
        calc _ = PowerSeries.C (3 : ℚ) *
              ((PowerSeries.C (2 : ℚ) ^ k * W.pi ^ k + W.pi ^ (k + 1) * w) * (a + W.pi * da)) -
              W.pi ^ k * a - W.pi ^ k * (W.pi * (PowerSeries.C (3 : ℚ) *
              (PowerSeries.C (2 : ℚ) ^ k * da + w * (a + W.pi * da)))) := by rw [pow_succ]; ring
          _ = _ := by rw [hgy']; ring
      have hpi_k_ne : W.pi ^ k ≠ 0 := fun h0 ↦ by
        have hc := congrArg (PowerSeries.coeff k) h0; simp [W, cyclotomicWachRing] at hc
      have h0 := congrArg PowerSeries.constantCoeff (mul_left_cancel₀ hpi_k_ne hdiv)
      simp only [map_mul, map_sub, map_pow, map_one, PowerSeries.constantCoeff_C,
        W, cyclotomicWachRing, PowerSeries.constantCoeff_X, zero_mul] at h0
      have hne : (3 : ℚ) * (2 : ℚ) ^ k - 1 ≠ 0 := by
        have := one_le_pow₀ (a := (2 : ℚ)) (n := k) (by norm_num); linarith
      obtain ⟨a₁, rfl⟩ := PowerSeries.X_dvd_iff.mpr ((mul_eq_zero.mp h0).resolve_left hne)
      exact Ideal.mem_span_singleton.mpr ⟨a₁, by
        rw [pow_succ]; change W.pi ^ k * (W.pi * a₁) = W.pi ^ k * W.pi * a₁; ring⟩
  refine ⟨hW, hD, hiter, le_antisymm (fun f hf ↦ ?_) bot_le⟩
  rw [Submodule.mem_bot]; ext n
  rcases Ideal.mem_span_singleton.mp
    (hiter (n + 1) ▸ (Submodule.mem_iInf (p := wachStepIter hW hD ⊤)).mp hf (n + 1)) with ⟨g, rfl⟩
  exact coeff_lt_X_pow_mul (Nat.lt_succ_self n) g

end CyclotomicRealization

end PaperLib.PrismaticDieudonne

end
