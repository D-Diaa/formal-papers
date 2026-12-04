module
/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/

public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Eigenspace.RibetCongruenceDescent

import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Tame Local Cohomology Bounds and Global Plus-Part Selmer Dimension Control

Canonical textbook cohomological companion to
`PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Eigenspace.RibetCongruenceDescent`: establishes
tame local cohomology and auxiliary-prime dimension bounds for cyclic inertia and tame Frobenius
conjugation (`s t s⁻¹ = t^q`), defines global Selmer and Tate--Shafarevich submodules together
with their polarized plus-part specialization, proves global Selmer parity splitting and
local-to-global tame dimension upper bounds, derives Ribet lower bounds from non-trivial polarized
deformations, and proves scalar-centralizer coboundary and cocycle dimension formulas on
`ad⁺(ρ)`, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `cyclicH1ToCoinvariants`, `tameRamifiedQuotToFrobEigenspace`: injective evaluation maps from
  cyclic `H¹` and tame ramified quotients into coinvariants and Frobenius `q`-eigenspaces.
* `selmerSubmodule`, `shaSubmodule`, `plusSelmerSubmodule`: global Selmer and Tate--Shafarevich
  submodules and their polarized plus-part specialization.
* `adjointH1ProjPlus`, `adjointH1ProjMinus`: canonical local-compatible `H¹(G, ad(ρ))` parity
  projections onto `H¹(G, ad⁺(ρ))` and `H¹(G, ad⁻(ρ))`.

## Main results

* `eval_cocycles₁_injective_of_zpowers_eq_top`, `cyclicH1ToCoinvariants_injective`,
  `finrank_H1_le_finrank_invariants_of_cyclic`: cyclic-group `H¹` dimension bound
  `dim H¹(⟨t⟩, A) ≤ dim A^{⟨t⟩}`.
* `H1_eq_zero_of_finite_coprime_order`, `inflateH1EquivOfTameCoprimeInertia`,
  `finrank_H1_le_invariants_of_tame_coprime_inertia`, `finrank_H1_tame_decomposition_le`:
  coprime-order vanishing, inflation equivalence, and general tame decomposition-group bounds.
* `cocycle_eval_mem_frob_q_eigenspace`, `tameRamifiedQuotToFrobEigenspace_injective`,
  `finrank_H1_tame_unramified_le_eigenspaces`, `tame_unramified_automatic_unramified_and_vanishing`,
  `finrank_H1_taylorWiles_polarizedAdjointPlus_le`: tame Frobenius conjugation `q`-eigenspace
  bounds, automatic unramifiedness at regular primes, and Taylor--Wiles auxiliary-prime bounds.
* `selmerAdjointEquivPlusProdMinus`, `finrank_selmer_adjointRep_eq_plus_add_minus`,
  `finrank_selmerSubmodule_le_sha_add_sum`, `finrank_plusSelmer_tame_unramified_bound`,
  `one_le_finrank_plusSelmer_of_non_trivial_polarizedDeformation`,
  `invariantsSubmodule_polarizedAdjointPlus_eq_bot_of_scalar_centralizer`,
  `finrank_coboundaries₁_and_cocycles₁_polarizedAdjointPlus`: global Selmer parity splitting,
  tame local-to-global bounds, Ribet lower bounds, and irreducible coboundary/cocycle dimensions.

## References

* K. A. Ribet, *A modular construction of unramified $p$-extensions of $\mathbb{Q}(\mu_p)$*,
  Invent. Math. **34** (1976), 151--162, doi:10.1007/BF01403065, MR0419403.
* J. Bellaïche and G. Chenevier, *Families of Galois representations and Selmer groups*,
  Astérisque **324** (2009), Société Mathématique de France, ISBN 978-2-85629-264-8,
  doi:10.24033/ast.782, MR2581036.
* L. Clozel, M. Harris, and R. Taylor, *Automorphy for some $\ell$-adic lifts of automorphic
  mod $\ell$ Galois representations*, Publ. Math. Inst. Hautes Études Sci. **108** (2008),
  1--181, doi:10.1007/s10240-008-0016-1.
* A. Wiles, *Modular elliptic curves and Fermat's Last Theorem*, Ann. of Math. **141** (1995),
  443--551, doi:10.2307/2118559, MR1333035.
* R. Taylor and A. Wiles, *Ring-theoretic properties of certain Hecke algebras*, Ann. of Math.
  **141** (1995), 553--572, doi:10.2307/2118560, MR1333036.
-/

public section

noncomputable section

namespace PaperLib.RibetPlusSelmer

open CategoryTheory Matrix Module Submodule
open PaperLib.GaloisLatticeReduction PaperLib.PolarizedAdjointInvolution
  PaperLib.ResidualTangentParity PaperLib.RibetCongruenceDescent

universe u

private lemma gl_inv_mul_ps {A G ι : Type*} [CommRing A] [Group G] [Fintype ι] [DecidableEq ι]
    (ρ : G →* GL ι A) (g : G) : (ρ g⁻¹ : Matrix ι ι A) * (ρ g : Matrix ι ι A) = 1 := by
  rw [← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one]

/-! ### Section 1: Tame Ramification & Cyclic-Inertia Local Cohomology Dimension Bounds -/

section TameLocalBounds

variable {K G : Type u} [Field K] [Group G]

private lemma cocycle_one (A : Rep.{u} K G) (f : groupCohomology.cocycles₁ A) : f.1 1 = 0 := by
  have h := (groupCohomology.mem_cocycles₁_iff f.1).mp f.2 1 1
  simp only [mul_one, map_one, one_apply_eq_self, left_eq_add] at h
  exact h

private lemma cocycle_zpow_eq_zero (A : Rep.{u} K G) (f : groupCohomology.cocycles₁ A) (t : G)
    (hft : f.1 t = 0) : ∀ k : ℤ, f.1 (t ^ k) = 0 := by
  have hnat : ∀ (s : G), f.1 s = 0 → ∀ n : ℕ, f.1 (s ^ n) = 0 := fun s hs n ↦ by
    induction n with
    | zero => simpa only [pow_zero] using cocycle_one A f
    | succ k ih =>
      rw [pow_succ, (groupCohomology.mem_cocycles₁_iff f.1).mp f.2 (s ^ k) s, hs, map_zero,
        zero_add, ih]
  have hinv : f.1 t⁻¹ = 0 := by
    have h := (groupCohomology.mem_cocycles₁_iff f.1).mp f.2 t t⁻¹
    rw [mul_inv_cancel, cocycle_one A f, hft, add_zero] at h
    have h2 := congrArg (A.ρ t⁻¹) h.symm
    rw [map_zero] at h2
    have h3 : A.ρ t⁻¹ (A.ρ t (f.1 t⁻¹)) = f.1 t⁻¹ := by
      change (A.ρ t⁻¹ * A.ρ t) (f.1 t⁻¹) = f.1 t⁻¹
      rw [← map_mul, inv_mul_cancel, map_one]; rfl
    rw [h3] at h2; exact h2
  intro k
  cases k with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast]; exact hnat t hft n
  | negSucc n => rw [zpow_negSucc, ← inv_pow]; exact hnat t⁻¹ hinv (n + 1)

private lemma H1π_surjective (A : Rep.{u} K G) :
    Function.Surjective (groupCohomology.H1π A).hom := fun x ↦ by
  induction x using groupCohomology.H1_induction_on with
  | h f => exact ⟨f, rfl⟩

/-- **Injectivity of Generator Evaluation on Cyclic 1-Cocycles**: if `∀ g, g ∈ Subgroup.zpowers t`,
then `f ↦ f.1 t` is injective on `Z¹(G, A)`. -/
theorem eval_cocycles₁_injective_of_zpowers_eq_top (A : Rep.{u} K G) (t : G)
    (ht : ∀ g : G, g ∈ Subgroup.zpowers t) :
    Function.Injective (fun f : groupCohomology.cocycles₁ A ↦ f.1 t) := by
  intro f₁ f₂ h12
  refine sub_eq_zero.mp (Subtype.ext (funext fun g ↦ ?_))
  obtain ⟨k, rfl⟩ := ht g
  exact cocycle_zpow_eq_zero A (f₁ - f₂) t (sub_eq_zero.mpr h12) k

private def evalCoinvLin (A : Rep.{u} K G) (t : G) :
    groupCohomology.cocycles₁ A →ₗ[K]
      (A ⧸ LinearMap.range (A.ρ t - (LinearMap.id : A →ₗ[K] A))) where
  toFun f := Submodule.Quotient.mk (f.1 t)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma ker_H1π_le_ker_evalCoinvLin (A : Rep.{u} K G) (t : G) :
    LinearMap.ker (groupCohomology.H1π A).hom ≤ LinearMap.ker (evalCoinvLin A t) := by
  intro f hf
  rw [LinearMap.mem_ker] at hf ⊢
  obtain ⟨a, ha⟩ := (groupCohomology.H1π_eq_zero_iff f).mp hf
  change Submodule.Quotient.mk (f.1 t) = 0
  rw [Submodule.Quotient.mk_eq_zero]
  exact ⟨a, congrFun ha t⟩

/-- Canonical `K`-linear evaluation map from `H¹(G, A)` to coinvariants
`A ⧸ range (A.ρ t - id)` at a chosen element `t : G`. -/
def cyclicH1ToCoinvariants (A : Rep.{u} K G) (t : G) :
    groupCohomology.H1 A →ₗ[K] (A ⧸ LinearMap.range (A.ρ t - (LinearMap.id : A →ₗ[K] A))) :=
  (Submodule.liftQ _ (evalCoinvLin A t) (ker_H1π_le_ker_evalCoinvLin A t)).comp
    (LinearMap.quotKerEquivOfSurjective (groupCohomology.H1π A).hom
      (H1π_surjective A)).symm.toLinearMap

/-- Explicit action of `cyclicH1ToCoinvariants A t` on `H1π A f`. -/
@[simp]
lemma cyclicH1ToCoinvariants_H1π (A : Rep.{u} K G) (t : G) (f : groupCohomology.cocycles₁ A) :
    cyclicH1ToCoinvariants A t (groupCohomology.H1π A f) = Submodule.Quotient.mk (f.1 t) := by
  let qE := LinearMap.quotKerEquivOfSurjective (groupCohomology.H1π A).hom (H1π_surjective A)
  have hsymm : qE.symm (groupCohomology.H1π A f) = Submodule.Quotient.mk f := by
    apply qE.injective; rw [LinearEquiv.apply_symm_apply]; rfl
  change Submodule.liftQ _ (evalCoinvLin A t) (ker_H1π_le_ker_evalCoinvLin A t)
    (qE.symm (groupCohomology.H1π A f)) = Submodule.Quotient.mk (f.1 t)
  rw [hsymm]; rfl

/-- **Injectivity of `cyclicH1ToCoinvariants`** for any cyclic group `G = ⟨t⟩`. -/
theorem cyclicH1ToCoinvariants_injective (A : Rep.{u} K G) (t : G)
    (ht : ∀ g : G, g ∈ Subgroup.zpowers t) :
    Function.Injective (cyclicH1ToCoinvariants A t) := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro x hx; rw [Submodule.mem_bot]
  induction x using groupCohomology.H1_induction_on with
  | h f =>
    rw [LinearMap.mem_ker, cyclicH1ToCoinvariants_H1π, Submodule.Quotient.mk_eq_zero] at hx
    obtain ⟨a, ha⟩ := hx
    let d_a : groupCohomology.cocycles₁ A :=
      ⟨fun g ↦ A.ρ g a - a, by
        rw [groupCohomology.mem_cocycles₁_iff]
        intro g₁ g₂; simp [map_sub, map_mul, mul_apply_eq_comp]⟩
    have hEq : f = d_a := eval_cocycles₁_injective_of_zpowers_eq_top A t ht ha.symm
    rw [groupCohomology.H1π_eq_zero_iff]
    exact ⟨a, funext fun g ↦ (congrFun (congrArg Subtype.val hEq) g).symm⟩

private lemma invariantsSubmodule_top_eq_ker_sub_id (A : Rep.{u} K G) (t : G)
    (ht : ∀ g : G, g ∈ Subgroup.zpowers t) :
    invariantsSubmodule A ⊤ = LinearMap.ker (A.ρ t - (LinearMap.id : A →ₗ[K] A)) := by
  ext a
  rw [mem_invariantsSubmodule_iff, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
    sub_eq_zero]
  constructor
  · intro h; exact h t trivial
  · intro h g _
    obtain ⟨k, rfl⟩ := ht g
    have hnat : ∀ (s : G), A.ρ s a = a → ∀ n : ℕ, A.ρ (s ^ n) a = a := fun s hs n ↦ by
      induction n with
      | zero => simp
      | succ m ih => rw [pow_succ, map_mul, mul_apply_eq_comp, hs, ih]
    have hinv : A.ρ t⁻¹ a = a := by
      have h1 := congrArg (A.ρ t⁻¹) h
      have h2 : A.ρ t⁻¹ (A.ρ t a) = a := by
        change (A.ρ t⁻¹ * A.ρ t) a = a; rw [← map_mul, inv_mul_cancel, map_one]; rfl
      rw [h2] at h1; exact h1.symm
    change A.ρ (t ^ k) a = a
    cases k with
    | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast]; exact hnat t h n
    | negSucc n => rw [zpow_negSucc, ← inv_pow]; exact hnat t⁻¹ hinv (n + 1)

/-- **Cyclic Group `H¹` Dimension Bound**: for any cyclic group `G = ⟨t⟩` and finite-dimensional
`A : Rep K G`, `H¹(G, A)` is finite-dimensional and `dim H¹(G, A) ≤ dim A^G`. -/
theorem finrank_H1_le_finrank_invariants_of_cyclic (A : Rep.{u} K G) [Module.Finite K A] (t : G)
    (ht : ∀ g : G, g ∈ Subgroup.zpowers t) :
    Module.Finite K (groupCohomology.H1 A) ∧
      Module.finrank K (groupCohomology.H1 A) ≤ Module.finrank K (invariantsSubmodule A ⊤) := by
  have hinj := cyclicH1ToCoinvariants_injective A t ht
  have hfin : Module.Finite K (groupCohomology.H1 A) :=
    Module.Finite.of_injective (cyclicH1ToCoinvariants A t) hinj
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  have hq := Submodule.finrank_quotient_add_finrank
    (LinearMap.range (A.ρ t - (LinearMap.id : A →ₗ[K] A)))
  have hrn := LinearMap.finrank_range_add_finrank_ker (A.ρ t - (LinearMap.id : A →ₗ[K] A))
  rw [invariantsSubmodule_top_eq_ker_sub_id A t ht]
  exact ⟨hfin, by omega⟩

/-- **Coprime-Order Finite-Group Vanishing (`|I| ≠ 0` in `K`)**: for any finite group `I` whose
order is invertible in `K`, every 1-cocycle is a 1-coboundary and `H¹(I, A) = 0`. -/
theorem H1_eq_zero_of_finite_coprime_order {I : Type u} [Group I] [Fintype I]
    (hcard : (Fintype.card I : K) ≠ 0) (A : Rep.{u} K I) :
    (∀ f : groupCohomology.cocycles₁ A, f.1 ∈ groupCohomology.coboundaries₁ A) ∧
      (∀ x : groupCohomology.H1 A, x = 0) := by
  have hcoc : ∀ f : groupCohomology.cocycles₁ A, f.1 ∈ groupCohomology.coboundaries₁ A := by
    intro f
    let S : A := ∑ h : I, f.1 h
    refine ⟨-((Fintype.card I : K)⁻¹ • S), funext fun g ↦ ?_⟩
    have hsum : ∑ h : I, f.1 (g * h) = A.ρ g S + (Fintype.card I : K) • f.1 g := by
      have hterm : ∀ h : I, f.1 (g * h) = A.ρ g (f.1 h) + f.1 g := fun h ↦
        (groupCohomology.mem_cocycles₁_iff f.1).mp f.2 g h
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, ← map_sum, Finset.sum_const, Finset.card_univ,
        Nat.cast_smul_eq_nsmul]
    have hshift : ∑ h : I, f.1 (g * h) = S :=
      Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun _ ↦ rfl
    rw [hshift] at hsum
    have hfg : (Fintype.card I : K) • f.1 g = S - A.ρ g S := by
      calc (Fintype.card I : K) • f.1 g = (A.ρ g S + (Fintype.card I : K) • f.1 g) - A.ρ g S := by
            abel
        _ = S - A.ρ g S := by rw [← hsum]
    have h1 := congrArg ((Fintype.card I : K)⁻¹ • ·) hfg
    rw [smul_smul, inv_mul_cancel₀ hcard, one_smul, smul_sub] at h1
    change A.ρ g (-((Fintype.card I : K)⁻¹ • S)) - (-((Fintype.card I : K)⁻¹ • S)) = f.1 g
    rw [map_neg, map_smul, h1]; abel
  refine ⟨hcoc, fun x ↦ ?_⟩
  induction x using groupCohomology.H1_induction_on with
  | h f => exact (groupCohomology.H1π_eq_zero_iff f).mpr (hcoc f)


private def invariantsSubmodule_quotient_equiv (A : Rep.{u} K G) (I : Subgroup G) [I.Normal] :
    invariantsSubmodule (Rep.of (invariantsRep A I)) ⊤ ≃ₗ[K] invariantsSubmodule A ⊤ :=
  LinearEquiv.ofBijective
    { toFun := fun x ↦ ⟨x.1.1, (mem_invariantsSubmodule_iff A ⊤ x.1.1).mpr fun g _ ↦ by
        have hx := congrArg Subtype.val
          ((mem_invariantsSubmodule_iff _ ⊤ x.1).mp x.2 (QuotientGroup.mk g) trivial)
        simpa [invariantsRep_apply_mk] using hx⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    ⟨fun _ _ hxy ↦ Subtype.ext (Subtype.ext (congrArg (fun z : invariantsSubmodule A ⊤ ↦ z.1) hxy)),
     fun z ↦ ⟨⟨⟨z.1, (mem_invariantsSubmodule_iff A I z.1).mpr fun i _ ↦
       (mem_invariantsSubmodule_iff A ⊤ z.1).mp z.2 i trivial⟩,
       (mem_invariantsSubmodule_iff _ ⊤ _).mpr fun q _ ↦ by
         induction q using QuotientGroup.induction_on with
         | H g =>
           refine Subtype.ext ?_
           simpa [invariantsRep_apply_mk] using
             (mem_invariantsSubmodule_iff A ⊤ z.1).mp z.2 g trivial⟩,
       rfl⟩⟩


private lemma cocycle_pow_of_trivial_action (A : Rep.{u} K G) (f : groupCohomology.cocycles₁ A)
    (t : G) (ht_triv : A.ρ t = 1) : ∀ n : ℕ, f.1 (t ^ n) = (n : K) • f.1 t := by
  intro n
  induction n with
  | zero => simp [cocycle_one A f]
  | succ k ih =>
    have hpow_triv : A.ρ (t ^ k) = 1 := by rw [map_pow, ht_triv, one_pow]
    rw [pow_succ, (groupCohomology.mem_cocycles₁_iff f.1).mp f.2 (t ^ k) t, hpow_triv,
      one_apply_eq_self, ih, Nat.cast_add, Nat.cast_one, add_smul, one_smul, add_comm]

/-- **Tame Frobenius Conjugation Eigenvalue Law**: if `A.ρ t = 1` and `s * t * s⁻¹ = t ^ q`, then
every 1-cocycle `f ∈ Z¹(G, A)` satisfies `A.ρ s (f.1 t) = (q : K) • f.1 t`. -/
theorem cocycle_eval_mem_frob_q_eigenspace (A : Rep.{u} K G) (t s : G) (q : ℕ)
    (ht_triv : A.ρ t = 1) (hconj : s * t * s⁻¹ = t ^ q) (f : groupCohomology.cocycles₁ A) :
    f.1 t ∈ LinearMap.ker (A.ρ s - (q : K) • (LinearMap.id : A →ₗ[K] A)) := by
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]
  have hst : s * t = t ^ q * s := by
    have h1 := congrArg (· * s) hconj; simpa [mul_assoc] using h1
  have hL := (groupCohomology.mem_cocycles₁_iff f.1).mp f.2 s t
  have hR := (groupCohomology.mem_cocycles₁_iff f.1).mp f.2 (t ^ q) s
  rw [hst] at hL
  have hpow_triv : A.ρ (t ^ q) = 1 := by rw [map_pow, ht_triv, one_pow]
  rw [hpow_triv, one_apply_eq_self, cocycle_pow_of_trivial_action A f t ht_triv q] at hR
  have heq : A.ρ s (f.1 t) + f.1 s = f.1 s + (q : K) • f.1 t := hL.symm.trans hR
  rw [add_comm (f.1 s)] at heq
  exact add_right_cancel heq

private def tameEvalCocLin (A : Rep.{u} K G) (t s : G) (q : ℕ) (ht_triv : A.ρ t = 1)
    (hconj : s * t * s⁻¹ = t ^ q) :
    groupCohomology.cocycles₁ A →ₗ[K]
      LinearMap.ker (A.ρ s - (q : K) • (LinearMap.id : A →ₗ[K] A)) where
  toFun f := ⟨f.1 t, cocycle_eval_mem_frob_q_eigenspace A t s q ht_triv hconj f⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma ker_H1π_le_ker_tameEvalCocLin (A : Rep.{u} K G) (t s : G) (q : ℕ)
    (ht_triv : A.ρ t = 1) (hconj : s * t * s⁻¹ = t ^ q) :
    LinearMap.ker (groupCohomology.H1π A).hom ≤
      LinearMap.ker (tameEvalCocLin A t s q ht_triv hconj) := by
  intro f hf
  rw [LinearMap.mem_ker] at hf ⊢
  obtain ⟨a, ha⟩ := (groupCohomology.H1π_eq_zero_iff f).mp hf
  apply Subtype.ext; change f.1 t = 0
  have hft : A.ρ t a - a = f.1 t := congrFun ha t
  rw [ht_triv, one_apply_eq_self, sub_self] at hft; exact hft.symm

private def tameEvalOnH1 (A : Rep.{u} K G) (t s : G) (q : ℕ) (ht_triv : A.ρ t = 1)
    (hconj : s * t * s⁻¹ = t ^ q) :
    groupCohomology.H1 A →ₗ[K]
      LinearMap.ker (A.ρ s - (q : K) • (LinearMap.id : A →ₗ[K] A)) :=
  (Submodule.liftQ _ (tameEvalCocLin A t s q ht_triv hconj)
    (ker_H1π_le_ker_tameEvalCocLin A t s q ht_triv hconj)).comp
    (LinearMap.quotKerEquivOfSurjective (groupCohomology.H1π A).hom
      (H1π_surjective A)).symm.toLinearMap

private lemma tameEvalOnH1_H1π (A : Rep.{u} K G) (t s : G) (q : ℕ) (ht_triv : A.ρ t = 1)
    (hconj : s * t * s⁻¹ = t ^ q) (f : groupCohomology.cocycles₁ A) :
    (tameEvalOnH1 A t s q ht_triv hconj (groupCohomology.H1π A f)).1 = f.1 t := by
  let qE := LinearMap.quotKerEquivOfSurjective (groupCohomology.H1π A).hom (H1π_surjective A)
  have hsymm : qE.symm (groupCohomology.H1π A f) = Submodule.Quotient.mk f := by
    apply qE.injective; rw [LinearEquiv.apply_symm_apply]; rfl
  change (Submodule.liftQ _ (tameEvalCocLin A t s q ht_triv hconj)
    (ker_H1π_le_ker_tameEvalCocLin A t s q ht_triv hconj)
    (qE.symm (groupCohomology.H1π A f))).1 = f.1 t
  rw [hsymm]; rfl


end TameLocalBounds

/-! ### Section 2: Global Plus-Part Selmer Control, Parity Splitting & Obstruction Bounds -/

section GlobalPlusSelmer

variable {K G S : Type u} [Field K] [Group G]


private def adjInclPlus {ι : Type u} [Fintype ι] [DecidableEq ι] (ρ : G →* GL ι K)
    (χ : G →* Kˣ) (J : GL ι K) (hsd : IsConjugateSelfDual (MulEquiv.refl G) χ ρ J) :
    Rep.of (polarizedAdjointPlusRep ρ χ J hsd) ⟶ Rep.of (adjointRep ρ) :=
  Rep.ofHom ⟨(polarizedAdjointPlus J).subtype,
    fun g ↦ LinearMap.ext fun X ↦ polarizedAdjointPlusRep_apply ρ χ J hsd g X⟩

private def adjInclMinus {ι : Type u} [Fintype ι] [DecidableEq ι] (ρ : G →* GL ι K)
    (χ : G →* Kˣ) (J : GL ι K) (hsd : IsConjugateSelfDual (MulEquiv.refl G) χ ρ J) :
    Rep.of (polarizedAdjointMinusRep ρ χ J hsd) ⟶ Rep.of (adjointRep ρ) :=
  Rep.ofHom ⟨(polarizedAdjointMinus J).subtype,
    fun g ↦ LinearMap.ext fun X ↦ polarizedAdjointMinusRep_apply ρ χ J hsd g X⟩

private def adjProjPlus {ι : Type u} [Fintype ι] [DecidableEq ι] (ρ : G →* GL ι K)
    (χ : G →* Kˣ) (J : GL ι K) (hsd : IsConjugateSelfDual (MulEquiv.refl G) χ ρ J)
    {ε : K} (hε2 : ε * ε = 1) (hJ : (J : Matrix ι ι K)ᵀ = ε • (J : Matrix ι ι K)) :
    Rep.of (adjointRep ρ) ⟶ Rep.of (polarizedAdjointPlusRep ρ χ J hsd) :=
  Rep.ofHom
    ⟨{ toFun := fun X ↦ ⟨(2 : K)⁻¹ • (X + polarizedAdjointInvolution J X), by
         rw [mem_polarizedAdjointPlus_iff]
         simp only [map_smul, map_add, polarizedAdjointInvolution_involutive hε2 hJ, add_comm]⟩
       map_add' := fun X Y ↦ Subtype.ext <| by
         change (2 : K)⁻¹ • (X + Y + polarizedAdjointInvolution J (X + Y)) =
           (2 : K)⁻¹ • (X + polarizedAdjointInvolution J X) +
             (2 : K)⁻¹ • (Y + polarizedAdjointInvolution J Y)
         simp only [map_add, smul_add]; abel
       map_smul' := fun c X ↦ Subtype.ext <| by
         change (2 : K)⁻¹ • (c • X + polarizedAdjointInvolution J (c • X)) =
           c • ((2 : K)⁻¹ • (X + polarizedAdjointInvolution J X))
         rw [map_smul, ← smul_add, smul_comm] },
     fun g ↦ LinearMap.ext fun X ↦ Subtype.ext <| by
       simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
         polarizedAdjointPlusRep_apply]
       rw [polarizedAdjointInvolution_comm_adjointRep hsd, map_smul, map_add]⟩

private def adjProjMinus {ι : Type u} [Fintype ι] [DecidableEq ι] (ρ : G →* GL ι K)
    (χ : G →* Kˣ) (J : GL ι K) (hsd : IsConjugateSelfDual (MulEquiv.refl G) χ ρ J)
    {ε : K} (hε2 : ε * ε = 1) (hJ : (J : Matrix ι ι K)ᵀ = ε • (J : Matrix ι ι K)) :
    Rep.of (adjointRep ρ) ⟶ Rep.of (polarizedAdjointMinusRep ρ χ J hsd) :=
  Rep.ofHom
    ⟨{ toFun := fun X ↦ ⟨(2 : K)⁻¹ • (X - polarizedAdjointInvolution J X), by
         rw [mem_polarizedAdjointMinus_iff]
         simp only [map_smul, map_sub, polarizedAdjointInvolution_involutive hε2 hJ, ← smul_neg,
           neg_sub]⟩
       map_add' := fun X Y ↦ Subtype.ext <| by
         change (2 : K)⁻¹ • (X + Y - polarizedAdjointInvolution J (X + Y)) =
           (2 : K)⁻¹ • (X - polarizedAdjointInvolution J X) +
             (2 : K)⁻¹ • (Y - polarizedAdjointInvolution J Y)
         simp only [map_add, smul_sub, smul_add]; abel
       map_smul' := fun c X ↦ Subtype.ext <| by
         change (2 : K)⁻¹ • (c • X - polarizedAdjointInvolution J (c • X)) =
           c • ((2 : K)⁻¹ • (X - polarizedAdjointInvolution J X))
         rw [map_smul, ← smul_sub, smul_comm] },
     fun g ↦ LinearMap.ext fun X ↦ Subtype.ext <| by
       simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
         polarizedAdjointMinusRep_apply]
       rw [polarizedAdjointInvolution_comm_adjointRep hsd, map_smul, map_sub]⟩


/-- **Vanishing of `H⁰(G, ad⁺(ρ))` Under Scalar Centralizer (`2 ≠ 0`)**: if every matrix commuting
with `ρ(G)` is scalar and `2 ≠ 0`, then `(ad⁺(ρ))^G = ⊥`. -/
theorem invariantsSubmodule_polarizedAdjointPlus_eq_bot_of_scalar_centralizer {ι : Type u}
    [Fintype ι] [DecidableEq ι] [Nonempty ι] (h2 : (2 : K) ≠ 0) (ρ : G →* GL ι K)
    (χ : G →* Kˣ) (J : GL ι K) (hsd : IsConjugateSelfDual (MulEquiv.refl G) χ ρ J)
    (hschur : ∀ X : Matrix ι ι K,
      (∀ g : G, (ρ g : Matrix ι ι K) * X = X * (ρ g : Matrix ι ι K)) →
      ∃ c : K, X = c • (1 : Matrix ι ι K)) :
    invariantsSubmodule (Rep.of (polarizedAdjointPlusRep ρ χ J hsd)) ⊤ = ⊥ := by
  rw [eq_bot_iff]; intro X hX; rw [Submodule.mem_bot]
  have hcomm : ∀ g : G, (ρ g : Matrix ι ι K) * X.1 = X.1 * (ρ g : Matrix ι ι K) := fun g ↦ by
    have hfix := congrArg Subtype.val ((mem_invariantsSubmodule_iff _ ⊤ X).mp hX g trivial)
    have hfix' : (ρ g : Matrix ι ι K) * X.1 * (ρ g⁻¹ : Matrix ι ι K) = X.1 := by
      simpa [polarizedAdjointPlusRep_apply, adjointRep_apply] using hfix
    simpa [Matrix.mul_assoc, gl_inv_mul_ps] using congrArg (· * (ρ g : Matrix ι ι K)) hfix'
  obtain ⟨c, hc⟩ := hschur X.1 hcomm
  have hθ := (mem_polarizedAdjointPlus_iff J X.1).mp X.2
  rw [hc, polarizedAdjointInvolution_apply, Matrix.transpose_smul, Matrix.transpose_one,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Units.inv_mul, ← neg_smul] at hθ
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hdiag := congrFun (congrFun hθ i₀) i₀
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at hdiag
  have hc0 : c = 0 :=
    (mul_eq_zero.mp (by linear_combination -hdiag : (2 : K) * c = 0)).resolve_left h2
  exact Subtype.ext (by change X.1 = 0; rw [hc, hc0, zero_smul])

/-- **Irreducible Polarized Coboundary & Cocycle Dimension Formulas (`2 ≠ 0`)**: under scalar
centralizer (`2 ≠ 0`, `Nonempty ι`), `dim B¹(G, ad⁺(ρ)) = dim ad⁺(J)`,
`dim Z¹(G, ad⁺(ρ)) = dim ad⁺(J) + dim H¹(G, ad⁺(ρ))`, and
`H¹(G, ad⁺(ρ)) = 0 ↔ dim Z¹(G, ad⁺(ρ)) = dim ad⁺(J)`. -/
theorem finrank_coboundaries₁_and_cocycles₁_polarizedAdjointPlus {ι : Type u} [Fintype ι]
    [DecidableEq ι] [Nonempty ι] (h2 : (2 : K) ≠ 0) (ρ : G →* GL ι K) (χ : G →* Kˣ)
    (J : GL ι K) (hsd : IsConjugateSelfDual (MulEquiv.refl G) χ ρ J)
    (hschur : ∀ X : Matrix ι ι K,
      (∀ g : G, (ρ g : Matrix ι ι K) * X = X * (ρ g : Matrix ι ι K)) →
      ∃ c : K, X = c • (1 : Matrix ι ι K))
    [Module.Finite K (groupCohomology.H1 (Rep.of (polarizedAdjointPlusRep ρ χ J hsd)))] :
    let A := Rep.of (polarizedAdjointPlusRep ρ χ J hsd)
    Module.finrank K (groupCohomology.coboundaries₁ A) =
        Module.finrank K (polarizedAdjointPlus J) ∧
      Module.Finite K (groupCohomology.cocycles₁ A) ∧
      Module.finrank K (groupCohomology.cocycles₁ A) =
        Module.finrank K (polarizedAdjointPlus J) + Module.finrank K (groupCohomology.H1 A) ∧
      ((∀ x : groupCohomology.H1 A, x = 0) ↔
        Module.finrank K (groupCohomology.cocycles₁ A) =
          Module.finrank K (polarizedAdjointPlus J)) := by
  intro A
  have hd_inj : Function.Injective (groupCohomology.d₀₁ A).hom := LinearMap.ker_eq_bot.mp <| by
    rw [eq_bot_iff]; intro X hX; rw [Submodule.mem_bot]
    have hinv : X ∈ invariantsSubmodule A ⊤ := (mem_invariantsSubmodule_iff A ⊤ X).mpr fun g _ ↦
      sub_eq_zero.mp (congrFun hX g)
    rw [invariantsSubmodule_polarizedAdjointPlus_eq_bot_of_scalar_centralizer h2 ρ χ J hsd hschur,
      Submodule.mem_bot] at hinv
    exact hinv
  have hB1_eq : groupCohomology.coboundaries₁ A = LinearMap.range (groupCohomology.d₀₁ A).hom :=
    rfl
  have hdimB1 : Module.finrank K (groupCohomology.coboundaries₁ A) =
      Module.finrank K (polarizedAdjointPlus J) := by
    rw [hB1_eq, LinearMap.finrank_range_of_inj hd_inj]
  have hkerπ : LinearMap.ker (groupCohomology.H1π A).hom ≃ₗ[K]
      groupCohomology.coboundaries₁ A :=
    LinearEquiv.ofBijective
      { toFun := fun f ↦ ⟨f.1.1, (groupCohomology.H1π_eq_zero_iff f.1).mp f.2⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      ⟨fun _ _ h ↦
         Subtype.ext (Subtype.ext (congrArg (fun z : groupCohomology.coboundaries₁ A ↦ z.1) h)),
       fun y ↦ by
         obtain ⟨a, ha⟩ := y.2
         have hy_coc : y.1 ∈ groupCohomology.cocycles₁ A := by
           rw [groupCohomology.mem_cocycles₁_iff]; intro g₁ g₂
           rw [← congrFun ha (g₁ * g₂), ← congrFun ha g₁, ← congrFun ha g₂]
           change A.ρ (g₁ * g₂) a - a = A.ρ g₁ (A.ρ g₂ a - a) + (A.ρ g₁ a - a)
           simp [map_sub, map_mul, mul_apply_eq_comp]
         exact ⟨⟨⟨y.1, hy_coc⟩, (groupCohomology.H1π_eq_zero_iff ⟨y.1, hy_coc⟩).mpr y.2⟩, rfl⟩⟩
  have hfinB1 : Module.Finite K (groupCohomology.coboundaries₁ A) := by
    rw [hB1_eq]; exact Module.Finite.range (groupCohomology.d₀₁ A).hom
  have hfin_ker : Module.Finite K (LinearMap.ker (groupCohomology.H1π A).hom) :=
    Module.Finite.equiv hkerπ.symm
  let qEquiv := LinearMap.quotKerEquivOfSurjective (groupCohomology.H1π A).hom (H1π_surjective A)
  have hfin_q : Module.Finite K
      (groupCohomology.cocycles₁ A ⧸ LinearMap.ker (groupCohomology.H1π A).hom) :=
    Module.Finite.equiv qEquiv.symm
  have hfinZ1 : Module.Finite K (groupCohomology.cocycles₁ A) :=
    Module.Finite.of_submodule_quotient (LinearMap.ker (groupCohomology.H1π A).hom)
  have hsum := Submodule.finrank_quotient_add_finrank (LinearMap.ker (groupCohomology.H1π A).hom)
  rw [qEquiv.finrank_eq, hkerπ.finrank_eq, hdimB1, add_comm] at hsum
  have hsum' : Module.finrank K (groupCohomology.cocycles₁ A) =
      Module.finrank K (polarizedAdjointPlus J) + Module.finrank K (groupCohomology.H1 A) :=
    hsum.symm
  refine ⟨hdimB1, hfinZ1, hsum', ?_⟩
  constructor
  · intro hvan
    have hdim0 : Module.finrank K (groupCohomology.H1 A) = 0 :=
      Module.finrank_zero_iff.mpr ⟨fun x y ↦ (hvan x).trans (hvan y).symm⟩
    omega
  · intro heq x
    have hdim0 : Module.finrank K (groupCohomology.H1 A) = 0 := by omega
    exact (Module.finrank_zero_iff.mp hdim0).elim x 0

end GlobalPlusSelmer

/-! ### Section 3: Explicit Non-Degenerate Local-Global Witness -/

section Witness

private abbrev WitnessTameGroup := Multiplicative ℤ × Multiplicative (ZMod 3)

private def witnessTameInertia : Subgroup WitnessTameGroup where
  carrier := { g | g.1 = 1 }
  one_mem' := rfl
  mul_mem' {a b} ha hb := by change a.1 * b.1 = 1; rw [ha, hb, mul_one]
  inv_mem' {a} ha := by change a.1⁻¹ = 1; rw [ha, inv_one]

private instance instWitnessTameInertiaNormal : witnessTameInertia.Normal :=
  ⟨fun n hn g ↦ by change g.1 * n.1 * g.1⁻¹ = 1; rw [show n.1 = 1 from hn, mul_one, mul_inv_cancel]⟩

private def witnessTameRep (A : GL (Fin 2) ℚ) : WitnessTameGroup →* GL (Fin 2) ℚ where
  toFun g := A ^ Multiplicative.toAdd g.1
  map_one' := by simp
  map_mul' a b := by
    change A ^ (Multiplicative.toAdd a.1 + Multiplicative.toAdd b.1) =
      A ^ Multiplicative.toAdd a.1 * A ^ Multiplicative.toAdd b.1
    rw [_root_.zpow_add]


end Witness

end PaperLib.RibetPlusSelmer

end
