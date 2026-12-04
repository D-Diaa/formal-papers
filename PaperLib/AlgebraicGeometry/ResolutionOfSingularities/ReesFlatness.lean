/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.FiniteType

import TauCeti.RingTheory.Spectrum.Prime.GenericFreeness
import TauCeti.RingTheory.Flat.Extensions
import Mathlib.RingTheory.Nakayama
import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# Uniform Generic Flatness via Rees Algebras and Fixed-Support Nakayama Nonvanishing

This module establishes the commutative-algebraic ingredients used to separate distinct multiplier
ideals uniformly on fibers of an integral model:

1. **Uniform Generic Flatness via Rees Algebras** (`exists_basicOpen_flat_quot_pow_mul`):
   For a finite-type `A`-algebra `R` over a Noetherian domain `A` and ideals `I, L : Ideal R`,
   the Rees subalgebra `ℛ = ⨁_{n ≥ 0} I^n T^n ⊆ R[T]` is of finite type over `A`. Applying
   generic freeness (`Module.freeLocus_mem_nhds_of_mem_minimalPrimes`) to the cyclic `ℛ`-modules
   `ℛ ⧸ (I · ℛ)` and `ℛ ⧸ (L · ℛ)` yields a single nonzero `a : A` on whose basic open
   every degree-`n` graded retract `I^n ⧸ I^{n+1}` and `I^n ⧸ (I^n * L)` is flat over `A_t`.
   Induction on `n` via short exact sequences (`Function.Exact.flat_of_injective_of_surjective`)
   gives uniform flatness of `A_t ⊗[A] (R ⧸ (I^n * L))` for all `n : ℕ`.
2. **Saturation Transfer** (`flat_baseChange_quot_of_le_of_map_eq_fractionRing`):
   Since `A_t`-flat modules are `A_t`-torsion-free, if `L ≤ K_id` have the same extension to
   `K ⊗[A] R` (`K = Frac A`), then `A_t ⊗[A] (R ⧸ L)` is isomorphic to `A_t ⊗[A] (R ⧸ K_id)`
   and hence flat over `A_t`.
3. **Fixed-Support Nakayama Nonvanishing** (`nontrivial_tensor_of_annihilator_le_prime` and
   `nontrivial_residue_of_free_of_fractionRing`):
   If a finite `R`-module `N` has an element `n₀` whose annihilator lies in a prime ideal `𝔭`
   and `κ ⊗[A] (R ⧸ 𝔭)` is nontrivial over a field `κ`, then `κ ⊗[A] N` is nontrivial.

## References

* A. Grothendieck, *Éléments de géométrie algébrique. IV. Étude locale des schémas et des
  morphismes de schémas. II*, Publ. Math. Inst. Hautes Études Sci. **24** (1965), §6.9.
* H. Matsumura, *Commutative Ring Theory*, Cambridge Studies in Advanced Mathematics, vol. 8,
  Cambridge University Press, Cambridge, 1986, ISBN `978-0-521-36764-6`,
  DOI `10.1017/CBO9781139171762`, §2, §7, and §22.
-/

public section

namespace PaperLib.AlgebraicGeometry.ResolutionOfSingularities

open Polynomial
open scoped TensorProduct

universe u

/-! ### 1. Uniform Generic Flatness via Rees Algebras -/

section ReesFlatness

/-- A retract of a flat module is flat. -/
private lemma flat_of_retract {S P Q : Type u} [CommRing S] [AddCommGroup P] [AddCommGroup Q]
    [Module S P] [Module S Q] [Module.Flat S Q]
    (f : P →ₗ[S] Q) (g : Q →ₗ[S] P) (hgf : g.comp f = LinearMap.id) :
    Module.Flat S P := by
  rw [Module.Flat.iff_lTensor_preserves_injective_linearMap]
  intro M₁ M₂ _ _ _ _ u hu
  have hcomm : (f.rTensor M₂).comp (u.lTensor P) = (u.lTensor Q).comp (f.rTensor M₁) := by
    ext p m
    simp
  have hf_inj : Function.Injective (f.rTensor M₂) := by
    refine Function.LeftInverse.injective (g := g.rTensor M₂) fun z ↦ ?_
    have hcomp : (g.rTensor M₂).comp (f.rTensor M₂) = LinearMap.id := by
      rw [← LinearMap.rTensor_comp, hgf, LinearMap.rTensor_id]
    exact LinearMap.congr_fun hcomp z
  have hfu_inj : Function.Injective ((f.rTensor M₂).comp (u.lTensor P)) := by
    rw [hcomm]
    refine (Module.Flat.lTensor_preserves_injective_linearMap u hu).comp ?_
    refine Function.LeftInverse.injective (g := g.rTensor M₁) fun z ↦ ?_
    have hcomp : (g.rTensor M₁).comp (f.rTensor M₁) = LinearMap.id := by
      rw [← LinearMap.rTensor_comp, hgf, LinearMap.rTensor_id]
    exact LinearMap.congr_fun hcomp z
  exact Function.Injective.of_comp hfu_inj

/-- Flatness of the middle quotient in `0 → K₂/K₁ → R/K₁ → R/K₂ → 0`
after flat base change. -/
private lemma flat_baseChange_middle_of_le {A A_t R : Type u} [CommRing A] [CommRing A_t]
    [CommRing R] [Algebra A A_t] [Module.Flat A A_t] [Algebra A R]
    {K₁ K₂ : Ideal R} (hK : K₁ ≤ K₂)
    (hsub : Module.Flat A_t (A_t ⊗[A] (Submodule.map K₁.mkQ K₂)))
    (hquot : Module.Flat A_t (A_t ⊗[A] (R ⧸ K₂))) :
    Module.Flat A_t (A_t ⊗[A] (R ⧸ K₁)) := by
  let N : Submodule R (R ⧸ K₁) := Submodule.map K₁.mkQ K₂
  let ι : N →ₗ[A] (R ⧸ K₁) := N.subtype.restrictScalars A
  let π : (R ⧸ K₁) →ₗ[A] (R ⧸ K₂) := (Submodule.factor hK).restrictScalars A
  have hex : Function.Exact ι π := by
    intro x
    change Submodule.factor hK x = 0 ↔ x ∈ Set.range ι
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mk K₂ r = 0 ↔ _
    rw [Ideal.Quotient.eq_zero_iff_mem]
    constructor
    · intro hr
      exact ⟨⟨K₁.mkQ r, Submodule.mem_map_of_mem hr⟩, rfl⟩
    · rintro ⟨⟨_, hr⟩, heq⟩
      rw [Submodule.mem_map] at hr
      obtain ⟨r', hr', hr'eq⟩ := hr
      have hdiff : r - r' ∈ K₁ := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub]
        have h1 : Ideal.Quotient.mk K₁ r' = Ideal.Quotient.mk K₁ r := hr'eq.trans heq
        rw [h1, sub_self]
      have : r = (r - r') + r' := by abel
      rw [this]
      exact K₂.add_mem (hK hdiff) hr'
  have hι_inj : Function.Injective (ι.baseChange A_t) :=
    Module.Flat.lTensor_preserves_injective_linearMap ι Subtype.val_injective
  have hπ_surj : Function.Surjective (π.baseChange A_t) :=
    LinearMap.lTensor_surjective A_t (Submodule.factor_surjective hK)
  have hex_t : Function.Exact (ι.baseChange A_t) (π.baseChange A_t) :=
    Module.Flat.lTensor_exact A_t hex
  exact hex_t.flat_of_injective_of_surjective hι_inj hπ_surj

/-- The Rees subalgebra `⨁_{n ≥ 0} I^n T^n ⊆ R[T]` of an ideal `I : Ideal R`. -/
private def reesSubalgebra {R : Type u} [CommRing R] (I : Ideal R) :
    Subalgebra R (Polynomial R) where
  carrier := { p : Polynomial R | ∀ n : ℕ, p.coeff n ∈ I ^ n }
  mul_mem' {p q} hp hq n := by
    rw [Polynomial.coeff_mul]
    refine Submodule.sum_mem _ fun k hk ↦ ?_
    have hsum : k.1 + k.2 = n := Finset.mem_antidiagonal.mp hk
    rw [← hsum, pow_add]
    exact Ideal.mul_mem_mul (hp k.1) (hq k.2)
  add_mem' {p q} hp hq n := by
    rw [Polynomial.coeff_add]
    exact (I ^ n).add_mem (hp n) (hq n)
  algebraMap_mem' r n := by
    change (Polynomial.C r).coeff n ∈ I ^ n
    rw [Polynomial.coeff_C]
    split_ifs with h0
    · subst h0; simp
    · exact (I ^ n).zero_mem

private lemma monomial_mem_reesSubalgebra {R : Type u} [CommRing R] {I : Ideal R}
    {n : ℕ} {x : R} (hx : x ∈ I ^ n) :
    Polynomial.monomial n x ∈ reesSubalgebra I := by
  intro k
  change (Polynomial.monomial n x).coeff k ∈ I ^ k
  by_cases hkn : n = k
  · subst hkn; simp [hx]
  · simp [Polynomial.coeff_monomial, hkn]

/-- The Rees subalgebra of an ideal in a finite-type `A`-algebra (over a Noetherian ring `A`) is of
finite type over `A`. -/
private lemma finiteType_reesSubalgebra {A R : Type u} [CommRing A] [IsNoetherianRing A]
    [CommRing R] [Algebra A R] [Algebra.FiniteType A R] (I : Ideal R) :
    Algebra.FiniteType A (reesSubalgebra I) := by
  classical
  have _ : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing A R
  obtain ⟨S_R, hS_R⟩ := ‹Algebra.FiniteType A R›.out
  obtain ⟨G, hG⟩ := IsNoetherian.noetherian I
  let incR : R →ₐ[A] reesSubalgebra I :=
    (Algebra.ofId R (reesSubalgebra I)).restrictScalars A
  let genR : Finset (reesSubalgebra I) := S_R.image incR
  let mkLin : R → reesSubalgebra I := fun g ↦
    if hg : g ∈ I then
      ⟨Polynomial.monomial 1 g, monomial_mem_reesSubalgebra (by simpa using hg)⟩
    else 0
  let genI : Finset (reesSubalgebra I) := G.image mkLin
  refine ⟨⟨genR ∪ genI, ?_⟩⟩
  let T : Subalgebra A (reesSubalgebra I) := Algebra.adjoin A ((genR ∪ genI : Finset _) : Set _)
  have hR_mem : ∀ r : R, incR r ∈ T := by
    intro r
    have hr : r ∈ Algebra.adjoin A (S_R : Set R) := hS_R.symm ▸ Algebra.mem_top
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hr
    · intro x hx
      refine Algebra.subset_adjoin ?_
      rw [Finset.coe_union, Set.mem_union]
      left
      exact Finset.mem_coe.mpr (Finset.mem_image_of_mem incR hx)
    · intro a
      have ha : incR (algebraMap A R a) = algebraMap A (reesSubalgebra I) a := rfl
      rw [ha]
      exact Subalgebra.algebraMap_mem T a
    · intro x y _ _ ihx ihy; rw [map_add]; exact T.add_mem ihx ihy
    · intro x y _ _ ihx ihy; rw [map_mul]; exact T.mul_mem ihx ihy
  have hG_mem : ∀ g (hg : g ∈ G),
      (⟨Polynomial.monomial 1 g, monomial_mem_reesSubalgebra (by
        rw [pow_one, ← hG]; exact Ideal.subset_span (Finset.mem_coe.mpr hg))⟩ :
        reesSubalgebra I) ∈ T := by
    intro g hg
    have hgI : g ∈ I := hG ▸ Ideal.subset_span (Finset.mem_coe.mpr hg)
    have hmk : mkLin g = ⟨Polynomial.monomial 1 g,
        monomial_mem_reesSubalgebra (by simpa using hgI)⟩ := by simp [mkLin, hgI]
    rw [← hmk]
    refine Algebra.subset_adjoin ?_
    rw [Finset.coe_union, Set.mem_union]
    right
    exact Finset.mem_coe.mpr (Finset.mem_image_of_mem mkLin hg)
  have hmon_mem : ∀ (n : ℕ) (x : R) (hx : x ∈ I ^ n),
      (⟨Polynomial.monomial n x, monomial_mem_reesSubalgebra hx⟩ : reesSubalgebra I) ∈ T := by
    intro n
    induction n with
    | zero =>
      intro x hx
      have heq : (⟨Polynomial.monomial 0 x, monomial_mem_reesSubalgebra hx⟩ :
          reesSubalgebra I) = incR x := by
        apply Subtype.ext
        change Polynomial.monomial 0 x = Polynomial.C x
        exact Polynomial.monomial_zero_left (R := R) (a := x)
      rw [heq]
      exact hR_mem x
    | succ n ih =>
      intro x hx
      have hx' : x ∈ I * I ^ n := pow_succ' I n ▸ hx
      induction hx' using Submodule.mul_induction_on' with
      | mem_mul_mem a ha b hb =>
        rw [← hG] at ha
        refine Submodule.span_induction (p := fun a' ha' ↦
          (⟨Polynomial.monomial (n + 1) (a' * b),
            monomial_mem_reesSubalgebra (pow_succ' I n ▸ Ideal.mul_mem_mul (hG ▸ ha') hb)⟩ :
            reesSubalgebra I) ∈ T) ?_ ?_ ?_ ?_ ha
        · intro g hg
          have hgG : g ∈ G := Finset.mem_coe.mp hg
          have hprod :
              (⟨Polynomial.monomial (n + 1) (g * b),
                monomial_mem_reesSubalgebra
                  (pow_succ' I n ▸ Ideal.mul_mem_mul (hG ▸ Ideal.subset_span hg) hb)⟩ :
                reesSubalgebra I) =
              ⟨Polynomial.monomial 1 g,
                monomial_mem_reesSubalgebra (by
                  rw [pow_one, ← hG]; exact Ideal.subset_span hg)⟩ *
              ⟨Polynomial.monomial n b, monomial_mem_reesSubalgebra hb⟩ := by
            apply Subtype.ext
            change Polynomial.monomial (n + 1) (g * b) =
              Polynomial.monomial 1 g * Polynomial.monomial n b
            rw [Polynomial.monomial_mul_monomial, add_comm]
          rw [hprod]
          exact T.mul_mem (hG_mem g hgG) (ih b hb)
        · have hz : (⟨Polynomial.monomial (n + 1) (0 * b),
              monomial_mem_reesSubalgebra
                (pow_succ' I n ▸ Ideal.mul_mem_mul (Submodule.zero_mem I) hb)⟩ :
              reesSubalgebra I) = 0 := by
            apply Subtype.ext; simp
          rw [hz]; exact T.zero_mem
        · intro a₁ a₂ ha₁ ha₂ ih₁ ih₂
          have hadd : (⟨Polynomial.monomial (n + 1) ((a₁ + a₂) * b),
              monomial_mem_reesSubalgebra
                (pow_succ' I n ▸ Ideal.mul_mem_mul (hG ▸ Ideal.add_mem _ ha₁ ha₂) hb)⟩ :
              reesSubalgebra I) =
            ⟨Polynomial.monomial (n + 1) (a₁ * b), monomial_mem_reesSubalgebra
              (pow_succ' I n ▸ Ideal.mul_mem_mul (hG ▸ ha₁) hb)⟩ +
            ⟨Polynomial.monomial (n + 1) (a₂ * b), monomial_mem_reesSubalgebra
              (pow_succ' I n ▸ Ideal.mul_mem_mul (hG ▸ ha₂) hb)⟩ := by
            apply Subtype.ext
            change Polynomial.monomial (n + 1) ((a₁ + a₂) * b) =
              Polynomial.monomial (n + 1) (a₁ * b) + Polynomial.monomial (n + 1) (a₂ * b)
            rw [add_mul, map_add]
          rw [hadd]; exact T.add_mem ih₁ ih₂
        · intro r a' ha' iha'
          have hsm : (⟨Polynomial.monomial (n + 1) ((r • a') * b),
              monomial_mem_reesSubalgebra
                (pow_succ' I n ▸ Ideal.mul_mem_mul (hG ▸ Ideal.mul_mem_left _ r ha') hb)⟩ :
              reesSubalgebra I) =
            incR r * ⟨Polynomial.monomial (n + 1) (a' * b), monomial_mem_reesSubalgebra
              (pow_succ' I n ▸ Ideal.mul_mem_mul (hG ▸ ha') hb)⟩ := by
            apply Subtype.ext
            change Polynomial.monomial (n + 1) (r * a' * b) =
              Polynomial.C r * Polynomial.monomial (n + 1) (a' * b)
            rw [mul_assoc, Polynomial.C_mul_monomial]
          rw [hsm]; exact T.mul_mem (hR_mem r) iha'
      | add y₁ hy₁ y₂ hy₂ ih₁ ih₂ =>
        have hadd : (⟨Polynomial.monomial (n + 1) (y₁ + y₂),
            monomial_mem_reesSubalgebra (pow_succ' I n ▸ (I * I ^ n).add_mem hy₁ hy₂)⟩ :
            reesSubalgebra I) =
          ⟨Polynomial.monomial (n + 1) y₁,
            monomial_mem_reesSubalgebra (pow_succ' I n ▸ hy₁)⟩ +
          ⟨Polynomial.monomial (n + 1) y₂,
            monomial_mem_reesSubalgebra (pow_succ' I n ▸ hy₂)⟩ := by
          apply Subtype.ext
          exact map_add (Polynomial.monomial (n + 1)) y₁ y₂
        rw [hadd]
        exact T.add_mem (ih₁ (pow_succ' I n ▸ hy₁)) (ih₂ (pow_succ' I n ▸ hy₂))
  refine eq_top_iff.mpr fun p _ ↦ ?_
  have hsum : p = ∑ n ∈ p.1.support,
      (⟨Polynomial.monomial n (p.1.coeff n), monomial_mem_reesSubalgebra (p.2 n)⟩ :
        reesSubalgebra I) := by
    apply Subtype.ext
    change p.1 = (reesSubalgebra I).val _
    rw [map_sum]
    simpa only [Subalgebra.coe_val] using Polynomial.as_sum_support p.1
  rw [hsum]
  exact T.sum_mem fun n _ ↦ hmon_mem n (p.1.coeff n) (p.2 n)

/-- Membership in `J · ℛ` is characterized degreewise by `p.coeff n ∈ J * I ^ n`. -/
private lemma mem_map_reesSubalgebra_iff {R : Type u} [CommRing R] (I J : Ideal R)
    (p : reesSubalgebra I) :
    p ∈ J.map (algebraMap R (reesSubalgebra I)) ↔ ∀ n : ℕ, p.1.coeff n ∈ J * I ^ n := by
  constructor
  · intro hp
    let K_ideal : Ideal (reesSubalgebra I) :=
      { carrier := { q : reesSubalgebra I | ∀ n : ℕ, q.1.coeff n ∈ J * I ^ n }
        add_mem' := fun {q₁ q₂} h₁ h₂ n ↦ by
          change (q₁.1 + q₂.1).coeff n ∈ J * I ^ n
          rw [Polynomial.coeff_add]
          exact (J * I ^ n).add_mem (h₁ n) (h₂ n)
        zero_mem' := fun n ↦ by
          change (0 : Polynomial R).coeff n ∈ J * I ^ n
          simp
        smul_mem' := fun c {q} hq n ↦ by
          change (c.1 * q.1).coeff n ∈ J * I ^ n
          rw [Polynomial.coeff_mul]
          refine Submodule.sum_mem _ fun k hk ↦ ?_
          have hsum : k.1 + k.2 = n := Finset.mem_antidiagonal.mp hk
          have hc : c.1.coeff k.1 ∈ I ^ k.1 := c.2 k.1
          have hqk : q.1.coeff k.2 ∈ J * I ^ k.2 := hq k.2
          have hmul : c.1.coeff k.1 * q.1.coeff k.2 ∈ I ^ k.1 * (J * I ^ k.2) :=
            Ideal.mul_mem_mul hc hqk
          have heq : I ^ k.1 * (J * I ^ k.2) = J * I ^ n := by
            rw [← mul_assoc, mul_comm (I ^ k.1) J, mul_assoc, ← pow_add, hsum]
          rwa [heq] at hmul }
    have hle : J.map (algebraMap R (reesSubalgebra I)) ≤ K_ideal := by
      refine Ideal.map_le_iff_le_comap.mpr fun j hj n ↦ ?_
      change (Polynomial.C j).coeff n ∈ J * I ^ n
      rw [Polynomial.coeff_C]
      split_ifs with h0
      · subst h0; simpa using hj
      · exact (J * I ^ n).zero_mem
    exact hle hp
  · intro hp
    have hsum : p = ∑ n ∈ p.1.support,
        (⟨Polynomial.monomial n (p.1.coeff n), monomial_mem_reesSubalgebra (p.2 n)⟩ :
          reesSubalgebra I) := by
      apply Subtype.ext
      change p.1 = (reesSubalgebra I).val _
      rw [map_sum]
      simpa only [Subalgebra.coe_val] using Polynomial.as_sum_support p.1
    rw [hsum]
    refine Submodule.sum_mem _ fun n _ ↦ ?_
    have hstep : ∀ (x : R) (hx : x ∈ J * I ^ n),
        (⟨Polynomial.monomial n x, monomial_mem_reesSubalgebra (Ideal.mul_le_right hx)⟩ :
          reesSubalgebra I) ∈ J.map (algebraMap R (reesSubalgebra I)) := by
      intro x hx
      induction hx using Submodule.mul_induction_on' with
      | mem_mul_mem j hj x hx =>
        have heq :
            (⟨Polynomial.monomial n (j * x),
              monomial_mem_reesSubalgebra (Ideal.mul_le_right (Ideal.mul_mem_mul hj hx))⟩ :
              reesSubalgebra I) =
            algebraMap R (reesSubalgebra I) j *
              ⟨Polynomial.monomial n x, monomial_mem_reesSubalgebra hx⟩ := by
          apply Subtype.ext
          change Polynomial.monomial n (j * x) = Polynomial.C j * Polynomial.monomial n x
          rw [Polynomial.C_mul_monomial]
        rw [heq]
        exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hj)
      | add y₁ hy₁ y₂ hy₂ ih₁ ih₂ =>
        have hadd :
            (⟨Polynomial.monomial n (y₁ + y₂),
              monomial_mem_reesSubalgebra
                (Ideal.mul_le_right ((J * I ^ n).add_mem hy₁ hy₂))⟩ :
              reesSubalgebra I) =
            ⟨Polynomial.monomial n y₁,
              monomial_mem_reesSubalgebra (Ideal.mul_le_right hy₁)⟩ +
            ⟨Polynomial.monomial n y₂,
              monomial_mem_reesSubalgebra (Ideal.mul_le_right hy₂)⟩ := by
          apply Subtype.ext
          exact map_add (Polynomial.monomial n) y₁ y₂
        rw [hadd]
        exact Ideal.add_mem _ ih₁ ih₂
    exact hstep (p.1.coeff n) (hp n)

/-- On a single nonempty basic open of `Spec A`, all subquotients `I^n / (J * I^n)` (`n : ℕ`) are
simultaneously flat over `A_t` as retracts of `ℛ ⧸ (J · ℛ)`. -/
private lemma exists_basicOpen_flat_subquot_pow {A R : Type u} [CommRing A] [IsDomain A]
    [IsNoetherianRing A] [CommRing R] [Algebra A R] [Algebra.FiniteType A R] (I J : Ideal R) :
    ∃ a : A, a ≠ 0 ∧ ∀ (n : ℕ) (t : PrimeSpectrum A), t ∈ PrimeSpectrum.basicOpen a →
      Module.Flat (Localization.AtPrime t.asIdeal)
        (Localization.AtPrime t.asIdeal ⊗[A]
          (Submodule.map (J * I ^ n).mkQ (I ^ n))) := by
  let ℛ := reesSubalgebra I
  have _ : Algebra.FiniteType A ℛ := finiteType_reesSubalgebra I
  let J_ℛ : Ideal ℛ := J.map (algebraMap R ℛ)
  let Q_ℛ := ℛ ⧸ J_ℛ
  have _ : Module.Finite ℛ Q_ℛ :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ ℛ J_ℛ).toLinearMap
      Ideal.Quotient.mk_surjective
  have hbot : (⊥ : Ideal A) ∈ minimalPrimes A :=
    ⟨⟨Ideal.isPrime_bot, le_rfl⟩, fun _ _ _ ↦ bot_le⟩
  have hnhds := Module.freeLocus_mem_nhds_of_mem_minimalPrimes (A := A) (B := ℛ) Q_ℛ hbot
  rw [PrimeSpectrum.isTopologicalBasis_basic_opens.mem_nhds_iff] at hnhds
  obtain ⟨_, ⟨a, rfl⟩, ha_bot, ha_sub⟩ := hnhds
  have ha_ne : a ≠ 0 := by
    have h1 : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum A) ∈ PrimeSpectrum.basicOpen a :=
      ha_bot
    rw [PrimeSpectrum.mem_basicOpen] at h1
    exact fun h0 ↦ h1 (h0 ▸ Submodule.zero_mem _)
  refine ⟨a, ha_ne, fun n t hta ↦ ?_⟩
  let A_t := Localization.AtPrime t.asIdeal
  have _ : Module.Free A_t (A_t ⊗[A] Q_ℛ) :=
    (Module.mem_freeLocus_iff_tensor t A_t).mp (ha_sub hta)
  have _ : Module.Flat A_t (A_t ⊗[A] Q_ℛ) := Module.Flat.of_free
  let N : Submodule R (R ⧸ (J * I ^ n)) := Submodule.map (J * I ^ n).mkQ (I ^ n)
  let g_n : ℛ →ₗ[A] N :=
    { toFun := fun p ↦ ⟨(J * I ^ n).mkQ (p.1.coeff n), Submodule.mem_map_of_mem (p.2 n)⟩
      map_add' := fun p q ↦ by
        apply Subtype.ext
        change (J * I ^ n).mkQ ((p.1 + q.1).coeff n) =
          (J * I ^ n).mkQ (p.1.coeff n) + (J * I ^ n).mkQ (q.1.coeff n)
        rw [Polynomial.coeff_add, map_add]
      map_smul' := fun c p ↦ by
        apply Subtype.ext
        change (J * I ^ n).mkQ ((c • p.1).coeff n) = c • (J * I ^ n).mkQ (p.1.coeff n)
        rw [Algebra.smul_def]
        change (J * I ^ n).mkQ ((Polynomial.C (algebraMap A R c) * p.1).coeff n) = _
        rw [Polynomial.coeff_C_mul, ← Algebra.smul_def]
        exact ((J * I ^ n).mkQ.restrictScalars A).map_smul c (p.1.coeff n) }
  have hg_ker : J_ℛ.restrictScalars A ≤ LinearMap.ker g_n := by
    intro p hp
    rw [LinearMap.mem_ker]
    apply Subtype.ext
    change Ideal.Quotient.mk (J * I ^ n) (p.1.coeff n) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact (mem_map_reesSubalgebra_iff I J p).mp hp n
  let π_n : Q_ℛ →ₗ[A] N := Submodule.liftQ (J_ℛ.restrictScalars A) g_n hg_ker
  let f_n : (I ^ n : Submodule R R) →ₗ[A] Q_ℛ :=
    { toFun := fun x ↦
        Ideal.Quotient.mk J_ℛ ⟨Polynomial.monomial n x.1, monomial_mem_reesSubalgebra x.2⟩
      map_add' := fun x y ↦ by
        change Ideal.Quotient.mk J_ℛ ⟨Polynomial.monomial n (x.1 + y.1), _⟩ =
          Ideal.Quotient.mk J_ℛ ⟨Polynomial.monomial n x.1, _⟩ +
          Ideal.Quotient.mk J_ℛ ⟨Polynomial.monomial n y.1, _⟩
        rw [← map_add]
        congr 1; apply Subtype.ext; exact map_add (Polynomial.monomial n) x.1 y.1
      map_smul' := fun c x ↦ by
        change Ideal.Quotient.mk J_ℛ ⟨Polynomial.monomial n (c • x.1), _⟩ =
          c • Ideal.Quotient.mk J_ℛ ⟨Polynomial.monomial n x.1, _⟩
        change _ = Ideal.Quotient.mk J_ℛ (c • ⟨Polynomial.monomial n x.1, _⟩)
        congr 1; apply Subtype.ext
        change Polynomial.monomial n (c • x.1) = c • Polynomial.monomial n x.1
        rw [Algebra.smul_def, Algebra.smul_def]
        change Polynomial.monomial n (algebraMap A R c * x.1) =
          Polynomial.C (algebraMap A R c) * Polynomial.monomial n x.1
        rw [Polynomial.C_mul_monomial] }
  let q_n : (I ^ n : Submodule R R) →ₗ[A] N :=
    { toFun := fun x ↦ ⟨(J * I ^ n).mkQ x.1, Submodule.mem_map_of_mem x.2⟩
      map_add' := fun x y ↦ by apply Subtype.ext; exact map_add _ _ _
      map_smul' := fun c x ↦ by
        apply Subtype.ext
        exact ((J * I ^ n).mkQ.restrictScalars A).map_smul c x.1 }
  have hq_surj : Function.Surjective q_n := by
    rintro ⟨y, hy⟩
    rw [Submodule.mem_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨⟨x, hx⟩, rfl⟩
  let e_n : ((I ^ n : Submodule R R) ⧸ LinearMap.ker q_n) ≃ₗ[A] N :=
    LinearEquiv.ofBijective (Submodule.liftQ (LinearMap.ker q_n) q_n le_rfl)
      ⟨LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl), by
        intro z
        obtain ⟨x, rfl⟩ := hq_surj z
        exact ⟨Submodule.Quotient.mk x, rfl⟩⟩
  have hf_ker : LinearMap.ker q_n ≤ LinearMap.ker f_n := by
    intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    have hmem : x.1 ∈ J * I ^ n := by
      have h0 := congrArg Subtype.val hx
      exact Ideal.Quotient.eq_zero_iff_mem.mp h0
    change Ideal.Quotient.mk J_ℛ ⟨Polynomial.monomial n x.1, _⟩ = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, mem_map_reesSubalgebra_iff]
    intro k
    change (Polynomial.monomial n x.1).coeff k ∈ J * I ^ k
    by_cases hkn : n = k
    · subst hkn; simp [hmem]
    · simp [Polynomial.coeff_monomial, hkn]
  let ι_n : N →ₗ[A] Q_ℛ :=
    (Submodule.liftQ (LinearMap.ker q_n) f_n hf_ker).comp e_n.symm.toLinearMap
  have hretract : π_n.comp ι_n = LinearMap.id := by
    apply LinearMap.ext
    intro z
    obtain ⟨x, rfl⟩ := hq_surj z
    have hsymm : e_n.symm (q_n x) = Submodule.Quotient.mk x :=
      e_n.injective (by rw [e_n.apply_symm_apply]; rfl)
    change π_n ((Submodule.liftQ (LinearMap.ker q_n) f_n hf_ker) (e_n.symm (q_n x))) = q_n x
    rw [hsymm]
    change g_n ⟨Polynomial.monomial n x.1, monomial_mem_reesSubalgebra x.2⟩ = q_n x
    apply Subtype.ext
    change (J * I ^ n).mkQ ((Polynomial.monomial n x.1).coeff n) = (J * I ^ n).mkQ x.1
    rw [Polynomial.coeff_monomial_same]
  have hretract_t : (π_n.baseChange A_t).comp (ι_n.baseChange A_t) = LinearMap.id := by
    rw [← LinearMap.baseChange_comp, hretract, LinearMap.baseChange_id]
  exact flat_of_retract (ι_n.baseChange A_t) (π_n.baseChange A_t) hretract_t

/-- On a single nonempty basic open of `Spec A`, all quotients `R ⧸ (I ^ n * L)` (`n : ℕ`) are
uniformly flat over `A_t`. -/
theorem exists_basicOpen_flat_quot_pow_mul {A R : Type u} [CommRing A] [IsDomain A]
    [IsNoetherianRing A] [CommRing R] [Algebra A R] [Algebra.FiniteType A R] (I L : Ideal R) :
    ∃ a : A, a ≠ 0 ∧ ∀ (n : ℕ) (t : PrimeSpectrum A), t ∈ PrimeSpectrum.basicOpen a →
      Module.Flat (Localization.AtPrime t.asIdeal)
        (Localization.AtPrime t.asIdeal ⊗[A] (R ⧸ (I ^ n * L))) := by
  obtain ⟨a₁, ha₁_ne, ha₁⟩ := exists_basicOpen_flat_subquot_pow (A := A) I I
  obtain ⟨a₂, ha₂_ne, ha₂⟩ := exists_basicOpen_flat_subquot_pow (A := A) I L
  refine ⟨a₁ * a₂, mul_ne_zero ha₁_ne ha₂_ne, fun n t hta ↦ ?_⟩
  rw [PrimeSpectrum.basicOpen_mul] at hta
  let A_t := Localization.AtPrime t.asIdeal
  have _ : Module.Flat A A_t := IsLocalization.flat A_t t.asIdeal.primeCompl
  have hpow_flat : ∀ k : ℕ, Module.Flat A_t (A_t ⊗[A] (R ⧸ I ^ k)) := by
    intro k
    induction k with
    | zero =>
      have _ : Subsingleton (R ⧸ I ^ 0) :=
        Submodule.Quotient.subsingleton_iff.mpr (by rw [pow_zero, Ideal.one_eq_top])
      have _ : Subsingleton (A_t ⊗[A] (R ⧸ I ^ 0)) := inferInstance
      exact Module.Flat.of_free
    | succ k ih =>
      have hle : I ^ (k + 1) ≤ I ^ k := by
        rw [pow_succ']
        exact Ideal.mul_le_right
      have hsub_flat : Module.Flat A_t (A_t ⊗[A] (Submodule.map (I ^ (k + 1)).mkQ (I ^ k))) := by
        rw [pow_succ']
        exact ha₁ k t hta.1
      exact flat_baseChange_middle_of_le hle hsub_flat ih
  have hmul_comm : L * I ^ n = I ^ n * L := mul_comm L (I ^ n)
  have hsubL : Module.Flat A_t (A_t ⊗[A] (Submodule.map (I ^ n * L).mkQ (I ^ n))) := by
    have h := ha₂ n t hta.2
    rw [hmul_comm] at h
    exact h
  exact flat_baseChange_middle_of_le (Ideal.mul_le_left (I := I ^ n) (J := L)) hsubL (hpow_flat n)

end ReesFlatness

/-! ### 2. Saturation Transfer for Flat Quotients -/

section SaturationTransfer

/-- If `L ≤ K_id` are ideals of `R` with the same extension to `K ⊗[A] R` (`K = Frac A`) and
`A_t ⊗[A] (R ⧸ L)` is flat over `A_t`, then `A_t ⊗[A] (R ⧸ K_id)` is isomorphic to
`A_t ⊗[A] (R ⧸ L)` and hence flat over `A_t`. -/
theorem flat_baseChange_quot_of_le_of_map_eq_fractionRing {A K R : Type u}
    [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
    [CommRing R] [Algebra A R]
    {L K_id : Ideal R} (hLK : L ≤ K_id)
    (hmap : L.map (Algebra.TensorProduct.includeRight (R := A) (A := K) (B := R)).toRingHom =
      K_id.map (Algebra.TensorProduct.includeRight (R := A) (A := K) (B := R)).toRingHom)
    (t : PrimeSpectrum A)
    (hflat : Module.Flat (Localization.AtPrime t.asIdeal)
      (Localization.AtPrime t.asIdeal ⊗[A] (R ⧸ L))) :
    Module.Flat (Localization.AtPrime t.asIdeal)
      (Localization.AtPrime t.asIdeal ⊗[A] (R ⧸ K_id)) := by
  let A_t := Localization.AtPrime t.asIdeal
  have _ : Module.Flat A A_t := IsLocalization.flat A_t t.asIdeal.primeCompl
  have hsub_nzd : t.asIdeal.primeCompl ≤ nonZeroDivisors A := fun x hx ↦
    mem_nonZeroDivisors_iff_ne_zero.mpr fun h0 ↦ hx (h0 ▸ t.asIdeal.zero_mem)
  have _ : IsDomain A_t :=
    IsLocalization.isDomain_of_le_nonZeroDivisors A_t hsub_nzd
  have hAt_inj : Function.Injective (algebraMap A A_t) :=
    IsLocalization.injective A_t hsub_nzd
  let incK : R →+* K ⊗[A] R :=
    (Algebra.TensorProduct.includeRight (R := A) (A := K) (B := R)).toRingHom
  let π : (R ⧸ L) →ₗ[A] (R ⧸ K_id) := (Submodule.factor hLK).restrictScalars A
  let N : Submodule R (R ⧸ L) := Submodule.map L.mkQ K_id
  let ι : N →ₗ[A] (R ⧸ L) := N.subtype.restrictScalars A
  have hex : Function.Exact ι π := by
    intro x
    change Submodule.factor hLK x = 0 ↔ x ∈ Set.range ι
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mk K_id r = 0 ↔ _
    rw [Ideal.Quotient.eq_zero_iff_mem]
    constructor
    · intro hr; exact ⟨⟨L.mkQ r, Submodule.mem_map_of_mem hr⟩, rfl⟩
    · rintro ⟨⟨_, hr⟩, heq⟩
      rw [Submodule.mem_map] at hr
      obtain ⟨r', hr', hr'eq⟩ := hr
      have hdiff : r - r' ∈ L := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub]
        have h1 : Ideal.Quotient.mk L r' = Ideal.Quotient.mk L r := hr'eq.trans heq
        rw [h1, sub_self]
      have : r = (r - r') + r' := by abel
      rw [this]
      exact K_id.add_mem (hLK hdiff) hr'
  have hex_t : Function.Exact (ι.baseChange A_t) (π.baseChange A_t) :=
    Module.Flat.lTensor_exact A_t hex
  have hπt_surj : Function.Surjective (π.baseChange A_t) :=
    LinearMap.lTensor_surjective A_t (Submodule.factor_surjective hLK)
  have hιt_zero : ∀ z : A_t ⊗[A] N, (ι.baseChange A_t) z = 0 := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul c n =>
      rcases n with ⟨q, hq⟩
      rw [Submodule.mem_map] at hq
      obtain ⟨r, hrK, rfl⟩ := hq
      have hrL : incK r ∈ L.map incK := hmap ▸ Ideal.mem_map_of_mem incK hrK
      let ψ : (K ⊗[A] R) →+* (K ⊗[A] (R ⧸ L)) :=
        (Algebra.TensorProduct.map (AlgHom.id A K) (Ideal.Quotient.mkₐ A L)).toRingHom
      have hker_le : L.map incK ≤ RingHom.ker ψ := by
        refine Ideal.map_le_iff_le_comap.mpr fun x hx ↦ ?_
        rw [Ideal.mem_comap, RingHom.mem_ker]
        change (Algebra.TensorProduct.map (AlgHom.id A K) (Ideal.Quotient.mkₐ A L))
          ((1 : K) ⊗ₜ[A] x) = 0
        rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Ideal.Quotient.mkₐ_eq_mk,
          Ideal.Quotient.eq_zero_iff_mem.mpr hx, TensorProduct.tmul_zero]
      have hK_zero : (1 : K) ⊗ₜ[A] (L.mkQ r) = 0 := by
        have h0 := RingHom.mem_ker.mp (hker_le hrL)
        change (Algebra.TensorProduct.map (AlgHom.id A K) (Ideal.Quotient.mkₐ A L))
          ((1 : K) ⊗ₜ[A] r) = 0 at h0
        rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Ideal.Quotient.mkₐ_eq_mk] at h0
        exact h0
      have hloc : LocalizedModule.mk (L.mkQ r) (1 : nonZeroDivisors A) = 0 := by
        let eL := LocalizedModule.equivTensorProduct (nonZeroDivisors A) (R ⧸ L)
        let eK := IsLocalization.algEquiv (nonZeroDivisors A)
          (Localization (nonZeroDivisors A)) K
        let eT : Localization (nonZeroDivisors A) ⊗[A] (R ⧸ L) ≃ₗ[A] K ⊗[A] (R ⧸ L) :=
          TensorProduct.congr (eK.toLinearEquiv.restrictScalars A) (LinearEquiv.refl A (R ⧸ L))
        apply eL.injective
        apply eT.injective
        rw [LinearEquiv.map_zero, LinearEquiv.map_zero]
        have h1 : eL (LocalizedModule.mk (L.mkQ r) (1 : nonZeroDivisors A)) =
            (1 : Localization (nonZeroDivisors A)) ⊗ₜ[A] (L.mkQ r) := by
          rw [LocalizedModule.equivTensorProduct_apply_mk]
          congr 1
          exact (Localization.mk_one_eq_algebraMap 1).trans (map_one _)
        rw [h1]
        change eK 1 ⊗ₜ[A] (L.mkQ r) = 0
        rw [map_one]
        exact hK_zero
      rw [← LocalizedModule.zero_mk 1, LocalizedModule.mk_eq] at hloc
      obtain ⟨u, hu⟩ := hloc
      have hu_ne : u.1 ≠ 0 := nonZeroDivisors.ne_zero u.2
      have hu_kill : u.1 • L.mkQ r = 0 := by
        change u.1 • (1 : nonZeroDivisors A).1 • L.mkQ r =
          u.1 • (1 : nonZeroDivisors A).1 • 0 at hu
        rw [Submonoid.coe_one, one_smul, one_smul, smul_zero] at hu
        exact hu
      have huAt_ne : algebraMap A A_t u.1 ≠ 0 := fun hz ↦
        hu_ne (hAt_inj (hz.trans (map_zero _).symm))
      let M_t := A_t ⊗[A] (R ⧸ L)
      have hsmul_zero : (algebraMap A A_t u.1) • (c ⊗ₜ[A] L.mkQ r : M_t) = 0 := by
        have h1 : (algebraMap A A_t u.1) • (c ⊗ₜ[A] L.mkQ r : M_t) =
            (u.1 • c) ⊗ₜ[A] L.mkQ r := by
          rw [TensorProduct.smul_tmul', smul_eq_mul, Algebra.smul_def]
        rw [h1, TensorProduct.smul_tmul, hu_kill, TensorProduct.tmul_zero]
      have hmul_inj : Function.Injective (LinearMap.mulLeft A_t (algebraMap A A_t u.1)) :=
        fun x y hxy ↦ mul_left_cancel₀ huAt_ne hxy
      have hrt_inj : Function.Injective
          ((LinearMap.mulLeft A_t (algebraMap A A_t u.1)).rTensor M_t) :=
        Module.Flat.rTensor_preserves_injective_linearMap _ hmul_inj
      have hsmul_inj : Function.Injective (fun m : M_t ↦ (algebraMap A A_t u.1) • m) := by
        intro m₁ m₂ hm
        have h1 : (TensorProduct.lid A_t M_t).symm ((algebraMap A A_t u.1) • m₁) =
            ((LinearMap.mulLeft A_t (algebraMap A A_t u.1)).rTensor M_t)
              ((TensorProduct.lid A_t M_t).symm m₁) := by
          rw [TensorProduct.lid_symm_apply, TensorProduct.lid_symm_apply, LinearMap.rTensor_tmul,
            LinearMap.mulLeft_apply, mul_one, ← TensorProduct.smul_tmul, smul_eq_mul, mul_one]
        have h2 : (TensorProduct.lid A_t M_t).symm ((algebraMap A A_t u.1) • m₂) =
            ((LinearMap.mulLeft A_t (algebraMap A A_t u.1)).rTensor M_t)
              ((TensorProduct.lid A_t M_t).symm m₂) := by
          rw [TensorProduct.lid_symm_apply, TensorProduct.lid_symm_apply, LinearMap.rTensor_tmul,
            LinearMap.mulLeft_apply, mul_one, ← TensorProduct.smul_tmul, smul_eq_mul, mul_one]
        dsimp only at hm
        have h3 : (TensorProduct.lid A_t M_t).symm m₁ = (TensorProduct.lid A_t M_t).symm m₂ :=
          hrt_inj (by rw [← h1, ← h2, hm])
        exact (TensorProduct.lid A_t M_t).symm.injective h3
      exact hsmul_inj (by dsimp only; rw [smul_zero]; exact hsmul_zero)
    | add z₁ z₂ hz₁ hz₂ => rw [map_add, hz₁, hz₂, add_zero]
  have hπt_inj : Function.Injective (π.baseChange A_t) := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker] at hx
    obtain ⟨z, rfl⟩ := (hex_t x).mp hx
    rw [hιt_zero z, Submodule.mem_bot]
  exact Module.Flat.of_linearEquiv
    (LinearEquiv.ofBijective (π.baseChange A_t) ⟨hπt_inj, hπt_surj⟩).symm

end SaturationTransfer

/-! ### 3. Fixed-Support Nakayama Nonvanishing -/

section NakayamaSupport

/-- If a finite `R`-module `N` has an element `n₀` whose annihilator lies in a prime ideal
`𝔭 : Ideal R`, and `κ ⊗[A] (R ⧸ 𝔭)` is nontrivial for a field `κ` over `A`, then
`κ ⊗[A] N` is nontrivial. -/
theorem nontrivial_tensor_of_annihilator_le_prime {A R κ N : Type u}
    [CommRing A] [CommRing R] [Algebra A R] [Field κ] [Algebra A κ]
    [AddCommGroup N] [Module R N] [Module A N] [IsScalarTower A R N] [Module.Finite R N]
    {𝔭 : Ideal R} (n₀ : N) (hann : ∀ u : R, u • n₀ = 0 → u ∈ 𝔭)
    (hκp : Nontrivial (κ ⊗[A] (R ⧸ 𝔭))) :
    Nontrivial (κ ⊗[A] N) := by
  classical
  obtain ⟨𝔪, h𝔪⟩ := Ideal.exists_maximal (κ ⊗[A] (R ⧸ 𝔭))
  let F := (κ ⊗[A] (R ⧸ 𝔭)) ⧸ 𝔪
  let _ : Field F := Ideal.Quotient.field 𝔪
  let φ_κ : κ →+* F :=
    (Ideal.Quotient.mk 𝔪).comp
      (Algebra.TensorProduct.includeLeft (R := A) (S := A) (A := κ) (B := R ⧸ 𝔭)).toRingHom
  let φ_R : R →+* F :=
    ((Ideal.Quotient.mk 𝔪).comp
      (Algebra.TensorProduct.includeRight (R := A) (A := κ) (B := R ⧸ 𝔭)).toRingHom).comp
      (Ideal.Quotient.mk 𝔭)
  have hcompat : φ_κ.comp (algebraMap A κ) = φ_R.comp (algebraMap A R) := by
    ext a
    simp only [RingHom.comp_apply, φ_κ, φ_R]
    congr 1
    change (algebraMap A κ a) ⊗ₜ[A] (1 : R ⧸ 𝔭) =
      (1 : κ) ⊗ₜ[A] Ideal.Quotient.mk 𝔭 (algebraMap A R a)
    rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
    congr 1
    rw [← Algebra.algebraMap_eq_smul_one]
    rfl
  let Q : Ideal R := RingHom.ker φ_R
  have _ : Q.IsPrime := RingHom.ker_isPrime φ_R
  have h𝔭Q : 𝔭 ≤ Q := by
    intro r hr
    rw [RingHom.mem_ker]
    change Ideal.Quotient.mk 𝔪 ((1 : κ) ⊗ₜ[A] Ideal.Quotient.mk 𝔭 r) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hr, TensorProduct.tmul_zero, map_zero]
  let R_Q := Localization.AtPrime Q
  let N_Q := R_Q ⊗[R] N
  have _ : Module.Finite R_Q N_Q := inferInstance
  have hNQ_nt : Nontrivial N_Q := by
    refine ⟨⟨(1 : R_Q) ⊗ₜ[R] n₀, 0, fun h0 ↦ ?_⟩⟩
    have hloc : LocalizedModule.mk n₀ (1 : Q.primeCompl) = 0 := by
      let eL := LocalizedModule.equivTensorProduct Q.primeCompl N
      apply eL.injective
      rw [LinearEquiv.map_zero, LocalizedModule.equivTensorProduct_apply_mk]
      have h1 : Localization.mk (1 : R) (1 : Q.primeCompl) = (1 : R_Q) :=
        (Localization.mk_one_eq_algebraMap 1).trans (map_one _)
      change Localization.mk (1 : R) (1 : Q.primeCompl) ⊗ₜ[R] n₀ = 0
      rw [h1]
      exact h0
    rw [← LocalizedModule.zero_mk 1, LocalizedModule.mk_eq] at hloc
    obtain ⟨u, hu⟩ := hloc
    have hu_kill : u.1 • n₀ = 0 := by
      change u.1 • (1 : Q.primeCompl).1 • n₀ = u.1 • (1 : Q.primeCompl).1 • 0 at hu
      rw [Submonoid.coe_one, one_smul, one_smul, smul_zero] at hu
      exact hu
    exact u.2 (h𝔭Q (hann u.1 hu_kill))
  let m_Q := IsLocalRing.maximalIdeal R_Q
  have hm_ne_top : m_Q • (⊤ : Submodule R_Q N_Q) ≠ ⊤ := by
    intro htop
    have hbot : (⊤ : Submodule R_Q N_Q) = ⊥ :=
      Submodule.eq_bot_of_le_smul_of_le_jacobson m_Q (⊤ : Submodule R_Q N_Q)
        (Module.Finite.fg_top) htop.symm.le
        (by rw [← Ideal.jacobson_bot, IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top])
    obtain ⟨x, y, hxy⟩ := hNQ_nt
    have hx : x = 0 := (Submodule.mem_bot R_Q).mp (hbot ▸ Submodule.mem_top)
    have hy : y = 0 := (Submodule.mem_bot R_Q).mp (hbot ▸ Submodule.mem_top)
    exact hxy (hx.trans hy.symm)
  let κ_Q := R_Q ⧸ m_Q
  let _ : Field κ_Q := Ideal.Quotient.field m_Q
  have hκQ_nt : Nontrivial (κ_Q ⊗[R_Q] N_Q) := by
    let e := TensorProduct.quotTensorEquivQuotSMul N_Q m_Q
    have hquot_nt : Nontrivial (N_Q ⧸ (m_Q • (⊤ : Submodule R_Q N_Q))) :=
      Submodule.Quotient.nontrivial_iff.mpr hm_ne_top
    exact e.symm.injective.nontrivial
  let _ : Algebra R F := φ_R.toAlgebra
  have hunitQ : ∀ y : Q.primeCompl, IsUnit (φ_R y) := fun y ↦
    isUnit_iff_ne_zero.mpr fun h0 ↦ y.2 (RingHom.mem_ker.mpr h0)
  let φ_RQ : R_Q →+* F := IsLocalization.lift (M := Q.primeCompl) hunitQ
  let _ : Algebra R_Q F := φ_RQ.toAlgebra
  have _ : IsScalarTower R R_Q F :=
    IsScalarTower.of_algebraMap_eq fun r ↦ (IsLocalization.lift_eq hunitQ r).symm
  have hmQ_le_ker : m_Q ≤ RingHom.ker φ_RQ := by
    change IsLocalRing.maximalIdeal R_Q ≤ RingHom.ker φ_RQ
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal Q R_Q]
    refine Ideal.map_le_iff_le_comap.mpr fun r hr ↦ ?_
    rw [Ideal.mem_comap, RingHom.mem_ker, IsLocalization.lift_eq]
    exact RingHom.mem_ker.mp hr
  let φ_κQ : κ_Q →+* F :=
    Ideal.Quotient.lift m_Q φ_RQ fun x hx ↦ RingHom.mem_ker.mp (hmQ_le_ker hx)
  let _ : Algebra κ_Q F := φ_κQ.toAlgebra
  have _ : IsScalarTower R_Q κ_Q F :=
    IsScalarTower.of_algebraMap_eq fun x ↦ rfl
  have hFN_nt : Nontrivial (F ⊗[R] N) := by
    let b := Module.Free.chooseBasis κ_Q (κ_Q ⊗[R_Q] N_Q)
    obtain ⟨i₀⟩ := b.index_nonempty
    let bF := b.baseChange F
    have hF_nt : Nontrivial (F ⊗[κ_Q] (κ_Q ⊗[R_Q] N_Q)) := by
      refine ⟨⟨bF i₀, 0, fun h0 ↦ ?_⟩⟩
      have h1 : bF.repr (bF i₀) i₀ = (1 : F) := by simp
      rw [h0, LinearEquiv.map_zero, Finsupp.zero_apply] at h1
      exact one_ne_zero h1.symm
    let e1 := TensorProduct.AlgebraTensorModule.cancelBaseChange R_Q κ_Q F F N_Q
    let e2 := TensorProduct.AlgebraTensorModule.cancelBaseChange R R_Q F F N
    have _ : Nontrivial (F ⊗[R_Q] N_Q) := e1.injective.nontrivial
    exact e2.injective.nontrivial
  by_contra hnot
  rw [not_nontrivial_iff_subsingleton] at hnot
  have hF_zero : ∀ z : F ⊗[R] N, z = 0 := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul c n =>
      let B_c : κ →ₗ[A] N →ₗ[A] (F ⊗[R] N) :=
        { toFun := fun k ↦
            { toFun := fun m ↦ (c * φ_κ k) ⊗ₜ[R] m
              map_add' := fun m₁ m₂ ↦ TensorProduct.tmul_add _ _ _
              map_smul' := fun a m ↦ by
                change (c * φ_κ k) ⊗ₜ[R] (a • m) = a • ((c * φ_κ k) ⊗ₜ[R] m)
                rw [← algebraMap_smul R a m, ← TensorProduct.smul_tmul,
                  TensorProduct.smul_tmul']
                congr 1
                rw [Algebra.smul_def, Algebra.smul_def]
                change φ_R (algebraMap A R a) * (c * φ_κ k) =
                  φ_κ (algebraMap A κ a) * (c * φ_κ k)
                have ha := congrArg (fun f : A →+* F ↦ f a) hcompat
                change φ_κ (algebraMap A κ a) = φ_R (algebraMap A R a) at ha
                rw [ha] }
          map_add' := fun k₁ k₂ ↦ by
            ext m
            change (c * φ_κ (k₁ + k₂)) ⊗ₜ[R] m =
              (c * φ_κ k₁) ⊗ₜ[R] m + (c * φ_κ k₂) ⊗ₜ[R] m
            rw [map_add, mul_add, TensorProduct.add_tmul]
          map_smul' := fun a k ↦ by
            ext m
            change (c * φ_κ (a • k)) ⊗ₜ[R] m = a • ((c * φ_κ k) ⊗ₜ[R] m)
            rw [Algebra.smul_def, map_mul, ← mul_assoc, mul_comm c (φ_κ (algebraMap A κ a)),
              mul_assoc, TensorProduct.smul_tmul', Algebra.smul_def]
            rfl }
      have h0 : (1 : κ) ⊗ₜ[A] n = 0 := Subsingleton.elim _ _
      have hval := congrArg (TensorProduct.lift B_c) h0
      rw [TensorProduct.lift.tmul, map_zero] at hval
      change (c * φ_κ 1) ⊗ₜ[R] n = 0 at hval
      rwa [map_one, mul_one] at hval
    | add z₁ z₂ hz₁ hz₂ => rw [hz₁, hz₂, add_zero]
  obtain ⟨x, y, hxy⟩ := hFN_nt
  exact hxy ((hF_zero x).trans (hF_zero y).symm)

/-- A free `A_t`-module whose `K`-base change is nontrivial also has nontrivial `κ`-base change. -/
theorem nontrivial_residue_of_free_of_fractionRing {A K A_t κ M : Type u}
    [CommRing A] [Field K] [CommRing A_t] [Field κ] [AddCommGroup M]
    [Module A M] [Algebra A K] [Algebra A A_t] [Algebra A κ]
    [Algebra A_t K] [IsScalarTower A A_t K] [Algebra A_t κ] [IsScalarTower A A_t κ]
    (hKM : Nontrivial (K ⊗[A] M)) (hfree : Module.Free A_t (A_t ⊗[A] M)) :
    Nontrivial (κ ⊗[A] M) := by
  let eK := TensorProduct.AlgebraTensorModule.cancelBaseChange A A_t K K M
  have hAtM_nt : Nontrivial (A_t ⊗[A] M) := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    have _ : Subsingleton (K ⊗[A_t] (A_t ⊗[A] M)) := inferInstance
    exact not_subsingleton (K ⊗[A] M) (eK.symm.toEquiv.subsingleton)
  let b := Module.Free.chooseBasis A_t (A_t ⊗[A] M)
  obtain ⟨i₀⟩ := b.index_nonempty
  let bκ := b.baseChange κ
  have hκ_nt : Nontrivial (κ ⊗[A_t] (A_t ⊗[A] M)) := by
    refine ⟨⟨bκ i₀, 0, fun h0 ↦ ?_⟩⟩
    have h1 : bκ.repr (bκ i₀) i₀ = (1 : κ) := by simp
    rw [h0, LinearEquiv.map_zero, Finsupp.zero_apply] at h1
    exact one_ne_zero h1.symm
  let eκ := TensorProduct.AlgebraTensorModule.cancelBaseChange A A_t κ κ M
  exact eκ.injective.nontrivial

end NakayamaSupport

end PaperLib.AlgebraicGeometry.ResolutionOfSingularities
