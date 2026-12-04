/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.EuclideanDomain.MotzkinSet
public import TauCeti.NumberTheory.NumberField.QuadraticAlgebra

import Mathlib.SetTheory.Ordinal.Rank
import TauCeti.NumberTheory.ClassNumberOne.HeegnerNumbers
import TauCeti.NumberTheory.NumberField.Quadratic.Model
import TauCeti.NumberTheory.NumberField.Quadratic.Units

/-!
# Motzkin–Samuel Transfinite Derived Sets and Non-Euclidean PIDs

This module develops Motzkin's and Samuel's transfinite Euclidean theory on commutative rings
and integral domains, constructs the transfinite derived filtration $E_\alpha(R)$ indexed by
ordinals, establishes the minimal transfinite Euclidean norm and its equivalence with
`EuclideanDomain` structures compatible with the given ring operations, proves the universal
side-divisor obstruction to transfinite Euclideanity, bridges the finite stages of $E_\alpha(R)$
to canonical `EuclideanDomain.motzkinSet`, and separates PIDs from Euclidean domains via the
multiplicative Dedekind–Hasse norm on
$\mathcal{O}_{\mathbb{Q}(\sqrt{-19})} \cong \mathbb{Z}[(1 + \sqrt{-19})/2]$.

All proofs use only the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.RingTheory.PrincipalIdealDomain.IsTransfiniteEuclideanFunction`,
  `PaperLib.RingTheory.PrincipalIdealDomain.IsTransfiniteEuclidean`: ordinal-valued Euclidean
  algorithms and transfinite Euclidean commutative rings.
* `PaperLib.RingTheory.PrincipalIdealDomain.motzkinDerivedSet`: the Motzkin–Samuel transfinite
  derived filtration $E_\alpha(R) \subseteq R \setminus \{0\}$ defined by well-founded
  recursion on `Ordinal.{u}`.
* `PaperLib.RingTheory.PrincipalIdealDomain.motzkinMinimalOrd`: the pointwise minimal
  ordinal-valued transfinite Euclidean norm on $R$.
* `PaperLib.RingTheory.PrincipalIdealDomain.IsUniversalSideDivisor`: Motzkin's universal side
  divisors characterizing the first derived stage $E_1(R) \setminus E_0(R)$.

## Main results

* `PaperLib.RingTheory.PrincipalIdealDomain.mem_motzkinDerivedSet_of_mul_mem`: Samuel's
  divisor-closure lemma for transfinite derived sets in an integral domain.
* `PaperLib.RingTheory.PrincipalIdealDomain.motzkinDerivedTransfinite_euclidean_iff_exhaust`:
  characterization of transfinite Euclidean rings by exhaustion $\bigcup_\alpha E_\alpha(R) =
  R \setminus \{0\}$.
* `PaperLib.RingTheory.PrincipalIdealDomain.nonempty_euclideanDomain_iff_isTransfiniteEuclidean`:
  equivalence between transfinite Euclideanity and existence of a compatible `EuclideanDomain`
  structure on an integral domain.
* `PaperLib.RingTheory.PrincipalIdealDomain.motzkinDerivedSet_natCast_eq_motzkinSet_diff_zero`:
  agreement of finite stages of $E_\alpha(R)$ with `EuclideanDomain.motzkinSet`.
* `PaperLib.RingTheory.PrincipalIdealDomain.pidUniversalSideDivisor_implies_nonEuclidean`:
  collapse of the transfinite filtration in the absence of a universal side divisor and the
  resulting obstruction to Euclideanity on non-field integral domains.
* `PaperLib.RingTheory.PrincipalIdealDomain.motzkinSideDivisor_sqrtNeg19_notEuclidean`: proof
  that $\mathcal{O}_{\mathbb{Q}(\sqrt{-19})}$ is a PID admitting a multiplicative Dedekind–Hasse
  norm yet no universal side divisor, no transfinite Euclidean function, and no compatible
  `EuclideanDomain` structure.

## References

* [T. Motzkin, *The Euclidean algorithm*][MR32592] (1949), Bulletin of the American Mathematical
  Society 55, 1142–1146, doi:10.1090/s0002-9904-1949-09344-8, MR32592.
* P. Samuel, *About Euclidean rings* (1971), Journal of Algebra 19, 282–301,
  doi:10.1016/0021-8693(71)90110-4.
* [P. Samuel, *Théorie algébrique des nombres*][samuel1967] (1967), Hermann, Paris.
* [N. Jacobson, *Basic algebra. I*][jacobson1974] (1974), W. H. Freeman and Company.

## Tags

transfinite Euclidean ring, Motzkin derived set, universal side divisor, non-Euclidean PID,
Dedekind-Hasse norm
-/

public section

namespace PaperLib.RingTheory.PrincipalIdealDomain

universe u

section TransfiniteEuclideanFun

variable {R : Type u} [CommRing R]

/-- A function $\varphi : R \to \mathrm{Ordinal}$ is a *transfinite Euclidean function* on $R$ if
every $a \in R$ and nonzero $b \in R$ admit $q, r \in R$ with $a = q b + r$ and either $r = 0$
or $\varphi(r) < \varphi(b)$. -/
def IsTransfiniteEuclideanFunction (φ : R → Ordinal.{u}) : Prop :=
  ∀ a b : R, b ≠ 0 → ∃ q r : R, a = q * b + r ∧ (r = 0 ∨ φ r < φ b)

/-- Definitional equality for `IsTransfiniteEuclideanFunction`. -/
lemma isTransfiniteEuclideanFunction_def (φ : R → Ordinal.{u}) :
    IsTransfiniteEuclideanFunction φ =
      (∀ a b : R, b ≠ 0 → ∃ q r : R, a = q * b + r ∧ (r = 0 ∨ φ r < φ b)) := by
  unfold IsTransfiniteEuclideanFunction
  rfl

/-- Unfolding characterization of `IsTransfiniteEuclideanFunction`. -/
theorem isTransfiniteEuclideanFunction_iff {φ : R → Ordinal.{u}} :
    IsTransfiniteEuclideanFunction φ ↔
      ∀ a b : R, b ≠ 0 → ∃ q r : R, a = q * b + r ∧ (r = 0 ∨ φ r < φ b) :=
  Iff.rfl

/-- Division with remainder for a transfinite Euclidean function. -/
theorem IsTransfiniteEuclideanFunction.exists_div_mod {φ : R → Ordinal.{u}}
    (hφ : IsTransfiniteEuclideanFunction φ) (a : R) {b : R} (hb : b ≠ 0) :
    ∃ q r : R, a = q * b + r ∧ (r = 0 ∨ φ r < φ b) :=
  hφ a b hb

/-- Transport of a transfinite Euclidean function along a ring equivalence. -/
theorem IsTransfiniteEuclideanFunction.comp_ringEquiv {S : Type u} [CommRing S]
    {φ : R → Ordinal.{u}} (hφ : IsTransfiniteEuclideanFunction φ) (σ : S ≃+* R) :
    IsTransfiniteEuclideanFunction (fun x ↦ φ (σ x)) := by
  intro a b hb
  have hσb : σ b ≠ 0 := fun h ↦ hb (σ.injective (h.trans (map_zero σ).symm))
  obtain ⟨q, r, hqr, hr⟩ := hφ (σ a) (σ b) hσb
  refine ⟨σ.symm q, σ.symm r, ?_, ?_⟩
  · apply σ.injective
    simp only [map_add, map_mul, RingEquiv.apply_symm_apply]
    exact hqr
  · rcases hr with rfl | hlt
    · exact Or.inl (map_zero σ.symm)
    · exact Or.inr (by simpa [RingEquiv.apply_symm_apply] using hlt)

/-- A function composed with a ring equivalence is transfinite Euclidean if and only if the
original function is. -/
theorem isTransfiniteEuclideanFunction_comp_ringEquiv_iff {S : Type u} [CommRing S]
    (σ : S ≃+* R) {φ : R → Ordinal.{u}} :
    IsTransfiniteEuclideanFunction (fun x ↦ φ (σ x)) ↔ IsTransfiniteEuclideanFunction φ := by
  constructor
  · intro h
    simpa [RingEquiv.apply_symm_apply] using h.comp_ringEquiv σ.symm
  · intro h
    exact h.comp_ringEquiv σ

/-- Post-composition with a strictly monotone map on ordinals preserves transfinite Euclidean
functions. -/
theorem IsTransfiniteEuclideanFunction.strictMono_comp {φ : R → Ordinal.{u}}
    (hφ : IsTransfiniteEuclideanFunction φ) {g : Ordinal.{u} → Ordinal.{u}}
    (hg : StrictMono g) : IsTransfiniteEuclideanFunction (g ∘ φ) := by
  intro a b hb
  obtain ⟨q, r, hqr, hr⟩ := hφ a b hb
  refine ⟨q, r, hqr, ?_⟩
  rcases hr with rfl | hlt
  · exact Or.inl rfl
  · exact Or.inr (hg hlt)

/-- Every $\mathbb{N}$-valued Euclidean division function lifts to a transfinite Euclidean
function via `Nat.cast : ℕ → Ordinal.{u}`. -/
theorem IsTransfiniteEuclideanFunction.of_nat_div_mod {f : R → ℕ}
    (hf : ∀ a b : R, b ≠ 0 → ∃ q r : R, a = q * b + r ∧ (r = 0 ∨ f r < f b)) :
    IsTransfiniteEuclideanFunction (fun x ↦ (f x : Ordinal.{u})) := by
  intro a b hb
  obtain ⟨q, r, hqr, hr⟩ := hf a b hb
  refine ⟨q, r, hqr, ?_⟩
  rcases hr with rfl | hlt
  · exact Or.inl rfl
  · exact Or.inr (Nat.cast_lt.mpr hlt)

/-- Every commutative ring admitting a transfinite Euclidean function is a principal ideal
ring. -/
theorem IsTransfiniteEuclideanFunction.isPrincipalIdealRing {φ : R → Ordinal.{u}}
    (hφ : IsTransfiniteEuclideanFunction φ) : IsPrincipalIdealRing R := by
  refine ⟨fun I ↦ ?_⟩
  by_cases hI : I = ⊥
  · exact ⟨⟨0, by simp [hI]⟩⟩
  · have hne : ∃ x ∈ I, x ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hI
      ext x
      simp only [Submodule.mem_bot]
      exact ⟨fun hx ↦ hall x hx, fun hx ↦ hx ▸ I.zero_mem⟩
    let S : Set Ordinal.{u} := {α | ∃ x ∈ I, x ≠ 0 ∧ φ x = α}
    have hSne : S.Nonempty := by
      obtain ⟨x, hxI, hx0⟩ := hne
      exact ⟨φ x, x, hxI, hx0, rfl⟩
    obtain ⟨b, hbI, hb0, hbmin⟩ := csInf_mem hSne
    refine ⟨⟨b, ?_⟩⟩
    apply le_antisymm
    · intro a haI
      obtain ⟨q, r, hqr, hr⟩ := hφ a b hb0
      have hrI : r ∈ I := by
        have hsub : a - q * b ∈ I := I.sub_mem haI (I.mul_mem_left q hbI)
        have hreq : r = a - q * b := by rw [hqr]; ring
        exact hreq ▸ hsub
      rcases hr with rfl | hlt
      · rw [add_zero] at hqr
        rw [Ideal.mem_span_singleton]
        exact ⟨q, by rw [hqr, mul_comm]⟩
      · by_cases hr0 : r = 0
        · rw [hr0, add_zero] at hqr
          rw [Ideal.mem_span_singleton]
          exact ⟨q, by rw [hqr, mul_comm]⟩
        · exfalso
          have hle : sInf S ≤ φ r := csInf_le (OrderBot.bddBelow S) ⟨r, hrI, hr0, rfl⟩
          rw [← hbmin] at hle
          exact not_lt_of_ge hle hlt
    · rw [Ideal.span_singleton_le_iff_mem]
      exact hbI

end TransfiniteEuclideanFun

/-- A commutative ring $R$ is *transfinite Euclidean* if it admits an ordinal-valued Euclidean
function $\varphi : R \to \mathrm{Ordinal}$. -/
def IsTransfiniteEuclidean (R : Type u) [CommRing R] : Prop :=
  ∃ φ : R → Ordinal.{u}, IsTransfiniteEuclideanFunction φ

/-- Definitional equality for `IsTransfiniteEuclidean`. -/
lemma isTransfiniteEuclidean_def (R : Type u) [CommRing R] :
    IsTransfiniteEuclidean R = ∃ φ : R → Ordinal.{u}, IsTransfiniteEuclideanFunction φ := by
  unfold IsTransfiniteEuclidean
  rfl

section TransfiniteEuclideanRing

variable {R : Type u} [CommRing R]

/-- Unfolding characterization of `IsTransfiniteEuclidean`. -/
theorem isTransfiniteEuclidean_iff :
    IsTransfiniteEuclidean R ↔ ∃ φ : R → Ordinal.{u}, IsTransfiniteEuclideanFunction φ :=
  Iff.rfl

/-- Every `EuclideanDomain` is transfinite Euclidean via the well-founded rank of
`EuclideanDomain.r`. -/
theorem isTransfiniteEuclidean_of_euclideanDomain (S : Type u) [EuclideanDomain S] :
    IsTransfiniteEuclidean S := by
  have : WellFounded (EuclideanDomain.r (R := S)) := EuclideanDomain.r_wellFounded
  refine ⟨WellFounded.rank (EuclideanDomain.r (R := S)), fun a b hb ↦ ?_⟩
  refine ⟨EuclideanDomain.quotient a b, EuclideanDomain.remainder a b, ?_, ?_⟩
  · rw [mul_comm, EuclideanDomain.quotient_mul_add_remainder_eq]
  · exact Or.inr (WellFounded.rank_lt_of_rel (EuclideanDomain.remainder_lt a hb))

/-- Any `EuclideanDomain` structure compatible with the given `CommRing S` structure witnesses
that $S$ is transfinite Euclidean. -/
theorem isTransfiniteEuclidean_of_compatible_euclideanDomain {S : Type u} [inst : CommRing S]
    (E : EuclideanDomain S) (hE : E.toCommRing = inst) : IsTransfiniteEuclidean S := by
  subst hE
  exact @isTransfiniteEuclidean_of_euclideanDomain S E

/-- Every transfinite Euclidean ring is a principal ideal ring. -/
theorem IsTransfiniteEuclidean.isPrincipalIdealRing (h : IsTransfiniteEuclidean R) :
    IsPrincipalIdealRing R := by
  obtain ⟨φ, hφ⟩ := h
  exact hφ.isPrincipalIdealRing

/-- Transfinite Euclideanity is invariant under ring equivalence. -/
theorem isTransfiniteEuclidean_ringEquiv_iff {S : Type u} [CommRing S] (e : R ≃+* S) :
    IsTransfiniteEuclidean R ↔ IsTransfiniteEuclidean S := by
  constructor
  · rintro ⟨φ, hφ⟩
    exact ⟨fun y ↦ φ (e.symm y), hφ.comp_ringEquiv e.symm⟩
  · rintro ⟨ψ, hψ⟩
    exact ⟨fun x ↦ ψ (e x), hψ.comp_ringEquiv e⟩

end TransfiniteEuclideanRing

section MotzkinDerivedSets

/-- The Motzkin–Samuel transfinite derived set $E_\alpha(R) \subseteq R \setminus \{0\}$ indexed
by $\alpha : \mathrm{Ordinal}$, defined by well-founded recursion: $x \in E_\alpha(R)$ iff
$x \ne 0$ and every $a \in R$ can be written as $a = q x + r$ with $r = 0$ or $r \in E_\beta(R)$
for some $\beta < \alpha$. -/
noncomputable def motzkinDerivedSet (R : Type u) [CommRing R] : Ordinal.{u} → Set R :=
  WellFoundedLT.fix fun α ih ↦
    {x : R | x ≠ 0 ∧ ∀ a : R, ∃ q r : R,
      a = q * x + r ∧ (r = 0 ∨ ∃ β : Ordinal.{u}, ∃ h : β < α, r ∈ ih β h)}

/-- Unfolding characterization of membership in `motzkinDerivedSet R α`. -/
theorem mem_motzkinDerivedSet_iff {R : Type u} [CommRing R] {α : Ordinal.{u}} {x : R} :
    x ∈ motzkinDerivedSet R α ↔
      x ≠ 0 ∧ ∀ a : R, ∃ q r : R,
        a = q * x + r ∧ (r = 0 ∨ ∃ β < α, r ∈ motzkinDerivedSet R β) := by
  have hfix : motzkinDerivedSet R α =
      {x : R | x ≠ 0 ∧ ∀ a : R, ∃ q r : R,
        a = q * x + r ∧ (r = 0 ∨ ∃ β : Ordinal.{u}, ∃ _ : β < α, r ∈ motzkinDerivedSet R β)} :=
    WellFoundedLT.fix_eq _ α
  rw [hfix]
  simp only [Set.mem_ofPred_eq, exists_prop]

/-- Set-level unfolding equation for `motzkinDerivedSet R α`. -/
lemma motzkinDerivedSet_eq (R : Type u) [CommRing R] (α : Ordinal.{u}) :
    motzkinDerivedSet R α =
      {x : R | x ≠ 0 ∧ ∀ a : R, ∃ q r : R,
        a = q * x + r ∧ (r = 0 ∨ ∃ β < α, r ∈ motzkinDerivedSet R β)} := by
  ext x
  exact mem_motzkinDerivedSet_iff

/-- The Motzkin–Samuel derived sets form an increasing ordinal-indexed filtration. -/
theorem motzkinDerivedSet_mono (R : Type u) [CommRing R] : Monotone (motzkinDerivedSet R) := by
  intro α β hαβ x hx
  rw [mem_motzkinDerivedSet_iff] at hx ⊢
  refine ⟨hx.1, fun a ↦ ?_⟩
  obtain ⟨q, r, hqr, hr⟩ := hx.2 a
  refine ⟨q, r, hqr, ?_⟩
  rcases hr with rfl | ⟨γ, hγα, hγ⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨γ, lt_of_lt_of_le hγα hαβ, hγ⟩

variable {R : Type u} [CommRing R]

/-- Zero never belongs to any transfinite derived set $E_\alpha(R)$. -/
@[simp]
theorem zero_notMem_motzkinDerivedSet (α : Ordinal.{u}) :
    (0 : R) ∉ motzkinDerivedSet R α := by
  rw [mem_motzkinDerivedSet_iff]
  exact fun h ↦ h.1 rfl

/-- Every element of a transfinite derived set is nonzero. -/
theorem ne_zero_of_mem_motzkinDerivedSet {α : Ordinal.{u}} {x : R}
    (hx : x ∈ motzkinDerivedSet R α) : x ≠ 0 :=
  (mem_motzkinDerivedSet_iff.mp hx).1

/-- Monotonicity of membership in `motzkinDerivedSet`. -/
theorem mem_motzkinDerivedSet_of_le {α β : Ordinal.{u}} {x : R}
    (hx : x ∈ motzkinDerivedSet R α) (hαβ : α ≤ β) : x ∈ motzkinDerivedSet R β :=
  motzkinDerivedSet_mono R hαβ hx

/-- At stage $0$, $x \in E_0(R)$ if and only if $x \ne 0$ and $x$ is a unit. -/
theorem mem_motzkinDerivedSet_zero_iff_ne_zero_and_isUnit {x : R} :
    x ∈ motzkinDerivedSet R 0 ↔ x ≠ 0 ∧ IsUnit x := by
  rw [mem_motzkinDerivedSet_iff]
  constructor
  · rintro ⟨hx0, hdiv⟩
    refine ⟨hx0, ?_⟩
    obtain ⟨q, r, h1, hr⟩ := hdiv 1
    rcases hr with rfl | ⟨β, hβ0, -⟩
    · rw [add_zero] at h1
      exact ⟨⟨x, q, by rw [mul_comm, ← h1], h1.symm⟩, rfl⟩
    · exact False.elim (not_lt_zero hβ0)
  · rintro ⟨hx0, ⟨u, rfl⟩⟩
    refine ⟨hx0, fun a ↦ ⟨a * ↑u⁻¹, 0, ?_, Or.inl rfl⟩⟩
    rw [add_zero, mul_assoc, Units.inv_mul, mul_one]

/-- On a nontrivial commutative ring, $x \in E_0(R)$ if and only if $x$ is a unit. -/
@[simp]
theorem mem_motzkinDerivedSet_zero_iff [Nontrivial R] {x : R} :
    x ∈ motzkinDerivedSet R 0 ↔ IsUnit x := by
  rw [mem_motzkinDerivedSet_zero_iff_ne_zero_and_isUnit]
  exact ⟨fun h ↦ h.2, fun hu ↦ ⟨hu.ne_zero, hu⟩⟩

/-- On a nontrivial commutative ring, $E_0(R) = R^\times$. -/
theorem motzkinDerivedSet_zero [Nontrivial R] :
    motzkinDerivedSet R 0 = {u : R | IsUnit u} := by
  ext x
  exact mem_motzkinDerivedSet_zero_iff

/-- Successor-stage characterization of $E_{\alpha + 1}(R)$. -/
theorem mem_motzkinDerivedSet_succ_iff {α : Ordinal.{u}} {x : R} :
    x ∈ motzkinDerivedSet R (α + 1) ↔
      x ≠ 0 ∧ ∀ a : R, ∃ q r : R, a = q * x + r ∧ (r = 0 ∨ r ∈ motzkinDerivedSet R α) := by
  rw [mem_motzkinDerivedSet_iff]
  constructor
  · rintro ⟨hx0, hdiv⟩
    refine ⟨hx0, fun a ↦ ?_⟩
    obtain ⟨q, r, hqr, hr⟩ := hdiv a
    refine ⟨q, r, hqr, ?_⟩
    rcases hr with rfl | ⟨β, hβ, hrβ⟩
    · exact Or.inl rfl
    · have hβα : β ≤ α := Order.lt_succ_iff.mp (by rwa [Order.succ_eq_add_one])
      exact Or.inr (mem_motzkinDerivedSet_of_le hrβ hβα)
  · rintro ⟨hx0, hdiv⟩
    refine ⟨hx0, fun a ↦ ?_⟩
    obtain ⟨q, r, hqr, hr⟩ := hdiv a
    refine ⟨q, r, hqr, ?_⟩
    rcases hr with rfl | hrα
    · exact Or.inl rfl
    · have hlt : α < α + 1 := by
        rw [← Order.succ_eq_add_one]
        exact Order.lt_succ α
      exact Or.inr ⟨α, hlt, hrα⟩

/-- Set-level successor equation for `motzkinDerivedSet`. -/
theorem motzkinDerivedSet_succ (α : Ordinal.{u}) :
    motzkinDerivedSet R (α + 1) =
      {x : R | x ≠ 0 ∧ ∀ a : R, ∃ q r : R,
        a = q * x + r ∧ (r = 0 ∨ r ∈ motzkinDerivedSet R α)} := by
  ext x
  exact mem_motzkinDerivedSet_succ_iff

private lemma mem_motzkinDerivedSet_of_mul_left_mem {α : Ordinal.{u}} {u x : R}
    (hux : u * x ∈ motzkinDerivedSet R α) : x ∈ motzkinDerivedSet R α := by
  rw [mem_motzkinDerivedSet_iff] at hux ⊢
  refine ⟨fun hx0 ↦ hux.1 (by rw [hx0, mul_zero]), fun a ↦ ?_⟩
  obtain ⟨q, r, hqr, hr⟩ := hux.2 a
  exact ⟨q * u, r, by rw [hqr]; ring, hr⟩

/-- Left multiplication by a unit preserves membership in $E_\alpha(R)$. -/
theorem unit_mul_mem_motzkinDerivedSet_iff {α : Ordinal.{u}} {u x : R} (hu : IsUnit u) :
    u * x ∈ motzkinDerivedSet R α ↔ x ∈ motzkinDerivedSet R α := by
  constructor
  · exact mem_motzkinDerivedSet_of_mul_left_mem
  · intro hx
    obtain ⟨u, rfl⟩ := hu
    have hinv : (↑u⁻¹ : R) * (↑u * x) ∈ motzkinDerivedSet R α := by
      simpa [mul_assoc] using hx
    exact mem_motzkinDerivedSet_of_mul_left_mem hinv

/-- Right multiplication by a unit preserves membership in $E_\alpha(R)$. -/
theorem mul_unit_mem_motzkinDerivedSet_iff {α : Ordinal.{u}} {x u : R} (hu : IsUnit u) :
    x * u ∈ motzkinDerivedSet R α ↔ x ∈ motzkinDerivedSet R α := by
  rw [mul_comm]
  exact unit_mul_mem_motzkinDerivedSet_iff hu

/-- Negation preserves membership in $E_\alpha(R)$. -/
theorem neg_mem_motzkinDerivedSet_iff {α : Ordinal.{u}} {x : R} :
    -x ∈ motzkinDerivedSet R α ↔ x ∈ motzkinDerivedSet R α := by
  have h := unit_mul_mem_motzkinDerivedSet_iff (α := α) (x := x) (isUnit_one.neg)
  simpa using h

/-- Ring equivalences preserve the Motzkin–Samuel transfinite derived sets. -/
theorem mem_motzkinDerivedSet_ringEquiv_iff {S : Type u} [CommRing S] (e : R ≃+* S)
    {α : Ordinal.{u}} {x : R} :
    e x ∈ motzkinDerivedSet S α ↔ x ∈ motzkinDerivedSet R α := by
  induction α using WellFoundedLT.induction generalizing x with
  | ind α ih =>
    rw [mem_motzkinDerivedSet_iff, mem_motzkinDerivedSet_iff]
    constructor
    · rintro ⟨hex0, hdiv⟩
      refine ⟨fun hx0 ↦ hex0 (by rw [hx0, map_zero]), fun a ↦ ?_⟩
      obtain ⟨q, r, hqr, hr⟩ := hdiv (e a)
      refine ⟨e.symm q, e.symm r, ?_, ?_⟩
      · apply e.injective
        simp only [map_add, map_mul, RingEquiv.apply_symm_apply]
        exact hqr
      · rcases hr with rfl | ⟨β, hβα, hrβ⟩
        · exact Or.inl (map_zero e.symm)
        · refine Or.inr ⟨β, hβα, (ih β hβα (x := e.symm r)).mp ?_⟩
          simpa [RingEquiv.apply_symm_apply] using hrβ
    · rintro ⟨hx0, hdiv⟩
      refine ⟨fun hex0 ↦ hx0 (e.injective (hex0.trans (map_zero e).symm)), fun a ↦ ?_⟩
      obtain ⟨q, r, hqr, hr⟩ := hdiv (e.symm a)
      refine ⟨e q, e r, ?_, ?_⟩
      · have := congrArg e hqr
        simpa [map_add, map_mul, RingEquiv.apply_symm_apply] using this
      · rcases hr with rfl | ⟨β, hβα, hrβ⟩
        · exact Or.inl (map_zero e)
        · exact Or.inr ⟨β, hβα, (ih β hβα (x := r)).mpr hrβ⟩

/-- **Samuel's Divisor-Closure Lemma**: in an integral domain $R$, every transfinite derived
set $E_\alpha(R)$ is closed under divisors; if $a b \in E_\alpha(R)$ and $b \ne 0$, then
$a \in E_\alpha(R)$. -/
theorem mem_motzkinDerivedSet_of_mul_mem [IsDomain R] {α : Ordinal.{u}} {a b : R}
    (hab : a * b ∈ motzkinDerivedSet R α) (hb : b ≠ 0) : a ∈ motzkinDerivedSet R α := by
  induction α using WellFoundedLT.induction generalizing a b with
  | ind α ih =>
    rw [mem_motzkinDerivedSet_iff] at hab ⊢
    obtain ⟨hab0, hdiv⟩ := hab
    have ha0 : a ≠ 0 := left_ne_zero_of_mul hab0
    refine ⟨ha0, fun c ↦ ?_⟩
    obtain ⟨q, r', hqr', hr'⟩ := hdiv (c * b)
    refine ⟨q, c - q * a, by ring, ?_⟩
    have hr'_eq : (c - q * a) * b = r' := by
      have : r' = c * b - q * (a * b) := by rw [hqr']; ring
      rw [this]; ring
    rcases hr' with rfl | ⟨β, hβα, hr'β⟩
    · exact Or.inl ((mul_eq_zero.mp hr'_eq).resolve_right hb)
    · rw [← hr'_eq] at hr'β
      exact Or.inr ⟨β, hβα, ih β hβα hr'β hb⟩

/-- In an integral domain $R$, if $a \mid c$ and $c \in E_\alpha(R)$, then $a \in E_\alpha(R)$. -/
theorem mem_motzkinDerivedSet_of_dvd [IsDomain R] {α : Ordinal.{u}} {a c : R}
    (hdvd : a ∣ c) (hc : c ∈ motzkinDerivedSet R α) : a ∈ motzkinDerivedSet R α := by
  obtain ⟨b, rfl⟩ := hdvd
  have hb : b ≠ 0 := right_ne_zero_of_mul (ne_zero_of_mem_motzkinDerivedSet hc)
  exact mem_motzkinDerivedSet_of_mul_mem hc hb

end MotzkinDerivedSets

section MinimalOrdAndExhaustion

/-- The minimal transfinite Euclidean ordinal of $x \in R$: $0$ if $x = 0$, and otherwise the
least ordinal $\alpha$ with $x \in E_\alpha(R)$ (or $0$ if no such $\alpha$ exists). -/
noncomputable def motzkinMinimalOrd (R : Type u) [CommRing R] (x : R) : Ordinal.{u} := by
  classical exact if x = 0 then 0 else sInf {α : Ordinal.{u} | x ∈ motzkinDerivedSet R α}

/-- Definitional equality for `motzkinMinimalOrd`. -/
lemma motzkinMinimalOrd_def (R : Type u) [CommRing R] (x : R) :
    motzkinMinimalOrd R x =
      by classical exact
        if x = 0 then 0 else sInf {α : Ordinal.{u} | x ∈ motzkinDerivedSet R α} := by
  unfold motzkinMinimalOrd
  rfl

variable {R : Type u} [CommRing R]

/-- The minimal transfinite Euclidean ordinal of `0` is `0`. -/
@[simp]
theorem motzkinMinimalOrd_zero : motzkinMinimalOrd R (0 : R) = 0 := by
  classical
  simp [motzkinMinimalOrd_def]

/-- For nonzero $x$, `motzkinMinimalOrd R x` is the infimum of the ordinals $\alpha$ with
$x \in E_\alpha(R)$. -/
theorem motzkinMinimalOrd_of_ne_zero {x : R} (hx : x ≠ 0) :
    motzkinMinimalOrd R x = sInf {α : Ordinal.{u} | x ∈ motzkinDerivedSet R α} := by
  classical
  simp [motzkinMinimalOrd_def, hx]

/-- Every nonzero element $x$ belongs to $E_{\varphi(x)}(R)$ for any transfinite Euclidean
function $\varphi : R \to \mathrm{Ordinal}$. -/
theorem IsTransfiniteEuclideanFunction.mem_motzkinDerivedSet {φ : R → Ordinal.{u}}
    (hφ : IsTransfiniteEuclideanFunction φ) {x : R} (hx : x ≠ 0) :
    x ∈ motzkinDerivedSet R (φ x) := by
  suffices ∀ α : Ordinal.{u}, ∀ y : R, y ≠ 0 → φ y = α → y ∈ motzkinDerivedSet R α from
    this (φ x) x hx rfl
  intro α
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    intro y hy0 hφy
    rw [mem_motzkinDerivedSet_iff]
    refine ⟨hy0, fun a ↦ ?_⟩
    obtain ⟨q, r, hqr, hr⟩ := hφ a y hy0
    refine ⟨q, r, hqr, ?_⟩
    rcases hr with rfl | hlt
    · exact Or.inl rfl
    · by_cases hr0 : r = 0
      · exact Or.inl hr0
      · rw [hφy] at hlt
        exact Or.inr ⟨φ r, hlt, ih (φ r) hlt r hr0 rfl⟩

/-- Minimality of `motzkinMinimalOrd`: $\theta(x) \le \varphi(x)$ for every transfinite
Euclidean function $\varphi$ and every $x \in R$. -/
theorem motzkinMinimalOrd_le {φ : R → Ordinal.{u}}
    (hφ : IsTransfiniteEuclideanFunction φ) (x : R) :
    motzkinMinimalOrd R x ≤ φ x := by
  by_cases hx : x = 0
  · rw [hx, motzkinMinimalOrd_zero]
    exact zero_le
  · rw [motzkinMinimalOrd_of_ne_zero hx]
    exact csInf_le (OrderBot.bddBelow _) (hφ.mem_motzkinDerivedSet hx)

/-- Any element lying in some derived set $E_\alpha(R)$ attains its minimum stage
`motzkinMinimalOrd R x`. -/
theorem mem_motzkinDerivedSet_motzkinMinimalOrd {x : R}
    (hx : ∃ α : Ordinal.{u}, x ∈ motzkinDerivedSet R α) :
    x ∈ motzkinDerivedSet R (motzkinMinimalOrd R x) := by
  obtain ⟨α, hα⟩ := hx
  have hx0 : x ≠ 0 := ne_zero_of_mem_motzkinDerivedSet hα
  rw [motzkinMinimalOrd_of_ne_zero hx0]
  exact csInf_mem (⟨α, hα⟩ : {β : Ordinal.{u} | x ∈ motzkinDerivedSet R β}.Nonempty)

/-- For any element lying in some derived set, $\theta(x) \le \beta \iff x \in E_\beta(R)$. -/
theorem motzkinMinimalOrd_le_iff {x : R}
    (hx : ∃ α : Ordinal.{u}, x ∈ motzkinDerivedSet R α) (β : Ordinal.{u}) :
    motzkinMinimalOrd R x ≤ β ↔ x ∈ motzkinDerivedSet R β := by
  constructor
  · intro hle
    exact mem_motzkinDerivedSet_of_le (mem_motzkinDerivedSet_motzkinMinimalOrd hx) hle
  · intro hβ
    have hx0 : x ≠ 0 := ne_zero_of_mem_motzkinDerivedSet hβ
    rw [motzkinMinimalOrd_of_ne_zero hx0]
    exact csInf_le (OrderBot.bddBelow _) hβ

/-- If the transfinite derived sets exhaust $R \setminus \{0\}$, then `motzkinMinimalOrd R` is
itself a transfinite Euclidean function on $R$. -/
theorem isTransfiniteEuclideanFunction_motzkinMinimalOrd
    (hexh : (⋃ α : Ordinal.{u}, motzkinDerivedSet R α) = {x : R | x ≠ 0}) :
    IsTransfiniteEuclideanFunction (motzkinMinimalOrd R) := by
  intro a b hb
  have hbmem : ∃ α : Ordinal.{u}, b ∈ motzkinDerivedSet R α := by
    have : b ∈ ⋃ α : Ordinal.{u}, motzkinDerivedSet R α := by rw [hexh]; exact hb
    exact Set.mem_iUnion.mp this
  have hmin := mem_motzkinDerivedSet_motzkinMinimalOrd hbmem
  obtain ⟨-, hdiv⟩ := mem_motzkinDerivedSet_iff.mp hmin
  obtain ⟨q, r, hqr, hr⟩ := hdiv a
  refine ⟨q, r, hqr, ?_⟩
  rcases hr with rfl | ⟨β, hβ, hrβ⟩
  · exact Or.inl rfl
  · have hrle : motzkinMinimalOrd R r ≤ β :=
      (motzkinMinimalOrd_le_iff ⟨β, hrβ⟩ β).mpr hrβ
    exact Or.inr (lt_of_le_of_lt hrle hβ)

end MinimalOrdAndExhaustion

/-- **Motzkin–Samuel Exhaustion Theorem**: a commutative ring $R$ is transfinite Euclidean if
and only if the transfinite derived sets $E_\alpha(R)$ exhaust $R \setminus \{0\}$. -/
theorem motzkinDerivedTransfinite_euclidean_iff_exhaust (R : Type u) [CommRing R] :
    IsTransfiniteEuclidean R ↔
      (⋃ α : Ordinal.{u}, motzkinDerivedSet R α) = {x : R | x ≠ 0} := by
  constructor
  · rintro ⟨φ, hφ⟩
    ext x
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨α, hxα⟩
      exact ne_zero_of_mem_motzkinDerivedSet hxα
    · intro hx0
      exact ⟨φ x, hφ.mem_motzkinDerivedSet hx0⟩
  · intro hexh
    exact ⟨motzkinMinimalOrd R, isTransfiniteEuclideanFunction_motzkinMinimalOrd hexh⟩

section MinimalOrdProperties

variable {R : Type u} [CommRing R]

/-- On any transfinite Euclidean ring, `motzkinMinimalOrd R` is a transfinite Euclidean
function. -/
theorem isTransfiniteEuclideanFunction_motzkinMinimalOrd_of_isTransfiniteEuclidean
    (h : IsTransfiniteEuclidean R) :
    IsTransfiniteEuclideanFunction (motzkinMinimalOrd R) :=
  isTransfiniteEuclideanFunction_motzkinMinimalOrd
    ((motzkinDerivedTransfinite_euclidean_iff_exhaust R).mp h)

/-- On a nontrivial transfinite Euclidean ring, a nonzero element has minimal ordinal $0$ if and
only if it is a unit. -/
theorem motzkinMinimalOrd_eq_zero_iff_isUnit [Nontrivial R] (h : IsTransfiniteEuclidean R)
    {x : R} (hx : x ≠ 0) : motzkinMinimalOrd R x = 0 ↔ IsUnit x := by
  have hexh := (motzkinDerivedTransfinite_euclidean_iff_exhaust R).mp h
  have hxmem : ∃ α : Ordinal.{u}, x ∈ motzkinDerivedSet R α := by
    have : x ∈ ⋃ α : Ordinal.{u}, motzkinDerivedSet R α := by rw [hexh]; exact hx
    exact Set.mem_iUnion.mp this
  rw [← nonpos_iff_eq_zero, motzkinMinimalOrd_le_iff hxmem 0, mem_motzkinDerivedSet_zero_iff]

/-- Ring equivalences commute with `motzkinMinimalOrd`. -/
theorem motzkinMinimalOrd_ringEquiv_apply {S : Type u} [CommRing S] (e : R ≃+* S) (x : R) :
    motzkinMinimalOrd S (e x) = motzkinMinimalOrd R x := by
  by_cases hx : x = 0
  · subst hx
    simp
  · have hex : e x ≠ 0 := fun h ↦ hx (e.injective (h.trans (map_zero e).symm))
    rw [motzkinMinimalOrd_of_ne_zero hex, motzkinMinimalOrd_of_ne_zero hx]
    congr 1
    ext α
    exact mem_motzkinDerivedSet_ringEquiv_iff e

/-- Left multiplication by a unit preserves `motzkinMinimalOrd`. -/
theorem motzkinMinimalOrd_unit_mul {u x : R} (hu : IsUnit u) :
    motzkinMinimalOrd R (u * x) = motzkinMinimalOrd R x := by
  by_cases hx : x = 0
  · subst hx
    simp
  · have hux : u * x ≠ 0 := by
      intro h
      obtain ⟨v, rfl⟩ := hu
      have : x = 0 := by
        calc
          x = ↑v⁻¹ * (↑v * x) := by rw [← mul_assoc, Units.inv_mul, one_mul]
          _ = 0 := by rw [h, mul_zero]
      exact hx this
    rw [motzkinMinimalOrd_of_ne_zero hux, motzkinMinimalOrd_of_ne_zero hx]
    congr 1
    ext α
    exact unit_mul_mem_motzkinDerivedSet_iff hu

/-- Right multiplication by a unit preserves `motzkinMinimalOrd`. -/
theorem motzkinMinimalOrd_mul_unit {x u : R} (hu : IsUnit u) :
    motzkinMinimalOrd R (x * u) = motzkinMinimalOrd R x := by
  rw [mul_comm]
  exact motzkinMinimalOrd_unit_mul hu

/-- Negation preserves `motzkinMinimalOrd`. -/
theorem motzkinMinimalOrd_neg (x : R) : motzkinMinimalOrd R (-x) = motzkinMinimalOrd R x := by
  simpa using motzkinMinimalOrd_unit_mul (x := x) isUnit_one.neg

/-- In a transfinite Euclidean integral domain, `motzkinMinimalOrd` is weakly submultiplicative:
$\theta(a) \le \theta(a b)$ for all $b \ne 0$. -/
theorem motzkinMinimalOrd_le_mul_right [IsDomain R] (h : IsTransfiniteEuclidean R)
    (a : R) {b : R} (hb : b ≠ 0) :
    motzkinMinimalOrd R a ≤ motzkinMinimalOrd R (a * b) := by
  by_cases ha : a = 0
  · rw [ha, motzkinMinimalOrd_zero]
    exact zero_le
  · have hab : a * b ≠ 0 := mul_ne_zero ha hb
    have hexh := (motzkinDerivedTransfinite_euclidean_iff_exhaust R).mp h
    have habmem : ∃ α : Ordinal.{u}, a * b ∈ motzkinDerivedSet R α := by
      have : a * b ∈ ⋃ α : Ordinal.{u}, motzkinDerivedSet R α := by rw [hexh]; exact hab
      exact Set.mem_iUnion.mp this
    have hmin := mem_motzkinDerivedSet_motzkinMinimalOrd habmem
    have hamem : a ∈ motzkinDerivedSet R (motzkinMinimalOrd R (a * b)) :=
      mem_motzkinDerivedSet_of_mul_mem hmin hb
    exact (motzkinMinimalOrd_le_iff ⟨_, hamem⟩ _).mpr hamem

/-- Symmetric form of weak submultiplicativity: $\theta(b) \le \theta(a b)$ for all $a \ne 0$. -/
theorem motzkinMinimalOrd_le_mul_left [IsDomain R] (h : IsTransfiniteEuclidean R)
    {a : R} (ha : a ≠ 0) (b : R) :
    motzkinMinimalOrd R b ≤ motzkinMinimalOrd R (a * b) := by
  rw [mul_comm]
  exact motzkinMinimalOrd_le_mul_right h b ha

/-- In a transfinite Euclidean integral domain, multiplication by a nonzero non-unit strictly
increases `motzkinMinimalOrd`: $\theta(a) < \theta(a b)$. -/
theorem motzkinMinimalOrd_lt_mul_right [IsDomain R] (h : IsTransfiniteEuclidean R)
    {a b : R} (ha : a ≠ 0) (hb : b ≠ 0) (hbu : ¬ IsUnit b) :
    motzkinMinimalOrd R a < motzkinMinimalOrd R (a * b) := by
  have hle : motzkinMinimalOrd R a ≤ motzkinMinimalOrd R (a * b) :=
    motzkinMinimalOrd_le_mul_right h a hb
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hexh := (motzkinDerivedTransfinite_euclidean_iff_exhaust R).mp h
  have hab : a * b ≠ 0 := mul_ne_zero ha hb
  have habmem : ∃ α : Ordinal.{u}, a * b ∈ motzkinDerivedSet R α := by
    have : a * b ∈ ⋃ α : Ordinal.{u}, motzkinDerivedSet R α := by rw [hexh]; exact hab
    exact Set.mem_iUnion.mp this
  have hmin := mem_motzkinDerivedSet_motzkinMinimalOrd habmem
  obtain ⟨-, hdiv⟩ := mem_motzkinDerivedSet_iff.mp hmin
  obtain ⟨q, r, hqr, hr⟩ := hdiv a
  have hr_eq : r = a * (1 - q * b) := by
    have hsub : r = a - q * (a * b) := by
      have := congrArg (fun t ↦ t - q * (a * b)) hqr
      simpa using this.symm
    rw [hsub]
    ring
  rcases hr with rfl | ⟨β, hβ, hrβ⟩
  · have h1 : 1 - q * b = 0 := (mul_eq_zero.mp hr_eq.symm).resolve_left ha
    have hqb : b * q = 1 := by
      rw [mul_comm]
      exact (sub_eq_zero.mp h1).symm
    exact hbu ⟨⟨b, q, hqb, by rw [mul_comm, hqb]⟩, rfl⟩
  · have hr0 : r ≠ 0 := ne_zero_of_mem_motzkinDerivedSet hrβ
    have h1 : 1 - q * b ≠ 0 := by
      intro hzero
      rw [hzero, mul_zero] at hr_eq
      exact hr0 hr_eq
    rw [hr_eq] at hrβ
    have haβ : a ∈ motzkinDerivedSet R β := mem_motzkinDerivedSet_of_mul_mem hrβ h1
    have hale : motzkinMinimalOrd R a ≤ β := (motzkinMinimalOrd_le_iff ⟨β, haβ⟩ β).mpr haβ
    rw [heq] at hale
    exact not_lt_of_ge hale hβ

/-- Every transfinite Euclidean integral domain carries a compatible `EuclideanDomain` structure
induced by `motzkinMinimalOrd` and Samuel's divisor-closure lemma. -/
@[instance_reducible]
noncomputable def IsTransfiniteEuclidean.toEuclideanDomain [IsDomain R]
    (h : IsTransfiniteEuclidean R) : EuclideanDomain R :=
  let g : R → Ordinal.{u} := motzkinMinimalOrd R
  let deg : R → Ordinal.{u} := fun x ↦ by classical exact if x = 0 then 0 else Order.succ (g x)
  have hg : IsTransfiniteEuclideanFunction g :=
    isTransfiniteEuclideanFunction_motzkinMinimalOrd_of_isTransfiniteEuclidean h
  have hdiv : ∀ (a : R) {b : R}, b ≠ 0 → ∃ q r : R, b * q + r = a ∧ (r = 0 ∨ g r < g b) :=
    fun a {b} hb ↦ by
      obtain ⟨q, r, hqr, hr⟩ := hg.exists_div_mod a hb
      exact ⟨q, r, by rw [hqr, mul_comm], hr⟩
  { quotient := fun a b ↦ by classical exact if hb : b = 0 then 0 else (hdiv a hb).choose
    quotient_zero := fun _ ↦ by classical simp
    remainder := fun a b ↦ by
      classical exact if hb : b = 0 then a else (hdiv a hb).choose_spec.choose
    quotient_mul_add_remainder_eq := fun a b ↦ by
      classical
      by_cases hb : b = 0
      · simp [hb]
      · simp only [hb, ↓reduceDIte]
        exact (hdiv a hb).choose_spec.choose_spec.1
    r := InvImage (· < ·) deg
    r_wellFounded := InvImage.wf deg wellFounded_lt
    remainder_lt := fun a {b} hb ↦ by
      classical
      simp only [hb, ↓reduceDIte, ↓reduceIte, InvImage, deg]
      rcases (hdiv a hb).choose_spec.choose_spec.2 with h0 | hlt
      · simp only [h0, ↓reduceIte]
        exact lt_of_le_of_lt zero_le (Order.lt_succ _)
      · split_ifs
        · exact lt_of_le_of_lt zero_le (Order.lt_succ _)
        · exact Order.succ_lt_succ hlt
    mul_left_not_lt := fun a {b} hb ↦ by
      classical
      simp only [InvImage, deg, not_lt]
      rcases eq_or_ne a 0 with rfl | ha
      · simp
      · have hab : a * b ≠ 0 := mul_ne_zero ha hb
        simp only [ha, hab, ↓reduceIte]
        exact Order.succ_le_succ (motzkinMinimalOrd_le_mul_right h a hb) }

end MinimalOrdProperties

/-- **Equivalence with `EuclideanDomain`**: an integral domain $(R, \mathrm{inst})$ admits a
compatible `EuclideanDomain` structure if and only if it is transfinite Euclidean. -/
theorem nonempty_euclideanDomain_iff_isTransfiniteEuclidean (R : Type u) [inst : CommRing R]
    [IsDomain R] :
    Nonempty {E : EuclideanDomain R // E.toCommRing = inst} ↔ IsTransfiniteEuclidean R := by
  constructor
  · rintro ⟨⟨E, hE⟩⟩
    exact isTransfiniteEuclidean_of_compatible_euclideanDomain E hE
  · intro h
    exact ⟨⟨h.toEuclideanDomain, rfl⟩⟩

section UniversalSideDivisor

variable {R : Type*} [CommRing R]

/-- An element $x \in R$ is a *universal side divisor* if $x$ is nonzero, not a unit, and every
$a \in R$ admits $q, r \in R$ with $a = q x + r$ and either $r = 0$ or $r$ a unit. -/
def IsUniversalSideDivisor (x : R) : Prop :=
  x ≠ 0 ∧ ¬ IsUnit x ∧ ∀ a : R, ∃ q r : R, a = q * x + r ∧ (r = 0 ∨ IsUnit r)

/-- Definitional equality for `IsUniversalSideDivisor`. -/
lemma isUniversalSideDivisor_def (x : R) :
    IsUniversalSideDivisor x =
      (x ≠ 0 ∧ ¬ IsUnit x ∧ ∀ a : R, ∃ q r : R, a = q * x + r ∧ (r = 0 ∨ IsUnit r)) := by
  unfold IsUniversalSideDivisor
  rfl

/-- Unfolding characterization of `IsUniversalSideDivisor`. -/
theorem isUniversalSideDivisor_iff {x : R} :
    IsUniversalSideDivisor x ↔
      x ≠ 0 ∧ ¬ IsUnit x ∧ ∀ a : R, ∃ q r : R, a = q * x + r ∧ (r = 0 ∨ IsUnit r) :=
  Iff.rfl

/-- A universal side divisor is nonzero. -/
theorem IsUniversalSideDivisor.ne_zero {x : R} (hx : IsUniversalSideDivisor x) : x ≠ 0 :=
  hx.1

/-- A universal side divisor is not a unit. -/
theorem IsUniversalSideDivisor.not_isUnit {x : R} (hx : IsUniversalSideDivisor x) : ¬ IsUnit x :=
  hx.2.1

/-- Every ring element admits division with remainder `0` or a unit modulo a universal side
divisor. -/
theorem IsUniversalSideDivisor.exists_div_mod_unit {x : R} (hx : IsUniversalSideDivisor x)
    (a : R) : ∃ q r : R, a = q * x + r ∧ (r = 0 ∨ IsUnit r) :=
  hx.2.2 a

private lemma isUnit_ringEquiv_iff {S : Type*} [CommRing S] (e : R ≃+* S) {x : R} :
    IsUnit (e x) ↔ IsUnit x :=
  ⟨fun hu ↦ by simpa using hu.map e.symm.toMonoidHom, fun hu ↦ hu.map e.toMonoidHom⟩

/-- Universal side divisors are preserved by ring equivalences. -/
theorem isUniversalSideDivisor_ringEquiv_iff {S : Type*} [CommRing S] (e : R ≃+* S) {x : R} :
    IsUniversalSideDivisor (e x) ↔ IsUniversalSideDivisor x := by
  simp only [isUniversalSideDivisor_iff, ne_eq, map_eq_zero_iff e e.injective,
    isUnit_ringEquiv_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h a ↦ ?_, fun h a ↦ ?_⟩
  · obtain ⟨q, r, hqr, hr⟩ := h (e a)
    refine ⟨e.symm q, e.symm r, ?_, ?_⟩
    · apply e.injective
      simpa [map_add, map_mul, RingEquiv.apply_symm_apply] using hqr
    · rcases hr with rfl | hu
      · exact Or.inl (map_zero e.symm)
      · exact Or.inr (hu.map e.symm.toMonoidHom)
  · obtain ⟨q, r, hqr, hr⟩ := h (e.symm a)
    refine ⟨e q, e r, ?_, ?_⟩
    · have := congrArg e hqr
      simpa [map_add, map_mul, RingEquiv.apply_symm_apply] using this
    · rcases hr with rfl | hu
      · exact Or.inl (map_zero e)
      · exact Or.inr (hu.map e.toMonoidHom)

/-- If $x$ is a universal side divisor in a ring with finitely many units, then every residue
class in $R / (x)$ is represented by $0$ or a unit, so
$\lvert R / (x) \rvert \le \lvert R^\times \rvert + 1$. -/
theorem IsUniversalSideDivisor.natCard_quotient_span_le [Finite Rˣ] {x : R}
    (hx : IsUniversalSideDivisor x) :
    Nat.card (R ⧸ Ideal.span ({x} : Set R)) ≤ Nat.card Rˣ + 1 := by
  let π : R →+* R ⧸ Ideal.span ({x} : Set R) := Ideal.Quotient.mk (Ideal.span ({x} : Set R))
  let cover : Option Rˣ → R ⧸ Ideal.span ({x} : Set R) := fun o ↦
    match o with
    | none => 0
    | some u => π (u : R)
  have hsurj : Function.Surjective cover := by
    intro y
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨q, r, hqr, hr⟩ := hx.exists_div_mod_unit a
    have hπx : π x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self x)
    have hπa : π a = π r := by rw [hqr, map_add, map_mul, hπx, mul_zero, zero_add]
    rcases hr with rfl | ⟨u, rfl⟩
    · exact ⟨none, (map_zero π).symm.trans hπa.symm⟩
    · exact ⟨some u, hπa.symm⟩
  have hcard : Nat.card (Option Rˣ) = Nat.card Rˣ + 1 := by
    let _ := Fintype.ofFinite Rˣ
    simp [Nat.card_eq_fintype_card]
  exact hcard ▸ Nat.card_le_card_of_surjective cover hsurj

end UniversalSideDivisor

section SideDivisorObstruction

variable {R : Type u} [CommRing R]

/-- On a nontrivial commutative ring, $x$ is a universal side divisor if and only if
$x \in E_1(R) \setminus E_0(R)$. -/
theorem isUniversalSideDivisor_iff_mem_motzkinDerivedSet_one [Nontrivial R] {x : R} :
    IsUniversalSideDivisor x ↔ x ∈ motzkinDerivedSet R 1 ∧ x ∉ motzkinDerivedSet R 0 := by
  have h1 : (1 : Ordinal.{u}) = 0 + 1 := (zero_add 1).symm
  rw [h1, mem_motzkinDerivedSet_succ_iff, mem_motzkinDerivedSet_zero_iff,
    isUniversalSideDivisor_iff]
  simp only [mem_motzkinDerivedSet_zero_iff]
  tauto

/-- If a nontrivial ring admits no universal side divisor, then $E_1(R) = E_0(R)$. -/
theorem motzkinDerivedSet_one_eq_zero_of_no_universalSideDivisor [Nontrivial R]
    (hno : ¬ ∃ x : R, IsUniversalSideDivisor x) :
    motzkinDerivedSet R 1 = motzkinDerivedSet R 0 := by
  apply Set.Subset.antisymm
  · intro x hx1
    by_contra hx0
    exact hno ⟨x, isUniversalSideDivisor_iff_mem_motzkinDerivedSet_one.mpr ⟨hx1, hx0⟩⟩
  · exact motzkinDerivedSet_mono R zero_le

/-- **Filtration Collapse Lemma**: if a nontrivial commutative ring admits no universal side
divisor, then the transfinite derived filtration stabilizes at stage $0$:
$E_\alpha(R) = R^\times$ for every ordinal $\alpha$. -/
theorem motzkinDerivedSet_eq_units_of_no_universalSideDivisor [Nontrivial R]
    (hno : ¬ ∃ x : R, IsUniversalSideDivisor x) (α : Ordinal.{u}) :
    motzkinDerivedSet R α = {u : R | IsUnit u} := by
  have h01 : motzkinDerivedSet R 1 = motzkinDerivedSet R 0 :=
    motzkinDerivedSet_one_eq_zero_of_no_universalSideDivisor hno
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    apply Set.Subset.antisymm
    · intro x hxα
      have hx1 : x ∈ motzkinDerivedSet R 1 := by
        have h1 : (1 : Ordinal.{u}) = 0 + 1 := (zero_add 1).symm
        rw [h1, mem_motzkinDerivedSet_succ_iff]
        obtain ⟨hx0, hdiv⟩ := mem_motzkinDerivedSet_iff.mp hxα
        refine ⟨hx0, fun a ↦ ?_⟩
        obtain ⟨q, r, hqr, hr⟩ := hdiv a
        refine ⟨q, r, hqr, ?_⟩
        rcases hr with rfl | ⟨β, hβα, hrβ⟩
        · exact Or.inl rfl
        · rw [ih β hβα] at hrβ
          exact Or.inr (mem_motzkinDerivedSet_zero_iff.mpr hrβ)
      rw [h01, motzkinDerivedSet_zero] at hx1
      exact hx1
    · rw [← motzkinDerivedSet_zero]
      exact motzkinDerivedSet_mono R zero_le

/-- Contrapositive of the obstruction theorem: every nontrivial non-field transfinite Euclidean
ring contains a universal side divisor. -/
theorem exists_universalSideDivisor_of_isTransfiniteEuclidean [Nontrivial R]
    (hnf : ¬ IsField R) (heuc : IsTransfiniteEuclidean R) :
    ∃ x : R, IsUniversalSideDivisor x := by
  by_contra hno
  have hexh := (motzkinDerivedTransfinite_euclidean_iff_exhaust R).mp heuc
  have hfield : IsField R := by
    refine ⟨exists_pair_ne R, mul_comm, fun {x} hx ↦ ?_⟩
    have hxU : x ∈ ⋃ α : Ordinal.{u}, motzkinDerivedSet R α := by rw [hexh]; exact hx
    obtain ⟨α, hxα⟩ := Set.mem_iUnion.mp hxU
    rw [motzkinDerivedSet_eq_units_of_no_universalSideDivisor hno α] at hxα
    obtain ⟨u, rfl⟩ := hxα
    exact ⟨↑u⁻¹, Units.mul_inv u⟩
  exact hnf hfield

end SideDivisorObstruction

/-- **Universal Side-Divisor Obstruction Theorem**: if an integral domain $(R, \mathrm{inst})$ is
not a field and admits no universal side divisor, then $R$ is not transfinite Euclidean and
admits no compatible `EuclideanDomain` structure. -/
theorem pidUniversalSideDivisor_implies_nonEuclidean {R : Type u} [inst : CommRing R] [IsDomain R]
    (hnf : ¬ IsField R) (hno : ¬ ∃ x : R, IsUniversalSideDivisor x) :
    ¬ IsTransfiniteEuclidean R ∧ IsEmpty {E : EuclideanDomain R // E.toCommRing = inst} := by
  have hnot : ¬ IsTransfiniteEuclidean R := fun heuc ↦
    hno (exists_universalSideDivisor_of_isTransfiniteEuclidean hnf heuc)
  refine ⟨hnot, ⟨fun ⟨E, hE⟩ ↦
    hnot (isTransfiniteEuclidean_of_compatible_euclideanDomain E hE)⟩⟩

section FiniteMotzkinBridge

variable {R : Type u} [CommRing R]

/-- Each finite ordinal stage `n : ℕ` of the transfinite derived filtration coincides with the
nonzero part of the canonical finite Motzkin set `EuclideanDomain.motzkinSet R (n + 1)`. -/
theorem motzkinDerivedSet_natCast_eq_motzkinSet_diff_zero (n : ℕ) :
    motzkinDerivedSet R (n : Ordinal.{u}) = EuclideanDomain.motzkinSet R (n + 1) \ {0} := by
  induction n with
  | zero =>
    ext x
    simp only [Nat.cast_zero, Nat.zero_add, mem_motzkinDerivedSet_zero_iff_ne_zero_and_isUnit,
      Set.mem_sdiff, EuclideanDomain.mem_motzkinSet_one_iff, Set.mem_singleton_iff]
    tauto
  | succ k ih =>
    ext x
    rw [Nat.cast_succ, mem_motzkinDerivedSet_succ_iff, Set.mem_sdiff,
      EuclideanDomain.mem_motzkinSet_succ_iff, Set.mem_singleton_iff, ih]
    constructor
    · rintro ⟨hx0, hdiv⟩
      refine ⟨Or.inr fun a ↦ ?_, hx0⟩
      obtain ⟨q, r, ha, hr⟩ := hdiv a
      refine ⟨q, r, ?_, ha⟩
      rcases hr with rfl | ⟨hrM, _⟩
      · exact EuclideanDomain.zero_mem_motzkinSet (k + 1)
      · exact hrM
    · rintro ⟨hx0 | hdiv, hne⟩
      · exact absurd hx0 hne
      · refine ⟨hne, fun a ↦ ?_⟩
        obtain ⟨q, r, hrM, ha⟩ := hdiv a
        by_cases hr0 : r = 0
        · exact ⟨q, r, ha, Or.inl hr0⟩
        · exact ⟨q, r, ha, Or.inr ⟨hrM, hr0⟩⟩

end FiniteMotzkinBridge

section ConcreteWitnesses

open scoped NumberField

private lemma not_isSquare_neg_nineteen_int : ¬ IsSquare (-19 : ℤ) :=
  not_isSquare_of_neg (by norm_num)

private lemma not_isSquare_neg_nineteen_rat : ¬ IsSquare (-19 : ℚ) :=
  not_isSquare_of_neg (by norm_num)

private instance instFactNotIsSquareNegNineteenInt : Fact (¬ IsSquare (-19 : ℤ)) :=
  ⟨not_isSquare_neg_nineteen_int⟩

/-- Scoped `Fact` witnessing that $-19$ is not a square in $\mathbb{Q}$, supplying the field
and number-field structures on `QuadraticAlgebra ℚ (-19) 0`. -/
scoped instance instFactNotIsSquareNegNineteenRat : Fact (¬ IsSquare (-19 : ℚ)) :=
  ⟨not_isSquare_neg_nineteen_rat⟩

private lemma isTotallyComplex_sqrtNeg19 :
    NumberField.IsTotallyComplex (QuadraticAlgebra ℚ (-19) 0) :=
  QuadraticAlgebra.isTotallyComplex_iff.mpr (by norm_num)

private lemma finrank_sqrtNeg19 :
    Module.finrank ℚ (QuadraticAlgebra ℚ (-19) 0) = 2 :=
  NumberField.finrank_rat_eq_two (QuadraticAlgebra.minpoly_integralSqrt_omega (d := -19))
    (QuadraticAlgebra.adjoin_integralSqrt_omega (d := -19))

private lemma discr_sqrtNeg19 : NumberField.discr (QuadraticAlgebra ℚ (-19) 0) = -19 := by
  have hsf : Squarefree (-19 : ℤ) := (Int.prime_iff_natAbs_prime.mpr (by decide)).squarefree
  exact QuadraticAlgebra.discr_eq_of_mod_four_eq_one (d := -19) hsf (by decide)

private lemma isPrincipalIdealRing_sqrtNeg19 :
    IsPrincipalIdealRing (𝓞 (QuadraticAlgebra ℚ (-19) 0)) :=
  NumberField.classNumber_eq_one_iff.mp
    (TauCeti.classNumber_eq_one_of_mem_heegnerNumbers (d := 19) (by simp))

private lemma one_lt_natAbs_norm_of_ne_zero_of_not_isUnit {K : Type*} [Field K] [NumberField K]
    {c : 𝓞 K} (hc0 : c ≠ 0) (hcu : ¬ IsUnit c) : 1 < (Algebra.norm ℤ c).natAbs := by
  have hne0 : (Algebra.norm ℤ c).natAbs ≠ 0 := by
    rw [Int.natAbs_ne_zero]
    exact mt Algebra.norm_eq_zero_iff.mp hc0
  have hne1 : (Algebra.norm ℤ c).natAbs ≠ 1 := by
    rw [← Ideal.absNorm_span_singleton]
    intro h1
    exact hcu (Ideal.span_singleton_eq_top.mp (Ideal.absNorm_eq_one_iff.mp h1))
  omega

private lemma sq_add_nineteen_mul_sq_ne {A B k : ℤ} (hk : k = 8 ∨ k = 12) :
    A ^ 2 + 19 * B ^ 2 ≠ k := by
  intro h
  have hB : B = 0 := by rcases hk with rfl | rfl <;> nlinarith [sq_nonneg A, sq_nonneg B]
  rw [hB] at h
  have hlo : -3 ≤ A := by rcases hk with rfl | rfl <;> nlinarith
  have hhi : A ≤ 3 := by rcases hk with rfl | rfl <;> nlinarith
  interval_cases A <;> omega

private lemma natAbs_norm_ne_two_and_ne_three_sqrtNeg19 (α : 𝓞 (QuadraticAlgebra ℚ (-19) 0)) :
    (Algebra.norm ℤ α).natAbs ≠ 2 ∧ (Algebra.norm ℤ α).natAbs ≠ 3 := by
  have hsf : Squarefree (-19 : ℤ) := (Int.prime_iff_natAbs_prime.mpr (by decide)).squarefree
  obtain ⟨A, B, hAB⟩ := NumberField.exists_sq_sub_mul_sq_eq_four_mul_norm
    (QuadraticAlgebra.minpoly_integralSqrt_omega (d := -19))
    (QuadraticAlgebra.adjoin_integralSqrt_omega (d := -19)) hsf α
  change A ^ 2 - -19 * B ^ 2 = 4 * Algebra.norm ℤ α at hAB
  have hAB' : A ^ 2 + 19 * B ^ 2 = 4 * Algebra.norm ℤ α := by omega
  have hn : 0 ≤ Algebra.norm ℤ α := by
    have h4 : 0 ≤ 4 * Algebra.norm ℤ α := by rw [← hAB']; positivity
    omega
  have hnat : ((Algebra.norm ℤ α).natAbs : ℤ) = Algebra.norm ℤ α := Int.natAbs_of_nonneg hn
  exact ⟨fun h2 ↦ sq_add_nineteen_mul_sq_ne (A := A) (B := B) (Or.inl rfl) (by omega),
    fun h3 ↦ sq_add_nineteen_mul_sq_ne (A := A) (B := B) (Or.inr rfl) (by omega)⟩

private lemma mul_dedekindHasse_norm_sqrtNeg19 :
    (∀ a : 𝓞 (QuadraticAlgebra ℚ (-19) 0), (Algebra.norm ℤ a).natAbs = 0 ↔ a = 0) ∧
      (Algebra.norm ℤ (1 : 𝓞 (QuadraticAlgebra ℚ (-19) 0))).natAbs = 1 ∧
      (∀ a b : 𝓞 (QuadraticAlgebra ℚ (-19) 0),
        (Algebra.norm ℤ (a * b)).natAbs = (Algebra.norm ℤ a).natAbs * (Algebra.norm ℤ b).natAbs) ∧
      ∀ a b : 𝓞 (QuadraticAlgebra ℚ (-19) 0), b ≠ 0 →
        b ∣ a ∨ ∃ s t, 0 < (Algebra.norm ℤ (s * a + t * b)).natAbs ∧
          (Algebra.norm ℤ (s * a + t * b)).natAbs < (Algebra.norm ℤ b).natAbs := by
  have : IsPrincipalIdealRing (𝓞 (QuadraticAlgebra ℚ (-19) 0)) := isPrincipalIdealRing_sqrtNeg19
  refine ⟨fun a ↦ by rw [Int.natAbs_eq_zero, Algebra.norm_eq_zero_iff], by simp,
    fun a b ↦ by rw [map_mul, Int.natAbs_mul], fun a b hb ↦ ?_⟩
  let I : Ideal (𝓞 (QuadraticAlgebra ℚ (-19) 0)) := Ideal.span {a, b}
  obtain ⟨g, hg⟩ := IsPrincipalIdealRing.principal I
  change Ideal.span ({a, b} : Set _) = Ideal.span ({g} : Set _) at hg
  have haI : a ∈ Ideal.span ({g} : Set _) := by
    rw [← hg]; exact Ideal.subset_span (Set.mem_insert a {b})
  have hbI : b ∈ Ideal.span ({g} : Set _) := by
    rw [← hg]; exact Ideal.subset_span (Set.mem_insert_of_mem a (Set.mem_singleton b))
  obtain ⟨c, hbc⟩ := Ideal.mem_span_singleton.mp hbI
  have hg0 : g ≠ 0 := left_ne_zero_of_mul (hbc ▸ hb)
  have hc0 : c ≠ 0 := right_ne_zero_of_mul (hbc ▸ hb)
  by_cases hcu : IsUnit c
  · left
    obtain ⟨d, had⟩ := Ideal.mem_span_singleton.mp haI
    obtain ⟨u, rfl⟩ := hcu
    refine ⟨↑u⁻¹ * d, ?_⟩
    calc
      a = g * d := had
      _ = (g * ↑u) * (↑u⁻¹ * d) := by rw [mul_assoc, Units.mul_inv_cancel_left]
      _ = b * (↑u⁻¹ * d) := by rw [← hbc]
  · right
    have hgI : g ∈ Ideal.span ({a, b} : Set _) := by
      rw [hg]; exact Ideal.mem_span_singleton_self g
    rw [Ideal.mem_span_pair] at hgI
    obtain ⟨s, t, hst⟩ := hgI
    have hgpos : 0 < (Algebra.norm ℤ g).natAbs :=
      Nat.pos_of_ne_zero (by rw [Int.natAbs_ne_zero]; exact mt Algebra.norm_eq_zero_iff.mp hg0)
    have hcgt : 1 < (Algebra.norm ℤ c).natAbs :=
      one_lt_natAbs_norm_of_ne_zero_of_not_isUnit hc0 hcu
    refine ⟨s, t, ?_, ?_⟩
    · simpa [hst] using hgpos
    · rw [hst, hbc, map_mul, Int.natAbs_mul]
      nlinarith

/-- Every unit of $\mathcal{O}_{\mathbb{Q}(\sqrt{-19})}$ is $\pm 1$. -/
theorem units_eq_one_or_neg_one_sqrtNeg19 (u : (𝓞 (QuadraticAlgebra ℚ (-19) 0))ˣ) :
    u = 1 ∨ u = -1 := by
  have : NumberField.IsTotallyComplex (QuadraticAlgebra ℚ (-19) 0) :=
    isTotallyComplex_sqrtNeg19
  exact TauCeti.NumberField.Units.eq_one_or_neg_one_of_isTotallyComplex finrank_sqrtNeg19
    (by rw [discr_sqrtNeg19]; decide)
    (by rw [discr_sqrtNeg19]; decide) u

/-- The unit group $\mathcal{O}_{\mathbb{Q}(\sqrt{-19})}^\times$ has cardinality $2$. -/
theorem natCard_units_sqrtNeg19 :
    Nat.card (𝓞 (QuadraticAlgebra ℚ (-19) 0))ˣ = 2 := by
  have : NumberField.IsTotallyComplex (QuadraticAlgebra ℚ (-19) 0) :=
    isTotallyComplex_sqrtNeg19
  rw [TauCeti.NumberField.Units.card_units_of_isTotallyComplex_of_discr finrank_sqrtNeg19,
    discr_sqrtNeg19]
  decide

/-- The ring of integers $\mathcal{O}_{\mathbb{Q}(\sqrt{-19})}$ admits no universal side
divisor. -/
theorem no_universalSideDivisor_sqrtNeg19 :
    ¬ ∃ x : 𝓞 (QuadraticAlgebra ℚ (-19) 0), IsUniversalSideDivisor x := by
  rintro ⟨x, hx⟩
  have hcard : Nat.card (𝓞 (QuadraticAlgebra ℚ (-19) 0))ˣ = 2 := natCard_units_sqrtNeg19
  have hfin : Finite (𝓞 (QuadraticAlgebra ℚ (-19) 0))ˣ :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; decide)
  have hqle : Nat.card (𝓞 (QuadraticAlgebra ℚ (-19) 0) ⧸ Ideal.span ({x} : Set _)) ≤ 3 := by
    have := hx.natCard_quotient_span_le
    omega
  have hgt : 1 < (Algebra.norm ℤ x).natAbs :=
    one_lt_natAbs_norm_of_ne_zero_of_not_isUnit hx.ne_zero hx.not_isUnit
  have hnorm_card :
      (Algebra.norm ℤ x).natAbs =
        Nat.card (𝓞 (QuadraticAlgebra ℚ (-19) 0) ⧸ Ideal.span ({x} : Set _)) := by
    rw [← Ideal.absNorm_span_singleton x,
      Ideal.absNorm_of_ne_bot (mt Ideal.span_singleton_eq_bot.mp hx.ne_zero),
      Submodule.cardQuot_apply]
  obtain ⟨hne2, hne3⟩ := natAbs_norm_ne_two_and_ne_three_sqrtNeg19 x
  omega

/-- On $\mathcal{O}_{\mathbb{Q}(\sqrt{-19})}$, the first derived set equals the zeroth derived
set. -/
theorem motzkinDerivedSet_one_eq_zero_sqrtNeg19 :
    motzkinDerivedSet (𝓞 (QuadraticAlgebra ℚ (-19) 0)) 1 =
      motzkinDerivedSet (𝓞 (QuadraticAlgebra ℚ (-19) 0)) 0 :=
  motzkinDerivedSet_one_eq_zero_of_no_universalSideDivisor no_universalSideDivisor_sqrtNeg19

/-- On $\mathcal{O}_{\mathbb{Q}(\sqrt{-19})}$, every transfinite derived set collapses to the
unit group $\{\pm 1\}$. -/
theorem motzkinDerivedSet_eq_units_sqrtNeg19 (α : Ordinal.{0}) :
    motzkinDerivedSet (𝓞 (QuadraticAlgebra ℚ (-19) 0)) α =
      {u : 𝓞 (QuadraticAlgebra ℚ (-19) 0) | IsUnit u} :=
  motzkinDerivedSet_eq_units_of_no_universalSideDivisor no_universalSideDivisor_sqrtNeg19 α

/-- **Non-Euclidean PID Witness $\mathcal{O}_{\mathbb{Q}(\sqrt{-19})}$**:
$\mathcal{O}_{\mathbb{Q}(\sqrt{-19})} \cong \mathbb{Z}[(1 + \sqrt{-19})/2]$ is a principal ideal
domain admitting a multiplicative Dedekind–Hasse norm, yet it has no universal side divisor, is
not transfinite Euclidean, and admits no compatible `EuclideanDomain` structure. -/
theorem motzkinSideDivisor_sqrtNeg19_notEuclidean :
    IsPrincipalIdealRing (𝓞 (QuadraticAlgebra ℚ (-19) 0)) ∧
      (∃ φ : 𝓞 (QuadraticAlgebra ℚ (-19) 0) → ℕ,
        (∀ a, φ a = 0 ↔ a = 0) ∧ φ 1 = 1 ∧ (∀ a b, φ (a * b) = φ a * φ b) ∧
          ∀ a b, b ≠ 0 → b ∣ a ∨ ∃ s t, 0 < φ (s * a + t * b) ∧ φ (s * a + t * b) < φ b) ∧
      (¬ ∃ x : 𝓞 (QuadraticAlgebra ℚ (-19) 0), IsUniversalSideDivisor x) ∧
      ¬ IsTransfiniteEuclidean (𝓞 (QuadraticAlgebra ℚ (-19) 0)) ∧
      IsEmpty {E : EuclideanDomain (𝓞 (QuadraticAlgebra ℚ (-19) 0)) //
        E.toCommRing = (inferInstance : CommRing (𝓞 (QuadraticAlgebra ℚ (-19) 0)))} := by
  obtain ⟨hnotEuc, hempty⟩ :=
    pidUniversalSideDivisor_implies_nonEuclidean
      (NumberField.RingOfIntegers.not_isField (QuadraticAlgebra ℚ (-19) 0))
      no_universalSideDivisor_sqrtNeg19
  exact ⟨isPrincipalIdealRing_sqrtNeg19,
    ⟨fun α ↦ (Algebra.norm ℤ α).natAbs, mul_dedekindHasse_norm_sqrtNeg19⟩,
    no_universalSideDivisor_sqrtNeg19, hnotEuc, hempty⟩

/-- Concrete positive witness: $2 \in \mathbb{Z}$ is a universal side divisor. -/
theorem isUniversalSideDivisor_int_two : IsUniversalSideDivisor (2 : ℤ) := by
  refine ⟨by decide, ?_, fun a ↦ ⟨a / 2, a % 2, ?_, ?_⟩⟩
  · rw [Int.isUnit_iff]
    omega
  · omega
  · rcases Int.emod_two_eq_zero_or_one a with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (h1 ▸ isUnit_one)

/-- Concrete positive witness: $\mathbb{Z}$ is transfinite Euclidean. -/
theorem isTransfiniteEuclidean_int : IsTransfiniteEuclidean ℤ :=
  isTransfiniteEuclidean_of_euclideanDomain ℤ

/-- Concrete evaluation: `motzkinMinimalOrd ℤ 1 = 0`. -/
theorem motzkinMinimalOrd_int_one : motzkinMinimalOrd ℤ 1 = 0 :=
  (motzkinMinimalOrd_eq_zero_iff_isUnit isTransfiniteEuclidean_int one_ne_zero).mpr isUnit_one

/-- Concrete evaluation: `motzkinMinimalOrd ℤ 2 = 1`. -/
theorem motzkinMinimalOrd_int_two : motzkinMinimalOrd ℤ 2 = 1 := by
  have h2mem1 : (2 : ℤ) ∈ motzkinDerivedSet ℤ 1 :=
    (isUniversalSideDivisor_iff_mem_motzkinDerivedSet_one.mp isUniversalSideDivisor_int_two).1
  have hle1 : motzkinMinimalOrd ℤ 2 ≤ 1 :=
    (motzkinMinimalOrd_le_iff ⟨1, h2mem1⟩ 1).mpr h2mem1
  have hne0 : motzkinMinimalOrd ℤ 2 ≠ 0 := by
    intro h0
    have hu : IsUnit (2 : ℤ) :=
      (motzkinMinimalOrd_eq_zero_iff_isUnit isTransfiniteEuclidean_int (by decide)).mp h0
    exact isUniversalSideDivisor_int_two.not_isUnit hu
  have hpos : (0 : Ordinal.{0}) < motzkinMinimalOrd ℤ 2 :=
    pos_iff_ne_zero.mpr hne0
  have hge1 : (1 : Ordinal.{0}) ≤ motzkinMinimalOrd ℤ 2 := by
    simpa [Order.succ_eq_add_one] using Order.succ_le_of_lt hpos
  exact le_antisymm hle1 hge1

/-- Every field $K$ is transfinite Euclidean. -/
theorem isTransfiniteEuclidean_field (K : Type u) [Field K] : IsTransfiniteEuclidean K := by
  refine ⟨fun _ ↦ 0, fun a b hb ↦ ⟨a * b⁻¹, 0, ?_, Or.inl rfl⟩⟩
  rw [add_zero, mul_assoc, inv_mul_cancel₀ hb, mul_one]

/-- On any field $K$, the zeroth derived set already equals $K \setminus \{0\}$. -/
theorem motzkinDerivedSet_field_zero (K : Type u) [Field K] :
    motzkinDerivedSet K 0 = {x : K | x ≠ 0} := by
  ext x
  rw [mem_motzkinDerivedSet_zero_iff, Set.mem_ofPred_eq]
  exact isUnit_iff_ne_zero

/-- On any field $K$, the minimal transfinite Euclidean ordinal vanishes identically. -/
theorem motzkinMinimalOrd_field (K : Type u) [Field K] (x : K) :
    motzkinMinimalOrd K x = 0 := by
  by_cases hx : x = 0
  · rw [hx, motzkinMinimalOrd_zero]
  · exact (motzkinMinimalOrd_eq_zero_iff_isUnit (isTransfiniteEuclidean_field K) hx).mpr
      (isUnit_iff_ne_zero.mpr hx)

end ConcreteWitnesses

end PaperLib.RingTheory.PrincipalIdealDomain
