module

public import PaperLib.GroupTheory.Semigroup.TransformationSemigroup
public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Computability.DFA

import Mathlib.Algebra.Group.Submonoid.Operations
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Algebra.Group.Units.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.GroupTheory.Congruence.Hom
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Logic.Equiv.Defs
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.TFAE

/-!
# Aperiodic Finite Monoids, Syntactic Monoids, and Eilenberg Pseudovarieties

This module develops finite monoid $\omega$-powers, the equivalence between aperiodicity and
$\mathcal{H}$-triviality, syntactic congruences and monoids on `FreeMonoid`, the
Myhill–Nerode / Kleene–Eilenberg finiteness theorem for regular languages, monoid divisibility,
pseudovarieties of finite monoids, Eilenberg closure properties for syntactic monoids, and
concrete syntactic monoid separation witnesses, all under standard Lean axioms:

1. **Finite monoid $\omega$-powers and aperiodicity (`omegaPow`,
   `aperiodicMonoid_hTrivial_omegaIdempotent_iff`)**:
   the canonical idempotent power $x^\omega = x^{|M|!}$, uniqueness in $\langle x \rangle$,
   homomorphism compatibility, and the four-way equivalence among `Semigroup.IsAperiodic M`,
   `Semigroup.IsCombinatorial M` ($\mathcal{H}$-triviality), $x^{\omega + 1} = x^\omega$, and
   threshold power stabilization.
2. **Syntactic congruences, syntactic monoids, and Kleene–Myhill–Nerode (`syntacticCon`,
   `SyntacticMonoid`, `isFinite_syntacticMonoid_iff_exists_dfa`,
   `isRegular_iff_finite_syntacticMonoid`)**:
   syntactic quotients of `FreeMonoid A`, the universal syntactic division theorem, and the
   equivalence between finiteness of the syntactic monoid and recognizability by a finite `DFA`.
3. **Monoid divisibility, pseudovarieties, and Eilenberg closure (`MonoidDivides`,
   `MonoidPseudovariety`, `aperiodicPseudovariety`, `finiteGroupsPseudovariety`,
   `commFiniteMonoids`, `semilatticePseudovariety`)**:
   canonical pseudovarieties, structural inclusions and trivial intersection of aperiodics with
   finite groups, and Eilenberg's Boolean, quotient, and inverse-morphism closure theorems for
   syntactic monoids.
4. **Concrete syntactic monoid separation witnesses (`langABStar`, `langEvenParity`)**:
   the $5$-element non-commutative aperiodic syntactic monoid of $a^* b^*$ and the $2$-element
   group syntactic monoid $\mathbb{Z}/2\mathbb{Z}$ of the even-parity language.
-/

public section

namespace GroupTheory.SteinbergEilenbergWreath

universe u v w

/-! ### 1. Finite Monoid $\omega$-Powers and Aperiodic / $\mathcal{H}$-Trivial Equivalence -/

section OmegaPowAndAperiodicity

/-- Canonical $\omega$-power `x ^ (Nat.card M).factorial` of an element `x` in a finite monoid
`M`. -/
@[expose] noncomputable def omegaPow {M : Type*} [Monoid M] [Finite M] (x : M) : M :=
  let _ : Fintype M := Fintype.ofFinite M
  x ^ (Fintype.card M).factorial

lemma omegaPow_def {M : Type*} [Monoid M] [Finite M] (x : M) :
    omegaPow x = x ^ (Nat.card M).factorial := by
  let _ : Fintype M := Fintype.ofFinite M
  simp only [omegaPow, Nat.card_eq_fintype_card]

@[simp, grind =]
theorem omegaPow_one {M : Type*} [Monoid M] [Finite M] : omegaPow (1 : M) = 1 := by
  rw [omegaPow_def, one_pow]

/-- `omegaPow x` commutes with `x`. -/
theorem omegaPow_mul_comm {M : Type*} [Monoid M] [Finite M] (x : M) :
    omegaPow x * x = x * omegaPow x := by
  rw [omegaPow_def, ← pow_succ, ← pow_succ']

/-- If `x ^ (n + 1) = x ^ n` in a monoid, then `x ^ (n + k) = x ^ n` for every `k : ℕ`. -/
theorem pow_add_eq_of_pow_succ_eq {M : Type*} [Monoid M] {x : M} {n : ℕ}
    (h : x ^ (n + 1) = x ^ n) (k : ℕ) : x ^ (n + k) = x ^ n := by
  induction k with
  | zero => simp only [add_zero]
  | succ k ih => rw [← add_assoc, pow_succ, ih, ← pow_succ, h]

private lemma index_add_period_le_card {M : Type*} [Monoid M] [Finite M] {x : M} {m r : ℕ+}
    (hm : Semigroup.HasIndexPeriod x m r) : (m : ℕ) + (r : ℕ) - 1 ≤ Nat.card M := by
  classical
  let _ : Fintype M := Fintype.ofFinite M
  let f : Fin ((m : ℕ) + (r : ℕ) - 1) → M := fun i ↦ Semigroup.ppow x ⟨i.1 + 1, Nat.succ_pos _⟩
  have hfinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    wlog hlt : i.1 < j.1 generalizing i j
    · exact this hij.symm (Ne.symm hne)
        (lt_of_le_of_ne (le_of_not_gt hlt) (Fin.val_ne_of_ne (Ne.symm hne)))
    let a : ℕ+ := ⟨i.1 + 1, Nat.succ_pos _⟩
    let d : ℕ+ := ⟨j.1 - i.1, Nat.sub_pos_of_lt hlt⟩
    have had : a + d = ⟨j.1 + 1, Nat.succ_pos _⟩ :=
      PNat.eq (by change i.1 + 1 + (j.1 - i.1) = j.1 + 1; omega)
    have hpp_ad : Semigroup.ppow x a = Semigroup.ppow x (a + d) := by
      simpa only [f, had] using hij
    have hma : m ≤ a := hm.2.1 a d hpp_ad
    have ha_lt : (a : ℕ) < (m : ℕ) + (a : ℕ) * (r : ℕ) := by
      have hm_pos := m.pos
      have har := Nat.le_mul_of_pos_right (a : ℕ) r.pos
      omega
    let c : ℕ+ := ⟨(m : ℕ) + (a : ℕ) * (r : ℕ) - (a : ℕ), Nat.sub_pos_of_lt ha_lt⟩
    have hac : a + c = m + a * r := PNat.eq (by
      change (a : ℕ) + ((m : ℕ) + (a : ℕ) * (r : ℕ) - (a : ℕ)) = (m : ℕ) + (a : ℕ) * (r : ℕ)
      omega)
    have hadc : a + d + c = (m + d) + a * r := PNat.eq (by
      change (a : ℕ) + (d : ℕ) + ((m : ℕ) + (a : ℕ) * (r : ℕ) - (a : ℕ)) =
        (m : ℕ) + (d : ℕ) + (a : ℕ) * (r : ℕ)
      omega)
    have hmd_eq : Semigroup.ppow x m = Semigroup.ppow x (m + d) := by
      calc Semigroup.ppow x m = Semigroup.ppow x (m + a * r) :=
            (Semigroup.ppow_add_mul_eq_of_le hm.1 le_rfl a).symm
        _ = Semigroup.ppow x (a + c) := by rw [hac]
        _ = Semigroup.ppow x (a + d) * Semigroup.ppow x c := by rw [Semigroup.ppow_add, hpp_ad]
        _ = Semigroup.ppow x ((m + d) + a * r) := by rw [← Semigroup.ppow_add, hadc]
        _ = Semigroup.ppow x (m + d) :=
          Semigroup.ppow_add_mul_eq_of_le hm.1
            ((PNat.coe_le_coe _ _).mp (by simp only [PNat.add_coe]; omega)) a
    have hrd := hm.2.2 d hmd_eq
    have : (m : ℕ) ≤ i.1 + 1 := hma
    have : (r : ℕ) ≤ j.1 - i.1 := hrd
    omega
  simpa only [Nat.card_eq_fintype_card, Fintype.card_fin] using
    Fintype.card_le_of_injective f hfinj

/-- In any finite monoid `M`, `omegaPow x = x ^ |M|!` is idempotent. -/
theorem isIdempotentElem_omegaPow {M : Type*} [Monoid M] [Finite M] (x : M) :
    IsIdempotentElem (omegaPow x) := by
  obtain ⟨m, r, hmr⟩ :=
    Semigroup.exists_hasIndexPeriod_iff_finite_closure_singleton.mpr
      (Subtype.finite (p := (· ∈ Subsemigroup.closure ({x} : Set M))))
  have hbound := index_add_period_le_card hmr
  have hm_pos := m.pos
  have hr_pos := r.pos
  let d : ℕ+ := ⟨(Nat.card M).factorial, Nat.factorial_pos _⟩
  have hmd : m ≤ d :=
    (PNat.coe_le_coe _ _).mp
      ((by omega : (m : ℕ) ≤ Nat.card M).trans (Nat.self_le_factorial _))
  have hrd : (r : ℕ) ∣ (d : ℕ) := Nat.dvd_factorial hr_pos (by omega)
  have hid := Semigroup.isIdempotentElem_ppow_of_dvd hmr.1 hmd hrd
  rw [Semigroup.ppow_eq_pow] at hid
  rw [omegaPow_def]
  exact hid

@[simp]
theorem omegaPow_mul_omegaPow {M : Type*} [Monoid M] [Finite M] (x : M) :
    omegaPow x * omegaPow x = omegaPow x :=
  (isIdempotentElem_omegaPow x).eq

/-- `omegaPow x` is the unique idempotent element in the monogenic subsemigroup
$\langle x \rangle$. -/
theorem omegaPow_eq_of_isIdempotentElem_mem_closure {M : Type*} [Monoid M] [Finite M]
    {x e : M} (he_mem : e ∈ Subsemigroup.closure ({x} : Set M)) (he_idem : IsIdempotentElem e) :
    e = omegaPow x := by
  let d : ℕ+ := ⟨(Nat.card M).factorial, Nat.factorial_pos _⟩
  exact Semigroup.isIdempotentElem_eq_of_mem_closure_singleton he_mem he_idem
    (Semigroup.mem_closure_singleton_iff_exists_ppow.mpr
      ⟨d, by rw [Semigroup.ppow_eq_pow, omegaPow_def]; rfl⟩)
    (isIdempotentElem_omegaPow x)

/-- Semigroup homomorphisms between finite monoids commute with `omegaPow`. -/
theorem map_omegaPow {M N : Type*} [Monoid M] [Finite M] [Monoid N] [Finite N]
    (f : M →ₙ* N) (x : M) : f (omegaPow x) = omegaPow (f x) := by
  let d : ℕ+ := ⟨(Nat.card M).factorial, Nat.factorial_pos _⟩
  refine omegaPow_eq_of_isIdempotentElem_mem_closure
    (Semigroup.mem_closure_singleton_iff_exists_ppow.mpr
      ⟨d, by rw [← Semigroup.map_ppow, Semigroup.ppow_eq_pow, omegaPow_def]; rfl⟩) ?_
  change f (omegaPow x) * f (omegaPow x) = f (omegaPow x)
  rw [← map_mul, omegaPow_mul_omegaPow]

private lemma greenH_of_mem_isSubgroupSet {M : Type*} [Monoid M] {G : Set M}
    (hG : Semigroup.IsSubgroupSet G) {x y : M} (hx : x ∈ G) (hy : y ∈ G) :
    Semigroup.GreenH x y := by
  obtain ⟨e, _, _, hid, _, hinv⟩ := hG
  obtain ⟨y', _, hyy', hy'y⟩ := hinv y hy
  obtain ⟨x', _, hxx', hx'x⟩ := hinv x hx
  exact ⟨Semigroup.greenL_monoid_iff.mpr
      ⟨⟨x * y', by rw [mul_assoc, hy'y, (hid x hx).2]⟩,
       ⟨y * x', by rw [mul_assoc, hx'x, (hid y hy).2]⟩⟩,
    Semigroup.greenR_monoid_iff.mpr
      ⟨⟨y' * x, by rw [← mul_assoc, hyy', (hid x hx).1]⟩,
       ⟨x' * y, by rw [← mul_assoc, hxx', (hid y hy).1]⟩⟩⟩

private lemma greenH_right_pow_cancel {M : Type*} [Monoid M] {a b s t : M}
    (hab : Semigroup.GreenH a b) (hbs : b * s = a) (hat : a * t = b) :
    ∀ k : ℕ, ∀ x : M, Semigroup.GreenH x a →
      Semigroup.GreenH (x * s ^ k) a ∧ (x * s ^ k) * t ^ k = x := by
  intro k
  induction k with
  | zero =>
    intro x hx
    exact ⟨by simpa only [pow_zero, mul_one] using hx, by simp only [pow_zero, mul_one]⟩
  | succ k ih =>
    intro x hx
    obtain ⟨hkH, hk_eq⟩ := ih x hx
    obtain ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ := Semigroup.greenL_monoid_iff.mp (hkH.greenL.trans hab.greenL)
    have hxs_t : (x * s ^ k * s) * t = x * s ^ k := by
      calc (x * s ^ k * s) * t = (p * b * s) * t := by rw [hp]
        _ = p * (a * t) := by simp only [mul_assoc, hbs]
        _ = x * s ^ k := by rw [hat, hp]
    refine ⟨?_, ?_⟩
    · rw [pow_succ, ← mul_assoc]
      exact ⟨Semigroup.greenL_monoid_iff.mpr
          ⟨⟨p, by rw [← hp, mul_assoc, hbs]⟩, ⟨q, by rw [← mul_assoc, hq, hbs]⟩⟩,
        (hkH.greenR.symm.trans ⟨Semigroup.greenRLE_monoid_iff.mpr ⟨t, hxs_t⟩,
          Semigroup.greenRLE_monoid_iff.mpr ⟨s, rfl⟩⟩).symm⟩
    · calc (x * s ^ (k + 1)) * t ^ (k + 1)
          = (x * s ^ k * s * t) * t ^ k := by rw [pow_succ, pow_succ']; simp only [mul_assoc]
        _ = x := by rw [hxs_t, hk_eq]

/-- Four-way `List.TFAE` equivalence for finite monoids:
aperiodicity, combinatoriality ($\mathcal{H}$-triviality), the $\omega$-power identity
$x^{\omega + 1} = x^\omega$, and threshold power stabilization. -/
theorem aperiodicMonoid_hTrivial_omegaIdempotent_tfae (M : Type*) [Monoid M] [Finite M] :
    List.TFAE
      [Semigroup.IsAperiodic M,
        Semigroup.IsCombinatorial M,
        ∀ x : M, omegaPow x * x = omegaPow x,
        ∀ x : M, ∃ n : ℕ, x ^ (n + 1) = x ^ n] := by
  tfae_have 1 → 3 := fun hA x ↦ by
    obtain ⟨n, hn⟩ :=
      Semigroup.isPeriodic_and_isAperiodic_iff.mp ⟨Semigroup.IsPeriodic.of_finite M, hA⟩ x
    have hn_pow : x ^ ((n : ℕ) + 1) = x ^ (n : ℕ) := by
      simpa only [Semigroup.ppow_eq_pow, PNat.add_coe, PNat.one_coe] using hn
    have hpow_idem : (omegaPow x) ^ ((n : ℕ) + 1) = omegaPow x := by
      clear hn hn_pow
      induction (n : ℕ) with
      | zero => simp only [zero_add, pow_one]
      | succ k ih => rw [pow_succ, ih, omegaPow_mul_omegaPow]
    have hge : (n : ℕ) ≤ ((n : ℕ) + 1) * (Nat.card M).factorial := by
      have hmul := Nat.le_mul_of_pos_right ((n : ℕ) + 1) (Nat.factorial_pos (Nat.card M))
      omega
    have hstab : omegaPow x = x ^ (n : ℕ) := by
      rw [← hpow_idem, omegaPow_def, ← pow_mul, mul_comm (Nat.card M).factorial ((n : ℕ) + 1),
        show ((n : ℕ) + 1) * (Nat.card M).factorial =
          (n : ℕ) + (((n : ℕ) + 1) * (Nat.card M).factorial - (n : ℕ)) by omega,
        pow_add_eq_of_pow_succ_eq hn_pow]
    rw [hstab, ← pow_succ, hn_pow]
  tfae_have 3 → 2 := fun h3 a b hab ↦ by
    obtain ⟨⟨s, hbs⟩, ⟨t, hat⟩⟩ := Semigroup.greenR_monoid_iff.mp hab.greenR
    let N := (Nat.card M).factorial
    have hb_pow := (greenH_right_pow_cancel hab hbs hat N b hab.symm).2
    have ha_pow := (greenH_right_pow_cancel hab hbs hat N a (Semigroup.GreenH.refl a)).2
    symm
    calc b = (b * omegaPow s) * t ^ N := by rw [omegaPow_def]; exact hb_pow.symm
      _ = (b * (omegaPow s * s)) * t ^ N := by rw [h3 s]
      _ = ((b * s) * omegaPow s) * t ^ N := by rw [omegaPow_mul_comm s, ← mul_assoc]
      _ = (a * s ^ N) * t ^ N := by rw [hbs, omegaPow_def]
      _ = a := ha_pow
  tfae_have 2 → 1 := fun hC _ hG _ hx _ hy ↦ hC (greenH_of_mem_isSubgroupSet hG hx hy)
  tfae_have 3 → 4 := fun h3 x ↦ ⟨(Nat.card M).factorial, by rw [pow_succ, ← omegaPow_def, h3 x]⟩
  tfae_have 4 → 1 := fun h4 ↦ Semigroup.isAperiodic_of_forall_exists_ppow_succ_eq fun x ↦ by
    obtain ⟨n, hn⟩ := h4 x
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · refine ⟨1, ?_⟩
      simp only [Semigroup.ppow_eq_pow, PNat.add_coe, PNat.one_coe]
      rw [pow_zero, pow_one] at hn; rw [hn, one_pow, one_pow]
    · let m : ℕ+ := ⟨n, hn_pos⟩
      have hm : (m : ℕ) = n := rfl
      refine ⟨m, ?_⟩
      simpa only [Semigroup.ppow_eq_pow, PNat.add_coe, PNat.one_coe, hm] using hn
  tfae_finish

/-- Equivalence of `Semigroup.IsAperiodic`, `Semigroup.IsCombinatorial` ($\mathcal{H}$-triviality),
`omegaPow x * x = omegaPow x`, and threshold stabilization for finite monoids. -/
theorem aperiodicMonoid_hTrivial_omegaIdempotent_iff (M : Type*) [Monoid M] [Finite M] :
    (Semigroup.IsAperiodic M ↔ Semigroup.IsCombinatorial M) ∧
      (Semigroup.IsAperiodic M ↔ ∀ x : M, omegaPow x * x = omegaPow x) ∧
      (Semigroup.IsAperiodic M ↔ ∀ x : M, ∃ n : ℕ, x ^ (n + 1) = x ^ n) :=
  ⟨(aperiodicMonoid_hTrivial_omegaIdempotent_tfae M).out 1 2,
    (aperiodicMonoid_hTrivial_omegaIdempotent_tfae M).out 1 3,
    (aperiodicMonoid_hTrivial_omegaIdempotent_tfae M).out 1 4⟩

end OmegaPowAndAperiodicity

/-! ### 2. Syntactic Congruence, Syntactic Monoid, and Myhill–Nerode / Kleene -/

section SyntacticMonoidAndDFA

/-- The *syntactic congruence* $\equiv_L$ of a language $L \subseteq A^*$ on `FreeMonoid A`,
relating words $u, v$ that share all two-sided accepting contexts $x u y \in L \iff x v y \in L$. -/
@[expose] def syntacticCon {A : Type u} (L : Set (FreeMonoid A)) : Con (FreeMonoid A) where
  r u v := ∀ x y : FreeMonoid A, x * u * y ∈ L ↔ x * v * y ∈ L
  iseqv :=
    ⟨fun _ _ _ ↦ Iff.rfl, fun h x y ↦ (h x y).symm, fun h₁ h₂ x y ↦ (h₁ x y).trans (h₂ x y)⟩
  mul' {u₁ v₁ u₂ v₂} h₁ h₂ x y := by
    have hA : x * (u₁ * u₂) * y ∈ L ↔ x * (v₁ * u₂) * y ∈ L := by
      simpa only [mul_assoc] using h₁ x (u₂ * y)
    have hB : x * (v₁ * u₂) * y ∈ L ↔ x * (v₁ * v₂) * y ∈ L := by
      simpa only [mul_assoc] using h₂ (x * v₁) y
    exact hA.trans hB

lemma syntacticCon_def {A : Type u} (L : Set (FreeMonoid A)) (u v : FreeMonoid A) :
    syntacticCon L u v = (∀ x y : FreeMonoid A, x * u * y ∈ L ↔ x * v * y ∈ L) := rfl

@[simp, grind =]
theorem syntacticCon_iff {A : Type u} {L : Set (FreeMonoid A)} {u v : FreeMonoid A} :
    syntacticCon L u v ↔ ∀ x y : FreeMonoid A, x * u * y ∈ L ↔ x * v * y ∈ L := Iff.rfl

/-- The *syntactic monoid* $\mathrm{Synt}(L) = A^* / {\equiv_L}$ of a language
`L : Set (FreeMonoid A)`. -/
@[expose] def SyntacticMonoid {A : Type u} (L : Set (FreeMonoid A)) : Type u :=
  (syntacticCon L).Quotient

lemma SyntacticMonoid.def_eq {A : Type u} (L : Set (FreeMonoid A)) :
    SyntacticMonoid L = (syntacticCon L).Quotient := rfl

/-- Monoid instance on `SyntacticMonoid L` inherited from `(syntacticCon L).Quotient`. -/
instance instMonoidSyntacticMonoid {A : Type u} (L : Set (FreeMonoid A)) :
    Monoid (SyntacticMonoid L) :=
  inferInstanceAs (Monoid (syntacticCon L).Quotient)

/-- Canonical syntactic quotient homomorphism `A* →* SyntacticMonoid L`. -/
@[expose] def syntacticHom {A : Type u} (L : Set (FreeMonoid A)) :
    FreeMonoid A →* SyntacticMonoid L :=
  (syntacticCon L).mk'

lemma syntacticHom_def {A : Type u} (L : Set (FreeMonoid A)) :
    syntacticHom L = (syntacticCon L).mk' := rfl

/-- The canonical syntactic homomorphism `syntacticHom L` is surjective. -/
theorem syntacticHom_surjective {A : Type u} (L : Set (FreeMonoid A)) :
    Function.Surjective (syntacticHom L) :=
  Con.mk'_surjective

@[simp, grind =]
theorem syntacticHom_eq_iff {A : Type u} {L : Set (FreeMonoid A)} {u v : FreeMonoid A} :
    syntacticHom L u = syntacticHom L v ↔ syntacticCon L u v :=
  (syntacticCon L).eq

/-- `L` is saturated by `syntacticHom L`. -/
theorem mem_iff_syntacticHom_mem {A : Type u} (L : Set (FreeMonoid A)) (w : FreeMonoid A) :
    w ∈ L ↔ syntacticHom L w ∈ syntacticHom L '' L := by
  refine ⟨fun hw ↦ ⟨w, hw, rfl⟩, fun ⟨u, hu, huw⟩ ↦ ?_⟩
  have hcon := (syntacticHom_eq_iff.mp huw) 1 1
  rw [one_mul, mul_one, one_mul, mul_one] at hcon
  exact hcon.mp hu

/-- Complement invariance of the syntactic congruence: `syntacticCon Lᶜ = syntacticCon L`. -/
theorem syntacticCon_compl {A : Type u} (L : Set (FreeMonoid A)) :
    syntacticCon Lᶜ = syntacticCon L :=
  Con.ext fun _ _ ↦ forall₂_congr fun _ _ ↦ not_iff_not

/-- Canonical monoid isomorphism `SyntacticMonoid Lᶜ ≃* SyntacticMonoid L`. -/
def syntacticMonoidComplMulEquiv {A : Type u} (L : Set (FreeMonoid A)) :
    SyntacticMonoid Lᶜ ≃* SyntacticMonoid L :=
  Con.congr (MulEquiv.refl (FreeMonoid A)) (by rw [syntacticCon_compl]; rfl)

/-- Evaluation of `syntacticMonoidComplMulEquiv L` on a syntactic class. -/
@[simp, grind =]
theorem syntacticMonoidComplMulEquiv_apply {A : Type u} (L : Set (FreeMonoid A))
    (w : FreeMonoid A) :
    syntacticMonoidComplMulEquiv L (syntacticHom Lᶜ w) = syntacticHom L w := by
  dsimp [syntacticMonoidComplMulEquiv]; rfl

/-- Inverse evaluation of `syntacticMonoidComplMulEquiv L` on a syntactic class. -/
@[simp, grind =]
theorem syntacticMonoidComplMulEquiv_symm_apply {A : Type u} (L : Set (FreeMonoid A))
    (w : FreeMonoid A) :
    (syntacticMonoidComplMulEquiv L).symm (syntacticHom L w) = syntacticHom Lᶜ w := by
  dsimp [syntacticMonoidComplMulEquiv]; rfl

/-- A monoid `M` *divides* a monoid `N` (`MonoidDivides M N`) if `M` is a monoid homomorphic
image of a submonoid of `N`. -/
@[expose] def MonoidDivides (M : Type u) (N : Type v) [Monoid M] [Monoid N] : Prop :=
  ∃ (U : Submonoid N) (φ : U →* M), Function.Surjective φ

lemma monoidDivides_def (M : Type u) (N : Type v) [Monoid M] [Monoid N] :
    MonoidDivides M N = ∃ (U : Submonoid N) (φ : U →* M), Function.Surjective φ := rfl

@[simp, grind =]
theorem monoidDivides_iff {M : Type u} {N : Type v} [Monoid M] [Monoid N] :
    MonoidDivides M N ↔ ∃ (U : Submonoid N) (φ : U →* M), Function.Surjective φ := Iff.rfl

/-- Every monoid divisor is a semigroup divisor (`MonoidDivides M N → Semigroup.Divides M N`). -/
theorem MonoidDivides.toSemigroupDivides {M : Type u} {N : Type v} [Monoid M] [Monoid N]
    (h : MonoidDivides M N) : Semigroup.Divides M N :=
  let ⟨U, φ, hφ⟩ := h; ⟨U.toSubsemigroup, φ.toMulHom, hφ⟩

private lemma ker_le_syntacticCon {A : Type u} {M : Type v} [Monoid M] {L : Set (FreeMonoid A)}
    (φ : FreeMonoid A →* M) (P : Set M) (hL : φ ⁻¹' P = L) : Con.ker φ ≤ syntacticCon L := by
  intro u v huv x y
  have hxy : φ (x * u * y) = φ (x * v * y) := by
    rw [map_mul, map_mul, map_mul, map_mul, Con.ker_apply.mp huv]
  change x * u * y ∈ L ↔ x * v * y ∈ L
  rw [← hL, Set.mem_preimage, Set.mem_preimage, hxy]

/-- Universal syntactic division (recognizing homomorphism): if `φ : FreeMonoid A →* M`
recognizes `L` (`φ ⁻¹' P = L`), then `MonoidDivides (SyntacticMonoid L) M`. -/
theorem monoidDivides_syntacticMonoid_of_recognizes {A : Type u} {M : Type v} [Monoid M]
    {L : Set (FreeMonoid A)} (φ : FreeMonoid A →* M) (P : Set M) (hL : φ ⁻¹' P = L) :
    MonoidDivides (SyntacticMonoid L) M := by
  have hle := ker_le_syntacticCon φ P hL
  let q : (Con.ker φ).Quotient →* SyntacticMonoid L := (Con.ker φ).map (syntacticCon L) hle
  have hq : Function.Surjective q := fun s ↦ by
    obtain ⟨w, rfl⟩ := syntacticHom_surjective L s
    exact ⟨(Con.ker φ).mk' w, Con.map_apply hle w⟩
  let e : MonoidHom.mrange φ ≃* (Con.ker φ).Quotient := (Con.quotientKerEquivRange φ).symm
  exact ⟨MonoidHom.mrange φ, q.comp e.toMonoidHom, hq.comp e.surjective⟩

/-- Surjective recognition yields a direct surjective homomorphism `M →* SyntacticMonoid L`. -/
theorem exists_surjective_hom_syntacticMonoid_of_recognizes {A : Type u} {M : Type v} [Monoid M]
    {L : Set (FreeMonoid A)} (φ : FreeMonoid A →* M) (hsurj : Function.Surjective φ)
    (P : Set M) (hL : φ ⁻¹' P = L) :
    ∃ ψ : M →* SyntacticMonoid L, Function.Surjective ψ ∧ ψ.comp φ = syntacticHom L := by
  have hle := ker_le_syntacticCon φ P hL
  let q : (Con.ker φ).Quotient →* SyntacticMonoid L := (Con.ker φ).map (syntacticCon L) hle
  have hq : Function.Surjective q := fun s ↦ by
    obtain ⟨w, rfl⟩ := syntacticHom_surjective L s
    exact ⟨(Con.ker φ).mk' w, Con.map_apply hle w⟩
  let e : M ≃* (Con.ker φ).Quotient := (Con.quotientKerEquivOfSurjective φ hsurj).symm
  let ψ : M →* SyntacticMonoid L := q.comp e.toMonoidHom
  have hψ : Function.Surjective ψ := hq.comp e.surjective
  refine ⟨ψ, hψ, FreeMonoid.hom_eq fun a ↦ ?_⟩
  change q (e (φ (FreeMonoid.of a))) = syntacticHom L (FreeMonoid.of a)
  have heφ : e (φ (FreeMonoid.of a)) = (Con.ker φ).mk' (FreeMonoid.of a) :=
    (Con.quotientKerEquivOfSurjective φ hsurj).injective (by rw [MulEquiv.apply_symm_apply]; rfl)
  rw [heφ]; exact Con.map_apply hle (FreeMonoid.of a)

/-- **Universal Syntactic Division Theorem**: a monoid `M` recognizes `L` if and only if
`SyntacticMonoid L` divides `M` in the monoid sense (`MonoidDivides (SyntacticMonoid L) M`). -/
theorem monoidDivides_syntacticMonoid_iff {A : Type u} {M : Type v} [Monoid M]
    (L : Set (FreeMonoid A)) :
    MonoidDivides (SyntacticMonoid L) M ↔ ∃ (φ : FreeMonoid A →* M) (P : Set M), φ ⁻¹' P = L := by
  refine ⟨fun ⟨U, ψ, hψ⟩ ↦ ?_,
    fun ⟨φ, P, hL⟩ ↦ monoidDivides_syntacticMonoid_of_recognizes φ P hL⟩
  classical
  let φU : FreeMonoid A →* U :=
    FreeMonoid.lift fun a ↦ Classical.choose (hψ (syntacticHom L (.of a)))
  have hcomp : ψ.comp φU = syntacticHom L := FreeMonoid.hom_eq fun a ↦ by
    change ψ (φU (FreeMonoid.of a)) = syntacticHom L (FreeMonoid.of a)
    rw [FreeMonoid.lift_eval_of]
    exact Classical.choose_spec (hψ (syntacticHom L (FreeMonoid.of a)))
  refine ⟨U.subtype.comp φU, Subtype.val '' (ψ ⁻¹' (syntacticHom L '' L)), Set.ext fun w ↦ ?_⟩
  simp only [Set.mem_preimage, MonoidHom.comp_apply, Submonoid.coe_subtype]
  refine ⟨fun ⟨u, hu, huval⟩ ↦ ?_, fun hw ↦ ⟨φU w, ?_, rfl⟩⟩
  · have hmem : ψ (φU w) ∈ syntacticHom L '' L := Subtype.ext huval ▸ hu
    have hmem' : (ψ.comp φU) w ∈ syntacticHom L '' L := hmem
    rw [hcomp] at hmem'
    exact (mem_iff_syntacticHom_mem L w).mpr hmem'
  · have hmem' : (ψ.comp φU) w ∈ syntacticHom L '' L := by
      rw [hcomp]; exact (mem_iff_syntacticHom_mem L w).mp hw
    exact hmem'

/-- Transition monoid homomorphism of a `DFA A σ` into `Semigroup.EndRight σ`. -/
def transitionMonoidHom {A : Type u} {σ : Type v} (M : DFA A σ) :
    FreeMonoid A →* Semigroup.EndRight σ :=
  FreeMonoid.lift fun a ↦ Semigroup.EndRight.of σ (fun q ↦ M.step q a)

@[simp]
theorem transitionMonoidHom_unop_apply {A : Type u} {σ : Type v} (M : DFA A σ)
    (w : FreeMonoid A) (q : σ) :
    (transitionMonoidHom M w).unop q = M.evalFrom q w.toList := by
  induction w using FreeMonoid.inductionOn' generalizing q with
  | one => rw [map_one, Semigroup.EndRight.one_apply, FreeMonoid.toList_one, DFA.evalFrom_nil]
  | of_mul a w ih =>
    rw [map_mul, Semigroup.EndRight.mul_apply, FreeMonoid.toList_mul, FreeMonoid.toList_of,
      List.singleton_append, DFA.evalFrom_cons, ih]; rfl

/-- **Myhill–Nerode / Kleene–Eilenberg Finite Syntactic Monoid Theorem** (on `Set (FreeMonoid A)`):
`SyntacticMonoid L` is finite if and only if `L` is accepted by a finite `DFA`. -/
theorem isFinite_syntacticMonoid_iff_exists_dfa {A : Type u} (L : Set (FreeMonoid A)) :
    Finite (SyntacticMonoid L) ↔
      ∃ (σ : Type) (_ : Fintype σ) (M : DFA A σ), M.accepts = FreeMonoid.toList '' L := by
  constructor
  · intro hfin
    classical
    let _ : Fintype (SyntacticMonoid L) := Fintype.ofFinite (SyntacticMonoid L)
    let e : SyntacticMonoid L ≃ Fin (Fintype.card (SyntacticMonoid L)) := Fintype.equivFin _
    let M : DFA A (Fin (Fintype.card (SyntacticMonoid L))) :=
      { step := fun q a ↦ e (e.symm q * syntacticHom L (FreeMonoid.of a))
        start := e 1
        accept := {q | e.symm q ∈ syntacticHom L '' L} }
    have heval : ∀ (w : List A) (s : SyntacticMonoid L),
        M.evalFrom (e s) w = e (s * syntacticHom L (FreeMonoid.ofList w)) := fun w ↦ by
      induction w with
      | nil => intro s; rw [DFA.evalFrom_nil, FreeMonoid.ofList_nil, map_one, mul_one]
      | cons a w ih =>
        intro s; rw [DFA.evalFrom_cons]
        change M.evalFrom (e (e.symm (e s) * syntacticHom L (FreeMonoid.of a))) w = _
        rw [e.symm_apply_apply, ih, mul_assoc, ← map_mul]; rfl
    refine ⟨Fin (Fintype.card (SyntacticMonoid L)), inferInstance, M, Language.ext fun w ↦ ?_⟩
    rw [DFA.mem_accepts, DFA.eval]
    change M.evalFrom (e 1) w ∈ {q | e.symm q ∈ syntacticHom L '' L} ↔
      w ∈ FreeMonoid.toList '' L
    rw [heval w 1, one_mul]
    simp only [Set.mem_ofPred_eq, e.symm_apply_apply]
    rw [← mem_iff_syntacticHom_mem L (FreeMonoid.ofList w)]
    exact ⟨fun hw ↦ ⟨FreeMonoid.ofList w, hw, FreeMonoid.toList_ofList w⟩,
      fun ⟨u, hu, huw⟩ ↦ by rwa [← huw, FreeMonoid.ofList_toList]⟩
  · rintro ⟨σ, hfin, M, hacc⟩
    have _ : Finite (Semigroup.EndRight σ) := Finite.of_equiv (σ → σ) MulOpposite.opEquiv
    have hL : transitionMonoidHom M ⁻¹' {f | f.unop M.start ∈ M.accept} = L := by
      ext w
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, transitionMonoidHom_unop_apply]
      change w.toList ∈ M.accepts ↔ w ∈ L
      rw [hacc]
      exact ⟨fun ⟨u, hu, huw⟩ ↦ by
          have : u = w := by rw [← FreeMonoid.ofList_toList u, huw, FreeMonoid.ofList_toList]
          rwa [← this],
        fun hw ↦ ⟨w, hw, rfl⟩⟩
    obtain ⟨U, ψ, hψ⟩ := monoidDivides_syntacticMonoid_of_recognizes (transitionMonoidHom M) _ hL
    have _ : Finite U := Subtype.finite
    exact Finite.of_surjective ψ hψ

/-- **Myhill–Nerode / Kleene–Eilenberg Theorem** directly on `Language A`:
a language `L : Language A` is regular (`L.IsRegular`) if and only if its syntactic monoid is
finite. -/
theorem isRegular_iff_finite_syntacticMonoid {A : Type u} (L : Language A) :
    L.IsRegular ↔ Finite (SyntacticMonoid (FreeMonoid.toList ⁻¹' L)) := by
  rw [Language.isRegular_iff.{u, 0}, isFinite_syntacticMonoid_iff_exists_dfa]
  have himg : FreeMonoid.toList '' (FreeMonoid.toList ⁻¹' L) = L := by
    ext w; exact ⟨fun ⟨u, hu, huw⟩ ↦ huw ▸ hu, fun hw ↦ ⟨FreeMonoid.ofList w, hw, rfl⟩⟩
  rw [himg]

end SyntacticMonoidAndDFA

/-! ### 3. Monoid Divisibility, Pseudovarieties, and Eilenberg Closure -/

section MonoidDividesProps

namespace MonoidDivides

/-- Reflexivity of `MonoidDivides`. -/
@[refl]
theorem refl (M : Type u) [Monoid M] : MonoidDivides M M :=
  ⟨⊤, Submonoid.subtype ⊤, fun m ↦ ⟨⟨m, trivial⟩, rfl⟩⟩

/-- Monoid isomorphisms induce `MonoidDivides`. -/
theorem of_mulEquiv {M : Type u} {N : Type v} [Monoid M] [Monoid N] (e : M ≃* N) :
    MonoidDivides M N :=
  ⟨⊤, e.symm.toMonoidHom.comp (Submonoid.subtype ⊤),
    fun m ↦ ⟨⟨e m, trivial⟩, e.symm_apply_apply m⟩⟩

/-- Injections witness `MonoidDivides`. -/
theorem of_injective {M : Type u} {N : Type v} [Monoid M] [Monoid N]
    (f : M →* N) (hf : Function.Injective f) : MonoidDivides M N := by
  classical
  refine ⟨MonoidHom.mrange f,
    { toFun := fun y ↦ Classical.choose y.2
      map_one' := hf (by
        change f (Classical.choose (1 : MonoidHom.mrange f).2) = f 1
        rw [Classical.choose_spec (1 : MonoidHom.mrange f).2, map_one]; rfl)
      map_mul' := fun a b ↦ hf (by
        rw [Classical.choose_spec (mul_mem a.2 b.2), map_mul,
          Classical.choose_spec a.2, Classical.choose_spec b.2]) },
    fun m ↦ ⟨⟨f m, m, rfl⟩,
      hf (Classical.choose_spec (⟨m, rfl⟩ : f m ∈ MonoidHom.mrange f))⟩⟩

/-- Surjections witness `MonoidDivides`. -/
theorem of_surjective {M : Type u} {N : Type v} [Monoid M] [Monoid N]
    (f : N →* M) (hf : Function.Surjective f) : MonoidDivides M N :=
  ⟨⊤, f.comp (Submonoid.subtype ⊤), fun m ↦ let ⟨n, hn⟩ := hf m; ⟨⟨n, trivial⟩, hn⟩⟩

/-- Transitivity of `MonoidDivides`. -/
theorem trans {M : Type u} {N : Type v} {K : Type w} [Monoid M] [Monoid N] [Monoid K]
    (h₁ : MonoidDivides M N) (h₂ : MonoidDivides N K) : MonoidDivides M K := by
  rcases h₁ with ⟨U₁, φ₁, hφ₁⟩
  rcases h₂ with ⟨U₂, φ₂, hφ₂⟩
  let U : Submonoid K :=
    { carrier := {k : K | ∃ hk : k ∈ U₂, φ₂ ⟨k, hk⟩ ∈ U₁}
      one_mem' := ⟨one_mem U₂, by change φ₂ 1 ∈ U₁; rw [map_one]; exact one_mem U₁⟩
      mul_mem' := fun {a b} ⟨ha, ha1⟩ ⟨hb, hb1⟩ ↦ ⟨mul_mem ha hb, by
        change φ₂ (⟨a, ha⟩ * ⟨b, hb⟩) ∈ U₁; rw [map_mul]; exact mul_mem ha1 hb1⟩ }
  refine ⟨U,
    { toFun := fun k ↦ φ₁ ⟨φ₂ ⟨k.1, k.2.1⟩, k.2.2⟩
      map_one' := by
        have h1 : (⟨φ₂ ⟨1, (one_mem U).1⟩, (one_mem U).2⟩ : U₁) = 1 :=
          Subtype.ext (map_one φ₂)
        change φ₁ ⟨φ₂ ⟨1, (one_mem U).1⟩, (one_mem U).2⟩ = 1
        rw [h1, map_one]
      map_mul' := fun x y ↦ by
        have hm : (⟨φ₂ ⟨(x * y).1, (x * y).2.1⟩, (x * y).2.2⟩ : U₁) =
            ⟨φ₂ ⟨x.1, x.2.1⟩, x.2.2⟩ * ⟨φ₂ ⟨y.1, y.2.1⟩, y.2.2⟩ :=
          Subtype.ext (map_mul φ₂ ⟨x.1, x.2.1⟩ ⟨y.1, y.2.1⟩)
        change φ₁ ⟨φ₂ ⟨(x * y).1, (x * y).2.1⟩, (x * y).2.2⟩ = _
        rw [hm, map_mul] }, fun m ↦ ?_⟩
  obtain ⟨u, hu⟩ := hφ₁ m
  obtain ⟨v, hv⟩ := hφ₂ u.1
  refine ⟨⟨v.1, v.2, hv.symm ▸ u.2⟩, ?_⟩
  have heq : (⟨φ₂ ⟨v.1, v.2⟩, hv.symm ▸ u.2⟩ : U₁) = u := Subtype.ext hv
  change φ₁ ⟨φ₂ ⟨v.1, v.2⟩, _⟩ = m
  rw [heq, hu]

/-- Closure of `MonoidDivides` under binary direct products. -/
theorem prod {M₁ M₂ N₁ N₂ : Type*} [Monoid M₁] [Monoid M₂] [Monoid N₁] [Monoid N₂]
    (h₁ : MonoidDivides M₁ N₁) (h₂ : MonoidDivides M₂ N₂) :
    MonoidDivides (M₁ × M₂) (N₁ × N₂) := by
  rcases h₁ with ⟨U₁, φ₁, hφ₁⟩
  rcases h₂ with ⟨U₂, φ₂, hφ₂⟩
  refine ⟨U₁.prod U₂,
    { toFun := fun p ↦ (φ₁ ⟨p.1.1, p.2.1⟩, φ₂ ⟨p.1.2, p.2.2⟩)
      map_one' := Prod.ext (map_one φ₁) (map_one φ₂)
      map_mul' := fun p q ↦ Prod.ext (map_mul φ₁ ⟨p.1.1, p.2.1⟩ ⟨q.1.1, q.2.1⟩)
        (map_mul φ₂ ⟨p.1.2, p.2.2⟩ ⟨q.1.2, q.2.2⟩) }, fun ⟨m₁, m₂⟩ ↦ ?_⟩
  obtain ⟨⟨u₁, hu₁⟩, hm₁⟩ := hφ₁ m₁
  obtain ⟨⟨u₂, hu₂⟩, hm₂⟩ := hφ₂ m₂
  exact ⟨⟨(u₁, u₂), hu₁, hu₂⟩, Prod.ext hm₁ hm₂⟩

/-- Closure of `MonoidDivides` under arbitrary indexed products. -/
theorem pi {ι : Type*} {M N : ι → Type*} [∀ i, Monoid (M i)] [∀ i, Monoid (N i)]
    (h : ∀ i, MonoidDivides (M i) (N i)) :
    MonoidDivides (∀ i, M i) (∀ i, N i) := by
  classical
  choose U φ hφ using h
  refine ⟨Submonoid.pi Set.univ fun i ↦ U i,
    { toFun := fun f i ↦ φ i ⟨f.1 i, f.2 i trivial⟩
      map_one' := funext fun i ↦ map_one (φ i)
      map_mul' := fun f g ↦ funext fun i ↦ map_mul (φ i) ⟨f.1 i, f.2 i trivial⟩
        ⟨g.1 i, g.2 i trivial⟩ }, fun m ↦ ?_⟩
  choose u hu using fun i ↦ hφ i (m i)
  exact ⟨⟨fun i ↦ (u i).1, fun i _ ↦ (u i).2⟩, funext fun i ↦ hu i⟩

/-- Monoid divisibility preserves finiteness. -/
theorem finite {M : Type u} {N : Type v} [Monoid M] [Monoid N]
    (h : MonoidDivides M N) [Finite N] : Finite M :=
  let ⟨U, φ, hφ⟩ := h
  have _ : Finite U := Subtype.finite
  Finite.of_surjective φ hφ

/-- Every subsingleton monoid divides every monoid. -/
theorem of_subsingleton (M : Type u) (N : Type v) [Monoid M] [Monoid N] [Subsingleton M] :
    MonoidDivides M N :=
  ⟨(⊥ : Submonoid N), (1 : (⊥ : Submonoid N) →* M), fun m ↦ ⟨1, Subsingleton.elim 1 m⟩⟩

end MonoidDivides

end MonoidDividesProps

section Pseudovarieties

/-- Predicate characterizing a *monoid pseudovariety* of finite monoids in `Type u`:
every member is finite, `PUnit` is a member, and membership is closed under monoid divisibility
and binary direct products. -/
@[expose] def IsMonoidPseudovariety (V : ∀ (M : Type u), [Monoid M] → Prop) : Prop :=
  (∀ {M : Type u} [Monoid M], V M → Finite M) ∧
    V PUnit.{u + 1} ∧
    (∀ {M N : Type u} [Monoid M] [Monoid N], MonoidDivides M N → V N → V M) ∧
    (∀ {M N : Type u} [Monoid M] [Monoid N], V M → V N → V (M × N))

lemma isMonoidPseudovariety_def (V : ∀ (M : Type u), [Monoid M] → Prop) :
    IsMonoidPseudovariety V =
      ((∀ {M : Type u} [Monoid M], V M → Finite M) ∧ V PUnit.{u + 1} ∧
        (∀ {M N : Type u} [Monoid M] [Monoid N], MonoidDivides M N → V N → V M) ∧
        (∀ {M N : Type u} [Monoid M] [Monoid N], V M → V N → V (M × N))) := rfl

@[simp, grind =]
theorem isMonoidPseudovariety_iff {V : ∀ (M : Type u), [Monoid M] → Prop} :
    IsMonoidPseudovariety V ↔
      (∀ {M : Type u} [Monoid M], V M → Finite M) ∧ V PUnit.{u + 1} ∧
        (∀ {M N : Type u} [Monoid M] [Monoid N], MonoidDivides M N → V N → V M) ∧
        (∀ {M N : Type u} [Monoid M] [Monoid N], V M → V N → V (M × N)) := Iff.rfl

/-- A *monoid pseudovariety* (`MonoidPseudovariety.{u}`) is a class of finite monoids in
`Type u` satisfying `IsMonoidPseudovariety`. -/
@[expose] def MonoidPseudovariety : Type (u + 1) :=
  { V : ∀ (M : Type u), [Monoid M] → Prop // IsMonoidPseudovariety V }

namespace MonoidPseudovariety

/-- Membership of a monoid `M` in a pseudovariety `V`. -/
@[expose] def mem (V : MonoidPseudovariety.{u}) (M : Type u) [Monoid M] : Prop := V.1 M

lemma mem_def (V : MonoidPseudovariety.{u}) (M : Type u) [Monoid M] :
    V.mem M = V.1 M := rfl

/-- Extensionality for `MonoidPseudovariety`. -/
@[ext]
theorem ext {V W : MonoidPseudovariety.{u}}
    (h : ∀ (M : Type u) [Monoid M], V.mem M ↔ W.mem M) : V = W :=
  Subtype.ext (funext fun M ↦ funext fun _ ↦ propext (h M))

/-- Any member of a `MonoidPseudovariety` is finite. -/
theorem finite (V : MonoidPseudovariety.{u}) {M : Type u} [Monoid M] (h : V.mem M) : Finite M :=
  V.2.1 h

/-- Every `MonoidPseudovariety` contains `PUnit`. -/
theorem punit_mem (V : MonoidPseudovariety.{u}) : V.mem PUnit.{u + 1} := V.2.2.1

/-- Closure of a `MonoidPseudovariety` under `MonoidDivides`. -/
theorem divides (V : MonoidPseudovariety.{u}) {M N : Type u} [Monoid M] [Monoid N]
    (hdiv : MonoidDivides M N) (hN : V.mem N) : V.mem M := V.2.2.2.1 hdiv hN

/-- Closure of a `MonoidPseudovariety` under binary direct products. -/
theorem prod (V : MonoidPseudovariety.{u}) {M N : Type u} [Monoid M] [Monoid N]
    (hM : V.mem M) (hN : V.mem N) : V.mem (M × N) := V.2.2.2.2 hM hN

/-- Every `MonoidPseudovariety` contains every subsingleton monoid. -/
theorem mem_of_subsingleton (V : MonoidPseudovariety.{u}) (M : Type u) [Monoid M]
    [Subsingleton M] : V.mem M :=
  V.divides (MonoidDivides.of_subsingleton M PUnit.{u + 1}) V.punit_mem

/-- Closure of a `MonoidPseudovariety` under finite `Fin n`-indexed products. -/
theorem pi_fin (V : MonoidPseudovariety.{u}) :
    ∀ (n : ℕ) (M : Fin n → Type u) [∀ i, Monoid (M i)],
      (∀ i, V.mem (M i)) → V.mem (∀ i, M i)
  | 0, _, _, _ => V.mem_of_subsingleton _
  | n + 1, M, _, hM => by
    let e : (∀ i : Fin (n + 1), M i) ≃* (M 0 × ∀ j : Fin n, M j.succ) :=
      { toFun := fun f ↦ (f 0, fun j ↦ f j.succ)
        invFun := fun p ↦ Fin.cases p.1 p.2
        left_inv := fun f ↦ funext fun i ↦ by cases i using Fin.cases <;> rfl
        right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl }
    exact V.divides (MonoidDivides.of_mulEquiv e)
      (V.prod (hM 0) (V.pi_fin n (fun j : Fin n ↦ M j.succ) (fun j ↦ hM j.succ)))

/-- Closure of a `MonoidPseudovariety` under arbitrary finite indexed products. -/
theorem pi (V : MonoidPseudovariety.{u}) {ι : Type u} [Finite ι] (M : ι → Type u)
    [∀ i, Monoid (M i)] (hM : ∀ i, V.mem (M i)) : V.mem (∀ i, M i) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let φ : (∀ i : ι, M i) →* (∀ k : Fin (Fintype.card ι), M (e k)) :=
    { toFun := fun f k ↦ f (e k), map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
  have hφ : Function.Injective φ := fun f g hfg ↦ funext fun i ↦ by
    have hk : f (e (e.symm i)) = g (e (e.symm i)) := congrFun hfg (e.symm i)
    rw [Equiv.apply_symm_apply e i] at hk
    exact hk
  exact V.divides (MonoidDivides.of_injective φ hφ)
    (V.pi_fin (Fintype.card ι) (fun k ↦ M (e k)) (fun k ↦ hM (e k)))

/-- Inclusion order on `MonoidPseudovariety.{u}`. -/
instance instLE : LE (MonoidPseudovariety.{u}) where
  le V W := ∀ (M : Type u) [Monoid M], V.mem M → W.mem M

/-- Intersection of two `MonoidPseudovariety` instances. -/
instance instInf : Min (MonoidPseudovariety.{u}) where
  min V W :=
    ⟨fun M _ ↦ V.mem M ∧ W.mem M,
      fun h ↦ V.finite h.1, ⟨V.punit_mem, W.punit_mem⟩,
      fun hdiv hN ↦ ⟨V.divides hdiv hN.1, W.divides hdiv hN.2⟩,
      fun hM hN ↦ ⟨V.prod hM.1 hN.1, W.prod hM.2 hN.2⟩⟩

@[simp, grind =]
theorem le_iff {V W : MonoidPseudovariety.{u}} :
    V ≤ W ↔ ∀ (M : Type u) [Monoid M], V.mem M → W.mem M := Iff.rfl

@[simp, grind =]
theorem mem_inf_iff {V W : MonoidPseudovariety.{u}} {M : Type u} [Monoid M] :
    (V ⊓ W).mem M ↔ V.mem M ∧ W.mem M := Iff.rfl

end MonoidPseudovariety

/-- The pseudovariety $\mathbf{Fin}$ of all finite monoids. -/
def finiteMonoids : MonoidPseudovariety.{u} :=
  ⟨fun M _ ↦ Finite M, fun h ↦ h, inferInstance, fun hdiv _ ↦ hdiv.finite, fun _ _ ↦ inferInstance⟩

@[simp, grind =]
theorem mem_finiteMonoids_iff {M : Type u} [Monoid M] :
    finiteMonoids.mem M ↔ Finite M := Iff.rfl

/-- The pseudovariety $\mathbf{A}$ of all finite aperiodic ($\mathcal{H}$-trivial) monoids. -/
def aperiodicPseudovariety : MonoidPseudovariety.{u} :=
  ⟨fun M _ ↦ Finite M ∧ Semigroup.IsAperiodic M, fun h ↦ h.1,
    ⟨inferInstance, fun _ _ x _ y _ ↦ Subsingleton.elim x y⟩,
    by
      rintro M N _ _ ⟨U, φ, hφ⟩ ⟨_, hNap⟩
      have _ : Finite U := Subtype.finite
      exact ⟨Finite.of_surjective φ hφ,
        (Semigroup.IsPeriodic.of_finite U).isAperiodic_of_surjective
          (hNap.subsemigroup U.toSubsemigroup) φ.toMulHom hφ⟩,
    fun ⟨_, hM⟩ ⟨_, hN⟩ ↦ ⟨inferInstance, hM.prod hN⟩⟩

@[simp, grind =]
theorem mem_aperiodicPseudovariety_iff {M : Type u} [Monoid M] :
    aperiodicPseudovariety.mem M ↔ Finite M ∧ Semigroup.IsAperiodic M := Iff.rfl

/-- The pseudovariety $\mathbf{G}$ of all finite groups. -/
def finiteGroupsPseudovariety : MonoidPseudovariety.{u} :=
  ⟨fun M _ ↦ Finite M ∧ ∀ x : M, IsUnit x, fun h ↦ h.1,
    ⟨inferInstance, fun _ ↦ isUnit_of_subsingleton _⟩,
    by
      rintro M N _ _ ⟨U, φ, hφ⟩ ⟨_, hNunit⟩
      have _ : Finite Nˣ := Finite.of_injective Units.val Units.val_injective
      have _ : Finite U := Subtype.finite
      refine ⟨Finite.of_surjective φ hφ, fun m ↦ ?_⟩
      obtain ⟨u, rfl⟩ := hφ m
      obtain ⟨v, hv⟩ := hNunit u.1
      obtain ⟨k, hk_pos, hk_pow⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite v)
      have huk : u ^ k = 1 := Subtype.ext (by
        rw [SubmonoidClass.coe_pow, ← hv, ← Units.val_pow_eq_pow_val, hk_pow, Units.val_one,
          OneMemClass.coe_one])
      exact IsUnit.map φ ⟨⟨u, u ^ (k - 1),
        by rw [← pow_succ', Nat.sub_add_cancel hk_pos, huk],
        by rw [← pow_succ, Nat.sub_add_cancel hk_pos, huk]⟩, rfl⟩,
    fun ⟨_, hM⟩ ⟨_, hN⟩ ↦ ⟨inferInstance, fun ⟨a, b⟩ ↦ Prod.isUnit_iff.mpr ⟨hM a, hN b⟩⟩⟩

@[simp, grind =]
theorem mem_finiteGroupsPseudovariety_iff {M : Type u} [Monoid M] :
    finiteGroupsPseudovariety.mem M ↔ Finite M ∧ ∀ x : M, IsUnit x := Iff.rfl

/-- Characterization of `finiteGroupsPseudovariety.mem M` in terms of extending `[Monoid M]` to a
`Group` structure. -/
theorem mem_finiteGroupsPseudovariety_iff_exists_group {M : Type u} [Monoid M] :
    finiteGroupsPseudovariety.mem M ↔
      Finite M ∧ ∃ instG : Group M, instG.toMonoid = ‹Monoid M› := by
  refine ⟨fun ⟨hfin, hunit⟩ ↦ ⟨hfin, ?_⟩, fun ⟨hfin, instG, hmon⟩ ↦ ⟨hfin, fun x ↦ ?_⟩⟩
  · classical
    refine ⟨{
      inv := fun x ↦ ↑(hunit x).unit⁻¹
      inv_mul_cancel := fun x ↦ by
        change ↑(hunit x).unit⁻¹ * x = 1
        have hx : (↑(hunit x).unit : M) = x := (hunit x).unit_spec
        rw [← hx]
        exact Units.inv_mul (hunit x).unit }, rfl⟩
  · subst hmon; exact @Group.isUnit M instG x

/-- The pseudovariety $\mathbf{Com}$ of all finite commutative monoids. -/
def commFiniteMonoids : MonoidPseudovariety.{u} :=
  ⟨fun M _ ↦ Finite M ∧ ∀ x y : M, x * y = y * x, fun h ↦ h.1, ⟨inferInstance, fun _ _ ↦ rfl⟩,
    by
      rintro M N _ _ ⟨U, φ, hφ⟩ ⟨_, hNcomm⟩
      have _ : Finite U := Subtype.finite
      refine ⟨Finite.of_surjective φ hφ, fun x y ↦ ?_⟩
      obtain ⟨u, rfl⟩ := hφ x
      obtain ⟨v, rfl⟩ := hφ y
      rw [← map_mul, ← map_mul, show u * v = v * u from Subtype.ext (hNcomm u.1 v.1)],
    fun ⟨_, hM⟩ ⟨_, hN⟩ ↦
      ⟨inferInstance, fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ↦ Prod.ext (hM a₁ a₂) (hN b₁ b₂)⟩⟩

@[simp, grind =]
theorem mem_commFiniteMonoids_iff {M : Type u} [Monoid M] :
    commFiniteMonoids.mem M ↔ Finite M ∧ ∀ x y : M, x * y = y * x := Iff.rfl

/-- The pseudovariety $\mathbf{Sl}$ of all finite semilattice monoids (finite commutative
idempotent monoids). -/
def semilatticePseudovariety : MonoidPseudovariety.{u} :=
  ⟨fun M _ ↦ Finite M ∧ (∀ x : M, x * x = x) ∧ ∀ x y : M, x * y = y * x, fun h ↦ h.1,
    ⟨inferInstance, fun _ ↦ rfl, fun _ _ ↦ rfl⟩,
    by
      rintro M N _ _ ⟨U, φ, hφ⟩ ⟨_, hNidem, hNcomm⟩
      have _ : Finite U := Subtype.finite
      refine ⟨Finite.of_surjective φ hφ, fun x ↦ ?_, fun x y ↦ ?_⟩
      · obtain ⟨u, rfl⟩ := hφ x
        rw [← map_mul, show u * u = u from Subtype.ext (hNidem u.1)]
      · obtain ⟨u, rfl⟩ := hφ x; obtain ⟨v, rfl⟩ := hφ y
        rw [← map_mul, ← map_mul, show u * v = v * u from Subtype.ext (hNcomm u.1 v.1)],
    fun ⟨_, hMi, hMc⟩ ⟨_, hNi, hNc⟩ ↦
      ⟨inferInstance, fun ⟨a, b⟩ ↦ Prod.ext (hMi a) (hNi b),
        fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ↦ Prod.ext (hMc a₁ a₂) (hNc b₁ b₂)⟩⟩

@[simp, grind =]
theorem mem_semilatticePseudovariety_iff {M : Type u} [Monoid M] :
    semilatticePseudovariety.mem M ↔
      Finite M ∧ (∀ x : M, x * x = x) ∧ ∀ x y : M, x * y = y * x := Iff.rfl

/-- Every finite semilattice monoid is a finite commutative monoid:
$\mathbf{Sl} \le \mathbf{Com}$. -/
theorem semilatticePseudovariety_le_commFiniteMonoids :
    semilatticePseudovariety.{u} ≤ commFiniteMonoids.{u} :=
  fun _ _ ⟨hfin, _, hcomm⟩ ↦ ⟨hfin, hcomm⟩

/-- Every finite semilattice monoid is aperiodic: $\mathbf{Sl} \le \mathbf{A}$. -/
theorem semilatticePseudovariety_le_aperiodicPseudovariety :
    semilatticePseudovariety.{u} ≤ aperiodicPseudovariety.{u} :=
  fun _ _ ⟨hfin, hidem, _⟩ ↦
    ⟨hfin, Semigroup.isAperiodic_of_forall_exists_ppow_succ_eq fun x ↦
      ⟨1, by rw [Semigroup.ppow_succ, Semigroup.ppow_one, hidem x]⟩⟩

/-- Only trivial (subsingleton) monoids belong to both `aperiodicPseudovariety` and
`finiteGroupsPseudovariety`: $\mathbf{A} \cap \mathbf{G} = \mathbf{1}$. -/
theorem aperiodicPseudovariety_inter_finiteGroupsPseudovariety_iff_subsingleton
    (M : Type u) [Monoid M] :
    (aperiodicPseudovariety ⊓ finiteGroupsPseudovariety).mem M ↔ Subsingleton M := by
  refine ⟨fun ⟨⟨_, hA⟩, hgrp⟩ ↦ ⟨fun x y ↦ ?_⟩, fun _ ↦
    ⟨aperiodicPseudovariety.mem_of_subsingleton M,
      finiteGroupsPseudovariety.mem_of_subsingleton M⟩⟩
  obtain ⟨_, grp, hmon⟩ := mem_finiteGroupsPseudovariety_iff_exists_group.mp hgrp
  subst hmon
  exact @hA (Set.univ : Set M)
    (@Semigroup.isSubgroupSet_range_mulHom M M _ grp (MulHom.id M) |>
      fun h ↦ by simpa only [MulHom.coe_id, Set.range_id] using h) x trivial y trivial

end Pseudovarieties

section EilenbergVarietyClosure

/-- **Eilenberg Closure (Complement)**: if `SyntacticMonoid L` lies in a pseudovariety `V`, then
`SyntacticMonoid Lᶜ` also lies in `V`. -/
theorem mem_syntacticMonoid_compl (V : MonoidPseudovariety.{u}) {A : Type u}
    {L : Set (FreeMonoid A)} (hL : V.mem (SyntacticMonoid L)) : V.mem (SyntacticMonoid Lᶜ) :=
  V.divides (MonoidDivides.of_mulEquiv (syntacticMonoidComplMulEquiv L)) hL

/-- **Eilenberg Closure (Intersection)**: if `SyntacticMonoid L₁` and `SyntacticMonoid L₂` lie in
a pseudovariety `V`, then `SyntacticMonoid (L₁ ∩ L₂)` lies in `V`. -/
theorem mem_syntacticMonoid_inter (V : MonoidPseudovariety.{u}) {A : Type u}
    {L₁ L₂ : Set (FreeMonoid A)} (h₁ : V.mem (SyntacticMonoid L₁))
    (h₂ : V.mem (SyntacticMonoid L₂)) : V.mem (SyntacticMonoid (L₁ ∩ L₂)) := by
  let φ : FreeMonoid A →* SyntacticMonoid L₁ × SyntacticMonoid L₂ :=
    (syntacticHom L₁).prod (syntacticHom L₂)
  let P : Set (SyntacticMonoid L₁ × SyntacticMonoid L₂) :=
    (syntacticHom L₁ '' L₁) ×ˢ (syntacticHom L₂ '' L₂)
  have hpre : φ ⁻¹' P = L₁ ∩ L₂ := by
    ext w
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_inter_iff, φ, P, MonoidHom.prod_apply,
      ← mem_iff_syntacticHom_mem]
  exact V.divides (monoidDivides_syntacticMonoid_of_recognizes φ P hpre) (V.prod h₁ h₂)

/-- **Eilenberg Closure (Union)**: if `SyntacticMonoid L₁` and `SyntacticMonoid L₂` lie in a
pseudovariety `V`, then `SyntacticMonoid (L₁ ∪ L₂)` lies in `V`. -/
theorem mem_syntacticMonoid_union (V : MonoidPseudovariety.{u}) {A : Type u}
    {L₁ L₂ : Set (FreeMonoid A)} (h₁ : V.mem (SyntacticMonoid L₁))
    (h₂ : V.mem (SyntacticMonoid L₂)) : V.mem (SyntacticMonoid (L₁ ∪ L₂)) := by
  rw [show L₁ ∪ L₂ = (L₁ᶜ ∩ L₂ᶜ)ᶜ by rw [Set.compl_inter, compl_compl, compl_compl]]
  exact mem_syntacticMonoid_compl V
    (mem_syntacticMonoid_inter V
      (mem_syntacticMonoid_compl V h₁) (mem_syntacticMonoid_compl V h₂))

/-- **Eilenberg Closure (Left Quotient)**: for any word `a : FreeMonoid A`, if
`SyntacticMonoid L` lies in `V`, then `SyntacticMonoid {w | a * w ∈ L}` lies in `V`. -/
theorem mem_syntacticMonoid_leftQuotient (V : MonoidPseudovariety.{u}) {A : Type u}
    {L : Set (FreeMonoid A)} (a : FreeMonoid A) (hL : V.mem (SyntacticMonoid L)) :
    V.mem (SyntacticMonoid {w : FreeMonoid A | a * w ∈ L}) := by
  let P : Set (SyntacticMonoid L) := {m | syntacticHom L a * m ∈ syntacticHom L '' L}
  have hpre : syntacticHom L ⁻¹' P = {w : FreeMonoid A | a * w ∈ L} := by
    ext w
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, P, ← map_mul, ← mem_iff_syntacticHom_mem]
  exact V.divides (monoidDivides_syntacticMonoid_of_recognizes (syntacticHom L) P hpre) hL

/-- **Eilenberg Closure (Right Quotient)**: for any word `a : FreeMonoid A`, if
`SyntacticMonoid L` lies in `V`, then `SyntacticMonoid {w | w * a ∈ L}` lies in `V`. -/
theorem mem_syntacticMonoid_rightQuotient (V : MonoidPseudovariety.{u}) {A : Type u}
    {L : Set (FreeMonoid A)} (a : FreeMonoid A) (hL : V.mem (SyntacticMonoid L)) :
    V.mem (SyntacticMonoid {w : FreeMonoid A | w * a ∈ L}) := by
  let P : Set (SyntacticMonoid L) := {m | m * syntacticHom L a ∈ syntacticHom L '' L}
  have hpre : syntacticHom L ⁻¹' P = {w : FreeMonoid A | w * a ∈ L} := by
    ext w
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, P, ← map_mul, ← mem_iff_syntacticHom_mem]
  exact V.divides (monoidDivides_syntacticMonoid_of_recognizes (syntacticHom L) P hpre) hL

/-- **Eilenberg Closure (Inverse Morphism)**: for any monoid homomorphism
`f : FreeMonoid B →* FreeMonoid A`, if `SyntacticMonoid L` lies in `V`, then
`SyntacticMonoid (f ⁻¹' L)` lies in `V`. -/
theorem mem_syntacticMonoid_preimage_monoidHom (V : MonoidPseudovariety.{u}) {A B : Type u}
    (f : FreeMonoid B →* FreeMonoid A) {L : Set (FreeMonoid A)} (hL : V.mem (SyntacticMonoid L)) :
    V.mem (SyntacticMonoid (f ⁻¹' L)) := by
  let φ : FreeMonoid B →* SyntacticMonoid L := (syntacticHom L).comp f
  have hpre : φ ⁻¹' (syntacticHom L '' L) = f ⁻¹' L := by
    ext w; simp only [Set.mem_preimage, φ, MonoidHom.comp_apply, ← mem_iff_syntacticHom_mem]
  exact V.divides (monoidDivides_syntacticMonoid_of_recognizes φ _ hpre) hL

end EilenbergVarietyClosure

/-! ### 4. Concrete Syntactic Monoid Witnesses -/

section ConcreteSyntacticWitnesses

private inductive ABStarMonoid : Type
  | one | onlyA | onlyB | aThenB | dead
  deriving DecidableEq

private def abStarMul : ABStarMonoid → ABStarMonoid → ABStarMonoid
  | .one, x => x
  | x, .one => x
  | .onlyA, .onlyA => .onlyA
  | .onlyA, .onlyB | .onlyA, .aThenB | .aThenB, .onlyB => .aThenB
  | .onlyB, .onlyB => .onlyB
  | _, _ => .dead

private instance instMonoidABStarMonoid : Monoid ABStarMonoid where
  one := .one
  mul := abStarMul
  mul_assoc x y z := by cases x <;> cases y <;> cases z <;> rfl
  one_mul x := by cases x <;> rfl
  mul_one x := by cases x <;> rfl

private instance instFiniteABStarMonoid : Finite ABStarMonoid :=
  Finite.of_equiv (Fin 5)
    { toFun := fun | 0 => .one | 1 => .onlyA | 2 => .onlyB | 3 => .aThenB | 4 => .dead
      invFun := fun | .one => 0 | .onlyA => 1 | .onlyB => 2 | .aThenB => 3 | .dead => 4
      left_inv x := by fin_cases x <;> rfl
      right_inv x := by cases x <;> rfl }

/-- The star-free language $a^* b^*$ over alphabet `Bool` (`false` = $a$, `true` = $b$). -/
@[expose] def langABStar : Set (FreeMonoid Bool) :=
  {w | ∃ m n : ℕ, w = FreeMonoid.of false ^ m * FreeMonoid.of true ^ n}

private def abStarSpec : ABStarMonoid → FreeMonoid Bool → Prop
  | .one, w => w = 1
  | .onlyA, w => ∃ m, w = FreeMonoid.of false ^ (m + 1)
  | .onlyB, w => ∃ n, w = FreeMonoid.of true ^ (n + 1)
  | .aThenB, w => ∃ m n, w = FreeMonoid.of false ^ (m + 1) * FreeMonoid.of true ^ (n + 1)
  | .dead, _ => True

/-- Syntactic monoid witness for $a^* b^*$: finite, nontrivial, non-commutative, aperiodic
($\mathcal{H}$-trivial), and not a group. -/
theorem syntacticMonoid_ab_star_witness :
    Nontrivial (SyntacticMonoid langABStar) ∧ Finite (SyntacticMonoid langABStar) ∧
      aperiodicPseudovariety.mem (SyntacticMonoid langABStar) ∧
      Semigroup.IsCombinatorial (SyntacticMonoid langABStar) ∧
      (¬ ∀ x y : SyntacticMonoid langABStar, x * y = y * x) ∧
      ¬ finiteGroupsPseudovariety.mem (SyntacticMonoid langABStar) := by
  let φ : FreeMonoid Bool →* ABStarMonoid :=
    FreeMonoid.lift fun c ↦ if c then .onlyB else .onlyA
  have hspec : ∀ w : FreeMonoid Bool, abStarSpec (φ w) w := fun w ↦ by
    induction w using FreeMonoid.inductionOn' with
    | one => exact rfl
    | of_mul c w ih =>
      rw [map_mul, FreeMonoid.lift_eval_of]
      cases c <;> cases h : φ w <;> rw [h] at ih
      · exact ⟨0, by rw [ih, mul_one, pow_one]⟩
      · obtain ⟨m, hm⟩ := ih; exact ⟨m + 1, by rw [hm, ← pow_succ']⟩
      · obtain ⟨n, hn⟩ := ih; exact ⟨0, n, by rw [hn, zero_add, pow_one]⟩
      · obtain ⟨m, n, hmn⟩ := ih; exact ⟨m + 1, n, by rw [hmn, ← mul_assoc, ← pow_succ']⟩
      · trivial
      · exact ⟨0, by rw [ih, mul_one, pow_one]⟩
      · trivial
      · obtain ⟨n, hn⟩ := ih; exact ⟨n + 1, by rw [hn, ← pow_succ']⟩
      · trivial
      · trivial
  have hpow : ∀ (x : ABStarMonoid) (k : ℕ), x = .onlyA ∨ x = .onlyB →
      x ^ k = if k = 0 then .one else x := fun x k hx ↦ by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ, ih]; cases k <;> rcases hx with rfl | rfl <;> rfl
  have hpre : φ ⁻¹' {m : ABStarMonoid | m ≠ .dead} = langABStar := by
    ext w; simp only [Set.mem_preimage, Set.mem_ofPred_eq, langABStar]
    refine ⟨fun hne ↦ ?_, ?_⟩
    · have hs := hspec w
      cases hw : φ w <;> rw [hw] at hs
      · dsimp only [abStarSpec] at hs
        exact ⟨0, 0, by rw [pow_zero, pow_zero, mul_one]; exact hs⟩
      · obtain ⟨m, hm⟩ := hs; exact ⟨m + 1, 0, by rw [pow_zero, mul_one, hm]⟩
      · obtain ⟨n, hn⟩ := hs; exact ⟨0, n + 1, by rw [pow_zero, one_mul, hn]⟩
      · obtain ⟨m, n, hmn⟩ := hs; exact ⟨m + 1, n + 1, hmn⟩
      · exact False.elim (hne hw)
    · rintro ⟨m, n, rfl⟩
      rw [map_mul, map_pow, map_pow, FreeMonoid.lift_eval_of, FreeMonoid.lift_eval_of]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hpow .onlyA m (Or.inl rfl), hpow .onlyB n (Or.inr rfl)]
      split_ifs <;> decide
  have hmem_syn : aperiodicPseudovariety.mem (SyntacticMonoid langABStar) :=
    aperiodicPseudovariety.divides (monoidDivides_syntacticMonoid_of_recognizes φ _ hpre)
      ⟨inferInstance, (aperiodicMonoid_hTrivial_omegaIdempotent_iff ABStarMonoid).2.2.mpr
        fun x ↦ ⟨2, by cases x <;> rfl⟩⟩
  have hba_not : FreeMonoid.of true * FreeMonoid.of false ∉ langABStar := fun h ↦ by
    have h1 : φ (FreeMonoid.of true * FreeMonoid.of false) ≠ .dead :=
      Set.mem_preimage.mp (hpre.symm ▸ h)
    have h2 : φ (FreeMonoid.of true * FreeMonoid.of false) = .dead := by
      rw [map_mul, FreeMonoid.lift_eval_of, FreeMonoid.lift_eval_of]; rfl
    exact h1 h2
  have hab_in : FreeMonoid.of false * FreeMonoid.of true ∈ langABStar :=
    ⟨1, 1, by rw [pow_one, pow_one]⟩
  have hnontriv : Nontrivial (SyntacticMonoid langABStar) :=
    ⟨⟨syntacticHom langABStar (FreeMonoid.of false * FreeMonoid.of true),
      syntacticHom langABStar (FreeMonoid.of true * FreeMonoid.of false), fun h ↦ by
      have hc := (syntacticHom_eq_iff.mp h) 1 1
      rw [one_mul, mul_one, one_mul, mul_one] at hc; exact hba_not (hc.mp hab_in)⟩⟩
  have hncomm : ¬ ∀ x y : SyntacticMonoid langABStar, x * y = y * x := fun hc ↦ by
    have hEq := hc (syntacticHom langABStar (.of false)) (syntacticHom langABStar (.of true))
    rw [← map_mul, ← map_mul] at hEq
    have hc' := (syntacticHom_eq_iff.mp hEq) 1 1
    rw [one_mul, mul_one, one_mul, mul_one] at hc'; exact hba_not (hc'.mp hab_in)
  have _ : Finite (SyntacticMonoid langABStar) := hmem_syn.1
  refine ⟨hnontriv, hmem_syn.1, hmem_syn,
    (aperiodicMonoid_hTrivial_omegaIdempotent_iff _).1.mp hmem_syn.2, hncomm, fun hg ↦ ?_⟩
  have _ := (aperiodicPseudovariety_inter_finiteGroupsPseudovariety_iff_subsingleton
    (SyntacticMonoid langABStar)).mp ⟨hmem_syn, hg⟩
  exact false_of_nontrivial_of_subsingleton (SyntacticMonoid langABStar)

/-- The even-length parity language over `Unit`. -/
@[expose] def langEvenParity : Set (FreeMonoid Unit) :=
  {w | Even w.toList.length}

/-- Syntactic monoid witness for `langEvenParity`: `SyntacticMonoid langEvenParity ≃*
Multiplicative (ZMod 2)`, card $2$, group, non-aperiodic, non-combinatorial. -/
theorem syntacticMonoid_even_parity_witness :
    Nonempty (SyntacticMonoid langEvenParity ≃* Multiplicative (ZMod 2)) ∧
      Nontrivial (SyntacticMonoid langEvenParity) ∧ Finite (SyntacticMonoid langEvenParity) ∧
      Nat.card (SyntacticMonoid langEvenParity) = 2 ∧
      finiteGroupsPseudovariety.mem (SyntacticMonoid langEvenParity) ∧
      ¬ aperiodicPseudovariety.mem (SyntacticMonoid langEvenParity) ∧
      ¬ Semigroup.IsCombinatorial (SyntacticMonoid langEvenParity) := by
  let φ : FreeMonoid Unit →* Multiplicative (ZMod 2) :=
    FreeMonoid.lift fun _ ↦ Multiplicative.ofAdd (1 : ZMod 2)
  have hφ_apply : ∀ w : FreeMonoid Unit,
      φ w = Multiplicative.ofAdd ((w.toList.length : ℕ) : ZMod 2) := fun w ↦ by
    induction w using FreeMonoid.inductionOn' with
    | one => simp only [map_one, FreeMonoid.toList_one, List.length_nil, Nat.cast_zero, ofAdd_zero]
    | of_mul a w ih =>
      rw [map_mul, FreeMonoid.lift_eval_of, ih, FreeMonoid.toList_mul, FreeMonoid.toList_of,
        List.singleton_append, List.length_cons, Nat.cast_add, Nat.cast_one, add_comm, ofAdd_add]
  have hmem : ∀ w : FreeMonoid Unit, w ∈ langEvenParity ↔ φ w = 1 := fun w ↦ by
    rw [hφ_apply w]; change Even w.toList.length ↔ Multiplicative.ofAdd _ = 1
    rw [← ofAdd_zero, Equiv.apply_eq_iff_eq, ZMod.natCast_eq_zero_iff, even_iff_two_dvd]
  have hz2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have hker : syntacticCon langEvenParity = Con.ker φ := by
    apply Con.ext
    refine fun u v ↦ ⟨fun huv ↦ ?_, fun huv x y ↦ by
      rw [hmem, hmem, map_mul, map_mul, map_mul, map_mul, Con.ker_apply.mp huv]⟩
    rw [Con.ker_apply]
    have h1 : φ u = 1 ↔ φ v = 1 := by simpa only [← hmem, one_mul, mul_one] using huv 1 1
    rcases hz2 ((u.toList.length : ℕ) : ZMod 2) with hu | hu <;>
      rcases hz2 ((v.toList.length : ℕ) : ZMod 2) with hv | hv <;>
      simp_all
  have hsurj : Function.Surjective φ := fun z ↦ by
    rcases hz2 (Multiplicative.toAdd z) with hz | hz
    · exact ⟨1, by rw [map_one]; exact Multiplicative.toAdd.injective hz.symm⟩
    · exact ⟨FreeMonoid.of (),
        by rw [FreeMonoid.lift_eval_of]; exact Multiplicative.toAdd.injective hz.symm⟩
  let e : SyntacticMonoid langEvenParity ≃* Multiplicative (ZMod 2) :=
    (Con.congr (MulEquiv.refl (FreeMonoid Unit)) (by rw [hker]; rfl)).trans
      (Con.quotientKerEquivOfSurjective φ hsurj)
  have hfinZ2 : Finite (Multiplicative (ZMod 2)) := Finite.of_equiv (ZMod 2) Multiplicative.toAdd
  have hfinSyn : Finite (SyntacticMonoid langEvenParity) := Finite.of_equiv _ e.symm.toEquiv
  have _ : Nontrivial (Multiplicative (ZMod 2)) := Multiplicative.toAdd.nontrivial
  have hntSyn : Nontrivial (SyntacticMonoid langEvenParity) := e.toEquiv.nontrivial
  have hnap : ¬ aperiodicPseudovariety.mem (SyntacticMonoid langEvenParity) := fun hap ↦
    Semigroup.not_isAperiodic_of_group (Multiplicative (ZMod 2))
      (aperiodicPseudovariety.divides (MonoidDivides.of_mulEquiv e.symm) hap).2
  exact ⟨⟨e⟩, hntSyn, hfinSyn,
    by rw [Nat.card_congr e.toEquiv, Nat.card_congr Multiplicative.toAdd,
      Nat.card_eq_fintype_card, ZMod.card],
    finiteGroupsPseudovariety.divides (MonoidDivides.of_mulEquiv e) ⟨hfinZ2, Group.isUnit⟩,
    hnap, fun hc ↦ hnap ⟨hfinSyn, (aperiodicMonoid_hTrivial_omegaIdempotent_iff _).1.mpr hc⟩⟩

end ConcreteSyntacticWitnesses

end GroupTheory.SteinbergEilenbergWreath
