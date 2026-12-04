module

public import PaperLib.RingTheory.Ideal.PrimaryDecomposition

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Order.Irreducible
import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
import Mathlib.RingTheory.Ideal.Colon
import Mathlib.RingTheory.Ideal.IsPrimary
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Prime
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Noetherian.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Primary Ideals, Lasker–Noether Existence, and First & Second Uniqueness Theorems

This module develops the classical commutative-algebra theory of primary ideals and minimal
primary decompositions for ideals in commutative rings, proved under standard Lean axioms,
reusing the canonical `Ideal.IsPPrimary`, `Ideal.IsIsolatedComponent`, and
`Ideal.IsEmbeddedComponent` predicates from `PaperLib.RingTheory.Ideal.PrimaryDecomposition`.

## Main Definitions

* `PaperLib.RingTheory.MaximalPrimarySubring.IsPrimaryIdeal`: an ideal `Q` of a commutative ring
  `R` is primary if `Q ≠ ⊤` and `x * y ∈ Q` implies `x ∈ Q` or `∃ n : ℕ, y ^ n ∈ Q`.
* `PaperLib.RingTheory.MaximalPrimarySubring.IsIrreducibleIdeal`: a proper ideal `I` that cannot be
  written as the intersection of two strictly larger ideals.
* `PaperLib.RingTheory.MaximalPrimarySubring.MinimalPrimaryDecomposition`: an irredundant finite
  primary decomposition of an ideal `I` whose primary components have pairwise distinct prime
  radicals.

## Main Theorems

* `PaperLib.RingTheory.MaximalPrimarySubring.isPrimaryIdeal_iff_quotient_zeroDivisor_isNilpotent`:
  `Q` is primary iff `R ⧸ Q` is nontrivial and every zero-divisor of `R ⧸ Q` is nilpotent.
* `PaperLib.RingTheory.MaximalPrimarySubring.radical_of_isPrimary_isPrime`: the radical of any
  primary ideal is prime.
* `PaperLib.RingTheory.MaximalPrimarySubring.isPrimaryIdeal_of_isMaximal_radical`: any ideal with
  maximal radical is primary (in particular, positive powers of maximal ideals are `M`-primary).
* `PaperLib.RingTheory.MaximalPrimarySubring.exists_finset_inf_isIrreducibleIdeal` and
  `PaperLib.RingTheory.MaximalPrimarySubring.isPrimaryIdeal_of_isIrreducibleIdeal`: Emmy Noether's
  two-step irreducible-ideal proof of primary decomposition in Noetherian rings.
* `PaperLib.RingTheory.MaximalPrimarySubring.laskerNoether_exists_primaryDecomposition`: every
  proper ideal in a commutative Noetherian ring admits a minimal primary decomposition.
* `PaperLib.RingTheory.MaximalPrimarySubring.firstSecondUniqueness_primaryDecomposition`: First and
  Second Uniqueness Theorems for minimal primary decompositions, including the colon-radical
  characterization of associated primes and the localization characterization of isolated primary
  components.

## Concrete Witnesses

We also verify internal non-vacuity witnesses: `(4) ⊂ ℤ` is `(2)`-primary, irreducible, and not
prime; `(12) = (4) ∩ (3)` in `ℤ`; and `(X^2, X Y)` in `K[X, Y]` (in particular over `ℚ`) admits
two distinct minimal primary decompositions sharing the isolated component `(X)` while differing
in the embedded `(X, Y)`-primary component.
-/

namespace PaperLib.RingTheory.MaximalPrimarySubring

public section

universe u v

variable {R : Type u} [CommRing R]

/-! ### Section 1: Primary and `P`-Primary Ideals -/

/-- An ideal `Q` of a commutative ring `R` is *primary* if it is proper and whenever
`x * y ∈ Q`, either `x ∈ Q` or some power `y ^ n` lies in `Q`. -/
def IsPrimaryIdeal (Q : Ideal R) : Prop :=
  Q ≠ ⊤ ∧ ∀ ⦃x y : R⦄, x * y ∈ Q → x ∈ Q ∨ ∃ n : ℕ, y ^ n ∈ Q

/-- Definitional unfolding of `IsPrimaryIdeal`. -/
theorem isPrimaryIdeal_def {Q : Ideal R} :
    IsPrimaryIdeal Q ↔ Q ≠ ⊤ ∧ ∀ ⦃x y : R⦄, x * y ∈ Q → x ∈ Q ∨ ∃ n : ℕ, y ^ n ∈ Q :=
  Iff.rfl

/-- Characterization of primary ideals in terms of membership in the radical. -/
theorem isPrimaryIdeal_iff {Q : Ideal R} :
    IsPrimaryIdeal Q ↔ Q ≠ ⊤ ∧ ∀ ⦃x y : R⦄, x * y ∈ Q → x ∈ Q ∨ y ∈ Q.radical :=
  Iff.rfl

/-- Equivalence between `IsPrimaryIdeal` and Mathlib's `Ideal.IsPrimary`. -/
theorem isPrimaryIdeal_iff_idealIsPrimary {Q : Ideal R} :
    IsPrimaryIdeal Q ↔ Q.IsPrimary := by
  rw [isPrimaryIdeal_iff, Ideal.isPrimary_iff]

/-- A primary ideal is proper. -/
theorem IsPrimaryIdeal.ne_top {Q : Ideal R} (hQ : IsPrimaryIdeal Q) : Q ≠ ⊤ := hQ.1

/-- If `x * y ∈ Q` for a primary ideal `Q`, then `x ∈ Q` or `y ∈ Q.radical`. -/
theorem IsPrimaryIdeal.mem_or_mem_radical {Q : Ideal R} (hQ : IsPrimaryIdeal Q)
    {x y : R} (hxy : x * y ∈ Q) : x ∈ Q ∨ y ∈ Q.radical := hQ.2 hxy

/-- The unit ideal `⊤` is not primary. -/
@[simp]
theorem not_isPrimaryIdeal_top : ¬ IsPrimaryIdeal (⊤ : Ideal R) := fun h => h.1 rfl

/-- An ideal `Q` is primary if and only if the quotient ring `R ⧸ Q` is nontrivial and every
zero-divisor in `R ⧸ Q` is nilpotent. -/
theorem isPrimaryIdeal_iff_quotient_zeroDivisor_isNilpotent {Q : Ideal R} :
    IsPrimaryIdeal Q ↔
      Nontrivial (R ⧸ Q) ∧
        ∀ a : R ⧸ Q, (∃ b : R ⧸ Q, b ≠ 0 ∧ a * b = 0) → IsNilpotent a := by
  constructor
  · intro hQ
    refine ⟨Ideal.Quotient.nontrivial_iff.mpr hQ.1, fun a ⟨b, hb0, hab⟩ => ?_⟩
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective b
    have hx : x ∉ Q := fun hxQ => hb0 ((Ideal.Quotient.eq_zero_iff_mem).mpr hxQ)
    have hxy : x * y ∈ Q := by
      rw [mul_comm]
      exact (Ideal.Quotient.eq_zero_iff_mem).mp (by simpa [map_mul] using hab)
    rcases hQ.2 hxy with hxQ | ⟨n, hyn⟩
    · exact absurd hxQ hx
    · exact ⟨n, by rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact hyn⟩
  · rintro ⟨hnt, hzd⟩
    refine ⟨Ideal.Quotient.nontrivial_iff.mp hnt, fun x y hxy => ?_⟩
    by_cases hx : x ∈ Q
    · exact Or.inl hx
    · right
      have hb0 : Ideal.Quotient.mk Q x ≠ 0 := fun h => hx ((Ideal.Quotient.eq_zero_iff_mem).mp h)
      have hab : Ideal.Quotient.mk Q y * Ideal.Quotient.mk Q x = 0 := by
        rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, mul_comm]; exact hxy
      obtain ⟨n, hn⟩ := hzd (Ideal.Quotient.mk Q y) ⟨Ideal.Quotient.mk Q x, hb0, hab⟩
      exact ⟨n, (Ideal.Quotient.eq_zero_iff_mem).mp (by simpa [map_pow] using hn)⟩

/-- The radical of any primary ideal is a prime ideal. -/
theorem radical_of_isPrimary_isPrime {Q : Ideal R} (hQ : IsPrimaryIdeal Q) :
    Q.radical.IsPrime := by
  rw [Ideal.isPrime_iff]
  refine ⟨fun htop => hQ.1 ?_, fun {x y} hxy => ?_⟩
  · obtain ⟨n, hn⟩ : (1 : R) ∈ Q.radical := htop.symm ▸ Submodule.mem_top
    rw [one_pow] at hn
    exact Ideal.eq_top_of_isUnit_mem Q hn isUnit_one
  · obtain ⟨n, hn⟩ := hxy
    rw [mul_pow] at hn
    rcases hQ.2 hn with hxn | ⟨m, hym⟩
    · exact Or.inl ⟨n, hxn⟩
    · exact Or.inr ⟨n * m, by rwa [pow_mul]⟩

/-- Every prime ideal is primary. -/
theorem isPrimaryIdeal_of_isPrime {P : Ideal R} (hP : P.IsPrime) : IsPrimaryIdeal P :=
  ⟨hP.ne_top, fun _ _ hxy => (hP.mem_or_mem hxy).imp_right fun hy => ⟨1, by simpa using hy⟩⟩

/-- **Maximality criterion**: if the radical of an ideal `Q` is maximal, then `Q` is primary. -/
theorem isPrimaryIdeal_of_isMaximal_radical {Q : Ideal R} (hM : Q.radical.IsMaximal) :
    IsPrimaryIdeal Q := by
  refine ⟨fun htop => hM.ne_top (by rw [htop, Ideal.radical_top]), fun x y hxy => ?_⟩
  by_cases hy : y ∈ Q.radical
  · exact Or.inr hy
  · left
    have hsup : Q.radical ⊔ Ideal.span {y} = ⊤ := by
      by_contra hne
      exact hy ((hM.eq_of_le hne le_sup_left) ▸ Ideal.mem_sup_right (Ideal.subset_span rfl))
    obtain ⟨r, hr, s, hs, hrs⟩ := Submodule.mem_sup.mp (hsup.symm ▸ Submodule.mem_top : (1 : R) ∈ _)
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton.mp hs
    obtain ⟨n, hrn⟩ := hr
    have hpow : (1 : R) ∈ Q ⊔ Ideal.span {y} := by
      rw [← one_pow n, ← hrs, add_pow]
      refine Submodule.sum_mem _ fun k hk => ?_
      by_cases hkn : k = n
      · subst hkn
        simpa using Ideal.mem_sup_left hrn
      · have hpos : 1 ≤ n - k := Nat.sub_pos_of_lt
          (lt_of_le_of_ne (Finset.mem_range_succ_iff.mp hk) hkn)
        have hmul_y : (y * a) ^ (n - k) ∈ Ideal.span {y} := by
          rw [mul_pow, Ideal.mem_span_singleton]
          exact dvd_mul_of_dvd_left (dvd_pow_self y (Nat.pos_iff_ne_zero.mp hpos)) _
        exact Ideal.mem_sup_right (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ hmul_y))
    obtain ⟨q, hq, t, ht, hqt⟩ := Submodule.mem_sup.mp hpow
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp ht
    have hx_eq : x = x * q + b * (x * y) := by
      calc x = x * (q + y * b) := by rw [hqt, mul_one]
        _ = x * q + b * (x * y) := by ring
    rw [hx_eq]
    exact Q.add_mem (Q.mul_mem_left x hq) (Q.mul_mem_left b hxy)

/-- Contraction of a primary ideal along a ring homomorphism is primary. -/
theorem IsPrimaryIdeal.comap {S : Type v} [CommRing S] {Q : Ideal S}
    (hQ : IsPrimaryIdeal Q) (φ : R →+* S) : IsPrimaryIdeal (Q.comap φ) := by
  refine ⟨fun htop => hQ.1 ?_, fun x y hxy => ?_⟩
  · have h1 : (1 : R) ∈ Q.comap φ := htop.symm ▸ Submodule.mem_top
    rw [Ideal.mem_comap, map_one] at h1
    exact Ideal.eq_top_of_isUnit_mem Q h1 isUnit_one
  · rw [Ideal.mem_comap, map_mul] at hxy
    exact (hQ.2 hxy).imp_right fun ⟨n, hyn⟩ => ⟨n, by rw [Ideal.mem_comap, map_pow]; exact hyn⟩

private theorem map_ringEquiv_eq_comap_symm {S : Type v} [CommRing S] (e : R ≃+* S) (I : Ideal R) :
    I.map e.toRingHom = I.comap e.symm.toRingHom := by
  ext y
  rw [Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective]
  exact ⟨fun ⟨x, hx, hxy⟩ => by subst hxy; simpa [Ideal.mem_comap] using hx,
    fun hy => ⟨e.symm y, hy, e.apply_symm_apply y⟩⟩

/-- Transport of primary ideals along a ring isomorphism. -/
@[simp]
theorem isPrimaryIdeal_map_ringEquiv {S : Type v} [CommRing S] (e : R ≃+* S) (Q : Ideal R) :
    IsPrimaryIdeal (Q.map (e : R →+* S)) ↔ IsPrimaryIdeal Q := by
  refine ⟨fun h => ?_, fun h => by
    rw [← RingEquiv.toRingHom_eq_coe, map_ringEquiv_eq_comap_symm]
    exact h.comap e.symm.toRingHom⟩
  have hc := h.comap (e : R →+* S)
  rwa [Ideal.comap_map_of_bijective (e : R →+* S) e.bijective] at hc

/-- If `x ∈ Q`, then the colon ideal `Q.colon {x}` is the whole ring `⊤`. -/
theorem colon_singleton_eq_top_of_mem {Q : Ideal R} {x : R} (hx : x ∈ Q) :
    Q.colon {x} = ⊤ := by
  rw [eq_top_iff]
  intro r _
  rw [Submodule.mem_colon_singleton, smul_eq_mul]
  exact Q.mul_mem_left r hx

/-! ### Section 2: Emmy Noether's Irreducible-Ideal Proof of Lasker–Noether Existence -/

/-- An ideal `I` of a commutative ring `R` is *irreducible* if `I ≠ ⊤` and whenever `I = J ⊓ K`,
either `I = J` or `I = K`. -/
def IsIrreducibleIdeal (I : Ideal R) : Prop :=
  I ≠ ⊤ ∧ ∀ J K : Ideal R, I = J ⊓ K → I = J ∨ I = K

/-- Definitional unfolding of `IsIrreducibleIdeal`. -/
theorem isIrreducibleIdeal_def {I : Ideal R} :
    IsIrreducibleIdeal I ↔ I ≠ ⊤ ∧ ∀ J K : Ideal R, I = J ⊓ K → I = J ∨ I = K := Iff.rfl

/-- Strict-order characterization of irreducible ideals. -/
theorem isIrreducibleIdeal_iff {I : Ideal R} :
    IsIrreducibleIdeal I ↔ I ≠ ⊤ ∧ ∀ J K : Ideal R, I < J → I < K → I < J ⊓ K := by
  constructor
  · rintro ⟨hne, hirr⟩
    refine ⟨hne, fun J K hJ hK => lt_of_le_of_ne (le_inf hJ.le hK.le) fun heq => ?_⟩
    rcases hirr J K heq with rfl | rfl
    · exact hJ.ne rfl
    · exact hK.ne rfl
  · rintro ⟨hne, hstrict⟩
    refine ⟨hne, fun J K heq => ?_⟩
    by_contra h
    push Not at h
    exact (hstrict J K (lt_of_le_of_ne (heq.le.trans inf_le_left) h.1)
      (lt_of_le_of_ne (heq.le.trans inf_le_right) h.2)).ne heq

/-- Equivalence between `IsIrreducibleIdeal` and lattice-theoretic `InfIrred`. -/
theorem isIrreducibleIdeal_iff_infIrred {I : Ideal R} :
    IsIrreducibleIdeal I ↔ InfIrred I := by
  rw [isIrreducibleIdeal_def, InfIrred]
  exact ⟨fun ⟨hne, hirr⟩ => ⟨fun hm => hne (top_le_iff.mp (hm le_top)),
      fun J K hJK => (hirr J K hJK.symm).imp Eq.symm Eq.symm⟩,
    fun ⟨hnm, hirr⟩ => ⟨fun ht => hnm (ht ▸ isMax_top),
      fun J K hJK => (hirr hJK.symm).imp Eq.symm Eq.symm⟩⟩

/-- **Emmy Noether's Lemma (Step 1)**: In a commutative Noetherian ring, every proper ideal is
a finite nonempty intersection of irreducible ideals. -/
theorem exists_finset_inf_isIrreducibleIdeal [IsNoetherianRing R] (I : Ideal R) (hI : I ≠ ⊤) :
    ∃ s : Finset (Ideal R), s.Nonempty ∧ (∀ Q ∈ s, IsIrreducibleIdeal Q) ∧ s.inf id = I := by
  classical
  have hwf : WellFounded (fun A B : Ideal R => B < A) :=
    IsNoetherian.wf (inferInstance : IsNoetherian R R)
  revert hI
  induction I using hwf.induction with
  | h K ih =>
    intro hK
    by_cases hirr : IsIrreducibleIdeal K
    · exact ⟨{K}, Finset.singleton_nonempty K, by simpa using hirr, by simp⟩
    · rw [isIrreducibleIdeal_def] at hirr
      push Not at hirr
      obtain ⟨K₁, K₂, hKeq, hne₁, hne₂⟩ := hirr hK
      have hlt₁ : K < K₁ := lt_of_le_of_ne (hKeq.le.trans inf_le_left) hne₁
      have hlt₂ : K < K₂ := lt_of_le_of_ne (hKeq.le.trans inf_le_right) hne₂
      obtain ⟨s₁, hs₁_ne, hs₁_irr, hs₁_inf⟩ :=
        ih K₁ hlt₁ (fun htop => hne₂ (by rw [hKeq, htop, top_inf_eq]))
      obtain ⟨s₂, _, hs₂_irr, hs₂_inf⟩ :=
        ih K₂ hlt₂ (fun htop => hne₁ (by rw [hKeq, htop, inf_top_eq]))
      refine ⟨s₁ ∪ s₂, hs₁_ne.mono Finset.subset_union_left, fun Q hQ => ?_, ?_⟩
      · exact (Finset.mem_union.mp hQ).elim (hs₁_irr Q) (hs₂_irr Q)
      · rw [Finset.inf_union, hs₁_inf, hs₂_inf, ← hKeq]

/-- **Emmy Noether's Lemma (Step 2)**: In a commutative Noetherian ring, every irreducible ideal
is primary. Proved directly via stabilization of the ascending chain `I.colon {y ^ n}`. -/
theorem isPrimaryIdeal_of_isIrreducibleIdeal [IsNoetherianRing R] {I : Ideal R}
    (hI : IsIrreducibleIdeal I) : IsPrimaryIdeal I := by
  refine ⟨hI.1, fun x y hxy => ?_⟩
  by_cases hy : ∃ n : ℕ, y ^ n ∈ I
  · exact Or.inr hy
  · left
    let chain : ℕ →o Ideal R :=
      { toFun := fun n => I.colon {y ^ n}
        monotone' := fun m n hmn r hr => by
          rw [Submodule.mem_colon_singleton, smul_eq_mul] at hr ⊢
          have hpow : r * y ^ n = (r * y ^ m) * y ^ (n - m) := by
            rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hmn]
          rw [hpow]; exact I.mul_mem_right _ hr }
    obtain ⟨N, hN⟩ := (monotone_stabilizes_iff_noetherian.mpr
      (inferInstance : IsNoetherian R R)) chain
    have hstab : I.colon {y ^ (N + 1)} = I.colon {y ^ N} := (hN (N + 1) (Nat.le_succ N)).symm
    have hdecomp : I = (I ⊔ Ideal.span {x}) ⊓ (I ⊔ Ideal.span {y ^ N}) := by
      apply le_antisymm (le_inf le_sup_left le_sup_left)
      intro z hz
      rw [Submodule.mem_inf] at hz
      obtain ⟨i₁, hi₁, u₁, hu₁, hzu₁⟩ := Submodule.mem_sup.mp hz.1
      obtain ⟨i₂, hi₂, u₂, hu₂, hzu₂⟩ := Submodule.mem_sup.mp hz.2
      obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton.mp hu₁
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp hu₂
      have hyz : y * z ∈ I := by
        have : y * z = y * i₁ + a * (x * y) := by rw [← hzu₁]; ring
        rw [this]; exact I.add_mem (I.mul_mem_left y hi₁) (I.mul_mem_left a hxy)
      have hbN1 : b ∈ I.colon {y ^ (N + 1)} := by
        rw [Submodule.mem_colon_singleton, smul_eq_mul]
        have : b * y ^ (N + 1) = y * z - y * i₂ := by rw [← hzu₂, pow_succ]; ring
        rw [this]; exact I.sub_mem hyz (I.mul_mem_left y hi₂)
      rw [hstab, Submodule.mem_colon_singleton, smul_eq_mul] at hbN1
      rw [← hzu₂, mul_comm (y ^ N) b]
      exact I.add_mem hi₂ hbN1
    rcases hI.2 _ _ hdecomp with hleft | hright
    · exact hleft.symm ▸ Ideal.mem_sup_right (Ideal.subset_span rfl)
    · exact absurd ⟨N, hright.symm ▸ Ideal.mem_sup_right (Ideal.subset_span rfl)⟩ hy

/-! ### Section 3: Minimal Primary Decompositions and Lasker–Noether Existence -/

/-- A *minimal primary decomposition* of an ideal `I` in a commutative ring `R` is a finite set
`components` of primary ideals whose intersection is `I`, whose radicals are pairwise distinct,
and such that no component can be omitted without enlarging the intersection. -/
structure MinimalPrimaryDecomposition (I : Ideal R) where
  /-- The finite collection of primary ideals intersecting to `I`. -/
  components : Finset (Ideal R)
  /-- The intersection of the primary components equals `I`. -/
  inf_eq : components.inf id = I
  /-- Every component is a primary ideal. -/
  primary : ∀ ⦃Q⦄, Q ∈ components → IsPrimaryIdeal Q
  /-- Distinct components have distinct radicals. -/
  distinct_radicals : (components : Set (Ideal R)).Pairwise (fun Q₁ Q₂ => Q₁.radical ≠ Q₂.radical)
  /-- No component is redundant in the intersection. -/
  irredundant : ∀ ⦃Q⦄, Q ∈ components → ¬ (components.erase Q).inf id ≤ Q

/-- Two minimal primary decompositions of `I` are equal iff they have the same components. -/
@[ext]
theorem MinimalPrimaryDecomposition.ext {I : Ideal R}
    {D₁ D₂ : MinimalPrimaryDecomposition I} (h : D₁.components = D₂.components) : D₁ = D₂ := by
  cases D₁; cases D₂; simp only [MinimalPrimaryDecomposition.mk.injEq]; exact h

/-- The finite set of prime radicals arising from a minimal primary decomposition. -/
noncomputable def MinimalPrimaryDecomposition.radicals {I : Ideal R}
    (D : MinimalPrimaryDecomposition I) : Finset (Ideal R) := by
  classical exact D.components.image Ideal.radical

/-- Definitional unfolding of `MinimalPrimaryDecomposition.radicals`. -/
theorem MinimalPrimaryDecomposition.radicals_def {I : Ideal R}
    (D : MinimalPrimaryDecomposition I) :
    (D.radicals : Set (Ideal R)) = Ideal.radical '' (D.components : Set (Ideal R)) := by
  classical simp [MinimalPrimaryDecomposition.radicals]

/-- Membership in `D.radicals`. -/
@[simp]
theorem MinimalPrimaryDecomposition.mem_radicals {I : Ideal R}
    (D : MinimalPrimaryDecomposition I) {P : Ideal R} :
    P ∈ D.radicals ↔ ∃ Q ∈ D.components, Q.radical = P := by
  classical simp [MinimalPrimaryDecomposition.radicals]

/-- Every component of a minimal primary decomposition of `I` contains `I`. -/
theorem MinimalPrimaryDecomposition.le_of_mem {I : Ideal R}
    (D : MinimalPrimaryDecomposition I) {Q : Ideal R} (hQ : Q ∈ D.components) : I ≤ Q := by
  rw [← D.inf_eq]; exact Finset.inf_le (f := id) hQ

/-- The radical of every component in a minimal primary decomposition is prime. -/
theorem MinimalPrimaryDecomposition.radical_isPrime {I : Ideal R}
    (D : MinimalPrimaryDecomposition I) {Q : Ideal R} (hQ : Q ∈ D.components) :
    Q.radical.IsPrime := radical_of_isPrimary_isPrime (D.primary hQ)

/-- The radical map is injective on the components of a minimal primary decomposition. -/
theorem MinimalPrimaryDecomposition.injOn_radical {I : Ideal R}
    (D : MinimalPrimaryDecomposition I) :
    Set.InjOn Ideal.radical (D.components : Set (Ideal R)) := fun _ h₁ _ h₂ hrad =>
  by_contra fun hne => D.distinct_radicals h₁ h₂ hne hrad

/-- A minimal primary decomposition of a proper ideal has at least one component. -/
theorem MinimalPrimaryDecomposition.components_nonempty {I : Ideal R}
    (D : MinimalPrimaryDecomposition I) (hI : I ≠ ⊤) : D.components.Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro hemp; apply hI; rw [← D.inf_eq, hemp, Finset.inf_empty]

private theorem colon_univ_eq_self (Q : Ideal R) : Q.colon (Set.univ : Set R) = Q := by
  ext r; simp only [Submodule.mem_colon, Set.mem_univ, forall_const, smul_eq_mul]
  exact ⟨fun h => by simpa using h 1, fun hr x => Q.mul_mem_right x hr⟩

/-- Conversion from `MinimalPrimaryDecomposition I` to Mathlib's
`Submodule.IsMinimalPrimaryDecomposition`. -/
theorem MinimalPrimaryDecomposition.toSubmoduleMinimal {I : Ideal R}
    (D : MinimalPrimaryDecomposition I) : I.IsMinimalPrimaryDecomposition D.components :=
  { inf_eq := D.inf_eq
    primary := fun _ hQ => isPrimaryIdeal_iff_idealIsPrimary.mp (D.primary hQ)
    distinct := fun _ h₁ _ h₂ hne => by
      simpa [Function.onFun, colon_univ_eq_self] using D.distinct_radicals h₁ h₂ hne
    minimal := D.irredundant }

/-- Conversion from Mathlib's `Submodule.IsMinimalPrimaryDecomposition` to
`MinimalPrimaryDecomposition I`. -/
def MinimalPrimaryDecomposition.ofSubmoduleMinimal {I : Ideal R} {t : Finset (Ideal R)}
    (ht : I.IsMinimalPrimaryDecomposition t) : MinimalPrimaryDecomposition I where
  components := t
  inf_eq := ht.inf_eq
  primary := fun _ hQ => isPrimaryIdeal_iff_idealIsPrimary.mpr (ht.primary hQ)
  distinct_radicals := fun _ h₁ _ h₂ hne => by
    simpa [Function.onFun, colon_univ_eq_self] using ht.distinct h₁ h₂ hne
  irredundant := ht.minimal

private theorem radical_map_ringEquiv {S : Type v} [CommRing S] (e : R ≃+* S) (Q : Ideal R) :
    (Q.map e.toRingHom).radical = Q.radical.map e.toRingHom := by
  rw [map_ringEquiv_eq_comap_symm, map_ringEquiv_eq_comap_symm]
  ext x; simp only [Ideal.mem_radical_iff, Ideal.mem_comap, map_pow]

private theorem inf_map_ringEquiv {S : Type v} [CommRing S] (e : R ≃+* S)
    (s : Finset (Ideal R)) :
    (s.inf id).map e.toRingHom = s.inf (fun Q => Q.map e.toRingHom) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Ideal.map_top]
  | insert a t hat ih =>
    rw [Finset.inf_insert, Finset.inf_insert, ← ih]
    simp only [id_eq, map_ringEquiv_eq_comap_symm]
    exact Ideal.comap_inf e.symm.toRingHom a (t.inf id)

/-- Functorial transport of a minimal primary decomposition along a ring isomorphism. -/
noncomputable def MinimalPrimaryDecomposition.mapRingEquiv {S : Type v} [CommRing S]
    (e : R ≃+* S) {I : Ideal R} (D : MinimalPrimaryDecomposition I) :
    MinimalPrimaryDecomposition (I.map e.toRingHom) := by
  classical
  have hinj : Function.Injective (Ideal.map e.toRingHom) := fun _ _ h => by
    have := congrArg (Ideal.comap e.toRingHom) h
    rwa [Ideal.comap_map_of_bijective e.toRingHom e.bijective,
      Ideal.comap_map_of_bijective e.toRingHom e.bijective] at this
  refine
    { components := D.components.image (Ideal.map e.toRingHom)
      inf_eq := by
        rw [Finset.inf_image]
        simpa [Function.comp_def, D.inf_eq] using (inf_map_ringEquiv e D.components).symm
      primary := fun _ hQ => by
        obtain ⟨Q₀, hQ₀, rfl⟩ := Finset.mem_image.mp hQ
        exact (isPrimaryIdeal_map_ringEquiv e Q₀).mpr (D.primary hQ₀)
      distinct_radicals := fun _ h₁ _ h₂ hne => by
        obtain ⟨A₁, hA₁, rfl⟩ := Finset.mem_image.mp h₁
        obtain ⟨A₂, hA₂, rfl⟩ := Finset.mem_image.mp h₂
        rw [radical_map_ringEquiv, radical_map_ringEquiv]
        exact fun heq => D.distinct_radicals hA₁ hA₂ (fun h => hne (h ▸ rfl)) (hinj heq)
      irredundant := fun _ hQ hle => by
        obtain ⟨Q₀, hQ₀, rfl⟩ := Finset.mem_image.mp hQ
        rw [(Finset.image_erase hinj D.components Q₀).symm, Finset.inf_image] at hle
        change (D.components.erase Q₀).inf (fun Q => Q.map e.toRingHom) ≤ _ at hle
        rw [(inf_map_ringEquiv e (D.components.erase Q₀)).symm] at hle
        have hc := Ideal.comap_mono (f := e.toRingHom) hle
        rw [Ideal.comap_map_of_bijective e.toRingHom e.bijective,
          Ideal.comap_map_of_bijective e.toRingHom e.bijective] at hc
        exact D.irredundant hQ₀ hc }

/-- The components of `D.mapRingEquiv e` are the images of `D.components` under `e`. -/
@[simp]
theorem MinimalPrimaryDecomposition.mem_mapRingEquiv_components {S : Type v} [CommRing S]
    (e : R ≃+* S) {I : Ideal R} (D : MinimalPrimaryDecomposition I) {Q : Ideal S} :
    Q ∈ (D.mapRingEquiv e).components ↔ ∃ Q₀ ∈ D.components, Q₀.map e.toRingHom = Q := by
  classical simp [MinimalPrimaryDecomposition.mapRingEquiv]

private theorem exists_irredundant_subset {I : Ideal R} (s : Finset (Ideal R))
    (hinf : s.inf id = I) :
    ∃ t : Finset (Ideal R), t ⊆ s ∧ t.inf id = I ∧
      ∀ ⦃Q⦄, Q ∈ t → ¬ (t.erase Q).inf id ≤ Q := by
  classical
  induction hn : s.card using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    by_cases hirr : ∀ ⦃Q⦄, Q ∈ s → ¬ (s.erase Q).inf id ≤ Q
    · exact ⟨s, Finset.Subset.refl s, hinf, hirr⟩
    · push Not at hirr
      obtain ⟨Q, hQ, hle⟩ := hirr
      have herase_inf : (s.erase Q).inf id = I := by
        have h1 : (insert Q (s.erase Q)).inf id = Q ⊓ (s.erase Q).inf id := Finset.inf_insert ..
        rw [Finset.insert_erase hQ, hinf] at h1
        exact (inf_eq_right.mpr hle).symm.trans h1.symm
      have hcard : (s.erase Q).card < n := hn ▸ Finset.card_erase_lt_of_mem hQ
      obtain ⟨t, ht_sub, ht_inf, ht_irr⟩ := ih (s.erase Q).card hcard (s.erase Q) herase_inf rfl
      exact ⟨t, ht_sub.trans (Finset.erase_subset Q s), ht_inf, ht_irr⟩

/-- Any finite primary decomposition of `I` can be refined to a minimal primary decomposition. -/
theorem exists_minimalPrimaryDecomposition_of_primaryDecomposition {I : Ideal R}
    {s : Finset (Ideal R)} (hinf : s.inf id = I) (hprim : ∀ Q ∈ s, IsPrimaryIdeal Q) :
    Nonempty (MinimalPrimaryDecomposition I) := by
  classical
  let rads : Finset (Ideal R) := s.image Ideal.radical
  let grp : Ideal R → Ideal R := fun P => (s.filter (fun Q => Q.radical = P)).inf id
  have hgrp_prim : ∀ P ∈ rads, (grp P).IsPPrimary P := by
    intro P hP
    obtain ⟨Q₀, hQ₀, rfl⟩ := Finset.mem_image.mp hP
    have hne : (s.filter (fun Q => Q.radical = Q₀.radical)).Nonempty :=
      ⟨Q₀, Finset.mem_filter.mpr ⟨hQ₀, rfl⟩⟩
    exact Ideal.isPPrimary_finsetInf hne fun Q hQ => by
      obtain ⟨hQs, hQrad⟩ := Finset.mem_filter.mp hQ
      exact ⟨isPrimaryIdeal_iff_idealIsPrimary.mp (hprim Q hQs), hQrad⟩
  let merged : Finset (Ideal R) := rads.image grp
  have hmerged_inf : merged.inf id = I := by
    rw [← hinf]
    refine le_antisymm (Finset.le_inf fun Q hQ => ?_) (Finset.le_inf fun M hM => ?_)
    · exact (Finset.inf_le (f := id)
        (Finset.mem_image_of_mem grp (Finset.mem_image_of_mem Ideal.radical hQ))).trans
        (Finset.inf_le (f := id) (Finset.mem_filter.mpr ⟨hQ, rfl⟩))
    · obtain ⟨P, _, rfl⟩ := Finset.mem_image.mp hM
      exact Finset.le_inf fun Q hQ => Finset.inf_le (f := id) (Finset.mem_filter.mp hQ).1
  have hmerged_prim : ∀ M ∈ merged, IsPrimaryIdeal M := fun _ hM => by
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hM
    exact isPrimaryIdeal_iff_idealIsPrimary.mpr (hgrp_prim P hP).1
  have hmerged_dist : (merged : Set (Ideal R)).Pairwise
      (fun M₁ M₂ => M₁.radical ≠ M₂.radical) := fun _ h₁ _ h₂ hne => by
    obtain ⟨P₁, hP₁, rfl⟩ := Finset.mem_image.mp h₁
    obtain ⟨P₂, hP₂, rfl⟩ := Finset.mem_image.mp h₂
    rw [(hgrp_prim P₁ hP₁).2, (hgrp_prim P₂ hP₂).2]
    exact fun hPeq => hne (hPeq ▸ rfl)
  obtain ⟨t, ht_sub, ht_inf, ht_irr⟩ := exists_irredundant_subset merged hmerged_inf
  exact ⟨⟨t, ht_inf, fun _ hQ => hmerged_prim _ (ht_sub hQ), hmerged_dist.mono ht_sub, ht_irr⟩⟩

/-- **Lasker–Noether Existence Theorem**: every proper ideal in a commutative Noetherian ring
admits a minimal primary decomposition. -/
theorem laskerNoether_exists_primaryDecomposition [IsNoetherianRing R] (I : Ideal R)
    (hI : I ≠ ⊤) : Nonempty (MinimalPrimaryDecomposition I) := by
  obtain ⟨s, _, hs_irr, hs_inf⟩ := exists_finset_inf_isIrreducibleIdeal I hI
  exact exists_minimalPrimaryDecomposition_of_primaryDecomposition hs_inf
    fun Q hQ => isPrimaryIdeal_of_isIrreducibleIdeal (hs_irr Q hQ)

/-- Companion existence theorem for an arbitrary ideal `I` (including `I = ⊤`, represented by
the empty decomposition). -/
theorem laskerNoether_exists_primaryDecomposition_any [IsNoetherianRing R] (I : Ideal R) :
    Nonempty (MinimalPrimaryDecomposition I) := by
  by_cases hI : I = ⊤
  · subst hI
    exact ⟨⟨∅, by simp, fun _ h => absurd h (Finset.notMem_empty _),
      by simp, fun _ h => absurd h (Finset.notMem_empty _)⟩⟩
  · exact laskerNoether_exists_primaryDecomposition I hI

/-! ### Section 4: First Uniqueness Theorem -/

private theorem mem_finsetInf_iff {ι : Type*} (s : Finset ι) (f : ι → Ideal R) (r : R) :
    r ∈ s.inf f ↔ ∀ i ∈ s, r ∈ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih => rw [Finset.inf_insert, Submodule.mem_inf, ih]; simp

private theorem colon_finsetInf (s : Finset (Ideal R)) (x : R) :
    (s.inf id).colon {x} = s.inf (fun Q => Q.colon {x}) := by
  ext r; simp only [Submodule.mem_colon_singleton, smul_eq_mul, mem_finsetInf_iff, id_eq]

private theorem radical_finsetInf_map {ι : Type*} (s : Finset ι) (f : ι → Ideal R) :
    (s.inf f).radical = s.inf (fun i => (f i).radical) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Ideal.radical_top]
  | insert a t hat ih => rw [Finset.inf_insert, Finset.inf_insert, Ideal.radical_inf, ih]

private theorem exists_le_of_finsetInf_le_prime {ι : Type*} {s : Finset ι} {f : ι → Ideal R}
    {P : Ideal R} (hP : P.IsPrime) (hle : s.inf f ≤ P) : ∃ i ∈ s, f i ≤ P := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.inf_empty] at hle
    exact absurd (top_le_iff.mp hle) hP.ne_top
  | insert a t hat ih =>
    rw [Finset.inf_insert] at hle
    rcases hP.inf_le.mp hle with ha | ht
    · exact ⟨a, Finset.mem_insert_self a t, ha⟩
    · obtain ⟨i, hi, hile⟩ := ih ht; exact ⟨i, Finset.mem_insert_of_mem hi, hile⟩

/-- For any minimal primary decomposition `D` of `I` and any `x : R`, the radical of the colon
ideal `I.colon {x}` equals the intersection of the radicals of those components not containing
`x`. -/
theorem MinimalPrimaryDecomposition.radical_colon_eq_inf {I : Ideal R}
    (D : MinimalPrimaryDecomposition I) (x : R) :
    (I.colon {x}).radical =
      (by classical exact (D.components.filter (fun Q => x ∉ Q)).inf Ideal.radical) := by
  classical
  have hI : D.components.inf id = I := D.inf_eq
  conv_lhs => rw [← hI]
  rw [colon_finsetInf, radical_finsetInf_map]
  refine le_antisymm (Finset.le_inf fun Q hQ => ?_) (Finset.le_inf fun Q hQ => ?_)
  · obtain ⟨hQD, hxQ⟩ := Finset.mem_filter.mp hQ
    have hcol : (Q.colon {x}).radical = Q.radical :=
      (Ideal.IsPPrimary.colon_singleton_of_notMem
        ⟨isPrimaryIdeal_iff_idealIsPrimary.mp (D.primary hQD), rfl⟩ hxQ).2
    rw [← hcol]; exact Finset.inf_le hQD
  · by_cases hxQ : x ∈ Q
    · rw [colon_singleton_eq_top_of_mem hxQ, Ideal.radical_top]; exact le_top
    · rw [(Ideal.IsPPrimary.colon_singleton_of_notMem
        ⟨isPrimaryIdeal_iff_idealIsPrimary.mp (D.primary hQ), rfl⟩ hxQ).2]
      exact Finset.inf_le (Finset.mem_filter.mpr ⟨hQ, hxQ⟩)

/-- **First Uniqueness Theorem (Colon-Radical Characterization)**: the prime radicals appearing
in any minimal primary decomposition of `I` are precisely the prime ideals of the form
`(I.colon {x}).radical` for `x : R`. -/
theorem firstUniqueness_radical_image_eq {I : Ideal R} (D : MinimalPrimaryDecomposition I) :
    Ideal.radical '' (D.components : Set (Ideal R)) =
      {P : Ideal R | P.IsPrime ∧ ∃ x : R, P = (I.colon {x}).radical} := by
  classical
  ext P
  constructor
  · rintro ⟨Q, hQ, rfl⟩
    refine ⟨D.radical_isPrime hQ, ?_⟩
    obtain ⟨x, hx_inf, hxQ⟩ := IsConcreteLE.not_le_iff_exists.mp (D.irredundant hQ)
    refine ⟨x, ?_⟩
    rw [D.radical_colon_eq_inf x]
    have hfilt : D.components.filter (fun Q' => x ∉ Q') = {Q} := by
      ext Q'
      simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun ⟨hQ'D, hxQ'⟩ => by_contra fun hne =>
          hxQ' (Finset.inf_le (f := id) (Finset.mem_erase.mpr ⟨hne, hQ'D⟩) hx_inf),
        fun h => h ▸ ⟨hQ, hxQ⟩⟩
    rw [hfilt, Finset.inf_singleton]
  · rintro ⟨hP, x, rfl⟩
    rw [D.radical_colon_eq_inf x] at hP ⊢
    obtain ⟨Q, hQfilt, hQle⟩ := exists_le_of_finsetInf_le_prime hP le_rfl
    exact ⟨Q, (Finset.mem_filter.mp hQfilt).1, le_antisymm hQle (Finset.inf_le hQfilt)⟩

/-- **First Uniqueness Theorem (Uniqueness of Associated Radicals)**: any two minimal primary
decompositions of `I` determine the same finite set of prime radicals. -/
theorem firstUniqueness_radicals_eq {I : Ideal R}
    (D₁ D₂ : MinimalPrimaryDecomposition I) : D₁.radicals = D₂.radicals := by
  apply Finset.coe_injective
  rw [D₁.radicals_def, D₂.radicals_def,
    firstUniqueness_radical_image_eq D₁, firstUniqueness_radical_image_eq D₂]

/-- **First Uniqueness Theorem (Bridge to `associatedPrimes`)**: the prime radicals of any
minimal primary decomposition of `I` equal `I.associatedPrimes`. -/
theorem firstUniqueness_radical_image_eq_associatedPrimes {I : Ideal R}
    (D : MinimalPrimaryDecomposition I) :
    Ideal.radical '' (D.components : Set (Ideal R)) = I.associatedPrimes := by
  rw [firstUniqueness_radical_image_eq D]
  ext P
  rw [Submodule.AssociatePrimes.mem_iff, Submodule.isAssociatedPrime_def]
  simp only [Set.mem_ofPred_eq]

/-- Every minimal prime over `I` occurs as the radical of some component in every minimal
primary decomposition of `I`. -/
theorem minimalPrimes_subset_radical_image {I : Ideal R} (D : MinimalPrimaryDecomposition I) :
    I.minimalPrimes ⊆ Ideal.radical '' (D.components : Set (Ideal R)) := by
  intro P hP
  obtain ⟨Q, hQ, hQle⟩ := exists_le_of_finsetInf_le_prime hP.1.1 (D.inf_eq.le.trans hP.1.2)
  have hrad_le : Q.radical ≤ P := hP.1.1.radical ▸ Ideal.radical_mono hQle
  exact ⟨Q, hQ, le_antisymm hrad_le
    (hP.2 ⟨D.radical_isPrime hQ, (D.le_of_mem hQ).trans Ideal.le_radical⟩ hrad_le)⟩

/-- Every minimal prime over `I` is the radical of some component of `D`. -/
theorem exists_component_of_mem_minimalPrimes {I : Ideal R} (D : MinimalPrimaryDecomposition I)
    {P : Ideal R} (hP : P ∈ I.minimalPrimes) :
    ∃ Q ∈ D.components, Q.radical = P := minimalPrimes_subset_radical_image D hP

/-! ### Section 5: Isolated vs Embedded Components & Second Uniqueness Theorem -/

/-- **Saturation Characterization of Isolated Components**: if `Q` is an isolated component of a
minimal primary decomposition of `I` with radical `P ∈ I.minimalPrimes`, then `Q` equals the
saturation `{r : R | ∃ s ∉ P, s * r ∈ I}` of `I` with respect to `R \ P`. -/
theorem isolated_component_eq_saturation {I : Ideal R} (D : MinimalPrimaryDecomposition I)
    {Q : Ideal R} (hQ : Q ∈ D.components) (hmin : Q.radical ∈ I.minimalPrimes) :
    (Q : Set R) = {r : R | ∃ s ∉ Q.radical, s * r ∈ I} := by
  classical
  have hPprime : Q.radical.IsPrime := D.radical_isPrime hQ
  ext r
  simp only [SetLike.mem_coe, Set.mem_ofPred_eq]
  constructor
  · intro hr
    have hex : ∀ Q' : Ideal R, Q' ∈ D.components.erase Q → ∃ t ∈ Q', t ∉ Q.radical := by
      intro Q' hQ'
      obtain ⟨hne, hQ'D⟩ := Finset.mem_erase.mp hQ'
      have hnotle : ¬ Q'.radical ≤ Q.radical := fun hle =>
        D.distinct_radicals hQ'D hQ hne
          (le_antisymm hle (hmin.2 ⟨D.radical_isPrime hQ'D,
            (D.le_of_mem hQ'D).trans Ideal.le_radical⟩ hle))
      obtain ⟨s, ⟨n, hsn⟩, hsP⟩ := IsConcreteLE.not_le_iff_exists.mp hnotle
      exact ⟨s ^ n, hsn, fun hpow => hsP (hPprime.mem_of_pow_mem n hpow)⟩
    choose f hf using hex
    let s : R := ∏ Q' ∈ (D.components.erase Q).attach, f Q'.1 Q'.2
    refine ⟨s, fun hsP => ?_, ?_⟩
    · obtain ⟨Q', _, hQ'P⟩ := hPprime.prod_mem_iff.mp hsP
      exact (hf Q'.1 Q'.2).2 hQ'P
    · rw [← D.inf_eq, mem_finsetInf_iff]
      intro Q' hQ'
      by_cases hEq : Q' = Q
      · subst hEq; exact Q'.mul_mem_left s hr
      · have hmem : Q' ∈ D.components.erase Q := Finset.mem_erase.mpr ⟨hEq, hQ'⟩
        have hdvd : f Q' hmem ∣ s := Finset.dvd_prod_of_mem
          (fun x : {x // x ∈ D.components.erase Q} => f x.1 x.2) (Finset.mem_attach _ ⟨Q', hmem⟩)
        obtain ⟨c, hc⟩ := hdvd
        rw [id_eq, hc, mul_assoc]; exact Q'.mul_mem_right _ (hf Q' hmem).1
  · rintro ⟨s, hsP, hsr⟩
    exact ((D.primary hQ).mem_or_mem_radical (mul_comm s r ▸ D.le_of_mem hQ hsr)).resolve_right hsP

/-- **Localization Characterization of Isolated Components**: an isolated primary component `Q`
with minimal prime radical `P` equals the contraction of the extended ideal `I S` along
`algebraMap R S` for any localization `S` of `R` at `P`. -/
theorem isolated_component_eq_comap_map_localization {I : Ideal R}
    (D : MinimalPrimaryDecomposition I) {Q P : Ideal R} [P.IsPrime]
    (hQ : Q ∈ D.components) (hQP : Q.radical = P) (hmin : P ∈ I.minimalPrimes)
    (S : Type v) [CommRing S] [Algebra R S] [IsLocalization.AtPrime S P] :
    Q = (I.map (algebraMap R S)).comap (algebraMap R S) := by
  have hsat := isolated_component_eq_saturation D hQ (hQP.symm ▸ hmin)
  ext r
  have hrQ : r ∈ Q ↔ ∃ s ∉ P, s * r ∈ I := by simpa [hQP] using Set.ext_iff.mp hsat r
  rw [hrQ, Ideal.mem_comap, IsLocalization.algebraMap_mem_map_algebraMap_iff P.primeCompl]
  rfl

/-- **Second Uniqueness Theorem**: isolated primary components are independent of the choice
of minimal primary decomposition. -/
theorem secondUniqueness_isolated_component_eq {I : Ideal R}
    (D₁ D₂ : MinimalPrimaryDecomposition I) {P Q₁ Q₂ : Ideal R}
    (hmin : P ∈ I.minimalPrimes)
    (hQ₁ : Q₁ ∈ D₁.components) (hQ₂ : Q₂ ∈ D₂.components)
    (hr₁ : Q₁.radical = P) (hr₂ : Q₂.radical = P) : Q₁ = Q₂ := by
  have h₁ := isolated_component_eq_saturation D₁ hQ₁ (hr₁.symm ▸ hmin)
  have h₂ := isolated_component_eq_saturation D₂ hQ₂ (hr₂.symm ▸ hmin)
  rw [hr₁] at h₁; rw [hr₂] at h₂
  exact SetLike.coe_injective (h₁.trans h₂.symm)

/-- **First and Second Uniqueness Theorems for Minimal Primary Decompositions**:
for any two minimal primary decompositions `D₁` and `D₂` of an ideal `I` in a commutative ring `R`:
1. The radicals of `D₁` are precisely the prime ideals of the form `(I.colon {x}).radical`.
2. `D₁` and `D₂` have the exact same finite set of prime radicals.
3. Every isolated primary component (whose radical `P` is minimal over `I`) is uniquely determined
   and coincides with the contraction of `I R_P` back to `R`. -/
theorem firstSecondUniqueness_primaryDecomposition {I : Ideal R}
    (D₁ D₂ : MinimalPrimaryDecomposition I) :
    (Ideal.radical '' (D₁.components : Set (Ideal R)) =
        {P : Ideal R | P.IsPrime ∧ ∃ x : R, P = (I.colon {x}).radical}) ∧
      D₁.radicals = D₂.radicals ∧
      ∀ (P : Ideal R) [P.IsPrime], P ∈ I.minimalPrimes →
        ∀ Q₁ ∈ D₁.components, ∀ Q₂ ∈ D₂.components,
          Q₁.radical = P → Q₂.radical = P →
            Q₁ = Q₂ ∧
              Q₁ = (I.map (algebraMap R (Localization.AtPrime P))).comap
                (algebraMap R (Localization.AtPrime P)) :=
  ⟨firstUniqueness_radical_image_eq D₁, firstUniqueness_radicals_eq D₁ D₂,
    fun P _ hmin _ hQ₁ _ hQ₂ hr₁ hr₂ =>
      ⟨secondUniqueness_isolated_component_eq D₁ D₂ hmin hQ₁ hQ₂ hr₁ hr₂,
        isolated_component_eq_comap_map_localization D₁ hQ₁ hr₁ hmin (Localization.AtPrime P)⟩⟩

/-! ### Section 6: Concrete Non-Vacuity Witnesses -/

private noncomputable def mkPairMPD {I Q₁ Q₂ : Ideal R} (hinf : Q₁ ⊓ Q₂ = I)
    (h₁ : IsPrimaryIdeal Q₁) (h₂ : IsPrimaryIdeal Q₂) (hrad : Q₁.radical ≠ Q₂.radical)
    (h12 : ¬ Q₂ ≤ Q₁) (h21 : ¬ Q₁ ≤ Q₂) : MinimalPrimaryDecomposition I := by
  classical
  have hne : Q₁ ≠ Q₂ := fun h => hrad (h ▸ rfl)
  refine
    { components := {Q₁, Q₂}
      inf_eq := by rw [Finset.inf_insert, Finset.inf_singleton, id_eq, id_eq, hinf]
      primary := fun _ hQ => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hQ
        exact hQ.elim (· ▸ h₁) (· ▸ h₂)
      distinct_radicals := fun _ hA _ hB hne' => by
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hA hB
        rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
        · exact absurd rfl hne'
        · exact hrad
        · exact hrad.symm
        · exact absurd rfl hne'
      irredundant := fun _ hQ hle => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hQ
        rcases hQ with rfl | rfl
        · rw [Finset.erase_insert (by simp [hne]), Finset.inf_singleton, id_eq] at hle
          exact h12 hle
        · rw [Finset.erase_insert_of_ne hne, Finset.erase_singleton] at hle
          simp only [Finset.inf_insert, Finset.inf_empty, id_eq, inf_top_eq] at hle
          exact h21 hle }

private theorem span_two_int_isMaximal : (Ideal.span {(2 : ℤ)}).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨fun h1 => by rw [Ideal.mem_span_singleton] at h1; omega, fun J a hle ha2 haJ => ?_⟩
  rw [Ideal.mem_span_singleton] at ha2
  have h1 : (1 : ℤ) = a - (a / 2) * 2 := by omega
  rw [h1]; exact J.sub_mem haJ (J.mul_mem_left _ (hle (Ideal.subset_span rfl)))

private theorem span_three_int_isMaximal : (Ideal.span {(3 : ℤ)}).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨fun h1 => by rw [Ideal.mem_span_singleton] at h1; omega, fun J a hle ha3 haJ => ?_⟩
  rw [Ideal.mem_span_singleton] at ha3
  have h3J : (3 : ℤ) ∈ J := hle (Ideal.subset_span rfl)
  rcases (by omega : a % 3 = 1 ∨ a % 3 = 2) with h1 | h2
  · rw [show (1 : ℤ) = a - (a / 3) * 3 by omega]; exact J.sub_mem haJ (J.mul_mem_left _ h3J)
  · rw [show (1 : ℤ) = (a / 3 + 1) * 3 - a by omega]; exact J.sub_mem (J.mul_mem_left _ h3J) haJ

private theorem witness_isPrimaryIdeal_span_four_int :
    (Ideal.span {(4 : ℤ)}).IsPPrimary (Ideal.span {(2 : ℤ)}) := by
  have hsq : Ideal.span {(4 : ℤ)} = Ideal.span {(2 : ℤ)} ^ 2 := by
    rw [Ideal.span_singleton_pow]; norm_num
  rw [hsq]
  exact Ideal.isPPrimary_pow_of_isMaximal span_two_int_isMaximal (by norm_num)

private theorem witness_span_four_not_isPrime : ¬ (Ideal.span {(4 : ℤ)}).IsPrime := by
  intro hP
  have h2 : (2 : ℤ) ∈ Ideal.span {(4 : ℤ)} :=
    (hP.mem_or_mem (Ideal.subset_span (by norm_num) : (2 : ℤ) * 2 ∈ _)).elim id id
  rw [Ideal.mem_span_singleton] at h2; omega

private theorem two_mem_of_span_four_lt {J : Ideal ℤ} (hlt : Ideal.span {(4 : ℤ)} < J) :
    (2 : ℤ) ∈ J := by
  obtain ⟨a, haJ, ha4⟩ := IsConcreteLE.not_le_iff_exists.mp (not_le_of_gt hlt)
  rw [Ideal.mem_span_singleton] at ha4
  have h4J : (4 : ℤ) ∈ J := hlt.le (Ideal.subset_span rfl)
  rcases (by omega : a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3) with h1 | h2 | h3
  · rw [show (2 : ℤ) = 2 * a - (2 * (a / 4)) * 4 by omega]
    exact J.sub_mem (J.mul_mem_left 2 haJ) (J.mul_mem_left _ h4J)
  · rw [show (2 : ℤ) = a - (a / 4) * 4 by omega]
    exact J.sub_mem haJ (J.mul_mem_left _ h4J)
  · rw [show (2 : ℤ) = (2 * (a / 4) + 2) * 4 - 2 * a by omega]
    exact J.sub_mem (J.mul_mem_left _ h4J) (J.mul_mem_left 2 haJ)

private theorem witness_isIrreducibleIdeal_span_four_int :
    IsIrreducibleIdeal (Ideal.span {(4 : ℤ)}) := by
  refine ⟨witness_isPrimaryIdeal_span_four_int.ne_top, fun J K hJK => ?_⟩
  by_contra h; push Not at h
  have h2 : (2 : ℤ) ∈ Ideal.span {(4 : ℤ)} := hJK ▸
    ⟨two_mem_of_span_four_lt (lt_of_le_of_ne (hJK.le.trans inf_le_left) h.1),
     two_mem_of_span_four_lt (lt_of_le_of_ne (hJK.le.trans inf_le_right) h.2)⟩
  rw [Ideal.mem_span_singleton] at h2; omega

private noncomputable def witnessMinimalPrimaryDecompositionTwelveInt :
    MinimalPrimaryDecomposition (Ideal.span {(12 : ℤ)}) :=
  mkPairMPD
    (by ext n; simp only [Submodule.mem_inf, Ideal.mem_span_singleton]; omega)
    (isPrimaryIdeal_iff_idealIsPrimary.mpr witness_isPrimaryIdeal_span_four_int.1)
    (isPrimaryIdeal_of_isPrime span_three_int_isMaximal.isPrime)
    (by
      rw [witness_isPrimaryIdeal_span_four_int.2, span_three_int_isMaximal.isPrime.radical]
      intro h; have h3 : (3 : ℤ) ∈ Ideal.span {(2 : ℤ)} := h ▸ Ideal.subset_span rfl
      rw [Ideal.mem_span_singleton] at h3; omega)
    (fun hle => by
      have h3 : (3 : ℤ) ∈ Ideal.span {(4 : ℤ)} := hle (Ideal.subset_span rfl)
      rw [Ideal.mem_span_singleton] at h3; omega)
    (fun hle => by
      have h4 : (4 : ℤ) ∈ Ideal.span {(3 : ℤ)} := hle (Ideal.subset_span rfl)
      rw [Ideal.mem_span_singleton] at h4; omega)

private theorem witness_twelve_components :
    witnessMinimalPrimaryDecompositionTwelveInt.components =
        {Ideal.span {(4 : ℤ)}, Ideal.span {(3 : ℤ)}} ∧
      witnessMinimalPrimaryDecompositionTwelveInt.radicals =
        {Ideal.span {(2 : ℤ)}, Ideal.span {(3 : ℤ)}} := by
  classical
  refine ⟨rfl, ?_⟩
  ext P
  simp only [MinimalPrimaryDecomposition.mem_radicals,
    witnessMinimalPrimaryDecompositionTwelveInt, mkPairMPD, Finset.mem_insert,
    Finset.mem_singleton]
  exact ⟨fun ⟨_, h,
    hr⟩ => h.elim (fun h4 => Or.inl (hr ▸ h4 ▸ witness_isPrimaryIdeal_span_four_int.2))
      (fun h3 => Or.inr (hr ▸ h3 ▸ span_three_int_isMaximal.isPrime.radical)),
    fun h => h.elim (fun h2 => ⟨Ideal.span {(4 : ℤ)}, Or.inl rfl,
      h2 ▸ witness_isPrimaryIdeal_span_four_int.2⟩)
      (fun h3 => ⟨Ideal.span {(3 : ℤ)}, Or.inr rfl, h3 ▸ span_three_int_isMaximal.isPrime.radical⟩)⟩

/-! #### Embedded Prime Non-Uniqueness Witness in `K[X, Y]` -/

section EmbeddedWitness

variable (K : Type u) [Field K]

private theorem monomial_factor_fin2 {a b : ℕ} {d : Fin 2 →₀ ℕ} (ha : a ≤ d 0) (hb : b ≤ d 1)
    (c : K) :
    MvPolynomial.monomial d c =
      MvPolynomial.monomial (Finsupp.single 0 a + Finsupp.single 1 b) 1 *
        MvPolynomial.monomial (d - (Finsupp.single 0 a + Finsupp.single 1 b)) c := by
  rw [MvPolynomial.monomial_mul_monomial, one_mul]
  refine congrArg (fun m => MvPolynomial.monomial m c) ?_
  ext i; fin_cases i
  · simp; omega
  · simp; omega

private theorem coeff_mul_monomial_eq_zero {p : MvPolynomial (Fin 2) K} {e d : Fin 2 →₀ ℕ}
    (h : ¬ e ≤ d) : (p * MvPolynomial.monomial e (1 : K)).coeff d = 0 := by
  rw [MvPolynomial.coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [Finset.mem_antidiagonal] at hx
  by_cases h2 : x.2 = e
  · exfalso; apply h; intro i
    have hi := congrArg (fun f : Fin 2 →₀ ℕ => f i) hx
    simp [h2] at hi; omega
  · simp [MvPolynomial.coeff_monomial, Ne.symm h2]

private theorem mon_X_eq : (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) =
    MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 0) 1 := by simp [MvPolynomial.X]

private theorem mon_Y_eq : (MvPolynomial.X 1 : MvPolynomial (Fin 2) K) =
    MvPolynomial.monomial (Finsupp.single 0 0 + Finsupp.single 1 1) 1 := by simp [MvPolynomial.X]

private theorem mon_X_sq_eq : ((MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ^ 2) =
    MvPolynomial.monomial (Finsupp.single 0 2 + Finsupp.single 1 0) 1 := by
  rw [sq, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
  refine congrArg (fun m => MvPolynomial.monomial m (1 : K)) ?_
  ext i; fin_cases i <;> simp

private theorem mon_XY_eq : ((MvPolynomial.X 0 : MvPolynomial (Fin 2) K) * MvPolynomial.X 1) =
    MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 := by
  rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]

private theorem mon_Y_sq_eq : ((MvPolynomial.X 1 : MvPolynomial (Fin 2) K) ^ 2) =
    MvPolynomial.monomial (Finsupp.single 0 0 + Finsupp.single 1 2) 1 := by
  rw [sq, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
  refine congrArg (fun m => MvPolynomial.monomial m (1 : K)) ?_
  ext i; fin_cases i <;> simp

private theorem mem_span_X_iff (f : MvPolynomial (Fin 2) K) :
    f ∈ Ideal.span ({(MvPolynomial.X 0 : MvPolynomial (Fin 2) K)} :
        Set (MvPolynomial (Fin 2) K)) ↔
      ∀ d : Fin 2 →₀ ℕ, d 0 = 0 → f.coeff d = 0 := by
  refine ⟨fun hf d hd => ?_, fun hcoeff => ?_⟩
  · obtain ⟨p, rfl⟩ := Ideal.mem_span_singleton.mp hf
    rw [mul_comm, mon_X_eq]
    exact coeff_mul_monomial_eq_zero K fun hle => by have := hle 0; simp at this; omega
  · rw [f.as_sum]
    refine Submodule.sum_mem _ fun d hd => ?_
    have hpos : 1 ≤ d 0 := by
      by_contra h; exact (MvPolynomial.mem_support_iff.mp hd) (hcoeff d (by omega))
    rw [monomial_factor_fin2 K hpos (Nat.zero_le _), ← mon_X_eq]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)

private theorem mem_span_X_sq_XY_iff (f : MvPolynomial (Fin 2) K) :
    f ∈ Ideal.span ({(MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ^ 2,
        MvPolynomial.X 0 * MvPolynomial.X 1} : Set (MvPolynomial (Fin 2) K)) ↔
      ∀ d : Fin 2 →₀ ℕ, (d 0 = 0 ∨ (d 0 = 1 ∧ d 1 = 0)) → f.coeff d = 0 := by
  refine ⟨fun hf d hd => ?_, fun hcoeff => ?_⟩
  · obtain ⟨a, b, rfl⟩ := Ideal.mem_span_pair.mp hf
    change (a * MvPolynomial.X 0 ^ 2).coeff d +
      (b * (MvPolynomial.X 0 * MvPolynomial.X 1)).coeff d = 0
    rw [mon_X_sq_eq, mon_XY_eq, coeff_mul_monomial_eq_zero K, coeff_mul_monomial_eq_zero K,
      add_zero]
    · intro hle; have h0 := hle 0; have h1 := hle 1; simp at h0 h1; omega
    · intro hle; have h0 := hle 0; simp at h0; omega
  · rw [f.as_sum]
    refine Submodule.sum_mem _ fun d hd => ?_
    have hne : f.coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
    by_cases h2 : 2 ≤ d 0
    · rw [monomial_factor_fin2 K h2 (Nat.zero_le _), ← mon_X_sq_eq]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert _ _))
    · have h1 : d 0 = 1 := by by_contra h; exact hne (hcoeff d (Or.inl (by omega)))
      have hy1 : 1 ≤ d 1 := by by_contra h; exact hne (hcoeff d (Or.inr ⟨h1, by omega⟩))
      rw [monomial_factor_fin2 K (by omega : 1 ≤ d 0) hy1, ← mon_XY_eq]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))

private theorem mem_span_X_sq_Y_iff (f : MvPolynomial (Fin 2) K) :
    f ∈ Ideal.span ({(MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ^ 2, MvPolynomial.X 1} :
        Set (MvPolynomial (Fin 2) K)) ↔
      ∀ d : Fin 2 →₀ ℕ, d 0 ≤ 1 ∧ d 1 = 0 → f.coeff d = 0 := by
  refine ⟨fun hf d ⟨hd0, hd1⟩ => ?_, fun hcoeff => ?_⟩
  · obtain ⟨a, b, rfl⟩ := Ideal.mem_span_pair.mp hf
    change (a * MvPolynomial.X 0 ^ 2).coeff d + (b * MvPolynomial.X 1).coeff d = 0
    rw [mon_X_sq_eq, mon_Y_eq, coeff_mul_monomial_eq_zero K, coeff_mul_monomial_eq_zero K,
      add_zero]
    · intro hle; have h1 := hle 1; simp at h1; omega
    · intro hle; have h0 := hle 0; simp at h0; omega
  · rw [f.as_sum]
    refine Submodule.sum_mem _ fun d hd => ?_
    have hne : f.coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
    by_cases h2 : 2 ≤ d 0
    · rw [monomial_factor_fin2 K h2 (Nat.zero_le _), ← mon_X_sq_eq]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert _ _))
    · have hy1 : 1 ≤ d 1 := by by_contra h; exact hne (hcoeff d ⟨by omega, by omega⟩)
      rw [monomial_factor_fin2 K (Nat.zero_le _) hy1, ← mon_Y_eq]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))

private theorem mem_span_sq_iff (f : MvPolynomial (Fin 2) K) :
    f ∈ Ideal.span ({(MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ^ 2,
        MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 1 ^ 2} :
        Set (MvPolynomial (Fin 2) K)) ↔
      ∀ d : Fin 2 →₀ ℕ, d 0 + d 1 ≤ 1 → f.coeff d = 0 := by
  refine ⟨fun hf d hd => ?_, fun hcoeff => ?_⟩
  · rw [Set.insert_eq, Ideal.span_union, Submodule.mem_sup] at hf
    obtain ⟨u, hu, v, hv, rfl⟩ := hf
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton.mp hu
    obtain ⟨b, c, rfl⟩ := Ideal.mem_span_pair.mp hv
    change (MvPolynomial.X 0 ^ 2 * a).coeff d +
      ((b * (MvPolynomial.X 0 * MvPolynomial.X 1)).coeff d +
        (c * MvPolynomial.X 1 ^ 2).coeff d) = 0
    rw [mul_comm (MvPolynomial.X 0 ^ 2) a, mon_X_sq_eq, mon_XY_eq, mon_Y_sq_eq,
      coeff_mul_monomial_eq_zero K, coeff_mul_monomial_eq_zero K, coeff_mul_monomial_eq_zero K,
      add_zero, add_zero]
    · intro hle; have h1 := hle 1; simp at h1; omega
    · intro hle; have h0 := hle 0; have h1 := hle 1; simp at h0 h1; omega
    · intro hle; have h0 := hle 0; simp at h0; omega
  · rw [f.as_sum]
    refine Submodule.sum_mem _ fun d hd => ?_
    have hsum : 2 ≤ d 0 + d 1 := by
      by_contra h; exact (MvPolynomial.mem_support_iff.mp hd) (hcoeff d (by omega))
    by_cases hx2 : 2 ≤ d 0
    · rw [monomial_factor_fin2 K hx2 (Nat.zero_le _), ← mon_X_sq_eq]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
    · by_cases hy2 : 2 ≤ d 1
      · rw [monomial_factor_fin2 K (Nat.zero_le _) hy2, ← mon_Y_sq_eq]
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
      · rw [monomial_factor_fin2 K (by omega : 1 ≤ d 0) (by omega : 1 ≤ d 1), ← mon_XY_eq]
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))

private theorem span_X_Y_isMaximal :
    (Ideal.span ({(MvPolynomial.X 0 : MvPolynomial (Fin 2) K), MvPolynomial.X 1} :
        Set (MvPolynomial (Fin 2) K))).IsMaximal := by
  have hker : Ideal.span ({(MvPolynomial.X 0 : MvPolynomial (Fin 2) K), MvPolynomial.X 1} :
        Set (MvPolynomial (Fin 2) K)) =
      RingHom.ker (MvPolynomial.constantCoeff (σ := Fin 2) (R := K)) := by
    ext f; rw [RingHom.mem_ker, MvPolynomial.constantCoeff_eq]
    refine ⟨fun hf => ?_, fun h0 => ?_⟩
    · obtain ⟨a, b, rfl⟩ := Ideal.mem_span_pair.mp hf
      change (a * MvPolynomial.X 0).coeff 0 + (b * MvPolynomial.X 1).coeff 0 = 0
      rw [mon_X_eq, mon_Y_eq, coeff_mul_monomial_eq_zero K, coeff_mul_monomial_eq_zero K, add_zero]
      · intro hle; have h1 := hle 1; simp at h1
      · intro hle; have h0 := hle 0; simp at h0
    · rw [f.as_sum]
      refine Submodule.sum_mem _ fun d hd => ?_
      have hdne : d ≠ 0 := fun h => (MvPolynomial.mem_support_iff.mp hd) (h ▸ h0)
      by_cases hx : 1 ≤ d 0
      · rw [monomial_factor_fin2 K hx (Nat.zero_le _), ← mon_X_eq]
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert _ _))
      · have hy : 1 ≤ d 1 := by
          by_contra h; exact hdne (by ext i; fin_cases i <;> simp <;> omega)
        rw [monomial_factor_fin2 K (Nat.zero_le _) hy, ← mon_Y_eq]
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
  rw [hker]
  exact RingHom.ker_isMaximal_of_surjective _
    fun c => ⟨MvPolynomial.C c, MvPolynomial.constantCoeff_C (Fin 2) c⟩

private theorem span_X_isPrime :
    (Ideal.span ({(MvPolynomial.X 0 : MvPolynomial (Fin 2) K)} :
        Set (MvPolynomial (Fin 2) K))).IsPrime := by
  classical
  rw [Ideal.isPrime_iff]
  refine ⟨fun htop => ?_, fun {f g} hfg => ?_⟩
  · have hc := (mem_span_X_iff K 1).mp (htop.symm ▸ Submodule.mem_top) 0 (by simp)
    simp at hc
  · by_contra hnot; push Not at hnot; obtain ⟨hf, hg⟩ := hnot
    rw [mem_span_X_iff] at hf hg hfg; push Not at hf hg
    obtain ⟨df, hdf0, hdfne⟩ := hf; obtain ⟨dg, hdg0, hdgne⟩ := hg
    let Sf : Finset ℕ := (f.support.filter (fun d => d 0 = 0)).image (fun d => d 1)
    let Sg : Finset ℕ := (g.support.filter (fun d => d 0 = 0)).image (fun d => d 1)
    have hSf : Sf.Nonempty := ⟨df 1, Finset.mem_image_of_mem _
      (Finset.mem_filter.mpr ⟨MvPolynomial.mem_support_iff.mpr hdfne, hdf0⟩)⟩
    have hSg : Sg.Nonempty := ⟨dg 1, Finset.mem_image_of_mem _
      (Finset.mem_filter.mpr ⟨MvPolynomial.mem_support_iff.mpr hdgne, hdg0⟩)⟩
    let m : ℕ := Sf.max' hSf; let n : ℕ := Sg.max' hSg
    have hm_ne : f.coeff (Finsupp.single 1 m) ≠ 0 := by
      obtain ⟨d, hd, hdm⟩ := Finset.mem_image.mp (Finset.max'_mem Sf hSf)
      obtain ⟨hds, hd0⟩ := Finset.mem_filter.mp hd
      rw [show Finsupp.single (1 : Fin 2) m = d by ext i; fin_cases i <;> simp [hd0, hdm, m]]
      exact MvPolynomial.mem_support_iff.mp hds
    have hn_ne : g.coeff (Finsupp.single 1 n) ≠ 0 := by
      obtain ⟨d, hd, hdn⟩ := Finset.mem_image.mp (Finset.max'_mem Sg hSg)
      obtain ⟨hds, hd0⟩ := Finset.mem_filter.mp hd
      rw [show Finsupp.single (1 : Fin 2) n = d by ext i; fin_cases i <;> simp [hd0, hdn, n]]
      exact MvPolynomial.mem_support_iff.mp hds
    have hzero : (f * g).coeff (Finsupp.single 1 (m + n)) = 0 := hfg _ (by simp)
    rw [MvPolynomial.coeff_mul,
      Finset.sum_eq_single (Finsupp.single 1 m, Finsupp.single 1 n)] at hzero
    · exact mul_ne_zero hm_ne hn_ne hzero
    · intro x hx hne
      rw [Finset.mem_antidiagonal] at hx
      by_cases h1 : x.1 ∈ f.support
      · by_cases h2 : x.2 ∈ g.support
        · exfalso
          have h0eq : x.1 0 + x.2 0 = 0 := by
            simpa using congrArg (fun u : Fin 2 →₀ ℕ => u 0) hx
          have h1eq : x.1 1 + x.2 1 = m + n := by
            simpa using congrArg (fun u : Fin 2 →₀ ℕ => u 1) hx
          have hx10 : x.1 0 = 0 := by omega
          have hx20 : x.2 0 = 0 := by omega
          have hx1_le : x.1 1 ≤ m := Finset.le_max' Sf (x.1 1)
            (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨h1, hx10⟩))
          have hx2_le : x.2 1 ≤ n := Finset.le_max' Sg (x.2 1)
            (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨h2, hx20⟩))
          exact hne (Prod.ext (by ext i; fin_cases i <;> simp [hx10]; omega)
            (by ext i; fin_cases i <;> simp [hx20]; omega))
        · simp [MvPolynomial.notMem_support_iff.mp h2]
      · simp [MvPolynomial.notMem_support_iff.mp h1]
    · intro hnm; exact absurd (Finset.mem_antidiagonal.mpr (Finsupp.single_add 1 m n).symm) hnm

private theorem witness_embedded_nonuniqueness_mvPolynomial :
    let X : MvPolynomial (Fin 2) K := MvPolynomial.X 0
    let Y : MvPolynomial (Fin 2) K := MvPolynomial.X 1
    let I : Ideal (MvPolynomial (Fin 2) K) := Ideal.span {X ^ 2, X * Y}
    let Q₁ : Ideal (MvPolynomial (Fin 2) K) := Ideal.span {X}
    let Q₂ : Ideal (MvPolynomial (Fin 2) K) := Ideal.span {X ^ 2, Y}
    let Q₂' : Ideal (MvPolynomial (Fin 2) K) := Ideal.span {X ^ 2, X * Y, Y ^ 2}
    ∃ D₁ D₂ : MinimalPrimaryDecomposition I,
      D₁.components = {Q₁, Q₂} ∧
      D₂.components = {Q₁, Q₂'} ∧
      D₁ ≠ D₂ ∧
      D₁.radicals = D₂.radicals ∧
      I.IsIsolatedComponent Q₁ ∧
      I.IsEmbeddedComponent Q₂ ∧
      I.IsEmbeddedComponent Q₂' := by
  classical
  dsimp only
  let I : Ideal (MvPolynomial (Fin 2) K) :=
    Ideal.span {MvPolynomial.X 0 ^ 2, MvPolynomial.X 0 * MvPolynomial.X 1}
  let Q₁ : Ideal (MvPolynomial (Fin 2) K) := Ideal.span {MvPolynomial.X 0}
  let Q₂ : Ideal (MvPolynomial (Fin 2) K) := Ideal.span {MvPolynomial.X 0 ^ 2, MvPolynomial.X 1}
  let Q₂' : Ideal (MvPolynomial (Fin 2) K) :=
    Ideal.span {MvPolynomial.X 0 ^ 2, MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 1 ^ 2}
  let P₂ : Ideal (MvPolynomial (Fin 2) K) := Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1}
  have hQ₁_prim : Q₁.IsPPrimary Q₁ := (span_X_isPrime K).isPPrimary_self
  have hQ₂_rad : Q₂.radical = P₂ := le_antisymm
    ((Ideal.radical_mono (Ideal.span_le.mpr (by
      rintro _ (rfl | rfl)
      · exact Ideal.pow_mem_of_mem _ (Ideal.subset_span (Set.mem_insert _ _)) 2 (by norm_num)
      · exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))).trans
      (span_X_Y_isMaximal K).isPrime.radical.le)
    (Ideal.span_le.mpr (by
      rintro _ (rfl | rfl)
      · exact ⟨2, Ideal.subset_span (Set.mem_insert _ _)⟩
      · exact ⟨1, by simpa using Ideal.subset_span (Set.mem_insert_of_mem _ rfl)⟩))
  have hQ₂'_rad : Q₂'.radical = P₂ := le_antisymm
    ((Ideal.radical_mono (Ideal.span_le.mpr (by
      rintro _ (rfl | rfl | rfl)
      · exact Ideal.pow_mem_of_mem _ (Ideal.subset_span (Set.mem_insert _ _)) 2 (by norm_num)
      · exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert _ _))
      · exact Ideal.pow_mem_of_mem _
          (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)) 2 (by norm_num)))).trans
      (span_X_Y_isMaximal K).isPrime.radical.le)
    (Ideal.span_le.mpr (by
      rintro _ (rfl | rfl)
      · exact ⟨2, Ideal.subset_span (by simp)⟩
      · exact ⟨2, Ideal.subset_span (by simp)⟩))
  have hQ₂_prim : Q₂.IsPPrimary P₂ :=
    Ideal.isPPrimary_of_isMaximal_radical (span_X_Y_isMaximal K) hQ₂_rad
  have hQ₂'_prim : Q₂'.IsPPrimary P₂ :=
    Ideal.isPPrimary_of_isMaximal_radical (span_X_Y_isMaximal K) hQ₂'_rad
  have hY_not_Q₁ : (MvPolynomial.X 1 : MvPolynomial (Fin 2) K) ∉ Q₁ := fun hY => by
    have h0 := (mem_span_X_iff K (MvPolynomial.X 1)).mp hY (Finsupp.single 1 1) (by simp)
    rw [MvPolynomial.coeff_X] at h0; simp at h0
  have hX_not_Q₂ : (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ∉ Q₂ := fun hX => by
    have h0 := (mem_span_X_sq_Y_iff K (MvPolynomial.X 0)).mp hX (Finsupp.single 0 1) (by simp)
    rw [MvPolynomial.coeff_X] at h0; simp at h0
  have hX_not_Q₂' : (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ∉ Q₂' := fun hX => by
    have h0 := (mem_span_sq_iff K (MvPolynomial.X 0)).mp hX (Finsupp.single 0 1) (by simp)
    rw [MvPolynomial.coeff_X] at h0; simp at h0
  have hY_not_Q₂' : (MvPolynomial.X 1 : MvPolynomial (Fin 2) K) ∉ Q₂' := fun hY => by
    have h0 := (mem_span_sq_iff K (MvPolynomial.X 1)).mp hY (Finsupp.single 1 1) (by simp)
    rw [MvPolynomial.coeff_X] at h0; simp at h0
  have hQ₁_ne_P₂ : Q₁ ≠ P₂ := fun h =>
    hY_not_Q₁ (h ▸ Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
  have hrad_ne : Q₁.radical ≠ P₂ := by rwa [hQ₁_prim.2]
  have hinf₁ : Q₁ ⊓ Q₂ = I := by
    ext f
    rw [Submodule.mem_inf, mem_span_X_iff, mem_span_X_sq_Y_iff, mem_span_X_sq_XY_iff]
    exact ⟨fun ⟨h1, h2⟩ d hd => hd.elim (h1 d) fun ⟨h0, h1'⟩ => h2 d ⟨by omega, h1'⟩,
      fun h => ⟨fun d h0 => h d (Or.inl h0), fun d ⟨hd0, hd1⟩ =>
        (eq_or_ne (d 0) 0).elim (fun h0 => h d (Or.inl h0))
          (fun h0 => h d (Or.inr ⟨by omega, hd1⟩))⟩⟩
  have hinf₂ : Q₁ ⊓ Q₂' = I := by
    ext f
    rw [Submodule.mem_inf, mem_span_X_iff, mem_span_sq_iff, mem_span_X_sq_XY_iff]
    exact ⟨fun ⟨h1, h2⟩ d hd => hd.elim (h1 d) fun ⟨h0, h1'⟩ => h2 d (by omega),
      fun h => ⟨fun d h0 => h d (Or.inl h0), fun d hsum =>
        (eq_or_ne (d 0) 0).elim (fun h0 => h d (Or.inl h0))
          (fun h0 => h d (Or.inr ⟨by omega, by omega⟩))⟩⟩
  let D₁ : MinimalPrimaryDecomposition I := mkPairMPD hinf₁
    (isPrimaryIdeal_iff_idealIsPrimary.mpr hQ₁_prim.1)
    (isPrimaryIdeal_iff_idealIsPrimary.mpr hQ₂_prim.1)
    (by rwa [hQ₂_rad])
      (fun hle => hY_not_Q₁ (hle (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))))
    (fun hle => hX_not_Q₂ (hle (Ideal.subset_span rfl)))
  let D₂ : MinimalPrimaryDecomposition I := mkPairMPD hinf₂
    (isPrimaryIdeal_iff_idealIsPrimary.mpr hQ₁_prim.1)
    (isPrimaryIdeal_iff_idealIsPrimary.mpr hQ₂'_prim.1)
    (by rwa [hQ₂'_rad])
    (fun hle => hY_not_Q₁ ((span_X_isPrime K).mem_of_pow_mem 2 (hle (Ideal.subset_span (by simp)))))
    (fun hle => hX_not_Q₂' (hle (Ideal.subset_span rfl)))
  have hD_ne : D₁ ≠ D₂ := fun h => by
    have hmem : Q₂ ∈ D₂.components :=
      (congrArg MinimalPrimaryDecomposition.components h) ▸
        Finset.mem_insert_of_mem (Finset.mem_singleton_self Q₂)
    simp only [D₂, mkPairMPD, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h1 | h2
    · exact hrad_ne (by rw [← h1, hQ₂_rad])
    · exact hY_not_Q₂' (h2 ▸ Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
  have hQ₁_min : Q₁.radical ∈ I.minimalPrimes := by
    rw [hQ₁_prim.2]
    refine ⟨⟨span_X_isPrime K, hinf₁ ▸ inf_le_left⟩, fun P ⟨hPprime, hIP⟩ _ => Ideal.span_le.mpr ?_⟩
    rintro _ rfl
    exact hPprime.mem_of_pow_mem 2 (hIP (Ideal.subset_span (Set.mem_insert _ _)))
  have hP₂_not_min : P₂ ∉ I.minimalPrimes := fun hmin => by
    have hQ₁_le_P₂ : Q₁ ≤ P₂ :=
      Ideal.span_le.mpr (by rintro _ rfl; exact Ideal.subset_span (Set.mem_insert _ _))
    exact hQ₁_ne_P₂ (le_antisymm hQ₁_le_P₂
      (hmin.2 ⟨span_X_isPrime K, hinf₁ ▸ inf_le_left⟩ hQ₁_le_P₂))
  have hP₂_assoc : P₂ ∈ I.associatedPrimes := by
    rw [← firstUniqueness_radical_image_eq_associatedPrimes D₁]
    exact ⟨Q₂, Finset.mem_insert_of_mem (Finset.mem_singleton_self Q₂), hQ₂_rad⟩
  exact ⟨D₁, D₂, rfl, rfl, hD_ne, firstUniqueness_radicals_eq D₁ D₂,
    ⟨hQ₁_prim.1, hQ₁_min⟩,
    ⟨hQ₂_prim.1, hQ₂_rad.symm ▸ hP₂_assoc, hQ₂_rad.symm ▸ hP₂_not_min⟩,
    ⟨hQ₂'_prim.1, hQ₂'_rad.symm ▸ hP₂_assoc, hQ₂'_rad.symm ▸ hP₂_not_min⟩⟩

end EmbeddedWitness

private theorem witness_embedded_nonuniqueness_mvPolynomial_rat :
    let X : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 0
    let Y : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 1
    let I : Ideal (MvPolynomial (Fin 2) ℚ) := Ideal.span {X ^ 2, X * Y}
    let Q₁ : Ideal (MvPolynomial (Fin 2) ℚ) := Ideal.span {X}
    let Q₂ : Ideal (MvPolynomial (Fin 2) ℚ) := Ideal.span {X ^ 2, Y}
    let Q₂' : Ideal (MvPolynomial (Fin 2) ℚ) := Ideal.span {X ^ 2, X * Y, Y ^ 2}
    ∃ D₁ D₂ : MinimalPrimaryDecomposition I,
      D₁.components = {Q₁, Q₂} ∧
      D₂.components = {Q₁, Q₂'} ∧
      D₁ ≠ D₂ ∧
      D₁.radicals = D₂.radicals ∧
      I.IsIsolatedComponent Q₁ ∧
      I.IsEmbeddedComponent Q₂ ∧
      I.IsEmbeddedComponent Q₂' :=
  witness_embedded_nonuniqueness_mvPolynomial ℚ

end

end PaperLib.RingTheory.MaximalPrimarySubring
