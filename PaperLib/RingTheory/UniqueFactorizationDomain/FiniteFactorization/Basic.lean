module

public import PaperLib.RingTheory.DedekindDomain.HalfFactorial
public import Mathlib.Algebra.QuadraticAlgebra.Defs
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt

import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.Nat
import Mathlib.Algebra.Polynomial.Basic

/-!
# Idf-Monoids, Element-Level Finite Factorization, and Finite Factorization Domains

Foundational arithmetic theory of irreducible-divisor-finite (idf) monoids (Grams–Warner 1975),
element-level finite factorization, and finite factorization monoids with zero and finite
factorization domains (Anderson–Anderson–Zafrullah 1990), building on
`PaperLib.RingTheory.DedekindDomain.HalfFactorial`:

1. **Idf-monoids (`IsIdfMonoid`)**: commutative monoids with zero where every nonzero nonunit has
   finitely many irreducible associate-class divisors, with `MulEquiv` and `RingEquiv` invariance.
2. **Element-level finite factorization (`HasFiniteFactorization`)**: elements admitting finitely
   many multisets of nonunit associate classes with product `Associates.mk x`, failure at $0$,
   unit/irreducible bases, associate invariance, and `MulEquiv`/`RingEquiv` invariance.
3. **Cancellative element characterization**: equivalence of `HasFiniteFactorization x` with
   $x \neq 0$ and finiteness of `{a : Associates M₀ | a ∣ Associates.mk x}`, pairwise
   non-associate finiteness and sequence criteria, and atomicity of divisors.
4. **Finite factorization monoids and AAZ equivalence (`IsFiniteFactorizationMonoid`)**:
   `IsAtomicMonoid` + `IsIdfMonoid`, Dickson's-lemma (`Pi.wellQuasiOrderedLE`) equivalences
   (`isFiniteFactorizationMonoid_tfae`), and BFM/UFM hierarchy instances.
5. **Integral-domain separation witnesses**: `intPlusXGaussianIntPoly`
   ($\mathbb{Z} + X\mathbb{Z}[i][X]$, FFD not UFD) and `ratPlusXGaussianRatPoly`
   ($\mathbb{Q} + X\mathbb{Q}(i)[X]$, BFD not idf/FFD).

## Main definitions

- `PaperLib.FiniteFactorization.IsIdfMonoid`: irreducible-divisor-finite (idf) monoids.
- `PaperLib.FiniteFactorization.HasFiniteFactorization`: element-level finite factorization.
- `PaperLib.FiniteFactorization.IsFiniteFactorizationMonoid`: finite factorization monoids/domains.
- `PaperLib.FiniteFactorization.intPlusXGaussianIntPoly`,
  `PaperLib.FiniteFactorization.ratPlusXGaussianRatPoly`: separation witness subrings.

## Main results

- `PaperLib.FiniteFactorization.isIdfMonoid_iff`,
  `PaperLib.FiniteFactorization.IsIdfMonoid.finite_irreducible_divisors_of_ne_zero`,
  `PaperLib.MulEquiv.isIdfMonoid_iff`, `PaperLib.RingEquiv.isIdfMonoid_iff`: idf-monoids and
  permanence.
- `PaperLib.FiniteFactorization.hasFiniteFactorization_def`,
  `PaperLib.FiniteFactorization.hasFiniteFactorization_iff`,
  `PaperLib.FiniteFactorization.not_hasFiniteFactorization_zero`,
  `PaperLib.FiniteFactorization.HasFiniteFactorization.ne_zero`,
  `PaperLib.IsUnit.hasFiniteFactorization`, `PaperLib.Irreducible.hasFiniteFactorization`,
  `PaperLib.Associated.hasFiniteFactorization_iff`, `PaperLib.MulEquiv.hasFiniteFactorization_iff`,
  `PaperLib.RingEquiv.hasFiniteFactorization_iff`: element-level finite factorization.
- `PaperLib.FiniteFactorization.hasFiniteFactorization_iff_ne_zero_and_finite_divisors`,
  `PaperLib.FiniteFactorization.hasFiniteFactorization_iff_finite_divisors`,
  `PaperLib.FiniteFactorization.HasFiniteFactorization.finite_of_pairwise_not_associated`,
  `PaperLib.FiniteFactorization.HasFiniteFactorization.finite_index_of_not_associated`,
  `PaperLib.FiniteFactorization.hasFiniteFactorization_of_forall_dvd_finite`,
  `PaperLib.FiniteFactorization.HasFiniteFactorization.isAtomicElement_of_dvd`:
  cancellative element characterization and divisor atomicity.
- `PaperLib.FiniteFactorization.isFiniteFactorizationMonoid_iff`,
  `PaperLib.FiniteFactorization.isFiniteFactorizationMonoid_iff_finite_divisors`,
  `PaperLib.FiniteFactorization.isFiniteFactorizationMonoid_tfae`,
  `PaperLib.FiniteFactorization.IsFiniteFactorizationMonoid.instIsBoundedFactorizationMonoid`,
  `PaperLib.UniqueFactorizationMonoid.instIsFiniteFactorizationMonoid`: AAZ equivalences and
  hierarchy.

## References

- D. D. Anderson, D. F. Anderson, M. Zafrullah, *Factorization in integral domains*,
  J. Pure Appl. Algebra 69 (1990), 1–19.
- A. Grams, H. Warner, *Irreducible divisors in domains of finite character*,
  Duke Math. J. 42 (1975), 271–284.
- D. F. Anderson, B. Mullins, *Finite factorization domains*,
  Proc. Amer. Math. Soc. 124 (1996), 389–396.
-/

public section

namespace PaperLib

section IdfMonoid

namespace FiniteFactorization

/-- A commutative monoid with zero $M_0$ is an *idf-monoid* (irreducible-divisor-finite monoid)
if every nonzero nonunit element has only finitely many irreducible divisors up to associates. -/
class IsIdfMonoid (M₀ : Type*) [CommMonoidWithZero M₀] : Prop where
  /-- Every nonzero nonunit element $a \in M_0$ has finitely many irreducible associate-class
  divisors. -/
  finite_irreducible_divisors :
    ∀ a : M₀, a ≠ 0 → ¬ IsUnit a → {p : Associates M₀ | Irreducible p ∧ p ∣ Associates.mk a}.Finite

variable {M₀ : Type*} [CommMonoidWithZero M₀]

/-- A commutative monoid with zero `M₀` is an idf-monoid if and only if every nonzero nonunit
element has finitely many irreducible divisors in `Associates M₀`. -/
@[grind =] lemma isIdfMonoid_iff :
    IsIdfMonoid M₀ ↔
      ∀ a : M₀, a ≠ 0 → ¬ IsUnit a →
        {p : Associates M₀ | Irreducible p ∧ p ∣ Associates.mk a}.Finite :=
  ⟨fun h ↦ h.finite_irreducible_divisors, fun h ↦ ⟨h⟩⟩

/-- Every nonzero element of an idf-monoid has finitely many irreducible divisors up to
associates. -/
lemma IsIdfMonoid.finite_irreducible_divisors_of_ne_zero [IsIdfMonoid M₀] {a : M₀} (ha : a ≠ 0) :
    {p : Associates M₀ | Irreducible p ∧ p ∣ Associates.mk a}.Finite := by
  by_cases hau : IsUnit a
  · suffices {p : Associates M₀ | Irreducible p ∧ p ∣ Associates.mk a} = ∅ by simp [this]
    ext p; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    exact fun hp hd ↦ hp.not_isUnit (isUnit_of_dvd_unit hd (Associates.isUnit_mk.mpr hau))
  · exact IsIdfMonoid.finite_irreducible_divisors a ha hau

private lemma isIdfMonoid_of_mulEquiv {N₀ : Type*} [CommMonoidWithZero N₀] (e : M₀ ≃* N₀)
    [IsIdfMonoid M₀] : IsIdfMonoid N₀ := ⟨fun b hb0 hbu ↦ by
  have ha0 : e.symm b ≠ 0 := (map_ne_zero_iff e.symm e.symm.injective).mpr hb0
  have hau : ¬ IsUnit (e.symm b) := mt (MulEquiv.isUnit_map e.symm).mp hbu
  refine ((IsIdfMonoid.finite_irreducible_divisors (e.symm b) ha0 hau).image
    (Associates.congr e)).subset fun q ⟨hqirr, hqdvd⟩ ↦ ?_
  exact ⟨Associates.congr e.symm q,
    ⟨(MulEquiv.irreducible_iff (Associates.congr e.symm)).mpr hqirr,
      by simpa using map_dvd (Associates.congr e.symm) hqdvd⟩,
    (Associates.congr e).apply_symm_apply q⟩⟩

end FiniteFactorization

open FiniteFactorization in
/-- Multiplicative equivalences between commutative monoids with zero preserve `IsIdfMonoid`. -/
lemma MulEquiv.isIdfMonoid_iff {M₀ N₀ : Type*} [CommMonoidWithZero M₀] [CommMonoidWithZero N₀]
    (e : M₀ ≃* N₀) : IsIdfMonoid M₀ ↔ IsIdfMonoid N₀ :=
  ⟨fun h ↦ @FiniteFactorization.isIdfMonoid_of_mulEquiv M₀ _ N₀ _ e h,
   fun h ↦ @FiniteFactorization.isIdfMonoid_of_mulEquiv N₀ _ M₀ _ e.symm h⟩

open FiniteFactorization in
/-- Ring equivalences between commutative semirings preserve `IsIdfMonoid`. -/
lemma RingEquiv.isIdfMonoid_iff {R S : Type*} [CommSemiring R] [CommSemiring S] (e : R ≃+* S) :
    IsIdfMonoid R ↔ IsIdfMonoid S := PaperLib.MulEquiv.isIdfMonoid_iff e.toMulEquiv

end IdfMonoid

section ElementFiniteFactorization

namespace FiniteFactorization

variable {M₀ : Type*} [CommMonoidWithZero M₀]

/-- An element $x \in M_0$ has the *finite factorization property* if there are only finitely many
multisets of nonunit associate classes in `Associates M₀` whose product equals `Associates.mk x`. -/
def HasFiniteFactorization (x : M₀) : Prop :=
  {L : Multiset (Associates M₀) | (∀ a ∈ L, ¬ IsUnit a) ∧ L.prod = Associates.mk x}.Finite

/-- Unfolding equation for `HasFiniteFactorization x`. -/
lemma hasFiniteFactorization_def (x : M₀) : HasFiniteFactorization x =
    {L : Multiset (Associates M₀) | (∀ a ∈ L, ¬ IsUnit a) ∧ L.prod = Associates.mk x}.Finite := by
  rfl

/-- An element `x : M₀` satisfies `HasFiniteFactorization x` iff the set of multisets of nonunit
associate classes whose product is `Associates.mk x` is finite. -/
@[grind =] lemma hasFiniteFactorization_iff {x : M₀} :
    HasFiniteFactorization x ↔
      {L : Multiset (Associates M₀) | (∀ a ∈ L, ¬ IsUnit a) ∧ L.prod = Associates.mk x}.Finite := by
  rfl

/-- In a nontrivial commutative monoid with zero, $0$ never has the finite factorization
property. -/
theorem not_hasFiniteFactorization_zero [Nontrivial M₀] : ¬ HasFiniteFactorization (0 : M₀) := by
  intro h; rw [hasFiniteFactorization_iff] at h
  let f : ℕ → Multiset (Associates M₀) := fun n ↦ Multiset.replicate (n + 1) 0
  have hf_inj : Function.Injective f := fun m n hmn ↦ by
    have hc := congrArg Multiset.card hmn; simp only [f, Multiset.card_replicate] at hc; omega
  refine Set.infinite_range_of_injective hf_inj (h.subset ?_)
  rintro _ ⟨n, rfl⟩
  exact ⟨fun a ha ↦ (Multiset.mem_replicate.mp ha).2 ▸ not_isUnit_zero,
    by simp [f, Multiset.prod_replicate]⟩

/-- In a nontrivial commutative monoid with zero, every element with finite factorization is
nonzero. -/
lemma HasFiniteFactorization.ne_zero [Nontrivial M₀] {x : M₀} (hx : HasFiniteFactorization x) :
    x ≠ 0 := by rintro rfl; exact not_hasFiniteFactorization_zero hx

private lemma hasFiniteFactorization_of_isUnit {x : M₀} (hx : IsUnit x) :
    HasFiniteFactorization x := by
  rw [hasFiniteFactorization_iff]
  refine (Set.finite_singleton 0).subset fun L ⟨hL₁, hL₂⟩ ↦ ?_
  rw [Set.mem_singleton_iff, Multiset.eq_zero_iff_forall_notMem]
  exact fun a ha ↦ hL₁ a ha (isUnit_of_dvd_one
    (Associates.mk_eq_one.mpr hx ▸ hL₂ ▸ Multiset.dvd_prod ha : a ∣ 1))

/-- The multiplicative identity $1 \in M_0$ satisfies the finite factorization property. -/
lemma hasFiniteFactorization_one : HasFiniteFactorization (1 : M₀) :=
  hasFiniteFactorization_of_isUnit isUnit_one

private lemma hasFiniteFactorization_of_irreducible {p : M₀} (hp : Irreducible p) :
    HasFiniteFactorization p := by
  rw [hasFiniteFactorization_iff]
  refine (Set.finite_singleton {Associates.mk p}).subset fun L ⟨hL₁, hL₂⟩ ↦ ?_
  have hpirr : Irreducible (Associates.mk p) := Associates.irreducible_mk.mpr hp
  have hL0 : L ≠ 0 := by
    rintro rfl; simp only [Multiset.prod_zero] at hL₂; exact hpirr.not_isUnit (hL₂ ▸ isUnit_one)
  obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hL0
  obtain ⟨L', rfl⟩ := Multiset.exists_cons_of_mem ha; rw [Multiset.prod_cons] at hL₂
  have hu : IsUnit L'.prod :=
    (hpirr.isUnit_or_isUnit hL₂.symm).resolve_left (hL₁ a (Multiset.mem_cons_self a L'))
  have hL' : L' = 0 := Multiset.eq_zero_iff_forall_notMem.mpr fun b hb ↦
    hL₁ b (Multiset.mem_cons_of_mem hb) (isUnit_of_dvd_unit (Multiset.dvd_prod hb) hu)
  subst hL'; simp [Multiset.prod_zero, mul_one] at hL₂; simp [hL₂]

private lemma hasFiniteFactorization_map_of_mulEquiv {N₀ : Type*} [CommMonoidWithZero N₀]
    (e : M₀ ≃* N₀) {x : M₀} (hx : HasFiniteFactorization x) : HasFiniteFactorization (e x) := by
  rw [hasFiniteFactorization_iff] at hx ⊢
  let c := Associates.congr e
  refine (hx.image (Multiset.map c)).subset fun L' ⟨hL'₁, hL'₂⟩ ↦ ?_
  refine ⟨L'.map c.symm, ⟨fun a ha ↦ ?_, ?_⟩, ?_⟩
  · obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp ha
    exact fun hu ↦ hL'₁ b hb (by simpa using (MulEquiv.isUnit_map c).mpr hu)
  · rw [← map_multiset_prod c.symm, hL'₂]; change c.symm (Associates.mk (e x)) = _; simp [c]
  · rw [Multiset.map_map, show (c ∘ c.symm) = id from funext c.apply_symm_apply, Multiset.map_id]

end FiniteFactorization

open FiniteFactorization in
/-- Every unit $x \in M_0^\times$ satisfies the finite factorization property. -/
lemma IsUnit.hasFiniteFactorization {M₀ : Type*} [CommMonoidWithZero M₀] {x : M₀}
    (hx : IsUnit x) : HasFiniteFactorization x :=
  FiniteFactorization.hasFiniteFactorization_of_isUnit hx

open FiniteFactorization in
/-- Every irreducible element $p \in M_0$ satisfies the finite factorization property. -/
lemma Irreducible.hasFiniteFactorization {M₀ : Type*} [CommMonoidWithZero M₀] {p : M₀}
    (hp : Irreducible p) : HasFiniteFactorization p :=
  FiniteFactorization.hasFiniteFactorization_of_irreducible hp

open FiniteFactorization in
/-- Associated elements simultaneously satisfy or fail `HasFiniteFactorization`. -/
lemma Associated.hasFiniteFactorization_iff {M₀ : Type*} [CommMonoidWithZero M₀] {x y : M₀}
    (h : Associated x y) : HasFiniteFactorization x ↔ HasFiniteFactorization y := by
  rw [FiniteFactorization.hasFiniteFactorization_iff,
    FiniteFactorization.hasFiniteFactorization_iff, Associates.mk_eq_mk_iff_associated.mpr h]

open FiniteFactorization in
/-- Multiplicative equivalences preserve element-level finite factorization. -/
lemma MulEquiv.hasFiniteFactorization_iff {M₀ N₀ : Type*} [CommMonoidWithZero M₀]
    [CommMonoidWithZero N₀] (e : M₀ ≃* N₀) (x : M₀) :
    HasFiniteFactorization (e x) ↔ HasFiniteFactorization x :=
  ⟨fun h ↦ by simpa using FiniteFactorization.hasFiniteFactorization_map_of_mulEquiv e.symm h,
   fun h ↦ FiniteFactorization.hasFiniteFactorization_map_of_mulEquiv e h⟩

open FiniteFactorization in
/-- Ring equivalences between commutative semirings preserve element-level finite
factorization. -/
lemma RingEquiv.hasFiniteFactorization_iff {R S : Type*} [CommSemiring R] [CommSemiring S]
    (e : R ≃+* S) (x : R) : HasFiniteFactorization (e x) ↔ HasFiniteFactorization x :=
  PaperLib.MulEquiv.hasFiniteFactorization_iff e.toMulEquiv x

end ElementFiniteFactorization

section CancellativeElementFiniteFactorization

namespace FiniteFactorization

variable {M₀ : Type*} [CommMonoidWithZero M₀] [IsCancelMulZero M₀]

private lemma ssubset_divisors_of_mul_not_isUnit {a c : M₀} (ha0 : a ≠ 0) (hcu : ¬ IsUnit c) :
    {d : Associates M₀ | d ∣ Associates.mk a} ⊂
      {d : Associates M₀ | d ∣ Associates.mk (a * c)} := by
  refine ⟨fun d hd ↦ hd.trans (Associates.mk_dvd_mk.mpr ⟨c, rfl⟩), fun hmem ↦ ?_⟩
  obtain ⟨e, he⟩ := Associates.mk_dvd_mk.mp (hmem dvd_rfl)
  have hmul : a * (c * e) = a * 1 := by rw [← mul_assoc, ← he, mul_one]
  exact hcu (IsUnit.of_mul_eq_one e (mul_left_cancel₀ ha0 hmul))

omit [IsCancelMulZero M₀] in
private lemma finite_divisors_of_hasFiniteFactorization {x : M₀} (hx : HasFiniteFactorization x) :
    {a : Associates M₀ | a ∣ Associates.mk x}.Finite := by
  classical
  rw [hasFiniteFactorization_iff] at hx
  let F := {L : Multiset (Associates M₀) | (∀ a ∈ L, ¬ IsUnit a) ∧ L.prod = Associates.mk x}
  have hfinU : ({(1 : Associates M₀), Associates.mk x} ∪
      ⋃ L ∈ F, (L.toFinset : Set (Associates M₀))).Finite :=
    (Set.Finite.insert _ (Set.finite_singleton _)).union
      (hx.biUnion fun L _ ↦ L.toFinset.finite_toSet)
  refine hfinU.subset fun a ⟨b, hb⟩ ↦ ?_
  by_cases ha1 : a = 1
  · left; simp [ha1]
  by_cases hb1 : b = 1
  · left; right; rw [hb, hb1, mul_one]; rfl
  right
  refine Set.mem_iUnion₂.mpr ⟨a ::ₘ {b}, ⟨fun u hu ↦ ?_, by simp [← hb]⟩, by simp⟩
  rcases Multiset.mem_cons.mp hu with rfl | hu'
  · rwa [Associates.isUnit_iff_eq_one]
  · rw [Multiset.mem_singleton.mp hu', Associates.isUnit_iff_eq_one]; exact hb1

private lemma card_lt_ncard_divisors_of_prod_dvd {x : M₀}
    (hfin : {a : Associates M₀ | a ∣ Associates.mk x}.Finite) {L : Multiset (Associates M₀)}
    (hL₁ : ∀ a ∈ L, ¬ IsUnit a) (hL₂ : L.prod ∣ Associates.mk x) (hx0 : x ≠ 0) :
    L.card < {a : Associates M₀ | a ∣ L.prod}.ncard := by
  classical
  induction L using Multiset.induction_on with
  | empty =>
    have h1fin : {a : Associates M₀ | a ∣ (1 : Associates M₀)}.Finite :=
      hfin.subset fun a ha ↦ ha.trans (by simp)
    rw [Multiset.card_zero, Multiset.prod_zero]
    exact (Set.ncard_pos h1fin).mpr ⟨1, dvd_rfl⟩
  | @cons a L' ih =>
    have hL'dvd : L'.prod ∣ Associates.mk x :=
      (dvd_mul_left L'.prod a).trans (by simpa [Multiset.prod_cons] using hL₂)
    have hih := ih (fun b hb ↦ hL₁ b (Multiset.mem_cons_of_mem hb)) hL'dvd
    have hsub : {d : Associates M₀ | d ∣ L'.prod} ⊂ {d : Associates M₀ | d ∣ (a ::ₘ L').prod} := by
      refine ⟨fun d hd ↦ hd.trans (by rw [Multiset.prod_cons]; exact dvd_mul_left _ _), ?_⟩
      intro hmem
      obtain ⟨c, hc⟩ := hmem (dvd_rfl : (a ::ₘ L').prod ∈ {d : Associates M₀ | d ∣ (a ::ₘ L').prod})
      rw [Multiset.prod_cons] at hc
      have hL'0 : L'.prod ≠ 0 :=
        fun h0 ↦ hx0 (Associates.mk_eq_zero.mp (zero_dvd_iff.mp (h0 ▸ hL'dvd)))
      have hac : a * c = 1 :=
        mul_left_cancel₀ hL'0 (by rw [mul_left_comm, ← mul_assoc, ← hc, mul_one])
      exact hL₁ a (Multiset.mem_cons_self a L') (IsUnit.of_mul_eq_one c hac)
    have hlt := Set.ncard_lt_ncard hsub (hfin.subset fun d hd ↦ hd.trans hL₂)
    rw [Multiset.card_cons]; omega

private lemma finite_multiset_subset_card_le {α : Type*} (S : Finset α) (N : ℕ) :
    {L : Multiset α | (∀ a ∈ L, a ∈ S) ∧ L.card ≤ N}.Finite := by
  classical
  induction N with
  | zero =>
    refine (Set.finite_singleton 0).subset fun L hL ↦ ?_
    simp [Multiset.card_eq_zero.mp (Nat.le_zero.mp hL.2)]
  | succ N ih =>
    refine (ih.union (S.finite_toSet.biUnion fun a _ ↦ ih.image (a ::ₘ ·))).subset ?_
    intro L ⟨hmem, hcard⟩
    by_cases h0 : L = 0
    · left; exact ⟨hmem, by simp [h0]⟩
    · right; obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero h0
      refine Set.mem_iUnion₂.mpr ⟨a, hmem a ha, L.erase a,
        ⟨fun b hb ↦ hmem b (Multiset.mem_of_mem_erase hb), ?_⟩, Multiset.cons_erase ha⟩
      have := Multiset.card_erase_lt_of_mem ha; omega

/-- In a cancellative commutative monoid with zero, an element $x$ has the finite factorization
property if and only if $x \neq 0$ and $x$ has only finitely many divisors in `Associates M₀`. -/
theorem hasFiniteFactorization_iff_finite_divisors {x : M₀} (hx : x ≠ 0) :
    HasFiniteFactorization x ↔ {a : Associates M₀ | a ∣ Associates.mk x}.Finite := by
  refine ⟨finite_divisors_of_hasFiniteFactorization, fun hfin ↦ ?_⟩
  classical
  rw [hasFiniteFactorization_iff]
  refine (finite_multiset_subset_card_le hfin.toFinset
    {a : Associates M₀ | a ∣ Associates.mk x}.ncard).subset fun L ⟨hL₁, hL₂⟩ ↦ ?_
  refine ⟨fun a ha ↦ hfin.mem_toFinset.mpr (hL₂ ▸ Multiset.dvd_prod ha), ?_⟩
  have hlt := card_lt_ncard_divisors_of_prod_dvd hfin hL₁ (hL₂ ▸ dvd_rfl) hx
  rw [hL₂] at hlt; exact hlt.le

/-- In a nontrivial cancellative commutative monoid with zero, an element $x$ has the finite
factorization property if and only if $x \neq 0$ and `{a : Associates M₀ | a ∣ Associates.mk x}`
is finite. -/
theorem hasFiniteFactorization_iff_ne_zero_and_finite_divisors [Nontrivial M₀] {x : M₀} :
    HasFiniteFactorization x ↔ x ≠ 0 ∧ {a : Associates M₀ | a ∣ Associates.mk x}.Finite :=
  ⟨fun hx ↦ ⟨hx.ne_zero, finite_divisors_of_hasFiniteFactorization hx⟩,
   fun ⟨hx0, hfin⟩ ↦ (hasFiniteFactorization_iff_finite_divisors hx0).mpr hfin⟩

/-- Any divisor of an element with the finite factorization property also has the finite
factorization property. -/
lemma HasFiniteFactorization.hasFiniteFactorization_of_dvd {x d : M₀}
    (hx : HasFiniteFactorization x) (hd : d ∣ x) : HasFiniteFactorization d := by
  rcases subsingleton_or_nontrivial M₀ with _ | _
  · exact PaperLib.IsUnit.hasFiniteFactorization (isUnit_of_subsingleton d)
  · have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero hx.ne_zero hd
    exact (hasFiniteFactorization_iff_finite_divisors hd0).mpr
      ((finite_divisors_of_hasFiniteFactorization hx).subset
        fun a ha ↦ ha.trans (Associates.mk_dvd_mk.mpr hd))

omit [IsCancelMulZero M₀] in
/-- Every pairwise non-associated set of divisors of an element with finite factorization is
finite. -/
theorem HasFiniteFactorization.finite_of_pairwise_not_associated {x : M₀}
    (hx : HasFiniteFactorization x) {S : Set M₀} (hdvd : ∀ d ∈ S, d ∣ x)
    (hpw : S.Pairwise fun a b ↦ ¬ Associated a b) : S.Finite := by
  refine Set.Finite.of_finite_image (f := Associates.mk)
    ((finite_divisors_of_hasFiniteFactorization hx).subset ?_) ?_
  · rintro _ ⟨d, hd, rfl⟩; exact Associates.mk_dvd_mk.mpr (hdvd d hd)
  · intro d₁ hd₁ d₂ hd₂ hmk; by_contra hne
    exact hpw hd₁ hd₂ hne (Associates.mk_eq_mk_iff_associated.mp hmk)

omit [IsCancelMulZero M₀] in
/-- Any family of pairwise non-associated divisors of an element with finite factorization has a
finite index type. -/
theorem HasFiniteFactorization.finite_index_of_not_associated {ι : Type*} {x : M₀}
    (hx : HasFiniteFactorization x) {f : ι → M₀} (hdvd : ∀ i, f i ∣ x)
    (hnot : Pairwise fun i j ↦ ¬ Associated (f i) (f j)) : Finite ι := by
  have := (finite_divisors_of_hasFiniteFactorization hx).to_subtype
  refine Finite.of_injective (fun i ↦ (⟨Associates.mk (f i),
      Associates.mk_dvd_mk.mpr (hdvd i)⟩ : {a : Associates M₀ | a ∣ Associates.mk x})) ?_
  intro i j hij; by_contra hne
  exact hnot hne (Associates.mk_eq_mk_iff_associated.mp (congrArg Subtype.val hij))

/-- A nonzero element $x \in M_0$ satisfies `HasFiniteFactorization x` if every sequence of
divisors of $x$ contains two distinct associated terms. -/
theorem hasFiniteFactorization_of_forall_dvd_finite {x : M₀} (hx : x ≠ 0)
    (h : ∀ f : ℕ → M₀, (∀ n, f n ∣ x) → ∃ i j, i ≠ j ∧ Associated (f i) (f j)) :
    HasFiniteFactorization x := by
  rw [hasFiniteFactorization_iff_finite_divisors hx]
  by_contra hinf
  let g := Set.Infinite.natEmbedding _ hinf
  let f : ℕ → M₀ := fun n ↦ Quotient.out (g n : Associates M₀)
  obtain ⟨i, j, hij, hassoc⟩ := h f fun n ↦ by
    rw [← Associates.mk_dvd_mk, show Associates.mk (f n) = (g n : Associates M₀) from
      Associates.quot_out _]; exact (g n).2
  have hgi : (g i : Associates M₀) = (g j : Associates M₀) := by
    rw [← Associates.quot_out (g i : Associates M₀), ← Associates.quot_out (g j : Associates M₀)]
    exact Associates.mk_eq_mk_iff_associated.mpr hassoc
  exact hij (g.injective (Subtype.ext hgi))

private lemma isAtomicElement_of_ne_zero_of_finite_divisors {y : M₀} (hy0 : y ≠ 0)
    (hfin : {a : Associates M₀ | a ∣ Associates.mk y}.Finite) : IsAtomicElement y := by
  classical
  have hmain : ∀ n : ℕ, ∀ y : M₀, y ≠ 0 →
      {a : Associates M₀ | a ∣ Associates.mk y}.Finite →
      {a : Associates M₀ | a ∣ Associates.mk y}.ncard = n → IsAtomicElement y := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro y hy0 hfin hcard
      by_cases hyu : IsUnit y
      · exact ⟨0, isIrreducibleFactorization_zero_iff.mpr hyu⟩
      by_cases hyirr : Irreducible y
      · exact ⟨{y}, hyirr.isIrreducibleFactorization_singleton⟩
      obtain ⟨b, c, rfl, hbu, hcu⟩ : ∃ b c, y = b * c ∧ ¬ IsUnit b ∧ ¬ IsUnit c := by
        simpa [irreducible_iff, hyu, not_forall, not_or] using hyirr
      have hb0 : b ≠ 0 := left_ne_zero_of_mul hy0
      have hc0 : c ≠ 0 := right_ne_zero_of_mul hy0
      have hsb := ssubset_divisors_of_mul_not_isUnit hb0 hcu
      have hsc : {a : Associates M₀ | a ∣ Associates.mk c} ⊂
          {a : Associates M₀ | a ∣ Associates.mk (b * c)} := by
        simpa [mul_comm b c] using ssubset_divisors_of_mul_not_isUnit hc0 hbu
      obtain ⟨Lb, hLb⟩ :=
        ih _ (hcard ▸ Set.ncard_lt_ncard hsb hfin) b hb0 (hfin.subset hsb.subset) rfl
      obtain ⟨Lc, hLc⟩ :=
        ih _ (hcard ▸ Set.ncard_lt_ncard hsc hfin) c hc0 (hfin.subset hsc.subset) rfl
      exact ⟨Lb + Lc, isIrreducibleFactorization_iff.mpr ⟨fun p hp ↦
        (Multiset.mem_add.mp hp).elim (hLb.1 p) (hLc.1 p),
        Multiset.prod_add Lb Lc ▸ hLb.2.mul_mul hLc.2⟩⟩
  exact hmain _ y hy0 hfin rfl

/-- Every divisor of an element with finite factorization is atomic. -/
theorem HasFiniteFactorization.isAtomicElement_of_dvd {x d : M₀}
    (hx : HasFiniteFactorization x) (hd : d ∣ x) : IsAtomicElement d := by
  rcases subsingleton_or_nontrivial M₀ with _ | _
  · exact ⟨0, isIrreducibleFactorization_zero_iff.mpr (isUnit_of_subsingleton d)⟩
  · exact isAtomicElement_of_ne_zero_of_finite_divisors (ne_zero_of_dvd_ne_zero hx.ne_zero hd)
      (finite_divisors_of_hasFiniteFactorization (hx.hasFiniteFactorization_of_dvd hd))

end FiniteFactorization

end CancellativeElementFiniteFactorization

section FiniteFactorizationMonoid

namespace FiniteFactorization

/-- A commutative monoid with zero $M_0$ is a *finite factorization monoid with zero* (and an
integral domain is a *finite factorization domain*, FFD) if it is both atomic and an idf-monoid. -/
class IsFiniteFactorizationMonoid (M₀ : Type*) [CommMonoidWithZero M₀] : Prop
    extends IsAtomicMonoid M₀, IsIdfMonoid M₀

variable {M₀ : Type*} [CommMonoidWithZero M₀]

/-- Unfolding characterization of `IsFiniteFactorizationMonoid M₀`: atomic and idf. -/
@[grind =] lemma isFiniteFactorizationMonoid_iff :
    IsFiniteFactorizationMonoid M₀ ↔ IsAtomicMonoid M₀ ∧ IsIdfMonoid M₀ :=
  ⟨fun h ↦ ⟨h.toIsAtomicMonoid, h.toIsIdfMonoid⟩,
   fun ⟨h₁, h₂⟩ ↦ { toIsAtomicMonoid := h₁, toIsIdfMonoid := h₂ }⟩

end FiniteFactorization

open FiniteFactorization in
/-- Multiplicative equivalences preserve `IsFiniteFactorizationMonoid`. -/
lemma MulEquiv.isFiniteFactorizationMonoid_iff {M₀ N₀ : Type*} [CommMonoidWithZero M₀]
    [CommMonoidWithZero N₀] (e : M₀ ≃* N₀) :
    IsFiniteFactorizationMonoid M₀ ↔ IsFiniteFactorizationMonoid N₀ := by
  simp_rw [FiniteFactorization.isFiniteFactorizationMonoid_iff, e.isAtomicMonoid_iff,
    PaperLib.MulEquiv.isIdfMonoid_iff e]

open FiniteFactorization in
/-- Ring equivalences between commutative semirings preserve `IsFiniteFactorizationMonoid`. -/
lemma RingEquiv.isFiniteFactorizationMonoid_iff {R S : Type*} [CommSemiring R] [CommSemiring S]
    (e : R ≃+* S) : IsFiniteFactorizationMonoid R ↔ IsFiniteFactorizationMonoid S :=
  PaperLib.MulEquiv.isFiniteFactorizationMonoid_iff e.toMulEquiv

end FiniteFactorizationMonoid

section CancellativeAAZ

namespace FiniteFactorization

variable {M₀ : Type*} [CommMonoidWithZero M₀] [IsCancelMulZero M₀]

omit [IsCancelMulZero M₀] in
private lemma exists_multiset_mem_irreducible_divisors [IsAtomicMonoid M₀] {x : M₀} (hx0 : x ≠ 0)
    {y : Associates M₀} (hy : y ∣ Associates.mk x) :
    ∃ K : Multiset (Associates M₀),
      (∀ p ∈ K, p ∈ {p : Associates M₀ | Irreducible p ∧ p ∣ Associates.mk x}) ∧ K.prod = y := by
  let d := Quotient.out y
  have hd0 : d ≠ 0 := fun h0 ↦ by
    have hq := Associates.quot_out y
    change Associates.mk d = y at hq
    rw [h0, Associates.mk_zero] at hq
    exact hx0 (Associates.mk_eq_zero.mp (zero_dvd_iff.mp (hq ▸ hy)))
  obtain ⟨L, hL₁, hL₂⟩ := IsAtomicMonoid.isAtomicElement hd0
  refine ⟨L.map Associates.mk, fun p hp ↦ ?_, ?_⟩
  · obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.mp hp
    refine ⟨Associates.irreducible_mk.mpr (hL₁ q hq), ?_⟩
    have hqd : Associates.mk q ∣ Associates.mk d := by
      rw [← Associates.mk_eq_mk_iff_associated.mpr hL₂, ← Associates.prod_mk]
      exact Multiset.dvd_prod (Multiset.mem_map_of_mem _ hq)
    exact hqd.trans (by simpa [d] using hy)
  · rw [Associates.prod_mk, Associates.mk_eq_mk_iff_associated.mpr hL₂]
    exact Associates.quot_out y

private lemma finite_divisors_of_isFiniteFactorizationMonoid [IsFiniteFactorizationMonoid M₀]
    {x : M₀} (hx0 : x ≠ 0) : {a : Associates M₀ | a ∣ Associates.mk x}.Finite := by
  classical
  let P : Set (Associates M₀) := {p : Associates M₀ | Irreducible p ∧ p ∣ Associates.mk x}
  have : Finite P := (IsIdfMonoid.finite_irreducible_divisors_of_ne_zero hx0).to_subtype
  by_contra hinf
  let g := Set.Infinite.natEmbedding _ hinf
  let a : ℕ → Associates M₀ := fun n ↦ (g n : Associates M₀)
  have ha_dvd : ∀ n, a n ∣ Associates.mk x := fun n ↦ (g n).2
  choose b hb using fun n ↦ let ⟨b, hb⟩ := ha_dvd n; (⟨b, hb.symm⟩ : ∃ b, a n * b = _)
  choose K hKP hKprod using fun n ↦ exists_multiset_mem_irreducible_divisors hx0 (ha_dvd n)
  choose L hLP hLprod using fun n ↦
    exists_multiset_mem_irreducible_divisors hx0 (⟨a n, by rw [mul_comm, hb n]⟩ : b n ∣ _)
  obtain ⟨m, n, hmn, hle⟩ :=
    wellQuasiOrdered_le (fun n ↦ (fun p : P ↦ (K n).count p.1, fun p : P ↦ (L n).count p.1))
  have hle_m : ∀ {M : ℕ → Multiset (Associates M₀)}
      (hP : ∀ k p, p ∈ M k → p ∈ P) (_ : ∀ p : P, (M m).count p.1 ≤ (M n).count p.1),
      M m ≤ M n := by
    intro M hP hle'
    refine Multiset.le_iff_count.mpr fun p ↦ ?_
    by_cases hp : p ∈ P
    · exact hle' ⟨p, hp⟩
    · simp [Multiset.count_eq_zero.mpr (mt (hP m p) hp)]
  obtain ⟨u, hu⟩ : a m ∣ a n :=
    hKprod m ▸ hKprod n ▸ Associates.prod_le_prod (hle_m hKP hle.1)
  obtain ⟨v, hv⟩ : b m ∣ b n :=
    hLprod m ▸ hLprod n ▸ Associates.prod_le_prod (hle_m hLP hle.2)
  have hmul : Associates.mk x * (u * v) = Associates.mk x * 1 := by
    nth_rw 1 [← hb m]; rw [mul_mul_mul_comm, ← hu, ← hv, hb n, mul_one]
  have huv := mul_left_cancel₀ (Associates.mk_ne_zero.mpr hx0) hmul
  have hu1 : u = 1 := (Associates.isUnit_iff_eq_one u).mp (IsUnit.of_mul_eq_one v huv)
  have heq : a n = a m := by rw [hu, hu1, mul_one]
  exact hmn.ne (g.injective (Subtype.ext heq.symm))

private lemma wfDvdMonoid_of_forall_finite_divisors
    (h : ∀ x : M₀, x ≠ 0 → {a : Associates M₀ | a ∣ Associates.mk x}.Finite) :
    WfDvdMonoid M₀ := by
  classical
  let μ : M₀ → WithTop ℕ :=
    fun x ↦ if x = 0 then ⊤ else ↑({a : Associates M₀ | a ∣ Associates.mk x}.ncard)
  refine RelHomClass.wellFounded
    (⟨μ, ?_⟩ : (DvdNotUnit : M₀ → M₀ → Prop) →r ((· < ·) : WithTop ℕ → WithTop ℕ → Prop))
    wellFounded_lt
  rintro a b ⟨ha0, c, hcu, rfl⟩
  by_cases hbc : a * c = 0
  · simp [μ, ha0, hbc]
  · simp only [μ, ha0, hbc, ite_false]
    exact WithTop.coe_lt_coe.mpr
      (Set.ncard_lt_ncard (ssubset_divisors_of_mul_not_isUnit ha0 hcu) (h (a * c) hbc))

/-- **Anderson–Anderson–Zafrullah Equivalence (nonzero nonunits)**: a cancellative commutative
monoid with zero is a finite factorization monoid with zero if and only if every nonzero nonunit
has only finitely many divisors up to associates. -/
theorem isFiniteFactorizationMonoid_iff_finite_divisors :
    IsFiniteFactorizationMonoid M₀ ↔
      ∀ x : M₀, x ≠ 0 → ¬ IsUnit x → {a : Associates M₀ | a ∣ Associates.mk x}.Finite := by
  refine ⟨fun h x hx0 _ ↦ @finite_divisors_of_isFiniteFactorizationMonoid M₀ _ _ h x hx0,
    fun h ↦ ?_⟩
  have h_all : ∀ x : M₀, x ≠ 0 → {a : Associates M₀ | a ∣ Associates.mk x}.Finite := by
    intro x hx0; by_cases hxu : IsUnit x
    · exact (Set.finite_singleton (1 : Associates M₀)).subset fun a ha ↦
        (Associates.isUnit_iff_eq_one a).mp
          (isUnit_of_dvd_one (Associates.mk_eq_one.mpr hxu ▸ ha))
    · exact h x hx0 hxu
  exact isFiniteFactorizationMonoid_iff.mpr
    ⟨@WfDvdMonoid.instIsAtomicMonoid M₀ _ (wfDvdMonoid_of_forall_finite_divisors h_all),
     ⟨fun a ha0 hau ↦ (h a ha0 hau).subset fun p hp ↦ hp.2⟩⟩

/-- A cancellative commutative monoid with zero is a finite factorization monoid with zero iff
every nonzero element has finitely many divisors in `Associates M₀`. -/
theorem isFiniteFactorizationMonoid_iff_forall_ne_zero_finite_divisors :
    IsFiniteFactorizationMonoid M₀ ↔
      ∀ x : M₀, x ≠ 0 → {a : Associates M₀ | a ∣ Associates.mk x}.Finite :=
  ⟨fun h x hx0 ↦ @finite_divisors_of_isFiniteFactorizationMonoid M₀ _ _ h x hx0,
   fun h ↦ isFiniteFactorizationMonoid_iff_finite_divisors.mpr fun x hx0 _ ↦ h x hx0⟩

/-- A cancellative commutative monoid with zero is a finite factorization monoid with zero iff
every nonzero element satisfies `HasFiniteFactorization`. -/
theorem isFiniteFactorizationMonoid_iff_forall_hasFiniteFactorization :
    IsFiniteFactorizationMonoid M₀ ↔ ∀ x : M₀, x ≠ 0 → HasFiniteFactorization x := by
  rw [isFiniteFactorizationMonoid_iff_forall_ne_zero_finite_divisors]
  exact forall₂_congr fun x hx0 ↦ (hasFiniteFactorization_iff_finite_divisors hx0).symm

/-- A cancellative commutative monoid with zero is a finite factorization monoid with zero iff
every nonzero nonunit satisfies `HasFiniteFactorization`. -/
theorem isFiniteFactorizationMonoid_iff_forall_nonunit_hasFiniteFactorization :
    IsFiniteFactorizationMonoid M₀ ↔ ∀ x : M₀, x ≠ 0 → ¬ IsUnit x → HasFiniteFactorization x := by
  rw [isFiniteFactorizationMonoid_iff_finite_divisors]
  exact forall₃_congr fun x hx0 _ ↦ (hasFiniteFactorization_iff_finite_divisors hx0).symm

/-- **Anderson–Anderson–Zafrullah Equivalence (`TFAE`)**: six equivalent characterizations of
finite factorization on a nontrivial cancellative commutative monoid with zero. -/
theorem isFiniteFactorizationMonoid_tfae [Nontrivial M₀] :
    List.TFAE
      [ IsFiniteFactorizationMonoid M₀
      , ∀ x : M₀, x ≠ 0 → ¬ IsUnit x → {a : Associates M₀ | a ∣ Associates.mk x}.Finite
      , ∀ x : M₀, x ≠ 0 → {a : Associates M₀ | a ∣ Associates.mk x}.Finite
      , ∀ x : M₀, x ≠ 0 → HasFiniteFactorization x
      , ∀ x : M₀, x ≠ 0 → ¬ IsUnit x → HasFiniteFactorization x
      , ∀ x : M₀, HasFiniteFactorization x ↔ x ≠ 0 ] := by
  tfae_have 1 ↔ 2 := isFiniteFactorizationMonoid_iff_finite_divisors
  tfae_have 1 ↔ 3 := isFiniteFactorizationMonoid_iff_forall_ne_zero_finite_divisors
  tfae_have 1 ↔ 4 := isFiniteFactorizationMonoid_iff_forall_hasFiniteFactorization
  tfae_have 1 ↔ 5 := isFiniteFactorizationMonoid_iff_forall_nonunit_hasFiniteFactorization
  tfae_have 4 ↔ 6 :=
    ⟨fun h x ↦ ⟨HasFiniteFactorization.ne_zero, h x⟩, fun h x hx0 ↦ (h x).mpr hx0⟩
  tfae_finish

/-- In a cancellative FFM with zero, every nonzero element satisfies `HasFiniteFactorization`. -/
theorem IsFiniteFactorizationMonoid.hasFiniteFactorization [IsFiniteFactorizationMonoid M₀]
    {x : M₀} (hx : x ≠ 0) : HasFiniteFactorization x :=
  isFiniteFactorizationMonoid_iff_forall_hasFiniteFactorization.mp inferInstance x hx

/-- In a cancellative FFM with zero, every nonzero element has finitely many divisors in
`Associates M₀`. -/
theorem IsFiniteFactorizationMonoid.finite_divisors [IsFiniteFactorizationMonoid M₀]
    {x : M₀} (hx : x ≠ 0) : {a : Associates M₀ | a ∣ Associates.mk x}.Finite :=
  isFiniteFactorizationMonoid_iff_forall_ne_zero_finite_divisors.mp inferInstance x hx

/-- In a cancellative FFM with zero, any pairwise non-associated set of divisors of a nonzero
element is finite. -/
theorem IsFiniteFactorizationMonoid.finite_of_pairwise_not_associated
    [IsFiniteFactorizationMonoid M₀] {x : M₀} (hx : x ≠ 0) {S : Set M₀}
    (hdvd : ∀ d ∈ S, d ∣ x) (hpw : S.Pairwise fun a b ↦ ¬ Associated a b) : S.Finite :=
  (IsFiniteFactorizationMonoid.hasFiniteFactorization hx).finite_of_pairwise_not_associated
    hdvd hpw

namespace IsFiniteFactorizationMonoid

/-- Every cancellative finite factorization monoid with zero is a bounded factorization monoid. -/
instance instIsBoundedFactorizationMonoid [IsFiniteFactorizationMonoid M₀] :
    IsBoundedFactorizationMonoid M₀ where
  bddAbove_factorizationLengths a ha0 _ := by
    have hff : HasFiniteFactorization a := hasFiniteFactorization ha0
    rw [hasFiniteFactorization_iff] at hff
    refine (hff.image Multiset.card).bddAbove.mono ?_
    rintro n ⟨L, ⟨hL₁, hL₂⟩, rfl⟩
    refine ⟨L.map Associates.mk, ⟨fun u hu ↦ ?_, ?_⟩, Multiset.card_map _ _⟩
    · obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.mp hu
      exact mt Associates.isUnit_mk.mp (hL₁ q hq).not_isUnit
    · rw [Associates.prod_mk, Associates.mk_eq_mk_iff_associated.mpr hL₂]

end IsFiniteFactorizationMonoid

end FiniteFactorization

namespace UniqueFactorizationMonoid

open FiniteFactorization in
/-- Every `UniqueFactorizationMonoid` is a finite factorization monoid with zero. -/
instance instIsFiniteFactorizationMonoid {N₀ : Type*} [CommMonoidWithZero N₀]
    [UniqueFactorizationMonoid N₀] : IsFiniteFactorizationMonoid N₀ where
  finite_irreducible_divisors a ha0 _ := by
    classical
    refine ((UniqueFactorizationMonoid.factors a).toFinset.finite_toSet.image
      Associates.mk).subset fun p ⟨hpirr, hpdvd⟩ ↦ ?_
    let q := Quotient.out p
    have hqirr : Irreducible q := Associates.irreducible_mk.mp (by simpa [q] using hpirr)
    have hqdvd : q ∣ a := Associates.mk_dvd_mk.mp (by simpa [q] using hpdvd)
    obtain ⟨r, hr, hqr⟩ := UniqueFactorizationMonoid.exists_mem_factors_of_dvd ha0 hqirr hqdvd
    exact ⟨r, Multiset.mem_toFinset.mpr hr,
      (Associates.mk_eq_mk_iff_associated.mpr hqr.symm).trans (Associates.quot_out p)⟩

end UniqueFactorizationMonoid

end CancellativeAAZ

section Witnesses

namespace FiniteFactorization

/-- The subring $\mathbb{Z} + X\mathbb{Z}[i][X] \subseteq \mathbb{Z}[i][X]$ consisting of
polynomials over the Gaussian integers whose constant term is a rational integer. -/
def intPlusXGaussianIntPoly : Subring (Polynomial GaussianInt) where
  carrier := {p : Polynomial GaussianInt | (p.coeff 0).im = 0}
  mul_mem' {p q} hp hq := by dsimp at hp hq ⊢; simp [Polynomial.mul_coeff_zero, hp, hq]
  one_mem' := by simp
  add_mem' {p q} hp hq := by dsimp at hp hq ⊢; simp [hp, hq]
  zero_mem' := by simp
  neg_mem' {p} hp := by dsimp at hp ⊢; simp [hp]

/-- Unfolding characterization of `intPlusXGaussianIntPoly` as a set of polynomials. -/
lemma intPlusXGaussianIntPoly_def :
    (intPlusXGaussianIntPoly : Set (Polynomial GaussianInt)) =
      {p : Polynomial GaussianInt | (p.coeff 0).im = 0} := by
  rfl

/-- Membership characterization for `intPlusXGaussianIntPoly`. -/
@[simp, grind =] lemma mem_intPlusXGaussianIntPoly_iff {p : Polynomial GaussianInt} :
    p ∈ intPlusXGaussianIntPoly ↔ (p.coeff 0).im = 0 := by
  rfl

/-- $\mathbb{Z} + X\mathbb{Z}[i][X]$ is an integral domain. -/
theorem isDomain_intPlusXGaussianIntPoly : IsDomain intPlusXGaussianIntPoly := inferInstance

private lemma finite_gaussianInt_units : Finite GaussianIntˣ := by
  have hs : ({-1, 0, 1} : Set ℤ).Finite := ((Set.finite_singleton 1).insert 0).insert (-1)
  have hsub : {z : GaussianInt | IsUnit z}.Finite :=
    ((hs.prod hs).image fun p : ℤ × ℤ ↦ (⟨p.1, p.2⟩ : GaussianInt)).subset fun z ⟨u, hu⟩ ↦ by
      subst hu
      have hnorm : u.val.norm * u.inv.norm = 1 := by
        rw [← Zsqrtd.norm_mul, u.val_inv, Zsqrtd.norm_one]
      have hnn := Zsqrtd.norm_nonneg (by decide) u.val
      have h1 : u.val.norm = 1 := by
        rcases Int.isUnit_iff.mp (isUnit_of_dvd_one ⟨u.inv.norm, hnorm.symm⟩) with h | h <;> omega
      have hsq : u.val.re * u.val.re + u.val.im * u.val.im = 1 := by simpa [Zsqrtd.norm] using h1
      have hre : -1 ≤ u.val.re ∧ u.val.re ≤ 1 := ⟨by nlinarith, by nlinarith⟩
      have him : -1 ≤ u.val.im ∧ u.val.im ≤ 1 := ⟨by nlinarith, by nlinarith⟩
      refine ⟨(u.val.re, u.val.im), ⟨?_, ?_⟩, rfl⟩ <;>
        (simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; omega)
  have := hsub.to_subtype
  exact Finite.of_injective (fun u : GaussianIntˣ ↦ (⟨u.val, u.isUnit⟩ : {z | IsUnit z}))
    fun _ _ huv ↦ Units.ext (congrArg Subtype.val huv)

private lemma finite_polynomial_gaussianInt_units : Finite (Polynomial GaussianInt)ˣ := by
  have := finite_gaussianInt_units
  let toUnit : (Polynomial GaussianInt)ˣ → GaussianIntˣ := fun u ↦
    { val := (u : Polynomial GaussianInt).coeff 0, inv := u.inv.coeff 0
      val_inv := by
        have h := congrArg (fun p : Polynomial GaussianInt ↦ p.coeff 0) u.val_inv
        rwa [Polynomial.mul_coeff_zero, AddMonoidAlgebra.coeff_one_zero] at h
      inv_val := by
        have h := congrArg (fun p : Polynomial GaussianInt ↦ p.coeff 0) u.inv_val
        rwa [Polynomial.mul_coeff_zero, AddMonoidAlgebra.coeff_one_zero] at h }
  refine Finite.of_injective toUnit fun u v huv ↦ ?_
  obtain ⟨ru, _, hru⟩ := Polynomial.isUnit_iff.mp u.isUnit
  obtain ⟨rv, _, hrv⟩ := Polynomial.isUnit_iff.mp v.isUnit
  have hcoeff : ru = rv := by simpa [toUnit, ← hru, ← hrv] using congrArg Units.val huv
  exact Units.ext (by rw [← hru, ← hrv, hcoeff])

/-- $\mathbb{Z} + X\mathbb{Z}[i][X]$ is a finite factorization domain. -/
instance instIsFiniteFactorizationMonoidIntPlusXGaussianIntPoly :
    IsFiniteFactorizationMonoid intPlusXGaussianIntPoly := by
  rw [isFiniteFactorizationMonoid_iff_forall_ne_zero_finite_divisors]
  intro f hf0; have := finite_polynomial_gaussianInt_units
  have : Fintype (Polynomial GaussianInt)ˣ := Fintype.ofFinite _
  have : Fintype {g : Polynomial GaussianInt // g ∣ (f : Polynomial GaussianInt)} :=
    UniqueFactorizationMonoid.fintypeSubtypeDvd (f : Polynomial GaussianInt)
      (Subtype.coe_ne_coe.mpr hf0)
  have hfin_dvd : {d : intPlusXGaussianIntPoly | d ∣ f}.Finite :=
    Finite.of_injective (fun d : {d : intPlusXGaussianIntPoly | d ∣ f} ↦
        (⟨(d.1 : Polynomial GaussianInt), map_dvd intPlusXGaussianIntPoly.subtype d.2⟩ :
          {g : Polynomial GaussianInt // g ∣ (f : Polynomial GaussianInt)})) fun _ _ hd ↦
      Subtype.ext (Subtype.ext (congrArg
        (fun g : {g : Polynomial GaussianInt // g ∣ (f : Polynomial GaussianInt)} ↦ g.1) hd))
  refine (hfin_dvd.image Associates.mk).subset fun a ha ↦
    ⟨Quotient.out a, ?_, Associates.quot_out a⟩
  change Quotient.out a ∣ f; rw [← Associates.mk_dvd_mk]; simpa using ha

private lemma isUnit_of_mul_eq_X_intPlus {a b : intPlusXGaussianIntPoly}
    (h : a * b = ⟨Polynomial.X, by simp⟩) (ha0 : a.val.natDegree = 0) : IsUnit a := by
  have hC : a.val = Polynomial.C (a.val.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero ha0
  have hc1 := congrArg (fun p : Polynomial GaussianInt ↦ p.coeff 1) (congrArg Subtype.val h)
  rw [Subring.coe_mul, hC, Polynomial.coeff_C_mul, Polynomial.coeff_X_one] at hc1
  have him : (a.val.coeff 0).im = 0 := a.2
  have hcast : ((a.val.coeff 0).re : GaussianInt) = a.val.coeff 0 := by ext <;> simp [him]
  rw [← hcast] at hc1
  rcases Int.isUnit_iff.mp (isUnit_of_dvd_one
      ((Zsqrtd.intCast_dvd_intCast _ 1).mp ⟨b.val.coeff 1, hc1.symm⟩)) with h1 | hm1
  · have ha1 : a = 1 := Subtype.ext <| by
      rw [hC, show a.val.coeff 0 = 1 from by ext <;> simp [him, h1], map_one, OneMemClass.coe_one]
    exact ha1 ▸ isUnit_one
  · have ham1 : a = -1 := Subtype.ext <| by
      rw [hC, show a.val.coeff 0 = -1 from by ext <;> simp [him, hm1], map_neg, map_one,
        Subring.coe_neg, OneMemClass.coe_one]
    exact ham1 ▸ isUnit_one.neg

/-- $\mathbb{Z} + X\mathbb{Z}[i][X]$ is not a unique factorization domain: $X$ is irreducible but
not prime, since $X \mid (iX)^2 = -X^2$ while $X \nmid iX$. -/
theorem not_uniqueFactorizationMonoid_intPlusXGaussianIntPoly :
    ¬ UniqueFactorizationMonoid intPlusXGaussianIntPoly := by
  intro hufm
  let x : intPlusXGaussianIntPoly := ⟨Polynomial.X, by simp⟩
  let ix : intPlusXGaussianIntPoly := ⟨Polynomial.C ⟨0, 1⟩ * Polynomial.X, by simp⟩
  have hx_irr : Irreducible x := by
    refine ⟨fun hu ↦ Polynomial.not_isUnit_X (hu.map intPlusXGaussianIntPoly.subtype), ?_⟩
    intro a b hab
    have ha0 : a.val ≠ 0 := fun h0 ↦ by have hs := congrArg Subtype.val hab; simp [x, h0] at hs
    have hb0 : b.val ≠ 0 := fun h0 ↦ by have hs := congrArg Subtype.val hab; simp [x, h0] at hs
    have hdeg : (1 : ℕ) = a.val.natDegree + b.val.natDegree := by
      simpa [x, Polynomial.natDegree_mul ha0 hb0] using
        congrArg (fun p : intPlusXGaussianIntPoly ↦ p.val.natDegree) hab
    rcases (by omega : a.val.natDegree = 0 ∨ b.val.natDegree = 0) with h | h
    · exact Or.inl (isUnit_of_mul_eq_X_intPlus hab.symm h)
    · exact Or.inr (isUnit_of_mul_eq_X_intPlus (mul_comm b a ▸ hab.symm) h)
  have hdvd_sq : x ∣ ix * ix := ⟨-x, Subtype.ext <| by
    simp only [Subring.coe_mul, Subring.coe_neg, x, ix]
    have hi2 : (⟨0, 1⟩ : GaussianInt) * ⟨0, 1⟩ = -1 := by ext <;> simp
    rw [mul_mul_mul_comm, ← map_mul, hi2, map_neg, map_one]; ring⟩
  have hnot_dvd : ¬ (x ∣ ix) := by
    rintro ⟨q, hq⟩
    have hc1 := congrArg (fun p : Polynomial GaussianInt ↦ p.coeff 1) (congrArg Subtype.val hq)
    simp only [Subring.coe_mul, x, ix, Polynomial.coeff_C_mul_X, ite_true,
      Polynomial.coeff_X_mul] at hc1
    have him := congrArg Zsqrtd.im hc1
    change (1 : ℤ) = (q.val.coeff 0).im at him
    have hq0 : (q.val.coeff 0).im = 0 := q.2; omega
  exact (UniqueFactorizationMonoid.irreducible_iff_prime.mp hx_irr).dvd_or_dvd hdvd_sq
    |>.elim hnot_dvd hnot_dvd

/-- The subring $\mathbb{Q} + X\mathbb{Q}(i)[X] \subseteq \mathbb{Q}(i)[X]$ consisting of
polynomials over $\mathbb{Q}(i) = \mathrm{QuadraticAlgebra}\,\mathbb{Q}\,(-1)\,0$ whose constant
term lies in $\mathbb{Q}$. -/
def ratPlusXGaussianRatPoly : Subring (Polynomial (QuadraticAlgebra ℚ (-1) 0)) where
  carrier := {p : Polynomial (QuadraticAlgebra ℚ (-1) 0) | (p.coeff 0).im = 0}
  mul_mem' {p q} hp hq := by dsimp at hp hq ⊢; simp [Polynomial.mul_coeff_zero, hp, hq]
  one_mem' := by simp [QuadraticAlgebra.im_one]
  add_mem' {p q} hp hq := by dsimp at hp hq ⊢; simp [hp, hq]
  zero_mem' := by simp
  neg_mem' {p} hp := by dsimp at hp ⊢; simp [hp]

/-- Unfolding characterization of `ratPlusXGaussianRatPoly` as a set of polynomials. -/
lemma ratPlusXGaussianRatPoly_def :
    (ratPlusXGaussianRatPoly : Set (Polynomial (QuadraticAlgebra ℚ (-1) 0))) =
      {p : Polynomial (QuadraticAlgebra ℚ (-1) 0) | (p.coeff 0).im = 0} := by
  rfl

/-- Membership characterization for `ratPlusXGaussianRatPoly`. -/
@[simp, grind =] lemma mem_ratPlusXGaussianRatPoly_iff
    {p : Polynomial (QuadraticAlgebra ℚ (-1) 0)} :
    p ∈ ratPlusXGaussianRatPoly ↔ (p.coeff 0).im = 0 := by
  rfl

private lemma noZeroDivisors_gaussianRat : NoZeroDivisors (QuadraticAlgebra ℚ (-1) 0) where
  eq_zero_or_eq_zero_of_mul_eq_zero {a b} hab := by
    have hnorm : a.norm * b.norm = 0 := by
      rw [← QuadraticAlgebra.norm.map_mul, hab, QuadraticAlgebra.norm_zero]
    have hzero : ∀ z : QuadraticAlgebra ℚ (-1) 0, z.norm = 0 → z = 0 := fun z hz ↦ by
      rw [QuadraticAlgebra.norm_def] at hz
      ext <;> simp only [QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero] <;>
        nlinarith [mul_self_nonneg z.re, mul_self_nonneg z.im]
    exact (mul_eq_zero.mp hnorm).elim (fun h ↦ Or.inl (hzero a h)) (fun h ↦ Or.inr (hzero b h))

/-- $\mathbb{Q} + X\mathbb{Q}(i)[X]$ is an integral domain. -/
instance instIsDomainRatPlusXGaussianRatPoly : IsDomain ratPlusXGaussianRatPoly := by
  have : NoZeroDivisors (QuadraticAlgebra ℚ (-1) 0) := noZeroDivisors_gaussianRat
  have : NoZeroDivisors ratPlusXGaussianRatPoly :=
    ⟨fun {a b} hab ↦ (mul_eq_zero.mp (congrArg Subtype.val hab)).imp Subtype.ext Subtype.ext⟩
  exact NoZeroDivisors.to_isDomain _

private lemma ratPlusXGaussianRatPoly_isUnit_iff {p : ratPlusXGaussianRatPoly} :
    IsUnit p ↔ p ≠ 0 ∧ p.val.natDegree = 0 := by
  have : NoZeroDivisors (QuadraticAlgebra ℚ (-1) 0) := noZeroDivisors_gaussianRat
  refine ⟨fun hp ↦ ⟨hp.ne_zero, ?_⟩, fun ⟨hp0, hdeg⟩ ↦ ?_⟩
  · obtain ⟨u, hu⟩ := hp
    have hinv0 : (u.inv : Polynomial (QuadraticAlgebra ℚ (-1) 0)) ≠ 0 :=
      Subtype.coe_ne_coe.mpr (u⁻¹).ne_zero
    have h1 := congrArg (fun q : ratPlusXGaussianRatPoly ↦ q.val.natDegree) u.val_inv
    rw [Subring.coe_mul, Polynomial.natDegree_mul (Subtype.coe_ne_coe.mpr u.ne_zero) hinv0] at h1
    simp only [OneMemClass.coe_one, Polynomial.natDegree_one] at h1
    simpa [← hu] using (by omega : u.val.val.natDegree = 0)
  · have hC : p.val = Polynomial.C (p.val.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg
    have hc0 : p.val.coeff 0 ≠ 0 := fun h0 ↦
      (Subtype.coe_ne_coe.mpr hp0) (by rw [hC, h0, map_zero, ZeroMemClass.coe_zero])
    have him : (p.val.coeff 0).im = 0 := p.2; let r := (p.val.coeff 0).re
    have hre0 : r ≠ 0 := fun h0 ↦ hc0 (QuadraticAlgebra.ext h0 him)
    have hpc : p.val = Polynomial.C (⟨r, 0⟩ : QuadraticAlgebra ℚ (-1) 0) := by
      rw [hC, show p.val.coeff 0 = ⟨r, 0⟩ from QuadraticAlgebra.ext rfl him]
    let qInv : ratPlusXGaussianRatPoly :=
      ⟨Polynomial.C (⟨r⁻¹, 0⟩ : QuadraticAlgebra ℚ (-1) 0), by
        change ((Polynomial.C (⟨r⁻¹, 0⟩ : QuadraticAlgebra ℚ (-1) 0)).coeff 0).im = 0
        rw [Polynomial.coeff_C_zero]⟩
    refine IsUnit.of_mul_eq_one qInv (Subtype.ext ?_)
    simp only [Subring.coe_mul, OneMemClass.coe_one, qInv]; rw [hpc, ← map_mul]
    have hmul : (⟨r, 0⟩ : QuadraticAlgebra ℚ (-1) 0) * ⟨r⁻¹, 0⟩ = 1 := by
      ext <;> simp [mul_inv_cancel₀ hre0, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
    rw [hmul, map_one]

/-- $\mathbb{Q} + X\mathbb{Q}(i)[X]$ is a bounded factorization domain. -/
instance instIsBoundedFactorizationMonoidRatPlusXGaussianRatPoly :
    IsBoundedFactorizationMonoid ratPlusXGaussianRatPoly := by
  have : NoZeroDivisors (QuadraticAlgebra ℚ (-1) 0) := noZeroDivisors_gaussianRat
  have hwf : WfDvdMonoid ratPlusXGaussianRatPoly := by
    classical
    let ν : ratPlusXGaussianRatPoly → WithTop ℕ :=
      fun p ↦ if p = 0 then ⊤ else WithTop.some p.val.natDegree
    refine RelHomClass.wellFounded
      (⟨ν, ?_⟩ : (DvdNotUnit : ratPlusXGaussianRatPoly → ratPlusXGaussianRatPoly → Prop) →r
        ((· < ·) : WithTop ℕ → WithTop ℕ → Prop)) wellFounded_lt
    rintro a b ⟨ha0, c, hcu, rfl⟩
    by_cases hac : a * c = 0
    · simp [ν, ha0, hac]
    · have hc0 := right_ne_zero_of_mul hac
      have hca : 1 ≤ c.val.natDegree := by
        by_contra hlt; exact hcu (ratPlusXGaussianRatPoly_isUnit_iff.mpr ⟨hc0, by omega⟩)
      simp only [ν, ha0, hac, ite_false, Subring.coe_mul,
        Polynomial.natDegree_mul (Subtype.coe_ne_coe.mpr ha0) (Subtype.coe_ne_coe.mpr hc0)]
      exact WithTop.coe_lt_coe.mpr (by omega)
  have hcard_le : ∀ L : Multiset ratPlusXGaussianRatPoly,
      (∀ q ∈ L, ¬ IsUnit q) → L.prod ≠ 0 → L.card ≤ L.prod.val.natDegree := fun L ↦ by
    induction L using Multiset.induction_on with
    | empty => intro _ _; simp
    | @cons q L' ih =>
      intro hL hprod; rw [Multiset.prod_cons] at hprod
      have hq0 := left_ne_zero_of_mul hprod; have hL'0 := right_ne_zero_of_mul hprod
      have hq_deg : 1 ≤ q.val.natDegree := by
        by_contra hlt; exact hL q (Multiset.mem_cons_self q L')
          (ratPlusXGaussianRatPoly_isUnit_iff.mpr ⟨hq0, by omega⟩)
      have hih := ih (fun r hr ↦ hL r (Multiset.mem_cons_of_mem hr)) hL'0
      rw [Multiset.card_cons, Multiset.prod_cons, Subring.coe_mul,
        Polynomial.natDegree_mul (Subtype.coe_ne_coe.mpr hq0) (Subtype.coe_ne_coe.mpr hL'0)]; omega
  exact {
    toIsAtomicMonoid := @WfDvdMonoid.instIsAtomicMonoid _ _ hwf
    bddAbove_factorizationLengths := fun a _ _ ↦ ⟨a.val.natDegree, by
      rintro n ⟨L, ⟨hL₁, u, hu⟩, rfl⟩
      have hL0 : L.prod ≠ 0 := Multiset.prod_ne_zero fun hz ↦ (hL₁ 0 hz).ne_zero rfl
      have hcard := hcard_le L (fun q hq ↦ (hL₁ q hq).not_isUnit) hL0
      have hu0 : ((u : ratPlusXGaussianRatPoly).val : Polynomial (QuadraticAlgebra ℚ (-1) 0)) ≠ 0 :=
        Subtype.coe_ne_coe.mpr u.ne_zero
      have hudeg := (ratPlusXGaussianRatPoly_isUnit_iff.mp u.isUnit).2
      have ha_eq := congrArg (fun p : ratPlusXGaussianRatPoly ↦ p.val.natDegree) hu
      rw [Subring.coe_mul, Polynomial.natDegree_mul (Subtype.coe_ne_coe.mpr hL0) hu0, hudeg,
        add_zero] at ha_eq; omega⟩ }

/-- $\mathbb{Q} + X\mathbb{Q}(i)[X]$ is not an idf-domain: $X^2$ is divisible by the pairwise
non-associated irreducibles $(1 + n i) X$ for all $n \in \mathbb{N}$. -/
theorem not_isIdfMonoid_ratPlusXGaussianRatPoly : ¬ IsIdfMonoid ratPlusXGaussianRatPoly := by
  have : NoZeroDivisors (QuadraticAlgebra ℚ (-1) 0) := noZeroDivisors_gaussianRat
  intro hidf
  let x : ratPlusXGaussianRatPoly := ⟨Polynomial.X, by simp⟩
  let c : ℕ → QuadraticAlgebra ℚ (-1) 0 := fun n ↦ ⟨1, (n : ℚ)⟩
  let f : ℕ → ratPlusXGaussianRatPoly := fun n ↦ ⟨Polynomial.C (c n) * Polynomial.X, by simp⟩
  let g : ℕ → ratPlusXGaussianRatPoly := fun n ↦
    ⟨Polynomial.C ⟨(1 + (n : ℚ) ^ 2)⁻¹, -(n : ℚ) * (1 + (n : ℚ) ^ 2)⁻¹⟩ * Polynomial.X, by simp⟩
  have hf_irr : ∀ n, Irreducible (f n) := fun n ↦ by
    have hcn0 : c n ≠ 0 := fun h0 ↦ by simpa [c] using congrArg QuadraticAlgebra.re h0
    have hdeg1 : (f n).val.natDegree = 1 := by simp [f, Polynomial.natDegree_C_mul_X _ hcn0]
    refine ⟨fun hu ↦ by have := (ratPlusXGaussianRatPoly_isUnit_iff.mp hu).2; omega, ?_⟩
    intro a b hab
    have hfn0 : f n ≠ 0 := fun h0 ↦
      hcn0 (by simpa [f] using congrArg (fun p : ratPlusXGaussianRatPoly ↦ p.val.coeff 1) h0)
    have ha0 : a ≠ 0 := fun h0 ↦ hfn0 (by simp [hab, h0])
    have hb0 : b ≠ 0 := fun h0 ↦ hfn0 (by simp [hab, h0])
    have hdeg := congrArg (fun p : ratPlusXGaussianRatPoly ↦ p.val.natDegree) hab
    rw [hdeg1, Subring.coe_mul,
      Polynomial.natDegree_mul (Subtype.coe_ne_coe.mpr ha0) (Subtype.coe_ne_coe.mpr hb0)] at hdeg
    rcases (by omega : a.val.natDegree = 0 ∨ b.val.natDegree = 0) with h | h
    · exact Or.inl (ratPlusXGaussianRatPoly_isUnit_iff.mpr ⟨ha0, h⟩)
    · exact Or.inr (ratPlusXGaussianRatPoly_isUnit_iff.mpr ⟨hb0, h⟩)
  have hf_dvd : ∀ n, f n ∣ x ^ 2 := fun n ↦ ⟨g n, Subtype.ext <| by
    simp only [Subring.coe_mul, SubmonoidClass.coe_pow, x, f, g, c]
    have hden : (1 : ℚ) + (n : ℚ) ^ 2 ≠ 0 := by positivity
    have hmul : (⟨1, (n : ℚ)⟩ : QuadraticAlgebra ℚ (-1) 0) *
        ⟨(1 + (n : ℚ) ^ 2)⁻¹, -(n : ℚ) * (1 + (n : ℚ) ^ 2)⁻¹⟩ = 1 := by
      ext
      · simp [QuadraticAlgebra.re_one]; field_simp
      · simp [QuadraticAlgebra.im_one]
    rw [mul_mul_mul_comm, ← map_mul, hmul, map_one, one_mul, sq]⟩
  have hf_not_assoc : Pairwise fun m n ↦ ¬ Associated (f m) (f n) := fun m n hmn ⟨u, hu⟩ ↦ by
    have huC : (u : ratPlusXGaussianRatPoly).val =
        Polynomial.C ((u : ratPlusXGaussianRatPoly).val.coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero (ratPlusXGaussianRatPoly_isUnit_iff.mp u.isUnit).2
    have huim : ((u : ratPlusXGaussianRatPoly).val.coeff 0).im = 0 :=
      (u : ratPlusXGaussianRatPoly).2
    have hc1 := congrArg (fun p : Polynomial (QuadraticAlgebra ℚ (-1) 0) ↦ p.coeff 1)
      (congrArg Subtype.val hu)
    rw [Subring.coe_mul, huC] at hc1
    simp only [f, c, Polynomial.coeff_C_mul_X, ite_true] at hc1
    have hre : ((u : ratPlusXGaussianRatPoly).val.coeff 0).re = 1 := by
      simpa [huim] using congrArg QuadraticAlgebra.re hc1
    exact hmn (by simpa [huim, hre] using congrArg QuadraticAlgebra.im hc1)
  have hx2_ne : x ^ 2 ≠ 0 := fun h0 ↦ by
    simpa [x] using congrArg (fun p : ratPlusXGaussianRatPoly ↦ p.val.coeff 2) h0
  have hx2_not_unit : ¬ IsUnit (x ^ 2) := fun hu ↦ by
    have := (ratPlusXGaussianRatPoly_isUnit_iff.mp hu).2; simp [x] at this
  have := (hidf.finite_irreducible_divisors (x ^ 2) hx2_ne hx2_not_unit).to_subtype
  have := Finite.of_injective (fun n : ℕ ↦
      (⟨Associates.mk (f n), Associates.irreducible_mk.mpr (hf_irr n),
        Associates.mk_dvd_mk.mpr (hf_dvd n)⟩ :
          {p : Associates ratPlusXGaussianRatPoly | Irreducible p ∧ p ∣ Associates.mk (x ^ 2)}))
    fun m n hmn ↦ by_contra fun hne ↦
      hf_not_assoc hne (Associates.mk_eq_mk_iff_associated.mp (congrArg Subtype.val hmn))
  exact not_finite ℕ

/-- $\mathbb{Q} + X\mathbb{Q}(i)[X]$ is not a finite factorization domain. -/
theorem not_isFiniteFactorizationMonoid_ratPlusXGaussianRatPoly :
    ¬ IsFiniteFactorizationMonoid ratPlusXGaussianRatPoly :=
  fun h ↦ not_isIdfMonoid_ratPlusXGaussianRatPoly h.toIsIdfMonoid

/-- There exists a nontrivial idf-monoid (witnessed by $\mathbb{N}$). -/
lemma exists_isIdfMonoid : ∃ (M₀ : Type) (_ : CommMonoidWithZero M₀) (_ : Nontrivial M₀),
    IsIdfMonoid M₀ := ⟨ℕ, inferInstance, inferInstance, inferInstance⟩

/-- There exists a nontrivial non-idf-monoid (witnessed by $\mathbb{Q} + X\mathbb{Q}(i)[X]$). -/
lemma exists_not_isIdfMonoid : ∃ (M₀ : Type) (_ : CommMonoidWithZero M₀) (_ : Nontrivial M₀),
    ¬ IsIdfMonoid M₀ :=
  ⟨ratPlusXGaussianRatPoly, inferInstance, inferInstance, not_isIdfMonoid_ratPlusXGaussianRatPoly⟩

/-- There exists a nontrivial FFM with zero (witnessed by $\mathbb{N}$). -/
lemma exists_isFiniteFactorizationMonoid : ∃ (M₀ : Type) (_ : CommMonoidWithZero M₀)
    (_ : Nontrivial M₀), IsFiniteFactorizationMonoid M₀ :=
  ⟨ℕ, inferInstance, inferInstance, inferInstance⟩

/-- There exists a nontrivial non-FFM (witnessed by $\mathbb{Q} + X\mathbb{Q}(i)[X]$). -/
lemma exists_not_isFiniteFactorizationMonoid : ∃ (M₀ : Type) (_ : CommMonoidWithZero M₀)
    (_ : Nontrivial M₀), ¬ IsFiniteFactorizationMonoid M₀ :=
  ⟨ratPlusXGaussianRatPoly, inferInstance, inferInstance,
    not_isFiniteFactorizationMonoid_ratPlusXGaussianRatPoly⟩

/-- There exists an FFD that is not a UFD (witnessed by $\mathbb{Z} + X\mathbb{Z}[i][X]$). -/
lemma exists_isFiniteFactorizationMonoid_and_not_uniqueFactorizationMonoid :
    ∃ (D : Type) (_ : CommRing D) (_ : IsDomain D),
      IsFiniteFactorizationMonoid D ∧ ¬ UniqueFactorizationMonoid D :=
  ⟨intPlusXGaussianIntPoly, inferInstance, isDomain_intPlusXGaussianIntPoly,
    instIsFiniteFactorizationMonoidIntPlusXGaussianIntPoly,
    not_uniqueFactorizationMonoid_intPlusXGaussianIntPoly⟩

/-- There exists a BFD that is not an FFD (witnessed by $\mathbb{Q} + X\mathbb{Q}(i)[X]$). -/
lemma exists_isBoundedFactorizationMonoid_and_not_isFiniteFactorizationMonoid :
    ∃ (D : Type) (_ : CommRing D) (_ : IsDomain D),
      IsBoundedFactorizationMonoid D ∧ ¬ IsFiniteFactorizationMonoid D :=
  ⟨ratPlusXGaussianRatPoly, inferInstance, instIsDomainRatPlusXGaussianRatPoly,
    instIsBoundedFactorizationMonoidRatPlusXGaussianRatPoly,
    not_isFiniteFactorizationMonoid_ratPlusXGaussianRatPoly⟩

end FiniteFactorization

end Witnesses

end PaperLib
