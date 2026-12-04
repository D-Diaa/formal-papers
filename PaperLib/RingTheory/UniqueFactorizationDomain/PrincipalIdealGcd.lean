module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.RingTheory.Ideal.Span

import PaperLib.Algebra.Divisibility.PreSchreier
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Principal Ideal Characterizations of GCD and ACCP Domains and Square-Free Core Uniqueness

This module develops ideal-theoretic and divisibility foundations connecting GCD monoids,
well-founded strict divisibility (ACCP), square-times-squarefree factorizations, Boolean minterm
refinements of finite square-free families, and uniqueness of square parts and square-free cores:

1. **Principal-ideal intersection characterization of GCD semirings and domains (Cohn)**:
   $(a) \cap (b) = (\mathrm{lcm}(a, b))$ in any commutative semiring with a `GCDMonoid` structure,
   the 5-way equivalence uniting `IsGCDMonoid`, `Nonempty (NormalizedGCDMonoid R)`, principality
   of pairwise intersections of principal ideals, principality of $(a) \cap (b)$, and existence of
   least common multiples, plus the induced `DecompositionMonoid` constructor.
2. **Principal-ideal ACCP characterization of `WfDvdMonoid`**:
   $(x) \subsetneq (y) \iff y \mid_{\mathrm{strict}} x$ in any cancellative commutative semiring,
   and the 4-way equivalence uniting `WfDvdMonoid R`, well-foundedness of reverse inclusion on
   principal ideals, absence of strictly ascending sequences of principal ideals, and absence of
   strictly ascending sequences of singleton-generated ideals.
3. **Square-times-squarefree decomposition in `WfDvdMonoid`**:
   strict divisibility of both the square root and the cofactor in a non-unit square factorization
   of a nonzero element, and existence of $a = b^2 c$ with $c$ square-free (and $b$ a non-unit
   when $a$ is not square-free) in any `[CommMonoidWithZero M] [WfDvdMonoid M]`.
4. **Boolean minterm refinement of finite square-free families in GCD monoids**:
   every finite family $(s_i)_{i \in I}$ of square-free elements in an `[IsGCDMonoid M]` refines
   to a pairwise relatively prime family $(t_J)_{\emptyset \neq J \subseteq I}$ of square-free
   elements such that $s_i \sim \prod_{i \in J \subseteq I} t_J$ for all $i \in I$.
5. **Square-part and square-free core uniqueness in GCD monoids**:
   from $b^2 c = d^2 e$ with $c, e$ square-free in `[CommMonoidWithZero M] [IsGCDMonoid M]`, $b$
   and $d$ are unconditionally associated, and $c$ and $e$ are associated whenever $b \neq 0$.
6. **Concrete non-vacuity and sharpness witnesses**:
   sharpness of $b \neq 0$ over $\mathbb{Z}$ via $0^2 \cdot 2 = 0^2 \cdot 3$, non-Bézout
   principal-ideal intersection $(2) \cap (X) = (2 X)$ with $(2, X)$ non-principal over
   $\mathbb{Z}[X]$, and concrete square-free core uniqueness and minterm refinement witnesses over
   $\mathbb{Z}[X]$.

## Main declarations

- `PaperLib.Ideal.span_singleton_inf_span_singleton_eq_span_lcm`,
  `PaperLib.isGCDMonoid_iff_isPrincipal_inf`,
  `PaperLib.isGCDMonoid_iff_span_singleton_inf_isPrincipal`,
  `PaperLib.isGCDMonoid_principalIdeal_tfae`,
  `PaperLib.DecompositionMonoid.of_isPrincipal_inf`: Cohn's principal-ideal intersection
  characterization of GCD semirings and domains.
- `PaperLib.Ideal.span_singleton_lt_span_singleton_iff`,
  `PaperLib.wfDvdMonoid_iff_wellFoundedOn_isPrincipal`,
  `PaperLib.wfDvdMonoid_iff_not_exists_strictMono_isPrincipal`,
  `PaperLib.wfDvdMonoid_iff_not_exists_strictMono_span_singleton`,
  `PaperLib.wfDvdMonoid_principalIdeal_tfae`: principal-ideal ACCP characterizations of
  `WfDvdMonoid`.
- `PaperLib.dvdNotUnit_left_of_sq_mul_ne_zero`, `PaperLib.dvdNotUnit_right_of_sq_mul_ne_zero`,
  `PaperLib.WfDvdMonoid.exists_sq_mul_squarefree`,
  `PaperLib.WfDvdMonoid.exists_sq_mul_squarefree_of_not_squarefree`: square-times-squarefree
  decomposition under well-founded strict divisibility.
- `PaperLib.IsGCDMonoid.exists_squarefree_minterm_family`: Boolean minterm refinement of finite
  square-free families in GCD monoids.
- `PaperLib.IsGCDMonoid.associated_left_of_sq_mul_eq_sq_mul`,
  `PaperLib.IsGCDMonoid.associated_right_of_sq_mul_eq_sq_mul`,
  `PaperLib.IsGCDMonoid.eq_zero_or_associated_of_sq_mul_eq_sq_mul`: square-part and square-free
  core uniqueness in GCD monoids.
- `PaperLib.Int.squarefree_two`, `PaperLib.Int.squarefree_three`,
  `PaperLib.Int.not_associated_two_three`, `PaperLib.Int.exists_sq_mul_eq_sq_mul_not_associated`,
  `PaperLib.Polynomial.span_C_two_inf_span_X_int`,
  `PaperLib.Polynomial.not_isPrincipal_span_C_two_X_int`,
  `PaperLib.Polynomial.associated_C_two_X_neg_C_two_X_of_sq_mul`,
  `PaperLib.Polynomial.exists_squarefree_minterm_pair_int`: concrete sharpness and non-Bézout
  witnesses.
-/

public section

namespace PaperLib

section PrincipalIdealGcd

/-- In a commutative semiring $R$ equipped with a `GCDMonoid` structure, the intersection of the
principal ideals $(a)$ and $(b)$ equals the principal ideal $(\mathrm{lcm}(a, b))$. -/
theorem Ideal.span_singleton_inf_span_singleton_eq_span_lcm {R : Type*} [CommSemiring R]
    [GCDMonoid R] (a b : R) :
    Ideal.span ({a} : Set R) ⊓ Ideal.span ({b} : Set R) = Ideal.span ({lcm a b} : Set R) := by
  ext x
  simp only [Ideal.mem_inf, Ideal.mem_span_singleton, lcm_dvd_iff]

variable {R : Type*} [CommSemiring R] [IsCancelMulZero R]

/-- **Cohn's criterion**: a cancellative commutative semiring $R$ (in particular, any commutative
ring without nonzero zero divisors) admits a GCD monoid structure if and only if the intersection
$I \cap J$ of any two principal ideals $I, J$ of $R$ is principal. -/
theorem isGCDMonoid_iff_isPrincipal_inf :
    IsGCDMonoid R ↔ ∀ I J : Ideal R, I.IsPrincipal → J.IsPrincipal → (I ⊓ J).IsPrincipal := by
  constructor
  · rintro ⟨_⟩ I J ⟨a, rfl⟩ ⟨b, rfl⟩
    refine ⟨⟨lcm a b, ?_⟩⟩
    exact Ideal.span_singleton_inf_span_singleton_eq_span_lcm a b
  · intro h
    refine isGCDMonoid_iff_exists_lcm.mpr ⟨‹IsCancelMulZero R›, fun a b ↦ ?_⟩
    have hinf : (Ideal.span ({a} : Set R) ⊓ Ideal.span ({b} : Set R)).IsPrincipal :=
      h _ _ ⟨⟨a, rfl⟩⟩ ⟨⟨b, rfl⟩⟩
    rcases hinf with ⟨c, hc⟩
    refine ⟨c, fun d ↦ ?_⟩
    have hmem : d ∈ Ideal.span ({a} : Set R) ⊓ Ideal.span ({b} : Set R) ↔
        d ∈ Ideal.span ({c} : Set R) := by
      rw [hc]
    simpa only [Ideal.mem_inf, Ideal.mem_span_singleton] using hmem

/-- A cancellative commutative semiring $R$ admits a GCD monoid structure if and only if the
intersection $(a) \cap (b)$ of any two singleton-generated ideals is principal. -/
theorem isGCDMonoid_iff_span_singleton_inf_isPrincipal :
    IsGCDMonoid R ↔
      ∀ a b : R, (Ideal.span ({a} : Set R) ⊓ Ideal.span ({b} : Set R)).IsPrincipal := by
  rw [isGCDMonoid_iff_isPrincipal_inf]
  refine ⟨fun h a b ↦ h _ _ ⟨⟨a, rfl⟩⟩ ⟨⟨b, rfl⟩⟩, fun h I J hI hJ ↦ ?_⟩
  rcases hI with ⟨a, rfl⟩
  rcases hJ with ⟨b, rfl⟩
  exact h a b

/-- In a cancellative commutative semiring $R$, the following five characterizations of being a
GCD monoid are equivalent: (1) `IsGCDMonoid R`, (2) `Nonempty (NormalizedGCDMonoid R)`,
(3) the intersection of any two principal ideals is principal, (4) $(a) \cap (b)$ is principal for
all $a, b \in R$, and (5) every pair of elements admits a least common multiple. -/
theorem isGCDMonoid_principalIdeal_tfae :
    List.TFAE [IsGCDMonoid R,
      Nonempty (NormalizedGCDMonoid R),
      ∀ I J : Ideal R, I.IsPrincipal → J.IsPrincipal → (I ⊓ J).IsPrincipal,
      ∀ a b : R, (Ideal.span ({a} : Set R) ⊓ Ideal.span ({b} : Set R)).IsPrincipal,
      ∀ a b : R, ∃ c : R, ∀ d : R, a ∣ d ∧ b ∣ d ↔ c ∣ d] := by
  refine List.tfae_of_forall (b := IsGCDMonoid R) fun p hp ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact Iff.rfl
  · exact nonempty_normalizedGCDMonoid_iff_isGCDMonoid
  · exact isGCDMonoid_iff_isPrincipal_inf.symm
  · exact isGCDMonoid_iff_span_singleton_inf_isPrincipal.symm
  · exact (isGCDMonoid_iff_exists_lcm.trans (and_iff_right ‹IsCancelMulZero R›)).symm

/-- If the intersection of any two principal ideals in a cancellative commutative semiring $R$ is
principal, then $R$ is a pre-Schreier (decomposition) monoid. -/
theorem DecompositionMonoid.of_isPrincipal_inf
    (h : ∀ I J : Ideal R, I.IsPrincipal → J.IsPrincipal → (I ⊓ J).IsPrincipal) :
    DecompositionMonoid R := by
  have : IsGCDMonoid R := isGCDMonoid_iff_isPrincipal_inf.mpr h
  infer_instance

end PrincipalIdealGcd

section PrincipalIdealAccp

variable {R : Type*} [CommSemiring R] [IsCancelMulZero R]

/-- In a cancellative commutative semiring $R$ (including degenerate zero rings), the principal
ideal inclusion $(x) \subsetneq (y)$ holds if and only if $y$ strictly divides $x$
(`DvdNotUnit y x`). -/
theorem Ideal.span_singleton_lt_span_singleton_iff {x y : R} :
    Ideal.span ({x} : Set R) < Ideal.span ({y} : Set R) ↔ DvdNotUnit y x := by
  rw [lt_iff_le_not_ge, Ideal.span_singleton_le_span_singleton,
    Ideal.span_singleton_le_span_singleton, dvd_and_not_dvd_iff]

/-- A cancellative commutative semiring $R$ satisfies well-foundedness of strict divisibility
(`WfDvdMonoid R`) if and only if reverse inclusion is well-founded on its set of principal ideals
(the ascending chain condition on principal ideals). -/
theorem wfDvdMonoid_iff_wellFoundedOn_isPrincipal :
    WfDvdMonoid R ↔ {I : Ideal R | I.IsPrincipal}.WellFoundedOn (· > ·) := by
  have hset : {I : Ideal R | I.IsPrincipal} =
      ((fun a : R ↦ Ideal.span ({a} : Set R)) '' Set.univ) := by
    ext I
    simp [Submodule.isPrincipal_iff, eq_comm]
  rw [hset, Set.wellFoundedOn_image, Set.wellFoundedOn_univ]
  have hrel : Function.onFun (fun I J : Ideal R ↦ I > J) (fun a : R ↦ Ideal.span ({a} : Set R)) =
      DvdNotUnit := by
    ext a b
    exact Ideal.span_singleton_lt_span_singleton_iff
  rw [hrel]

/-- A cancellative commutative semiring $R$ satisfies `WfDvdMonoid R` if and only if there is no
strictly ascending sequence $I_0 \subsetneq I_1 \subsetneq \cdots$ of principal ideals of $R$. -/
theorem wfDvdMonoid_iff_not_exists_strictMono_isPrincipal :
    WfDvdMonoid R ↔ ¬ ∃ f : ℕ → Ideal R, StrictMono f ∧ ∀ n, (f n).IsPrincipal := by
  rw [wfDvdMonoid_iff_wellFoundedOn_isPrincipal, Set.wellFoundedOn_iff_no_descending_seq]
  constructor
  · rintro h ⟨f, hf, hprin⟩
    exact h ⟨⟨f, hf.injective⟩, hf.lt_iff_lt⟩ hprin
  · intro h g hg
    exact h ⟨g, fun _ _ hab ↦ g.map_rel_iff.mpr hab, hg⟩

/-- A cancellative commutative semiring $R$ satisfies `WfDvdMonoid R` if and only if there is no
sequence $(a_n)_{n \in \mathbb{N}}$ in $R$ with strictly ascending principal ideals
$(a_0) \subsetneq (a_1) \subsetneq \cdots$. -/
theorem wfDvdMonoid_iff_not_exists_strictMono_span_singleton :
    WfDvdMonoid R ↔ ¬ ∃ a : ℕ → R, StrictMono (fun n ↦ Ideal.span ({a n} : Set R)) := by
  rw [wfDvdMonoid_iff_not_exists_strictMono_isPrincipal]
  refine not_congr ⟨fun ⟨f, hf, hprin⟩ ↦ ?_, fun ⟨a, ha⟩ ↦ ⟨_, ha, fun n ↦ ⟨⟨a n, rfl⟩⟩⟩⟩
  choose a ha using fun n ↦ (Submodule.isPrincipal_iff _).mp (hprin n)
  refine ⟨a, ?_⟩
  simpa only [funext fun n ↦ (ha n).symm] using hf

/-- In a cancellative commutative semiring $R$, the following four conditions are equivalent:
(1) `WfDvdMonoid R`, (2) reverse inclusion is well-founded on principal ideals, (3) there is no
strictly ascending sequence of principal ideals, and (4) there is no sequence $(a_n)$ with
$(a_0) \subsetneq (a_1) \subsetneq \cdots$. -/
theorem wfDvdMonoid_principalIdeal_tfae :
    List.TFAE [WfDvdMonoid R,
      {I : Ideal R | I.IsPrincipal}.WellFoundedOn (· > ·),
      ¬ ∃ f : ℕ → Ideal R, StrictMono f ∧ ∀ n, (f n).IsPrincipal,
      ¬ ∃ a : ℕ → R, StrictMono (fun n ↦ Ideal.span ({a n} : Set R))] := by
  refine List.tfae_of_forall (b := WfDvdMonoid R) fun p hp ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact Iff.rfl
  · exact wfDvdMonoid_iff_wellFoundedOn_isPrincipal.symm
  · exact wfDvdMonoid_iff_not_exists_strictMono_isPrincipal.symm
  · exact wfDvdMonoid_iff_not_exists_strictMono_span_singleton.symm

end PrincipalIdealAccp

section SquareTimesSquarefree

/-- In a commutative monoid with zero $M$, if $a = b^2 c$ with $a \neq 0$ and $b$ not a unit, then
$b$ strictly divides $a$ (`DvdNotUnit b a`). -/
theorem dvdNotUnit_left_of_sq_mul_ne_zero {M : Type*} [CommMonoidWithZero M] {a b c : M}
    (ha : a ≠ 0) (hb : ¬ IsUnit b) (h : a = b ^ 2 * c) : DvdNotUnit b a := by
  have hb0 : b ≠ 0 := fun h0 ↦ ha (by rw [h, h0, zero_pow two_ne_zero, zero_mul])
  refine ⟨hb0, b * c, fun hu ↦ hb (isUnit_of_mul_isUnit_left hu), ?_⟩
  rw [h, sq, mul_assoc]

/-- In a commutative monoid with zero $M$, if $a = b^2 c$ with $a \neq 0$ and $b$ not a unit, then
the cofactor $c$ strictly divides $a$ (`DvdNotUnit c a`). -/
theorem dvdNotUnit_right_of_sq_mul_ne_zero {M : Type*} [CommMonoidWithZero M] {a b c : M}
    (ha : a ≠ 0) (hb : ¬ IsUnit b) (h : a = b ^ 2 * c) : DvdNotUnit c a := by
  have hc0 : c ≠ 0 := fun h0 ↦ ha (by rw [h, h0, mul_zero])
  refine ⟨hc0, b ^ 2, fun hu ↦ hb (isUnit_of_mul_isUnit_left (sq b ▸ hu)), ?_⟩
  rw [h, mul_comm]

/-- In any commutative monoid with zero $M$ satisfying well-foundedness of strict divisibility
(`WfDvdMonoid M`), every element $a \in M$ factors as $a = b^2 c$ with $c$ square-free. -/
theorem WfDvdMonoid.exists_sq_mul_squarefree {M : Type*} [CommMonoidWithZero M] [WfDvdMonoid M]
    (a : M) : ∃ b c : M, Squarefree c ∧ a = b ^ 2 * c := by
  refine wellFounded_dvdNotUnit.induction
    (C := fun x ↦ ∃ b c : M, Squarefree c ∧ x = b ^ 2 * c) a fun x ih ↦ ?_
  by_cases hsq : Squarefree x
  · exact ⟨1, x, hsq, by simp⟩
  · rcases eq_or_ne x 0 with rfl | hx0
    · exact ⟨0, 1, squarefree_one, by simp⟩
    · obtain ⟨b₁, c₁, hb₁, hxc₁⟩ := not_squarefree_iff_exists_sq_mul.mp hsq
      have hlt : DvdNotUnit c₁ x := dvdNotUnit_right_of_sq_mul_ne_zero hx0 hb₁ hxc₁
      obtain ⟨b₂, c, hc, hc₁eq⟩ := ih c₁ hlt
      refine ⟨b₁ * b₂, c, hc, ?_⟩
      rw [hxc₁, hc₁eq, mul_pow, mul_assoc]

/-- In any commutative monoid with zero $M$ satisfying `WfDvdMonoid M`, every non-square-free
element $a \in M$ factors as $a = b^2 c$ where $b$ is not a unit and $c$ is square-free. -/
theorem WfDvdMonoid.exists_sq_mul_squarefree_of_not_squarefree {M : Type*} [CommMonoidWithZero M]
    [WfDvdMonoid M] {a : M} (ha : ¬ Squarefree a) :
    ∃ b c : M, ¬ IsUnit b ∧ Squarefree c ∧ a = b ^ 2 * c := by
  obtain ⟨b₁, c₁, hb₁, haeq⟩ := not_squarefree_iff_exists_sq_mul.mp ha
  obtain ⟨b₂, c, hc, hc₁eq⟩ := WfDvdMonoid.exists_sq_mul_squarefree c₁
  refine ⟨b₁ * b₂, c, fun hu ↦ hb₁ (isUnit_of_mul_isUnit_left hu), hc, ?_⟩
  rw [haeq, hc₁eq, mul_pow, mul_assoc]

end SquareTimesSquarefree

section SquarefreeMinterms

private theorem finset_prod_dvd_of_pairwise_isRelPrime {M κ : Type*} [CommMonoid M]
    [DecompositionMonoid M] {S : Finset κ} {f : κ → M} {y : M}
    (hpw : (S : Set κ).Pairwise (Function.onFun IsRelPrime f)) (hdvd : ∀ x ∈ S, f x ∣ y) :
    (∏ x ∈ S, f x) ∣ y := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert x S hx ih =>
    rw [Finset.prod_insert hx]
    rw [Finset.coe_insert, Set.pairwise_insert] at hpw
    have hrel : IsRelPrime (f x) (∏ z ∈ S, f z) :=
      IsRelPrime.prod_right fun z hz ↦ (hpw.2 z hz fun hzx ↦ hx (hzx ▸ hz)).1
    exact hrel.mul_dvd (hdvd x (Finset.mem_insert_self x S))
      (ih hpw.1 fun z hz ↦ hdvd z (Finset.mem_insert_of_mem hz))

private theorem finset_prod_powerset_filter_mem_insert_self {M ι : Type*} [CommMonoid M]
    [DecidableEq ι] {I : Finset ι} {a : ι} (ha : a ∉ I) (f : Finset ι → M) :
    (∏ K ∈ (insert a I).powerset.filter (a ∈ ·), f K) =
      f {a} * ∏ J ∈ I.powerset.filter Finset.Nonempty, f (insert a J) := by
  have hmem : ({a} : Finset ι) ∈ (insert a I).powerset.filter (a ∈ ·) := by
    simp [Finset.singleton_subset_iff]
  rw [← Finset.mul_prod_erase _ f hmem]
  congr 1
  refine Finset.prod_bij' (fun K _ ↦ K.erase a) (fun J _ ↦ insert a J) ?_ ?_ ?_ ?_ ?_
  · intro K hK
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_powerset] at hK ⊢
    refine ⟨fun x hx ↦ ?_, ?_⟩
    · have hxK := Finset.mem_of_mem_erase hx
      have hxa := Finset.ne_of_mem_erase hx
      exact (Finset.mem_insert.mp (hK.2.1 hxK)).resolve_left hxa
    · by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      apply hK.1
      ext x
      simp only [Finset.mem_singleton]
      refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ hK.2.2⟩
      by_contra hxa
      have : x ∈ K.erase a := Finset.mem_erase.mpr ⟨hxa, hx⟩
      rw [hne] at this
      exact Finset.notMem_empty x this
  · intro J hJ
    simp only [Finset.mem_filter, Finset.mem_powerset] at hJ
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_powerset]
    refine ⟨?_, Finset.insert_subset_insert a hJ.1, Finset.mem_insert_self a J⟩
    obtain ⟨b, hb⟩ := hJ.2
    intro hsing
    have hba : b = a := by
      have : b ∈ ({a} : Finset ι) := hsing ▸ Finset.mem_insert_of_mem hb
      exact Finset.mem_singleton.mp this
    exact ha (hba ▸ hJ.1 hb)
  · intro K hK
    simp only [Finset.mem_erase, Finset.mem_filter] at hK
    exact Finset.insert_erase hK.2.2
  · intro J hJ
    simp only [Finset.mem_filter, Finset.mem_powerset] at hJ
    exact Finset.erase_insert fun h ↦ ha (hJ.1 h)
  · intro K hK
    simp only [Finset.mem_erase, Finset.mem_filter] at hK
    rw [Finset.insert_erase hK.2.2]

private theorem finset_prod_powerset_filter_mem_insert_of_ne {M ι : Type*} [CommMonoid M]
    [DecidableEq ι] {I : Finset ι} {a i : ι} (ha : a ∉ I) (hi : i ∈ I) (f : Finset ι → M) :
    (∏ K ∈ (insert a I).powerset.filter (i ∈ ·), f K) =
      (∏ J ∈ I.powerset.filter (i ∈ ·), f (insert a J)) *
        (∏ J ∈ I.powerset.filter (i ∈ ·), f J) := by
  have hia : i ≠ a := fun h ↦ ha (h ▸ hi)
  rw [← Finset.prod_filter_mul_prod_filter_not ((insert a I).powerset.filter (i ∈ ·)) (a ∈ ·) f]
  congr 1
  · refine Finset.prod_bij' (fun K _ ↦ K.erase a) (fun J _ ↦ insert a J) ?_ ?_ ?_ ?_ ?_
    · intro K hK
      simp only [Finset.mem_filter, Finset.mem_powerset] at hK ⊢
      refine ⟨fun x hx ↦ ?_, Finset.mem_erase.mpr ⟨hia, hK.1.2⟩⟩
      exact (Finset.mem_insert.mp (hK.1.1 (Finset.mem_of_mem_erase hx))).resolve_left
        (Finset.ne_of_mem_erase hx)
    · intro J hJ
      simp only [Finset.mem_filter, Finset.mem_powerset] at hJ ⊢
      exact ⟨⟨Finset.insert_subset_insert a hJ.1, Finset.mem_insert_of_mem hJ.2⟩,
        Finset.mem_insert_self a J⟩
    · intro K hK
      simp only [Finset.mem_filter] at hK
      exact Finset.insert_erase hK.2
    · intro J hJ
      simp only [Finset.mem_filter, Finset.mem_powerset] at hJ
      exact Finset.erase_insert fun h ↦ ha (hJ.1 h)
    · intro K hK
      simp only [Finset.mem_filter] at hK
      rw [Finset.insert_erase hK.2]
  · refine Finset.prod_congr ?_ fun _ _ ↦ rfl
    ext K
    simp only [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨fun ⟨⟨hsub, hiK⟩, haK⟩ ↦ ⟨fun x hx ↦ ?_, hiK⟩,
      fun ⟨hsub, hiK⟩ ↦ ⟨⟨hsub.trans (Finset.subset_insert a I), hiK⟩, fun h ↦ ha (hsub h)⟩⟩
    exact (Finset.mem_insert.mp (hsub hx)).resolve_left fun hxa ↦ haK (hxa ▸ hx)

/-- **Boolean minterm refinement of finite square-free families in GCD monoids**: given a finite
family $(s_i)_{i \in I}$ of square-free elements in a commutative monoid with zero $M$ admitting a
GCD monoid structure, there exists a family $(t_J)$ indexed by nonempty subsets $J \subseteq I$
such that each $t_J$ is square-free, distinct nonempty subsets have relatively prime $t_J$, and
each $s_i$ is associated to the product $\prod_{i \in J \subseteq I} t_J$. -/
theorem IsGCDMonoid.exists_squarefree_minterm_family {M ι : Type*} [CommMonoidWithZero M]
    [IsGCDMonoid M] [DecidableEq ι] (I : Finset ι) {s : ι → M}
    (hs : ∀ i ∈ I, Squarefree (s i)) :
    ∃ t : Finset ι → M,
      (∀ J ∈ I.powerset.filter Finset.Nonempty, Squarefree (t J)) ∧
      ((I.powerset.filter Finset.Nonempty : Set (Finset ι)).Pairwise
        (Function.onFun IsRelPrime t)) ∧
      (∀ i ∈ I, Associated (s i) (∏ J ∈ I.powerset.filter (i ∈ ·), t J)) := by
  obtain ⟨_⟩ := ‹IsGCDMonoid M›
  induction I using Finset.induction_on with
  | empty =>
    refine ⟨fun _ ↦ 1, ?_, ?_, ?_⟩
    · intro J hJ
      simp only [Finset.mem_filter, Finset.powerset_empty, Finset.mem_singleton] at hJ
      exact (hJ.2.ne_empty hJ.1).elim
    · intro J hJ
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.powerset_empty,
        Finset.mem_singleton] at hJ
      exact (hJ.2.ne_empty hJ.1).elim
    · intro i hi; simp at hi
  | insert a I ha ih =>
    have hs_a : Squarefree (s a) := hs a (Finset.mem_insert_self a I)
    have hs_I : ∀ i ∈ I, Squarefree (s i) := fun i hi ↦ hs i (Finset.mem_insert_of_mem hi)
    obtain ⟨t, ht_sq, ht_pw, ht_assoc⟩ := ih hs_I
    let g : Finset ι → M := fun J ↦ gcd (t J) (s a)
    choose q v hq_eq hv_eq hqv_unit using fun J ↦ extract_gcd (t J) (s a)
    have hq_dvd : ∀ J, q J ∣ t J := fun J ↦ ⟨g J, (hq_eq J).trans (mul_comm _ _)⟩
    have hq_sq : ∀ J ∈ I.powerset.filter Finset.Nonempty, Squarefree (q J) := fun J hJ ↦
      (hq_eq J ▸ ht_sq J hJ).of_mul_right
    have hg_sq : ∀ J ∈ I.powerset.filter Finset.Nonempty, Squarefree (g J) := fun J hJ ↦
      (hq_eq J ▸ ht_sq J hJ).of_mul_left
    have hgq_rel : ∀ J ∈ I.powerset.filter Finset.Nonempty, IsRelPrime (g J) (q J) := fun J hJ ↦
      IsRelPrime.of_squarefree_mul (hq_eq J ▸ ht_sq J hJ)
    have hq_sa : ∀ J ∈ I.powerset.filter Finset.Nonempty, IsRelPrime (q J) (s a) := fun J hJ ↦ by
      rw [hv_eq J]
      exact (hgq_rel J hJ).symm.mul_right (gcd_isUnit_iff_isRelPrime.mp (hqv_unit J))
    have hg_pw : ((I.powerset.filter Finset.Nonempty : Set (Finset ι)).Pairwise
        (Function.onFun IsRelPrime g)) := fun J₁ hJ₁ J₂ hJ₂ hne ↦
      ((ht_pw hJ₁ hJ₂ hne).of_dvd_left (gcd_dvd_left (t J₁) (s a))).of_dvd_right
        (gcd_dvd_left (t J₂) (s a))
    let P : M := ∏ J ∈ I.powerset.filter Finset.Nonempty, g J
    have hP_dvd : P ∣ s a :=
      finset_prod_dvd_of_pairwise_isRelPrime hg_pw fun J _ ↦ gcd_dvd_right (t J) (s a)
    obtain ⟨r, hr_eq⟩ := hP_dvd
    have hr_sq : Squarefree r := (hr_eq ▸ hs_a).of_mul_right
    have hPr_rel : IsRelPrime P r := IsRelPrime.of_squarefree_mul (hr_eq ▸ hs_a)
    have hgr_rel : ∀ J ∈ I.powerset.filter Finset.Nonempty, IsRelPrime (g J) r := fun J hJ ↦
      hPr_rel.of_dvd_left (Finset.dvd_prod_of_mem g hJ)
    have hqr_rel : ∀ J ∈ I.powerset.filter Finset.Nonempty, IsRelPrime (q J) r := fun J hJ ↦
      (hq_sa J hJ).of_dvd_right (hr_eq ▸ dvd_mul_left r P)
    have herase_mem : ∀ {K : Finset ι}, K ∈ (insert a I).powerset.filter Finset.Nonempty →
        K ≠ {a} → a ∈ K → K.erase a ∈ I.powerset.filter Finset.Nonempty := by
      intro K hK hKsing haK
      simp only [Finset.mem_filter, Finset.mem_powerset] at hK ⊢
      refine ⟨fun x hx ↦ (Finset.mem_insert.mp (hK.1 (Finset.mem_of_mem_erase hx))).resolve_left
        (Finset.ne_of_mem_erase hx), ?_⟩
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      apply hKsing
      ext x
      simp only [Finset.mem_singleton]
      refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ haK⟩
      by_contra hxa
      have : x ∈ K.erase a := Finset.mem_erase.mpr ⟨hxa, hx⟩
      rw [hne] at this
      exact Finset.notMem_empty x this
    have hnotmem_mem : ∀ {K : Finset ι}, K ∈ (insert a I).powerset.filter Finset.Nonempty →
        a ∉ K → K ∈ I.powerset.filter Finset.Nonempty := by
      intro K hK haK
      simp only [Finset.mem_filter, Finset.mem_powerset] at hK ⊢
      exact ⟨fun x hx ↦ (Finset.mem_insert.mp (hK.1 hx)).resolve_left fun hxa ↦ haK (hxa ▸ hx),
        hK.2⟩
    let t' : Finset ι → M := fun K ↦
      if K = {a} then r else if a ∈ K then g (K.erase a) else q K
    refine ⟨t', ?_, ?_, ?_⟩
    · intro K hK
      dsimp only [t']
      split_ifs with h1 h2
      · exact hr_sq
      · exact hg_sq _ (herase_mem hK h1 h2)
      · exact hq_sq _ (hnotmem_mem hK h2)
    · intro K₁ hK₁ K₂ hK₂ hne
      change IsRelPrime (t' K₁) (t' K₂)
      dsimp only [t']
      by_cases h1 : K₁ = {a}
      · rw [ite_eq_left h1]
        by_cases h2 : K₂ = {a}
        · exact (hne (h1.trans h2.symm)).elim
        · rw [ite_eq_right h2]
          by_cases h2a : a ∈ K₂
          · rw [ite_eq_left h2a]
            exact (hgr_rel _ (herase_mem hK₂ h2 h2a)).symm
          · rw [ite_eq_right h2a]
            exact (hqr_rel _ (hnotmem_mem hK₂ h2a)).symm
      · rw [ite_eq_right h1]
        by_cases h1a : a ∈ K₁
        · rw [ite_eq_left h1a]
          have h1m := herase_mem hK₁ h1 h1a
          by_cases h2 : K₂ = {a}
          · rw [ite_eq_left h2]
            exact hgr_rel _ h1m
          · rw [ite_eq_right h2]
            by_cases h2a : a ∈ K₂
            · rw [ite_eq_left h2a]
              have hne' : K₁.erase a ≠ K₂.erase a := fun heq ↦ hne <| by
                rw [← Finset.insert_erase h1a, heq, Finset.insert_erase h2a]
              exact hg_pw h1m (herase_mem hK₂ h2 h2a) hne'
            · rw [ite_eq_right h2a]
              have h2m := hnotmem_mem hK₂ h2a
              by_cases heq : K₁.erase a = K₂
              · rw [heq]; exact hgq_rel K₂ h2m
              · exact ((ht_pw h1m h2m heq).of_dvd_left (gcd_dvd_left _ _)).of_dvd_right
                  (hq_dvd K₂)
        · rw [ite_eq_right h1a]
          have h1m := hnotmem_mem hK₁ h1a
          by_cases h2 : K₂ = {a}
          · rw [ite_eq_left h2]
            exact hqr_rel _ h1m
          · rw [ite_eq_right h2]
            by_cases h2a : a ∈ K₂
            · rw [ite_eq_left h2a]
              have h2m := herase_mem hK₂ h2 h2a
              by_cases heq : K₁ = K₂.erase a
              · rw [heq]; exact (hgq_rel _ h2m).symm
              · exact ((ht_pw h1m h2m heq).of_dvd_left (hq_dvd K₁)).of_dvd_right
                  (gcd_dvd_left _ _)
            · rw [ite_eq_right h2a]
              exact ((ht_pw h1m (hnotmem_mem hK₂ h2a) hne).of_dvd_left (hq_dvd K₁)).of_dvd_right
                (hq_dvd K₂)
    · intro i hi
      rcases Finset.mem_insert.mp hi with hia | hiI
      · subst hia
        rw [finset_prod_powerset_filter_mem_insert_self ha t']
        have ht'a : t' {i} = r := ite_eq_left rfl
        have hprod : (∏ J ∈ I.powerset.filter Finset.Nonempty, t' (insert i J)) = P := by
          refine Finset.prod_congr rfl fun J hJ ↦ ?_
          simp only [Finset.mem_filter, Finset.mem_powerset] at hJ
          have hiJ : i ∉ J := fun h ↦ ha (hJ.1 h)
          have hne_sing : insert i J ≠ {i} := by
            obtain ⟨b, hb⟩ := hJ.2
            intro hsing
            have hbi : b = i := Finset.mem_singleton.mp (hsing ▸ Finset.mem_insert_of_mem hb)
            exact hiJ (hbi ▸ hb)
          simp only [t', ite_eq_right hne_sing, Finset.mem_insert_self, ite_true,
            Finset.erase_insert hiJ]
        rw [ht'a, hprod, mul_comm, ← hr_eq]
      · rw [finset_prod_powerset_filter_mem_insert_of_ne ha hiI t']
        have hia : i ≠ a := fun h ↦ ha (h ▸ hiI)
        have h1 : (∏ J ∈ I.powerset.filter (i ∈ ·), t' (insert a J)) =
            ∏ J ∈ I.powerset.filter (i ∈ ·), g J := by
          refine Finset.prod_congr rfl fun J hJ ↦ ?_
          simp only [Finset.mem_filter, Finset.mem_powerset] at hJ
          have haJ : a ∉ J := fun h ↦ ha (hJ.1 h)
          have hne_sing : insert a J ≠ {a} := fun hsing ↦
            hia (Finset.mem_singleton.mp (hsing ▸ Finset.mem_insert_of_mem hJ.2))
          simp only [t', ite_eq_right hne_sing, Finset.mem_insert_self, ite_true,
            Finset.erase_insert haJ]
        have h2 : (∏ J ∈ I.powerset.filter (i ∈ ·), t' J) =
            ∏ J ∈ I.powerset.filter (i ∈ ·), q J := by
          refine Finset.prod_congr rfl fun J hJ ↦ ?_
          simp only [Finset.mem_filter, Finset.mem_powerset] at hJ
          have haJ : a ∉ J := fun h ↦ ha (hJ.1 h)
          have hne_sing : J ≠ {a} := fun hsing ↦ haJ (hsing ▸ Finset.mem_singleton_self a)
          simp only [t', ite_eq_right hne_sing, ite_eq_right haJ]
        rw [h1, h2, ← Finset.prod_mul_distrib]
        have hcomb : (∏ J ∈ I.powerset.filter (i ∈ ·), g J * q J) =
            ∏ J ∈ I.powerset.filter (i ∈ ·), t J :=
          Finset.prod_congr rfl fun J _ ↦ (hq_eq J).symm
        rw [hcomb]
        exact ht_assoc i hiI

end SquarefreeMinterms

section SquarefreeCoreUniqueness

variable {M : Type*} [CommMonoidWithZero M] [IsGCDMonoid M]

private theorem sq_mul_eq_sq_mul_associated_aux {b d c e : M} (hb : b ≠ 0)
    (hc : Squarefree c) (he : Squarefree e) (h : b ^ 2 * c = d ^ 2 * e) :
    Associated b d ∧ Associated c e := by
  obtain ⟨_⟩ := ‹IsGCDMonoid M›
  obtain ⟨b', d', hb_eq, hd_eq, hg_unit⟩ := extract_gcd b d
  have hg0 : gcd b d ≠ 0 := gcd_ne_zero_of_left hb
  have h' : b' ^ 2 * c = d' ^ 2 * e := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hg0)
    calc
      gcd b d ^ 2 * (b' ^ 2 * c) = (gcd b d * b') ^ 2 * c := by rw [mul_pow, mul_assoc]
      _ = b ^ 2 * c := by rw [← hb_eq]
      _ = d ^ 2 * e := h
      _ = (gcd b d * d') ^ 2 * e := by rw [← hd_eq]
      _ = gcd b d ^ 2 * (d' ^ 2 * e) := by rw [mul_pow, mul_assoc]
  have hrel : IsRelPrime b' d' := gcd_isUnit_iff_isRelPrime.mp hg_unit
  have hb'_dvd : b' ^ 2 ∣ e := hrel.pow.dvd_of_mul_eq_mul_left h'
  have hd'_dvd : d' ^ 2 ∣ c := hrel.symm.pow.dvd_of_mul_eq_mul_left h'.symm
  have hb'_unit : IsUnit b' := he b' (sq b' ▸ hb'_dvd)
  have hd'_unit : IsUnit d' := hc d' (sq d' ▸ hd'_dvd)
  refine ⟨?_, ?_⟩
  · have hbd : Associated (gcd b d * b') (gcd b d * d') :=
      (associated_mul_unit_right (gcd b d) b' hb'_unit).symm.trans
        (associated_mul_unit_right (gcd b d) d' hd'_unit)
    rwa [← hb_eq, ← hd_eq] at hbd
  · have h1 : Associated c (b' ^ 2 * c) := (associated_unit_mul_left c _ (hb'_unit.pow 2)).symm
    have h2 : Associated (d' ^ 2 * e) e := associated_unit_mul_left e _ (hd'_unit.pow 2)
    exact (h1.trans (Associated.of_eq h')).trans h2

/-- **Uniqueness of the square part in GCD monoids**: if $b^2 c = d^2 e$ with $c$ and $e$
square-free in a commutative monoid with zero $M$ admitting a GCD monoid structure, then $b$ and
$d$ are unconditionally associated (including when $b = 0$ or $M$ is degenerate). -/
theorem IsGCDMonoid.associated_left_of_sq_mul_eq_sq_mul {b d c e : M}
    (hc : Squarefree c) (he : Squarefree e) (h : b ^ 2 * c = d ^ 2 * e) : Associated b d := by
  have := IsGCDMonoid.isCancelMulZero (α := M)
  rcases subsingleton_or_nontrivial M with _ | _
  · exact Associated.of_eq (Subsingleton.elim b d)
  · rcases eq_or_ne b 0 with rfl | hb
    · rw [zero_pow two_ne_zero, zero_mul] at h
      have hd2 : d ^ 2 = 0 := (mul_eq_zero.mp h.symm).resolve_right he.ne_zero
      have hd : d = 0 := mul_self_eq_zero.mp (sq d ▸ hd2)
      rw [hd]
    · exact (sq_mul_eq_sq_mul_associated_aux hb hc he h).1

/-- **Uniqueness of the square-free core in GCD monoids**: if $b^2 c = d^2 e$ with $b \neq 0$ and
$c, e$ square-free in a commutative monoid with zero $M$ admitting a GCD monoid structure, then $c$
and $e$ are associated. -/
theorem IsGCDMonoid.associated_right_of_sq_mul_eq_sq_mul {b d c e : M}
    (hb : b ≠ 0) (hc : Squarefree c) (he : Squarefree e) (h : b ^ 2 * c = d ^ 2 * e) :
    Associated c e :=
  (sq_mul_eq_sq_mul_associated_aux hb hc he h).2

/-- **Combined dichotomy for square-times-squarefree factorizations in GCD monoids**: if
$b^2 c = d^2 e$ with $c$ and $e$ square-free in a commutative monoid with zero $M$ admitting a GCD
monoid structure, then either $b = 0$ and $d = 0$, or else $b$ is associated to $d$ and $c$ is
associated to $e$. -/
theorem IsGCDMonoid.eq_zero_or_associated_of_sq_mul_eq_sq_mul {b d c e : M}
    (hc : Squarefree c) (he : Squarefree e) (h : b ^ 2 * c = d ^ 2 * e) :
    (b = 0 ∧ d = 0) ∨ (Associated b d ∧ Associated c e) := by
  have := IsGCDMonoid.isCancelMulZero (α := M)
  rcases subsingleton_or_nontrivial M with _ | _
  · exact Or.inl ⟨Subsingleton.elim b 0, Subsingleton.elim d 0⟩
  · rcases eq_or_ne b 0 with rfl | hb
    · rw [zero_pow two_ne_zero, zero_mul] at h
      have hd : d = 0 :=
        mul_self_eq_zero.mp (sq d ▸ (mul_eq_zero.mp h.symm).resolve_right he.ne_zero)
      exact Or.inl ⟨rfl, hd⟩
    · exact Or.inr (sq_mul_eq_sq_mul_associated_aux hb hc he h)

end SquarefreeCoreUniqueness

section ConcreteWitnesses

/-- The integer $2 \in \mathbb{Z}$ is square-free. -/
theorem Int.squarefree_two : Squarefree (2 : ℤ) :=
  (Nat.prime_iff_prime_int.mp Nat.prime_two).squarefree

/-- The integer $3 \in \mathbb{Z}$ is square-free. -/
theorem Int.squarefree_three : Squarefree (3 : ℤ) :=
  (Nat.prime_iff_prime_int.mp Nat.prime_three).squarefree

/-- The integers $2$ and $3$ are not associated in $\mathbb{Z}$. -/
theorem Int.not_associated_two_three : ¬ Associated (2 : ℤ) 3 := by
  rintro ⟨u, hu⟩
  rcases Int.isUnit_iff.mp u.isUnit with h | h <;> rw [h] at hu <;> omega

/-- Sharpness witness for `IsGCDMonoid.associated_right_of_sq_mul_eq_sq_mul`: without the
hypothesis $b \neq 0$, the identity $0^2 \cdot 2 = 0^2 \cdot 3$ in $\mathbb{Z}$ equates products
with non-associated square-free cores $2$ and $3$. -/
theorem Int.exists_sq_mul_eq_sq_mul_not_associated :
    ∃ b d c e : ℤ, Squarefree c ∧ Squarefree e ∧ b ^ 2 * c = d ^ 2 * e ∧ ¬ Associated c e :=
  ⟨0, 0, 2, 3, Int.squarefree_two, Int.squarefree_three, by norm_num, Int.not_associated_two_three⟩

/-- In the non-Bézout GCD domain $\mathbb{Z}[X]$, the intersection of the principal ideals $(2)$
and $(X)$ is the principal ideal $(2 X)$. -/
theorem Polynomial.span_C_two_inf_span_X_int :
    Ideal.span ({Polynomial.C (2 : ℤ)} : Set (Polynomial ℤ)) ⊓
      Ideal.span ({(Polynomial.X : Polynomial ℤ)} : Set (Polynomial ℤ)) =
      Ideal.span ({Polynomial.C (2 : ℤ) * Polynomial.X} : Set (Polynomial ℤ)) := by
  ext p
  simp only [Ideal.mem_inf, Ideal.mem_span_singleton]
  exact ⟨fun ⟨h2, hX⟩ ↦ Polynomial.isRelPrime_C_two_X_int.mul_dvd h2 hX,
    fun h ↦ ⟨(dvd_mul_right _ _).trans h, (dvd_mul_left _ _).trans h⟩⟩

/-- In the GCD domain $\mathbb{Z}[X]$, the ideal $(2, X)$ is not principal, showing that
Cohn's principal-ideal intersection criterion strictly separates GCD domains from Bézout domains
and PIDs. -/
theorem Polynomial.not_isPrincipal_span_C_two_X_int :
    ¬ (Ideal.span ({Polynomial.C (2 : ℤ), Polynomial.X} : Set (Polynomial ℤ))).IsPrincipal := by
  rintro ⟨g, hg⟩
  change Ideal.span ({Polynomial.C (2 : ℤ), Polynomial.X} : Set (Polynomial ℤ)) =
    Ideal.span ({g} : Set (Polynomial ℤ)) at hg
  have h2 : g ∣ Polynomial.C (2 : ℤ) := by
    have : Polynomial.C (2 : ℤ) ∈ Ideal.span ({g} : Set (Polynomial ℤ)) :=
      hg ▸ Ideal.subset_span (Set.mem_insert _ _)
    exact Ideal.mem_span_singleton.mp this
  have hX : g ∣ (Polynomial.X : Polynomial ℤ) := by
    have : (Polynomial.X : Polynomial ℤ) ∈ Ideal.span ({g} : Set (Polynomial ℤ)) :=
      hg ▸ Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    exact Ideal.mem_span_singleton.mp this
  have hgu : IsUnit g := Polynomial.isRelPrime_C_two_X_int h2 hX
  have h1 : (1 : Polynomial ℤ) ∈
      Ideal.span ({Polynomial.C (2 : ℤ), Polynomial.X} : Set (Polynomial ℤ)) := by
    rw [hg, Ideal.mem_span_singleton]
    exact hgu.dvd
  rw [Ideal.mem_span_pair] at h1
  obtain ⟨a, b, hab⟩ := h1
  exact Polynomial.not_isCoprime_C_two_X_int ⟨a, b, by simpa only [smul_eq_mul] using hab⟩

/-- Concrete non-PID square-free uniqueness realization in $\mathbb{Z}[X]$: from
$(2 X)^2 \cdot (2 X) = (-2 X)^2 \cdot (2 X)$ with $2 X$ square-free, the square parts $2 X$ and
$-2 X$ are associated (though distinct). -/
theorem Polynomial.associated_C_two_X_neg_C_two_X_of_sq_mul :
    Associated (Polynomial.C (2 : ℤ) * Polynomial.X) (-(Polynomial.C (2 : ℤ) * Polynomial.X)) ∧
      Polynomial.C (2 : ℤ) * Polynomial.X ≠ -(Polynomial.C (2 : ℤ) * Polynomial.X) := by
  refine ⟨IsGCDMonoid.associated_left_of_sq_mul_eq_sq_mul
    Polynomial.squarefree_C_two_mul_X_int Polynomial.squarefree_C_two_mul_X_int (by ring), ?_⟩
  intro h
  have hc1 := congr_arg (fun p : Polynomial ℤ ↦ p.coeff 1) h
  simp only [Polynomial.coeff_neg, Polynomial.coeff_C_mul, Polynomial.coeff_X_one] at hc1
  omega

/-- Concrete non-PID minterm refinement witness over $\mathbb{Z}[X]$: the two-element square-free
family $(2 X, X)$ in $\mathbb{Z}[X]$ admits a Boolean minterm refinement into pairwise relatively
prime square-free factors. -/
theorem Polynomial.exists_squarefree_minterm_pair_int :
    ∃ t : Finset (Fin 2) → Polynomial ℤ,
      (∀ J ∈ (Finset.univ : Finset (Fin 2)).powerset.filter Finset.Nonempty, Squarefree (t J)) ∧
      (((Finset.univ : Finset (Fin 2)).powerset.filter Finset.Nonempty :
          Set (Finset (Fin 2))).Pairwise
        (Function.onFun IsRelPrime t)) ∧
      (∀ i ∈ (Finset.univ : Finset (Fin 2)),
        Associated (if i = 0 then Polynomial.C (2 : ℤ) * Polynomial.X else Polynomial.X)
          (∏ J ∈ (Finset.univ : Finset (Fin 2)).powerset.filter (i ∈ ·), t J)) := by
  refine IsGCDMonoid.exists_squarefree_minterm_family (Finset.univ : Finset (Fin 2))
    (s := fun i ↦ if i = 0 then Polynomial.C (2 : ℤ) * Polynomial.X else Polynomial.X) ?_
  intro i _
  fin_cases i
  · simpa using Polynomial.squarefree_C_two_mul_X_int
  · simpa using Polynomial.prime_X.squarefree

end ConcreteWitnesses

end PaperLib

end
