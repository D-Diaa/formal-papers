module

public import PaperLib.RingTheory.Ideal.ZZeroIdeal
public import PaperLib.Topology.ContinuousMap.IntermediateRing
public import PaperLib.Topology.ContinuousMap.SupportIdeal
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.ContinuousMap.Lattice
public import Mathlib.Topology.InductiveDimension.Classes

/-!
# Ordered-Field Continuous Functions, Complete $F$-Regularity, and Intermediate Rings

This module develops foundational theory for rings $C(X, F)$ of continuous functions valued in a
totally ordered field $F$ equipped with its order topology:

1. **Non-reduced Kist theorem and reduced von Neumann regularity**: generalizes Kist's
   characterization of minimal prime ideals (`a ∈ P ↔ ∃ b ∉ P, IsNilpotent (a * b)`) to arbitrary
   commutative rings (`Ideal.mem_minimalPrime_iff_exists_notMem_isNilpotent_mul`) and proves that
   a reduced commutative ring is von Neumann regular if and only if every ideal is a
   $z^\circ$-ideal (`Ring.isVonNeumannRegular_iff_forall_isZZeroIdeal`).
2. **Zero sets, bounded subrings, and complete $F$-regularity**: defines `ContinuousMap.fZeroSet`,
   `TopologicalSpace.fZeroSets`, `ContinuousMap.boundedSubringOf` ($B(X, F)$), and
   `TopologicalSpace.IsCompletelyFRegular` (Hausdorff separation of points from closed sets by
   functions in $B(X, F)$), proves equivalence with `T35Space X` for $F = \mathbb{R}$ and with
   `T2Space X ∧ ZeroDimensionalSpace X` when $F$ is not Dedekind-complete, and constructs bounded
   bump functions (`ContinuousMap.exists_mem_boundedSubringOf_eq_one_compl_subset`).
3. **Ordered intermediate rings, $z^\circ$-ideals, zero divisors, and non-regularity**: defines
   `ContinuousMap.IsOrderedIntermediateRing` ($B(X, F) \le A \le C(X, F)$), proves absolute
   convexity (`IsOrderedIntermediateRing.mem_of_forall_abs_le`), induced lattice-ordered ring
   structure, support ideals `ContinuousMap.orderedSupportIdeal` and
   `ContinuousMap.orderedIntermediateSupportIdeal` ($C_{\mathcal{P}}(X, F) \cap A(X, F)$), fixed
   maximal ideals `ContinuousMap.fixedMaximalIdealOf`, the zero-divisor and annihilator
   characterizations on completely $F$-regular spaces, the characterization and extension of
   $z^\circ$-ideals via `ClosedSetIdeal`, and the theorem that no proper intermediate ring
   $A \subsetneq C(X, F)$ is von Neumann regular.

## Main declarations

- `Ideal.mem_minimalPrime_iff_exists_notMem_isNilpotent_mul`,
  `Ideal.mem_minimalPrimes_iff_forall_mem_exists_isNilpotent_mul`,
  `Ring.isVonNeumannRegular_iff_forall_isZZeroIdeal`
- `ContinuousMap.fZeroSet`, `TopologicalSpace.fZeroSets`, `ContinuousMap.boundedSubringOf`,
  `TopologicalSpace.IsCompletelyFRegular`,
  `TopologicalSpace.isCompletelyFRegular_real_iff_t35Space`,
  `TopologicalSpace.IsCompletelyFRegular.of_zeroDimensionalSpace`,
  `TopologicalSpace.isCompletelyFRegular_iff_zeroDimensionalSpace_of_not_dedekindComplete`,
  `ContinuousMap.exists_mem_boundedSubringOf_eq_one_compl_subset`
- `ContinuousMap.IsOrderedIntermediateRing`,
  `ContinuousMap.IsOrderedIntermediateRing.mem_of_forall_abs_le`,
  `ContinuousMap.orderedSupportIdeal`, `ContinuousMap.orderedIntermediateSupportIdeal`,
  `ContinuousMap.IsFixedIdealOf`, `ContinuousMap.fixedMaximalIdealOf`,
  `ContinuousMap.IsOrderedIntermediateRing.mem_zeroDivisors_iff`,
  `ContinuousMap.IsOrderedIntermediateRing.annihilator_subset_iff`,
  `ContinuousMap.IsOrderedIntermediateRing.mem_minimalPrimeInter_iff`,
  `ContinuousMap.IsOrderedIntermediateRing.exists_closedSetIdeal_eq_of_isZZeroIdeal`,
  `ContinuousMap.IsOrderedIntermediateRing.exists_isZZeroIdeal_le_of_subset_zeroDivisors`,
  `ContinuousMap.IsOrderedIntermediateRing.not_isVonNeumannRegular_of_ne_top`
-/

@[expose] public section

open Filter Set Topology

/-! ### 1. Non-reduced Kist theorem and reduced von Neumann regularity -/

section RingAlgebra

namespace Ideal

variable {R : Type*} [CommRing R]

/-- **Kist's theorem** for arbitrary commutative rings: an element `a` belongs to a minimal prime
ideal `𝔭` of `R` if and only if there exists `b ∉ 𝔭` such that `a * b` is nilpotent in `R`. -/
theorem mem_minimalPrime_iff_exists_notMem_isNilpotent_mul {𝔭 : Ideal R}
    (h𝔭 : 𝔭 ∈ minimalPrimes R) {a : R} :
    a ∈ 𝔭 ↔ ∃ b ∉ 𝔭, IsNilpotent (a * b) := by
  refine ⟨fun ha ↦ ?_, fun ⟨b, hb, hab⟩ ↦ ?_⟩
  · have h1 : (1 : R) ∉ 𝔭 := 𝔭.ne_top_iff_one.mp h𝔭.isPrime.ne_top
    let S : Submonoid R :=
      { carrier := {x : R | ∃ s ∉ 𝔭, ∃ n : ℕ, x = s * a ^ n}
        one_mem' := ⟨1, h1, 0, by simp⟩
        mul_mem' := fun ⟨s₁, hs₁, n₁, hx₁⟩ ⟨s₂, hs₂, n₂, hx₂⟩ ↦
          ⟨s₁ * s₂, fun hmul ↦ (h𝔭.isPrime.mem_or_mem hmul).elim hs₁ hs₂, n₁ + n₂, by
            rw [hx₁, hx₂]; ring⟩ }
    have hzero : (0 : R) ∈ S := by
      by_contra h0
      have hdisj : Disjoint ((⊥ : Ideal R) : Set R) S :=
        Set.disjoint_left.mpr fun x hx hxS ↦ h0 (Ideal.mem_bot.mp hx ▸ hxS)
      obtain ⟨𝔮, h𝔮_prime, _, h𝔮S⟩ := Ideal.exists_le_prime_disjoint (⊥ : Ideal R) S hdisj
      have h𝔮𝔭 : 𝔮 ≤ 𝔭 := fun x hx𝔮 ↦ by
        by_contra hx𝔭
        exact Set.disjoint_left.mp h𝔮S hx𝔮 ⟨x, hx𝔭, 0, by simp⟩
      exact Set.disjoint_left.mp h𝔮S (h𝔭.2 ⟨h𝔮_prime, bot_le⟩ h𝔮𝔭 ha) ⟨1, h1, 1, by simp⟩
    obtain ⟨s, hs, n, hsn⟩ := hzero
    cases n with
    | zero =>
      simp only [pow_zero, mul_one] at hsn
      exact False.elim (hs (hsn ▸ 𝔭.zero_mem))
    | succ k =>
      refine ⟨s, hs, k + 1, ?_⟩
      calc (a * s) ^ (k + 1) = s ^ k * (s * a ^ (k + 1)) := by ring
        _ = 0 := by rw [← hsn, mul_zero]
  · obtain ⟨n, hn⟩ := hab
    have hpow : (a * b) ^ n ∈ 𝔭 := hn ▸ 𝔭.zero_mem
    exact (h𝔭.isPrime.mem_or_mem (h𝔭.isPrime.mem_of_pow_mem n hpow)).resolve_right hb

/-- A prime ideal `𝔭` of a commutative ring `R` is a minimal prime ideal if and only if for
every `a ∈ 𝔭` there exists `b ∉ 𝔭` such that `a * b` is nilpotent in `R`. -/
theorem mem_minimalPrimes_iff_forall_mem_exists_isNilpotent_mul {𝔭 : Ideal R} (h𝔭 : 𝔭.IsPrime) :
    𝔭 ∈ minimalPrimes R ↔ ∀ a ∈ 𝔭, ∃ b ∉ 𝔭, IsNilpotent (a * b) := by
  refine ⟨fun hmin _ ha ↦ (mem_minimalPrime_iff_exists_notMem_isNilpotent_mul hmin).mp ha,
    fun h ↦ ⟨⟨h𝔭, bot_le⟩, fun 𝔮 ⟨h𝔮, _⟩ h𝔮𝔭 a ha ↦ ?_⟩⟩
  obtain ⟨b, hb, n, hn⟩ := h a ha
  have hpow : (a * b) ^ n ∈ 𝔮 := hn ▸ 𝔮.zero_mem
  exact (h𝔮.mem_or_mem (h𝔮.mem_of_pow_mem n hpow)).resolve_right fun hb𝔮 ↦ hb (h𝔮𝔭 hb𝔮)

end Ideal

namespace Ring

/-- In a reduced commutative ring `R`, `R` is von Neumann regular if and only if every ideal of
`R` is a $z^\circ$-ideal. -/
theorem isVonNeumannRegular_iff_forall_isZZeroIdeal (R : Type*) [CommRing R] [IsReduced R] :
    IsVonNeumannRegular R ↔ ∀ I : Ideal R, I.IsZZeroIdeal := by
  refine ⟨fun hvnr I ↦ ?_, fun hz ↦ ⟨fun a ↦ ?_⟩⟩
  · rw [Ideal.isZZeroIdeal_iff_annihilator_le]
    intro a b haI hann
    obtain ⟨x, hx⟩ := hvnr.exists_mul_self a
    have hmul : (1 - a * x) * a = 0 := by linear_combination -hx
    have hmul_b : (1 - a * x) * b = 0 := hann (1 - a * x) hmul
    have hb : b = x * b * a := by linear_combination hmul_b
    rw [hb]
    exact I.mul_mem_left (x * b) haI
  · have ha_mem : a ∈ Ideal.span {a ^ 2} := by
      refine Ideal.isZZeroIdeal_iff_annihilator_le.mp (hz (Ideal.span {a ^ 2}))
        (Ideal.subset_span (Set.mem_singleton (a ^ 2))) fun r hra ↦ ?_
      have hsq : (r * a) ^ 2 = 0 := by
        calc (r * a) ^ 2 = r * (r * a ^ 2) := by ring
          _ = 0 := by rw [hra, mul_zero]
      exact eq_zero_of_pow_eq_zero hsq
    obtain ⟨x, hx⟩ := Ideal.mem_span_singleton.mp ha_mem
    exact ⟨x, by linear_combination -hx⟩

/-- In a reduced commutative ring `R`, `R` is von Neumann regular if and only if every proper ideal
of `R` is a $z^\circ$-ideal. -/
theorem isVonNeumannRegular_iff_forall_ne_top_isZZeroIdeal (R : Type*) [CommRing R] [IsReduced R] :
    IsVonNeumannRegular R ↔ ∀ I : Ideal R, I ≠ ⊤ → I.IsZZeroIdeal := by
  rw [isVonNeumannRegular_iff_forall_isZZeroIdeal]
  refine ⟨fun h I _ ↦ h I, fun h I ↦ ?_⟩
  by_cases htop : I = ⊤
  · subst htop; exact Ideal.IsZZeroIdeal.top
  · exact h I htop

end Ring

end RingAlgebra

/-! ### 2. Zero sets, bounded subrings, and complete $F$-regularity -/

section BasicZeroSets

variable {X F : Type*} [TopologicalSpace X] [TopologicalSpace F] [Zero F]

namespace ContinuousMap

/-- The zero set $Z(f) := f^{-1}(\{0\})$ of a continuous map $f \in C(X, F)$. -/
def fZeroSet (f : C(X, F)) : Set X := f ⁻¹' {0}

/-- Explicit preimage unfolding of `ContinuousMap.fZeroSet`. -/
lemma fZeroSet_def (f : C(X, F)) : f.fZeroSet = f ⁻¹' {0} := rfl

/-- Membership characterization for `ContinuousMap.fZeroSet`. -/
@[simp, grind =]
theorem mem_fZeroSet_iff {f : C(X, F)} {x : X} : x ∈ f.fZeroSet ↔ f x = 0 := Iff.rfl

/-- The zero set of the zero function is `Set.univ`. -/
@[simp]
theorem fZeroSet_zero : (0 : C(X, F)).fZeroSet = Set.univ := by ext x; simp

/-- The zero set of the constant function `1` is `∅`. -/
@[simp]
theorem fZeroSet_one [One F] [NeZero (1 : F)] : (1 : C(X, F)).fZeroSet = ∅ := by
  ext x; simp

/-- Every zero set $Z(f)$ of $f \in C(X, F)$ is closed in $X$ whenever `F` is $T_1$. -/
theorem isClosed_fZeroSet [T1Space F] (f : C(X, F)) : IsClosed f.fZeroSet :=
  isClosed_singleton.preimage f.continuous

end ContinuousMap

namespace TopologicalSpace

variable (X F) in
/-- The family $\mathcal{Z}_F(X) := \{Z(f) \mid f \in C(X, F)\}$ of all $F$-zero sets in $X$. -/
def fZeroSets : Set (Set X) := Set.range (ContinuousMap.fZeroSet (X := X) (F := F))

variable (X F) in
/-- Explicit range unfolding of `TopologicalSpace.fZeroSets`. -/
lemma fZeroSets_def : fZeroSets X F = Set.range (ContinuousMap.fZeroSet (X := X) (F := F)) := rfl

/-- Membership characterization for `TopologicalSpace.fZeroSets`. -/
@[grind =]
theorem mem_fZeroSets_iff {Z : Set X} : Z ∈ fZeroSets X F ↔ ∃ f : C(X, F), f.fZeroSet = Z :=
  Iff.rfl

/-- Every member of $\mathcal{Z}_F(X)$ is closed in $X$ whenever `F` is $T_1$. -/
theorem isClosed_of_mem_fZeroSets [T1Space F] {Z : Set X} (hZ : Z ∈ fZeroSets X F) :
    IsClosed Z := by
  rcases hZ with ⟨f, rfl⟩; exact f.isClosed_fZeroSet

/-- `Set.univ` belongs to $\mathcal{Z}_F(X)$. -/
theorem univ_mem_fZeroSets : (Set.univ : Set X) ∈ fZeroSets X F :=
  ⟨0, ContinuousMap.fZeroSet_zero⟩

/-- `∅` belongs to $\mathcal{Z}_F(X)$ when $1 \neq 0$ in `F`. -/
theorem empty_mem_fZeroSets [One F] [NeZero (1 : F)] : (∅ : Set X) ∈ fZeroSets X F :=
  ⟨1, ContinuousMap.fZeroSet_one⟩

end TopologicalSpace

end BasicZeroSets

section OrderedFieldBasic

variable {X F : Type*} [TopologicalSpace X]
  [Field F] [LinearOrder F] [IsStrictOrderedRing F] [TopologicalSpace F] [OrderTopology F]

namespace ContinuousMap

/-- The zero set of a product $f \cdot g$ in $C(X, F)$ is $Z(f) \cup Z(g)$. -/
@[simp, grind =]
theorem fZeroSet_mul (f g : C(X, F)) : (f * g).fZeroSet = f.fZeroSet ∪ g.fZeroSet := by
  ext x; simp [mul_eq_zero]

/-- The zero set of $f^2 + g^2$ in $C(X, F)$ is the intersection $Z(f) \cap Z(g)$. -/
@[simp, grind =]
theorem fZeroSet_sq_add_sq (f g : C(X, F)) :
    (f ^ 2 + g ^ 2).fZeroSet = f.fZeroSet ∩ g.fZeroSet := by
  ext x
  simp only [mem_fZeroSet_iff, add_apply, pow_apply, Set.mem_inter_iff]
  refine ⟨fun h ↦ ?_, fun ⟨hf, hg⟩ ↦ by simp [hf, hg]⟩
  have h1 : (f x) ^ 2 ≤ 0 := by linarith [sq_nonneg (g x)]
  have h2 : (g x) ^ 2 ≤ 0 := by linarith [sq_nonneg (f x)]
  exact ⟨sq_eq_zero_iff.mp (le_antisymm h1 (sq_nonneg _)),
    sq_eq_zero_iff.mp (le_antisymm h2 (sq_nonneg _))⟩

end ContinuousMap

namespace TopologicalSpace

/-- $\mathcal{Z}_F(X)$ is closed under binary intersections. -/
theorem inter_mem_fZeroSets {Z₁ Z₂ : Set X} (hZ₁ : Z₁ ∈ fZeroSets X F)
    (hZ₂ : Z₂ ∈ fZeroSets X F) : Z₁ ∩ Z₂ ∈ fZeroSets X F := by
  rcases hZ₁ with ⟨f, rfl⟩; rcases hZ₂ with ⟨g, rfl⟩
  exact ⟨f ^ 2 + g ^ 2, ContinuousMap.fZeroSet_sq_add_sq f g⟩

/-- $\mathcal{Z}_F(X)$ is closed under binary unions. -/
theorem union_mem_fZeroSets {Z₁ Z₂ : Set X} (hZ₁ : Z₁ ∈ fZeroSets X F)
    (hZ₂ : Z₂ ∈ fZeroSets X F) : Z₁ ∪ Z₂ ∈ fZeroSets X F := by
  rcases hZ₁ with ⟨f, rfl⟩; rcases hZ₂ with ⟨g, rfl⟩
  exact ⟨f * g, ContinuousMap.fZeroSet_mul f g⟩

end TopologicalSpace

namespace ContinuousMap

variable (X F) in
/-- The bounded subring $B(X, F) \le C(X, F)$ of continuous functions bounded in absolute value by
some positive element of $F$. -/
def boundedSubringOf : Subring C(X, F) where
  carrier := {f : C(X, F) | ∃ lam : F, 0 < lam ∧ ∀ x : X, |f x| ≤ lam}
  one_mem' := ⟨1, zero_lt_one, fun _ ↦ by simp⟩
  mul_mem' := by
    rintro f g ⟨lf, hlf, hCf⟩ ⟨lg, hlg, hCg⟩
    refine ⟨lf * lg, mul_pos hlf hlg, fun x ↦ ?_⟩
    rw [ContinuousMap.mul_apply, abs_mul]
    exact mul_le_mul (hCf x) (hCg x) (abs_nonneg _) hlf.le
  zero_mem' := ⟨1, zero_lt_one, fun _ ↦ by simp [zero_le_one]⟩
  add_mem' := by
    rintro f g ⟨lf, hlf, hCf⟩ ⟨lg, hlg, hCg⟩
    exact ⟨lf + lg, add_pos hlf hlg,
      fun x ↦ (abs_add_le (f x) (g x)).trans (add_le_add (hCf x) (hCg x))⟩
  neg_mem' := by
    rintro f ⟨lam, hlam, hC⟩
    exact ⟨lam, hlam, fun x ↦ by simpa [abs_neg] using hC x⟩

variable (X F) in
/-- Explicit carrier unfolding of `ContinuousMap.boundedSubringOf`. -/
lemma boundedSubringOf_def :
    (boundedSubringOf X F : Set C(X, F)) =
      {f : C(X, F) | ∃ lam : F, 0 < lam ∧ ∀ x : X, |f x| ≤ lam} :=
  rfl

/-- Membership characterization for `ContinuousMap.boundedSubringOf`. -/
@[simp, grind =]
theorem mem_boundedSubringOf_iff {f : C(X, F)} :
    f ∈ boundedSubringOf X F ↔ ∃ lam : F, 0 < lam ∧ ∀ x : X, |f x| ≤ lam :=
  Iff.rfl

/-- Every constant $F$-valued function belongs to `ContinuousMap.boundedSubringOf X F`. -/
theorem const_mem_boundedSubringOf (c : F) :
    ContinuousMap.const X c ∈ boundedSubringOf X F :=
  ⟨|c| + 1, add_pos_of_nonneg_of_pos (abs_nonneg c) zero_lt_one, fun _ ↦ by simp⟩

/-- For any $f \in C(X, F)$, the continuous function $(1 + |f|)^{-1}$ belongs to $B(X, F)$. -/
theorem inv_one_add_abs_mem_boundedSubringOf (f : C(X, F)) :
    (⟨fun x ↦ (1 + |f x|)⁻¹,
      (continuous_const.add f.continuous.abs).inv₀
        fun x ↦ (add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg (f x))).ne'⟩ : C(X, F)) ∈
      boundedSubringOf X F := by
  refine mem_boundedSubringOf_iff.mpr ⟨1, zero_lt_one, fun x ↦ ?_⟩
  have h1 : 1 ≤ 1 + |f x| := le_add_of_nonneg_right (abs_nonneg (f x))
  have hpos : 0 < 1 + |f x| := zero_lt_one.trans_le h1
  rw [ContinuousMap.coe_mk, abs_of_pos (inv_pos.mpr hpos)]
  exact inv_le_one_of_one_le₀ h1

end ContinuousMap

namespace TopologicalSpace

variable (X F) in
/-- A topological space $X$ is *completely $F$-regular* if it is Hausdorff and for every point
$x \in X$ and closed set $K \subseteq X$ with $x \notin K$, there exists $f \in B(X, F)$ such that
$f(x) = 0$ and $f(y) = 1$ for all $y \in K$. -/
class IsCompletelyFRegular : Prop extends T2Space X where
  /-- Points can be separated from closed sets by bounded continuous $F$-valued maps. -/
  completely_f_regular :
    ∀ (x : X) (K : Set X), IsClosed K → x ∉ K →
      ∃ f ∈ ContinuousMap.boundedSubringOf X F, f x = 0 ∧ ∀ y ∈ K, f y = 1

/-- Equivalence characterization of `TopologicalSpace.IsCompletelyFRegular`. -/
@[grind =]
theorem isCompletelyFRegular_iff :
    IsCompletelyFRegular X F ↔
      T2Space X ∧ ∀ (x : X) (K : Set X), IsClosed K → x ∉ K →
        ∃ f ∈ ContinuousMap.boundedSubringOf X F, f x = 0 ∧ ∀ y ∈ K, f y = 1 :=
  ⟨fun h ↦ ⟨h.toT2Space, h.completely_f_regular⟩, fun ⟨_, h⟩ ↦ ⟨h⟩⟩

/-- For $F = \mathbb{R}$, complete $F$-regularity is equivalent to being Tychonoff (`T35Space`). -/
theorem isCompletelyFRegular_real_iff_t35Space :
    IsCompletelyFRegular X ℝ ↔ T35Space X := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have : T2Space X := h.toT2Space
    have : CompletelyRegularSpace X := ⟨fun x K hK hxK ↦ by
      obtain ⟨f, _, hfx, hfK⟩ := h.completely_f_regular x K hK hxK
      refine ⟨fun y ↦ ⟨max 0 (min 1 (f y)), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩,
        Continuous.subtype_mk (continuous_const.max (continuous_const.min f.continuous)) _, ?_,
        fun y hy ↦ ?_⟩
      · ext; simp [hfx, zero_le_one]
      · ext; simp [hfK y hy, zero_le_one]⟩
    exact ⟨⟩
  · refine ⟨fun x K hK hxK ↦ ?_⟩
    obtain ⟨g, hgc, hgx, hgK⟩ := CompletelyRegularSpace.completely_regular x K hK hxK
    refine ⟨⟨fun y ↦ (g y : ℝ), continuous_subtype_val.comp hgc⟩,
      ⟨1, zero_lt_one, fun y ↦ by
        rw [ContinuousMap.coe_mk, abs_of_nonneg (g y).2.1]
        exact (g y).2.2⟩,
      congrArg Subtype.val hgx, fun y hy ↦ congrArg Subtype.val (hgK hy)⟩

/-- Every zero-dimensional Hausdorff space is completely $F$-regular for any ordered field $F$. -/
theorem IsCompletelyFRegular.of_zeroDimensionalSpace [T2Space X] [ZeroDimensionalSpace X] :
    IsCompletelyFRegular X F where
  completely_f_regular := by
    classical
    intro x K hK hxK
    obtain ⟨U, ⟨hUcl, hxU⟩, hUK⟩ :=
      (nhds_basis_isClopen x).mem_iff.mp (hK.isOpen_compl.mem_nhds hxK)
    have hcont : Continuous (fun y : X ↦ if y ∈ U then (0 : F) else 1) := by
      refine continuous_of_cover_nhds (s := fun b : Bool ↦ if b then U else Uᶜ)
        (fun y ↦ if hy : y ∈ U then ⟨true, hUcl.isOpen.mem_nhds hy⟩
          else ⟨false, hUcl.isClosed.isOpen_compl.mem_nhds hy⟩) ?_
      rintro (_ | _)
      · exact (continuousOn_const (c := (1 : F))).congr fun y hy ↦
          ite_eq_right_iff.mpr fun h ↦ False.elim (hy h)
      · exact (continuousOn_const (c := (0 : F))).congr fun y hy ↦
          ite_eq_left_iff.mpr fun h ↦ False.elim (h hy)
    refine ⟨⟨_, hcont⟩, ⟨1, zero_lt_one, fun y ↦ by
        dsimp only [ContinuousMap.coe_mk]
        split_ifs <;> simp [zero_le_one]⟩,
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h hxU)),
      fun y hyK ↦ ite_eq_right_iff.mpr (fun hyU ↦ False.elim (hUK hyU hyK))⟩

/-- If $F$ is not Dedekind-complete, then complete $F$-regularity of $X$ is equivalent to $X$
being Hausdorff and zero-dimensional. -/
theorem isCompletelyFRegular_iff_zeroDimensionalSpace_of_not_dedekindComplete
    (hnot : ¬ ∀ S : Set F, S.Nonempty → BddAbove S → ∃ a : F, IsLUB S a) :
    IsCompletelyFRegular X F ↔ T2Space X ∧ ZeroDimensionalSpace X := by
  refine ⟨fun h ↦ ⟨h.toT2Space, ?_⟩, fun ⟨_, _⟩ ↦ IsCompletelyFRegular.of_zeroDimensionalSpace⟩
  push Not at hnot
  obtain ⟨S, hSne, ⟨u₀, hu₀⟩, hnoLUB⟩ := hnot
  let A : Set F := {x : F | ∃ s ∈ S, x < s}
  let B : Set F := {x : F | ∃ u ∈ upperBounds S, u < x}
  have hAopen : IsOpen A := by
    rw [show A = ⋃ s ∈ S, Set.Iio s by ext x; simp [A]]
    exact isOpen_biUnion fun _ _ ↦ isOpen_Iio
  have hBopen : IsOpen B := by
    rw [show B = ⋃ u ∈ upperBounds S, Set.Ioi u by ext x; simp [B]]
    exact isOpen_biUnion fun _ _ ↦ isOpen_Ioi
  have hdisj : Disjoint A B := Set.disjoint_left.mpr fun x ⟨s, hs, hxs⟩ ⟨u, hu, hux⟩ ↦
    lt_irrefl x (hxs.trans_le ((hu hs).trans_lt hux).le)
  have hcov : ∀ x : F, x ∈ A ∨ x ∈ B := fun x ↦ by
    by_cases hxA : x ∈ A
    · exact Or.inl hxA
    · right
      have hxub : x ∈ upperBounds S := fun s hs ↦ by
        by_contra hlt
        exact hxA ⟨s, hs, not_le.mp hlt⟩
      have hnotmin : ¬ IsLUB S x := fun hLUB ↦ hnoLUB x hLUB
      have hne : ∃ u ∈ upperBounds S, ¬ x ≤ u := by
        by_contra hall
        push Not at hall
        exact hnotmin ⟨hxub, hall⟩
      obtain ⟨u, hu, hux⟩ := hne
      exact ⟨u, hu, not_le.mp hux⟩
  obtain ⟨s₀, hs₀⟩ := hSne
  have haA : s₀ - 1 ∈ A := ⟨s₀, hs₀, sub_one_lt s₀⟩
  have hbB : u₀ + 1 ∈ B := ⟨u₀, hu₀, lt_add_one u₀⟩
  let d : F := (u₀ + 1) - (s₀ - 1)
  let τ : F → F := fun y ↦ (s₀ - 1) + d * y
  have hτcont : Continuous τ := continuous_const.add (continuous_const.mul continuous_id)
  let A' : Set F := τ ⁻¹' A
  let B' : Set F := τ ⁻¹' B
  have hA'open : IsOpen A' := hAopen.preimage hτcont
  have hB'open : IsOpen B' := hBopen.preimage hτcont
  have h0A' : (0 : F) ∈ A' := by simpa [A', τ] using haA
  have h1B' : (1 : F) ∈ B' := by
    change (s₀ - 1) + d * 1 ∈ B
    simpa [d] using hbB
  have hdisj' : Disjoint A' B' := hdisj.preimage τ
  have hcov' : ∀ y : F, y ∈ A' ∨ y ∈ B' := fun y ↦ hcov (τ y)
  have hA'cl : IsClosed A' := by
    rw [show A' = B'ᶜ by
      ext y; refine ⟨fun hyA hyB ↦ Set.disjoint_left.mp hdisj' hyA hyB, fun hyB ↦
        (hcov' y).resolve_right hyB⟩]
    exact hB'open.isClosed_compl
  rw [zeroDimensionalSpace_iff_nhds_hasBasis_isClopen]
  intro x
  refine ⟨fun s ↦ ?_⟩
  rw [mem_nhds_iff]
  refine ⟨fun ⟨t, hts, hto, hxt⟩ ↦ ?_, fun ⟨U, ⟨hcl, hxU⟩, hUs⟩ ↦ ⟨U, hUs, hcl.isOpen, hxU⟩⟩
  obtain ⟨f, _, hfx, hf_compl⟩ :=
    h.completely_f_regular x tᶜ hto.isClosed_compl (notMem_compl_iff.mpr hxt)
  refine ⟨f ⁻¹' A', ⟨⟨hA'cl.preimage f.continuous, hA'open.preimage f.continuous⟩,
    by simp [hfx, h0A']⟩, fun y hy ↦ hts ?_⟩
  by_contra hyt
  have hy1 : f y = 1 := hf_compl y hyt
  have hyA' : f y ∈ A' := hy
  rw [hy1] at hyA'
  exact Set.disjoint_left.mp hdisj' hyA' h1B'

end TopologicalSpace

namespace ContinuousMap

variable (F) in
/-- Bounded bump function on a completely $F$-regular space: for any open set $U \subseteq X$
and $x \in U$, there exists $f \in B(X, F)$ with $f(x) = 1$, $0 \le f \le 1$, and
$f|_{X \setminus U} = 0$. -/
theorem exists_mem_boundedSubringOf_eq_one_compl_subset
    [TopologicalSpace.IsCompletelyFRegular X F] {U : Set X} (hUo : IsOpen U) {x : X}
    (hxU : x ∈ U) :
    ∃ f ∈ boundedSubringOf X F, f x = 1 ∧ (∀ y : X, 0 ≤ f y ∧ f y ≤ 1) ∧ ∀ y ∉ U, f y = 0 := by
  obtain ⟨g, _, hgx, hgU⟩ :=
    TopologicalSpace.IsCompletelyFRegular.completely_f_regular (F := F) x Uᶜ hUo.isClosed_compl
      (notMem_compl_iff.mpr hxU)
  let f : C(X, F) := ((1 - g) ⊔ 0) ⊓ 1
  have hf_bounds : ∀ y : X, 0 ≤ f y ∧ f y ≤ 1 := fun y ↦ by
    change 0 ≤ min (max (1 - g y) 0) 1 ∧ min (max (1 - g y) 0) 1 ≤ 1
    exact ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩
  refine ⟨f, mem_boundedSubringOf_iff.mpr ⟨1, zero_lt_one, fun y ↦ ?_⟩, ?_, hf_bounds,
    fun y hyU ↦ ?_⟩
  · rw [abs_of_nonneg (hf_bounds y).1]; exact (hf_bounds y).2
  · change min (max (1 - g x) 0) 1 = 1
    rw [hgx, sub_zero, max_eq_left zero_le_one, min_self]
  · change min (max (1 - g y) 0) 1 = 0
    rw [hgU y hyU, sub_self, max_self, min_eq_left zero_le_one]

end ContinuousMap

end OrderedFieldBasic

/-! ### 3. Ordered intermediate rings, support ideals, zero divisors, and non-regularity -/

namespace ContinuousMap

section OrderedIntermediateRing

variable {X F : Type*} [TopologicalSpace X]
  [Field F] [LinearOrder F] [IsStrictOrderedRing F] [TopologicalSpace F] [OrderTopology F]

/-- A subring $A \le C(X, F)$ is an *ordered intermediate ring* if $B(X, F) \le A$. -/
class IsOrderedIntermediateRing (A : Subring C(X, F)) : Prop where
  /-- Every bounded continuous $F$-valued function belongs to $A$. -/
  boundedSubringOf_le : boundedSubringOf X F ≤ A

/-- Equivalence characterization of `ContinuousMap.IsOrderedIntermediateRing`. -/
@[simp, grind =]
theorem isOrderedIntermediateRing_iff {A : Subring C(X, F)} :
    IsOrderedIntermediateRing A ↔ boundedSubringOf X F ≤ A :=
  ⟨fun h ↦ h.boundedSubringOf_le, fun h ↦ ⟨h⟩⟩

namespace IsOrderedIntermediateRing

/-- The full ring $C(X, F)$ (`⊤`) is an ordered intermediate ring. -/
instance top : IsOrderedIntermediateRing (⊤ : Subring C(X, F)) := ⟨le_top⟩

/-- The bounded subring $B(X, F)$ is an ordered intermediate ring. -/
instance boundedSubringOf : IsOrderedIntermediateRing (ContinuousMap.boundedSubringOf X F) :=
  ⟨le_rfl⟩

variable {A : Subring C(X, F)} [hA : IsOrderedIntermediateRing A]

/-- Every constant $F$-valued function belongs to every intermediate ring $A(X, F)$. -/
theorem const_mem (c : F) : ContinuousMap.const X c ∈ A :=
  hA.boundedSubringOf_le (const_mem_boundedSubringOf c)

/-- For every $f \in C(X, F)$, $(1 + |f|)^{-1}$ belongs to every intermediate ring $A(X, F)$. -/
theorem inv_one_add_abs_mem (f : C(X, F)) :
    (⟨fun x ↦ (1 + |f x|)⁻¹,
      (continuous_const.add f.continuous.abs).inv₀
        fun x ↦ (add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg (f x))).ne'⟩ : C(X, F)) ∈ A :=
  hA.boundedSubringOf_le (inv_one_add_abs_mem_boundedSubringOf f)

/-- Every subring $A \le C(X, F)$ is a reduced ring. -/
instance instIsReduced (A : Subring C(X, F)) : IsReduced A :=
  ⟨fun f ⟨n, hn⟩ ↦
    Subtype.ext (eq_zero_of_pow_eq_zero (by simpa using congrArg Subtype.val hn))⟩

/-- **Absolute convexity of ordered intermediate rings**: if $g \in A(X, F)$ and
$|f(x)| \le |g(x)|$ for all $x \in X$ (where $f \in C(X, F)$), then $f \in A(X, F)$. -/
theorem mem_of_forall_abs_le {f g : C(X, F)} (hg : g ∈ A) (hfg : ∀ x : X, |f x| ≤ |g x|) :
    f ∈ A := by
  let h : C(X, F) :=
    ⟨fun x ↦ f x / (1 + |g x|),
      f.continuous.div (continuous_const.add g.continuous.abs)
        fun x ↦ (add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg (g x))).ne'⟩
  have hh_mem : h ∈ A := by
    refine hA.boundedSubringOf_le (mem_boundedSubringOf_iff.mpr ⟨1, zero_lt_one, fun x ↦ ?_⟩)
    have hpos : (0 : F) < 1 + |g x| := add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg (g x))
    rw [ContinuousMap.coe_mk, abs_div, abs_of_pos hpos, div_le_one hpos]
    exact (hfg x).trans (le_add_of_nonneg_left zero_le_one)
  have hden_mem : (1 : C(X, F)) + |g| ∈ A := by
    have hpow : (1 : C(X, F)) + g ^ 2 ∈ A := A.add_mem A.one_mem (A.pow_mem hg 2)
    have hdiv : (⟨fun x ↦ |g x| / (1 + g x ^ 2),
        g.continuous.abs.div (continuous_const.add (g.continuous.pow 2))
          fun x ↦ (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg (g x))).ne'⟩ : C(X, F)) ∈ A := by
      refine hA.boundedSubringOf_le (mem_boundedSubringOf_iff.mpr ⟨1, zero_lt_one, fun x ↦ ?_⟩)
      have hpos : (0 : F) < 1 + g x ^ 2 := add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _)
      rw [ContinuousMap.coe_mk, abs_div, abs_abs, abs_of_pos hpos, div_le_one hpos]
      have h0 : 0 ≤ (|g x| - 1) ^ 2 := sq_nonneg _
      have habs_sq : |g x| ^ 2 = g x ^ 2 := sq_abs (g x)
      nlinarith
    have habs_eq : |g| =
        (⟨fun x ↦ |g x| / (1 + g x ^ 2),
          g.continuous.abs.div (continuous_const.add (g.continuous.pow 2))
            fun x ↦ (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg (g x))).ne'⟩ : C(X, F)) *
          ((1 : C(X, F)) + g ^ 2) := by
      ext x
      have hne : (1 : F) + g x ^ 2 ≠ 0 :=
        (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _)).ne'
      simp only [ContinuousMap.mul_apply, ContinuousMap.add_apply, ContinuousMap.one_apply,
        ContinuousMap.pow_apply, ContinuousMap.abs_apply, ContinuousMap.coe_mk]
      exact (div_mul_cancel₀ _ hne).symm
    have habs_mem : |g| ∈ A := habs_eq ▸ A.mul_mem hdiv hpow
    exact A.add_mem A.one_mem habs_mem
  have heq : f = h * ((1 : C(X, F)) + |g|) := by
    ext x
    have hne : (1 : F) + |g x| ≠ 0 :=
      (add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg _)).ne'
    simp only [h, ContinuousMap.mul_apply, ContinuousMap.add_apply, ContinuousMap.one_apply,
      ContinuousMap.abs_apply, ContinuousMap.coe_mk]
    exact (div_mul_cancel₀ (f x) hne).symm
  exact heq ▸ A.mul_mem hh_mem hden_mem

/-- Order-theoretic form of absolute convexity: if $g \in A(X, F)$ and $|f| \le |g|$, then
$f \in A(X, F)$. -/
theorem mem_of_abs_le {f g : C(X, F)} (hg : g ∈ A) (hfg : |f| ≤ |g|) : f ∈ A :=
  mem_of_forall_abs_le hg fun x ↦ by simpa using hfg x

/-- Every ordered intermediate ring $A(X, F)$ is closed under pointwise absolute value. -/
theorem abs_mem {f : C(X, F)} (hf : f ∈ A) : |f| ∈ A :=
  mem_of_forall_abs_le hf fun x ↦ by simp

/-- Every ordered intermediate ring $A(X, F)$ is closed under binary suprema. -/
theorem sup_mem {f g : C(X, F)} (hf : f ∈ A) (hg : g ∈ A) : f ⊔ g ∈ A := by
  refine mem_of_forall_abs_le (A.add_mem (abs_mem hf) (abs_mem hg)) fun x ↦ ?_
  have hnonneg : 0 ≤ |f x| + |g x| := add_nonneg (abs_nonneg _) (abs_nonneg _)
  simp only [ContinuousMap.sup_apply, ContinuousMap.add_apply, ContinuousMap.abs_apply,
    abs_of_nonneg hnonneg, abs_le]
  constructor
  · exact le_sup_of_le_left (by linarith [neg_abs_le (f x), abs_nonneg (g x)])
  · exact sup_le (by linarith [le_abs_self (f x), abs_nonneg (g x)])
      (by linarith [le_abs_self (g x), abs_nonneg (f x)])

/-- Every ordered intermediate ring $A(X, F)$ is closed under binary infima. -/
theorem inf_mem {f g : C(X, F)} (hf : f ∈ A) (hg : g ∈ A) : f ⊓ g ∈ A := by
  have heq : f ⊓ g = -((-f) ⊔ (-g)) := by rw [neg_sup, neg_neg, neg_neg]
  rw [heq]
  exact A.neg_mem (sup_mem (A.neg_mem hf) (A.neg_mem hg))

/-- Canonical distributive lattice structure on any ordered intermediate ring $A(X, F)$. -/
instance instDistribLattice : DistribLattice A where
  sup f g := ⟨f.1 ⊔ g.1, sup_mem f.2 g.2⟩
  inf f g := ⟨f.1 ⊓ g.1, inf_mem f.2 g.2⟩
  le_sup_left _ _ _ := le_sup_left
  le_sup_right _ _ _ := le_sup_right
  sup_le _ _ _ h1 h2 x := sup_le (h1 x) (h2 x)
  inf_le_left _ _ _ := inf_le_left
  inf_le_right _ _ _ := inf_le_right
  le_inf _ _ _ h1 h2 x := le_inf (h1 x) (h2 x)
  le_sup_inf f g h x := le_sup_inf (x := f.1 x) (y := g.1 x) (z := h.1 x)

/-- Canonical `IsOrderedAddMonoid` structure on any ordered intermediate ring $A(X, F)$. -/
instance instIsOrderedAddMonoid : IsOrderedAddMonoid A where
  add_le_add_left _ _ hfg c x := add_le_add_left (hfg x) (c.1 x)

/-- Coercion of a binary supremum in $A(X, F)$ to $C(X, F)$. -/
@[simp, norm_cast]
theorem coe_sup (f g : A) : ((f ⊔ g : A) : C(X, F)) = (f : C(X, F)) ⊔ (g : C(X, F)) := rfl

/-- Coercion of a binary infimum in $A(X, F)$ to $C(X, F)$. -/
@[simp, norm_cast]
theorem coe_inf (f g : A) : ((f ⊓ g : A) : C(X, F)) = (f : C(X, F)) ⊓ (g : C(X, F)) := rfl

/-- Coercion of an absolute value in $A(X, F)$ to $C(X, F)$. -/
@[simp]
theorem abs_coe_eq_coe_abs (f : A) : ((|f| : A) : C(X, F)) = |(f : C(X, F))| := rfl

end IsOrderedIntermediateRing

end OrderedIntermediateRing

section SupportAndFixedIdeals

variable {X : Type*} [TopologicalSpace X] (F : Type*)
  [Field F] [LinearOrder F] [IsStrictOrderedRing F] [TopologicalSpace F] [OrderTopology F]

/-- The support ideal $C_{\mathcal{P}}(X, F) := \{f \in C(X, F) \mid
\overline{X \setminus Z(f)} \in \mathcal{P}\}$ associated with an ideal of closed sets
$\mathcal{P}$ on $X$. -/
def orderedSupportIdeal (P : TopologicalSpace.ClosedSetIdeal X) : Ideal C(X, F) where
  carrier := {f : C(X, F) | closure f.fZeroSetᶜ ∈ P}
  zero_mem' := by
    have h0 : (0 : C(X, F)).fZeroSetᶜ = ∅ := by ext x; simp
    change closure (0 : C(X, F)).fZeroSetᶜ ∈ P
    rw [h0, closure_empty]
    exact P.empty_mem
  add_mem' {f g} hf hg := by
    refine P.subset_mem (P.union_mem hf hg) isClosed_closure ?_
    rw [← closure_union]
    refine closure_mono fun x hx ↦ ?_
    simp only [Set.mem_compl_iff, mem_fZeroSet_iff, add_apply] at hx
    simp only [Set.mem_union, Set.mem_compl_iff, mem_fZeroSet_iff]
    by_contra! hfg
    exact hx (by rw [hfg.1, hfg.2, add_zero])
  smul_mem' c {f} hf := by
    refine P.subset_mem hf isClosed_closure (closure_mono fun x hx ↦ ?_)
    simp only [Set.mem_compl_iff, mem_fZeroSet_iff, smul_eq_mul, mul_apply] at hx ⊢
    exact right_ne_zero_of_mul hx

/-- Explicit carrier unfolding of `ContinuousMap.orderedSupportIdeal`. -/
lemma orderedSupportIdeal_def (P : TopologicalSpace.ClosedSetIdeal X) :
    (orderedSupportIdeal F P : Set C(X, F)) = {f : C(X, F) | closure f.fZeroSetᶜ ∈ P} := rfl

/-- Membership characterization for `ContinuousMap.orderedSupportIdeal`. -/
@[simp, grind =]
theorem mem_orderedSupportIdeal_iff {P : TopologicalSpace.ClosedSetIdeal X} {f : C(X, F)} :
    f ∈ orderedSupportIdeal F P ↔ closure f.fZeroSetᶜ ∈ P := Iff.rfl

variable {F}

/-- The ideal $C_{\mathcal{P}}(X, F) \cap A(X, F)$ of an intermediate subring $A \le C(X, F)$
associated with an ideal of closed sets $\mathcal{P}$ on $X$. -/
def orderedIntermediateSupportIdeal (A : Subring C(X, F))
    (P : TopologicalSpace.ClosedSetIdeal X) : Ideal A :=
  (orderedSupportIdeal F P).comap A.subtype

/-- Explicit unfolding of `ContinuousMap.orderedIntermediateSupportIdeal`. -/
lemma orderedIntermediateSupportIdeal_def (A : Subring C(X, F))
    (P : TopologicalSpace.ClosedSetIdeal X) :
    orderedIntermediateSupportIdeal A P = (orderedSupportIdeal F P).comap A.subtype := rfl

/-- Membership characterization for `ContinuousMap.orderedIntermediateSupportIdeal`. -/
@[simp, grind =]
theorem mem_orderedIntermediateSupportIdeal_iff {A : Subring C(X, F)}
    {P : TopologicalSpace.ClosedSetIdeal X} {f : A} :
    f ∈ orderedIntermediateSupportIdeal A P ↔ closure f.1.fZeroSetᶜ ∈ P := Iff.rfl

/-- $C_{\mathcal{P}}(X, F) \cap A(X, F)$ is proper if and only if $X \notin \mathcal{P}$. -/
theorem orderedIntermediateSupportIdeal_ne_top_iff (A : Subring C(X, F))
    (P : TopologicalSpace.ClosedSetIdeal X) :
    orderedIntermediateSupportIdeal A P ≠ ⊤ ↔ (Set.univ : Set X) ∉ P := by
  rw [ne_eq, Ideal.eq_top_iff_one, mem_orderedIntermediateSupportIdeal_iff]
  have h1 : closure (1 : A).1.fZeroSetᶜ = Set.univ := by
    have hcompl : (1 : C(X, F)).fZeroSetᶜ = Set.univ := by ext x; simp
    change closure (1 : C(X, F)).fZeroSetᶜ = Set.univ
    rw [hcompl, closure_univ]
  rw [h1]

/-- An ideal $I$ of a subring $A \le C(X, F)$ is *fixed* if all functions in $I$ share a common
zero in $X$. -/
def IsFixedIdealOf {A : Subring C(X, F)} (I : Ideal A) : Prop :=
  (⋂ f ∈ I, f.1.fZeroSet).Nonempty

/-- Definitional unfolding of `ContinuousMap.IsFixedIdealOf`. -/
lemma isFixedIdealOf_def {A : Subring C(X, F)} (I : Ideal A) :
    IsFixedIdealOf I = (⋂ f ∈ I, f.1.fZeroSet).Nonempty := rfl

/-- Pointwise characterization of `ContinuousMap.IsFixedIdealOf`. -/
@[grind =]
theorem isFixedIdealOf_iff_exists_forall {A : Subring C(X, F)} {I : Ideal A} :
    IsFixedIdealOf I ↔ ∃ x : X, ∀ f ∈ I, f.1 x = 0 := by
  simp [IsFixedIdealOf, Set.Nonempty]

/-- The fixed maximal ideal $M_x^A := \{f \in A \mid f(x) = 0\}$ of a subring $A \le C(X, F)$
at a point $x \in X$. -/
def fixedMaximalIdealOf (A : Subring C(X, F)) (x : X) : Ideal A :=
  RingHom.ker (((ContinuousMap.evalAlgHom F F x).toRingHom).comp A.subtype)

/-- Explicit kernel unfolding of `ContinuousMap.fixedMaximalIdealOf`. -/
lemma fixedMaximalIdealOf_def (A : Subring C(X, F)) (x : X) :
    fixedMaximalIdealOf A x =
      RingHom.ker (((ContinuousMap.evalAlgHom F F x).toRingHom).comp A.subtype) := rfl

/-- Membership characterization for `ContinuousMap.fixedMaximalIdealOf`. -/
@[simp, grind =]
theorem mem_fixedMaximalIdealOf_iff {A : Subring C(X, F)} {x : X} {f : A} :
    f ∈ fixedMaximalIdealOf A x ↔ f.1 x = 0 := Iff.rfl

/-- In any ordered intermediate ring $A(X, F)$, `fixedMaximalIdealOf A x` is a maximal ideal. -/
theorem isMaximal_fixedMaximalIdealOf (A : Subring C(X, F)) [IsOrderedIntermediateRing A]
    (x : X) : (fixedMaximalIdealOf A x).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ fun r ↦
    ⟨⟨ContinuousMap.const X r, IsOrderedIntermediateRing.const_mem r⟩, rfl⟩

/-- Every `fixedMaximalIdealOf A x` is a fixed ideal. -/
theorem isFixedIdealOf_fixedMaximalIdealOf (A : Subring C(X, F)) (x : X) :
    IsFixedIdealOf (fixedMaximalIdealOf A x) :=
  isFixedIdealOf_iff_exists_forall.mpr ⟨x, fun _ hf ↦ hf⟩

end SupportAndFixedIdeals

namespace IsOrderedIntermediateRing

variable {X F : Type*} [TopologicalSpace X]
  [Field F] [LinearOrder F] [IsStrictOrderedRing F] [TopologicalSpace F] [OrderTopology F]
  {A : Subring C(X, F)} [hA : IsOrderedIntermediateRing A]

variable (X F) in
/-- On a completely $F$-regular space $X$, an element $f$ of an ordered intermediate ring
$A(X, F)$ is a zero divisor if and only if $\mathrm{int}_X(Z(f)) \neq \emptyset$. -/
theorem mem_zeroDivisors_iff [TopologicalSpace.IsCompletelyFRegular X F] {f : A} :
    f ∈ Ring.zeroDivisors A ↔ (interior f.1.fZeroSet).Nonempty := by
  rw [Ring.mem_zeroDivisors_iff]
  constructor
  · rintro ⟨g, hg0, hfg⟩
    have hne : ∃ x : X, g.1 x ≠ 0 := by
      by_contra h
      push Not at h
      exact hg0 (Subtype.ext (ContinuousMap.ext h))
    obtain ⟨x, hx⟩ := hne
    have hsub : {y : X | g.1 y ≠ 0} ⊆ f.1.fZeroSet := fun y hy ↦ by
      have hmul : f.1 y * g.1 y = 0 := congrArg (fun k : A ↦ k.1 y) hfg
      exact (mul_eq_zero.mp hmul).resolve_right hy
    exact ⟨x, interior_maximal hsub (isOpen_ne.preimage g.1.continuous) hx⟩
  · rintro ⟨x, hx⟩
    obtain ⟨g, hg_bdd, hgx, _, hg_zero⟩ :=
      exists_mem_boundedSubringOf_eq_one_compl_subset F isOpen_interior hx
    let gA : A := ⟨g, hA.boundedSubringOf_le hg_bdd⟩
    refine ⟨gA, fun h0 ↦ ?_, Subtype.ext (ContinuousMap.ext fun y ↦ ?_)⟩
    · have : g x = 0 := congrArg (fun k : A ↦ k.1 x) h0
      linarith [zero_lt_one (α := F)]
    · change f.1 y * g y = 0
      by_cases hy : y ∈ interior f.1.fZeroSet
      · have hfy : f.1 y = 0 := interior_subset hy
        simp [hfy]
      · simp [hg_zero y hy]

variable (X F) in
/-- On a completely $F$-regular space $X$, an element $f \in C(X, F)$ is a zero divisor in
$C(X, F)$ if and only if $\mathrm{int}_X(Z(f)) \neq \emptyset$. -/
theorem mem_zeroDivisors_continuousMap_iff [TopologicalSpace.IsCompletelyFRegular X F]
    {f : C(X, F)} : f ∈ Ring.zeroDivisors C(X, F) ↔ (interior f.fZeroSet).Nonempty := by
  have h1 : f ∈ Ring.zeroDivisors C(X, F) ↔
      (⟨f, trivial⟩ : (⊤ : Subring C(X, F))) ∈ Ring.zeroDivisors (⊤ : Subring C(X, F)) := by
    simp only [Ring.mem_zeroDivisors_iff]
    refine ⟨fun ⟨g, hg0, hfg⟩ ↦ ⟨⟨g, trivial⟩, fun h ↦ hg0 (congrArg Subtype.val h),
        Subtype.ext hfg⟩,
      fun ⟨g, hg0, hfg⟩ ↦ ⟨g.1, fun h ↦ hg0 (Subtype.ext h), congrArg Subtype.val hfg⟩⟩
  exact h1.trans (mem_zeroDivisors_iff X F (A := ⊤) (f := ⟨f, trivial⟩))

variable (X F) in
/-- On a completely $F$-regular space $X$, for $f, g \in A(X, F)$, one has
$\mathrm{Ann}(f) \subseteq \mathrm{Ann}(g)$ in $A(X, F)$ if and only if
$\mathrm{int}_X(Z(f)) \subseteq \mathrm{int}_X(Z(g))$. -/
theorem annihilator_subset_iff [TopologicalSpace.IsCompletelyFRegular X F] {f g : A} :
    (∀ r : A, r * f = 0 → r * g = 0) ↔ interior f.1.fZeroSet ⊆ interior g.1.fZeroSet := by
  constructor
  · intro hann
    refine interior_maximal (fun x hx ↦ ?_) isOpen_interior
    obtain ⟨rC, hr_bdd, hrx, _, hr_zero⟩ :=
      exists_mem_boundedSubringOf_eq_one_compl_subset F isOpen_interior hx
    let r : A := ⟨rC, hA.boundedSubringOf_le hr_bdd⟩
    have hrf : r * f = 0 := Subtype.ext <| ContinuousMap.ext fun y ↦ by
      change rC y * f.1 y = 0
      by_cases hy : y ∈ interior f.1.fZeroSet
      · have hfy : f.1 y = 0 := interior_subset hy
        rw [hfy, mul_zero]
      · simp [hr_zero y hy]
    have hrg := hann r hrf
    have hxmul : rC x * g.1 x = 0 := congrArg (fun k : A ↦ k.1 x) hrg
    rw [hrx, one_mul] at hxmul
    exact hxmul
  · intro hsub r hrf
    ext x
    change r.1 x * g.1 x = 0
    by_cases hrx : r.1 x = 0
    · simp [hrx]
    · have hU : {y : X | r.1 y ≠ 0} ⊆ f.1.fZeroSet := fun y hy ↦ by
        have hxmul : r.1 y * f.1 y = 0 := congrArg (fun k : A ↦ k.1 y) hrf
        exact (mul_eq_zero.mp hxmul).resolve_left hy
      have hxint : x ∈ interior f.1.fZeroSet :=
        interior_maximal hU (isOpen_ne.preimage r.1.continuous) hrx
      have hxg : g.1 x = 0 := interior_subset (hsub hxint)
      simp [hxg]

variable (X F) in
/-- Formula for basic $z^\circ$-ideals $P_f$ in an ordered intermediate ring $A(X, F)$ on a
completely $F$-regular space $X$:
$g \in P_f \iff \mathrm{int}_X(Z(f)) \subseteq \mathrm{int}_X(Z(g))$. -/
theorem mem_minimalPrimeInter_iff [TopologicalSpace.IsCompletelyFRegular X F] {f g : A} :
    g ∈ Ideal.minimalPrimeInter f ↔ interior f.1.fZeroSet ⊆ interior g.1.fZeroSet := by
  rw [Ideal.mem_minimalPrimeInter_iff_annihilator_le]
  exact annihilator_subset_iff X F

variable (X F) in
/-- For every ideal of closed sets $\mathcal{P}$ on a completely $F$-regular space $X$,
$C_{\mathcal{P}}(X, F) \cap A(X, F)$ is a $z^\circ$-ideal of $A(X, F)$. -/
theorem isZZeroIdeal_orderedIntermediateSupportIdeal
    [TopologicalSpace.IsCompletelyFRegular X F] (P : TopologicalSpace.ClosedSetIdeal X) :
    (orderedIntermediateSupportIdeal A P).IsZZeroIdeal := by
  rw [Ideal.isZZeroIdeal_iff_minimalPrimeInter_le]
  intro f hf g hg
  rw [mem_orderedIntermediateSupportIdeal_iff] at hf ⊢
  have hint : interior f.1.fZeroSet ⊆ interior g.1.fZeroSet :=
    (mem_minimalPrimeInter_iff X F).mp hg
  refine P.subset_mem hf isClosed_closure ?_
  rw [closure_compl, closure_compl]
  exact Set.compl_subset_compl.mpr hint

private def generatedClosedSetIdeal (I : Ideal A) : TopologicalSpace.ClosedSetIdeal X where
  carrier := {K : Set X | IsClosed K ∧ ∃ f ∈ I, K ⊆ closure f.1.fZeroSetᶜ}
  isClosed_of_mem' := fun _ h ↦ h.1
  empty_mem' := ⟨isClosed_empty, 0, I.zero_mem, Set.empty_subset _⟩
  union_mem' := by
    rintro A₁ A₂ ⟨hA₁, f₁, hf₁, hsub₁⟩ ⟨hA₂, f₂, hf₂, hsub₂⟩
    refine ⟨hA₁.union hA₂, f₁ ^ 2 + f₂ ^ 2,
      I.add_mem (pow_two f₁ ▸ I.mul_mem_left f₁ hf₁) (pow_two f₂ ▸ I.mul_mem_left f₂ hf₂), ?_⟩
    have hcz : (f₁ ^ 2 + f₂ ^ 2).1.fZeroSetᶜ = f₁.1.fZeroSetᶜ ∪ f₂.1.fZeroSetᶜ := by
      have hcoe : ((f₁ ^ 2 + f₂ ^ 2 : A) : C(X, F)) = f₁.1 ^ 2 + f₂.1 ^ 2 := by
        simp [Subring.coe_add]
      rw [hcoe, ContinuousMap.fZeroSet_sq_add_sq, Set.compl_inter]
    rw [hcz, closure_union]
    exact Set.union_subset_union hsub₁ hsub₂
  subset_mem' := fun _ _ ⟨_, f, hf, hsub⟩ hBc hBA ↦ ⟨hBc, f, hf, hBA.trans hsub⟩

variable (X F) in
/-- Every $z^\circ$-ideal $I$ of an ordered intermediate ring $A(X, F)$ on a completely $F$-regular
space $X$ has the form $C_{\mathcal{P}}(X, F) \cap A(X, F)$ for an ideal of closed sets
$\mathcal{P}$ on $X$. -/
theorem exists_closedSetIdeal_eq_of_isZZeroIdeal
    [TopologicalSpace.IsCompletelyFRegular X F] {I : Ideal A} (hI : I.IsZZeroIdeal) :
    ∃ P : TopologicalSpace.ClosedSetIdeal X, orderedIntermediateSupportIdeal A P = I := by
  refine ⟨generatedClosedSetIdeal I, le_antisymm ?_ ?_⟩
  · intro g hg
    rw [mem_orderedIntermediateSupportIdeal_iff] at hg
    obtain ⟨_, f, hfI, hsub⟩ := hg
    have hint : interior f.1.fZeroSet ⊆ interior g.1.fZeroSet := by
      rw [← Set.compl_subset_compl, ← closure_compl, ← closure_compl]
      exact hsub
    exact Ideal.isZZeroIdeal_iff_minimalPrimeInter_le.mp hI f hfI
      ((mem_minimalPrimeInter_iff X F).mpr hint)
  · intro f hf
    rw [mem_orderedIntermediateSupportIdeal_iff]
    exact ⟨isClosed_closure, f, hf, Subset.rfl⟩

variable (X F) in
/-- Any ideal $I$ of $A(X, F)$ consisting entirely of zero divisors can be extended to a proper
$z^\circ$-ideal of $A(X, F)$. -/
theorem exists_isZZeroIdeal_le_of_subset_zeroDivisors
    [TopologicalSpace.IsCompletelyFRegular X F] {I : Ideal A}
    (hzd : ∀ f ∈ I, f ∈ Ring.zeroDivisors A) :
    ∃ J : Ideal A, I ≤ J ∧ J ≠ ⊤ ∧ J.IsZZeroIdeal := by
  refine ⟨orderedIntermediateSupportIdeal A (generatedClosedSetIdeal I), fun f hf ↦ ?_, ?_,
    isZZeroIdeal_orderedIntermediateSupportIdeal X F (generatedClosedSetIdeal I)⟩
  · rw [mem_orderedIntermediateSupportIdeal_iff]
    exact ⟨isClosed_closure, f, hf, Subset.rfl⟩
  · rw [orderedIntermediateSupportIdeal_ne_top_iff]
    rintro ⟨_, f, hfI, huniv⟩
    obtain ⟨x, hx⟩ := (mem_zeroDivisors_iff X F).mp (hzd f hfI)
    have hnot : x ∉ closure f.1.fZeroSetᶜ := by
      rw [closure_compl]; exact notMem_compl_iff.mpr hx
    exact hnot (huniv (Set.mem_univ x))

/-- No proper ordered intermediate ring $A \subsetneq C(X, F)$ is von Neumann regular. -/
theorem not_isVonNeumannRegular_of_ne_top (hAne : A ≠ ⊤) : ¬ Ring.IsVonNeumannRegular A := by
  intro hvnr
  have hex : ∃ f : C(X, F), f ∉ A := by
    by_contra h
    push Not at h
    exact hAne ((Subring.eq_top_iff' A).mpr h)
  obtain ⟨f, hfA⟩ := hex
  let gC : C(X, F) :=
    ⟨fun x ↦ (1 + |f x|)⁻¹,
      (continuous_const.add f.continuous.abs).inv₀
        fun x ↦ (add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg (f x))).ne'⟩
  let g : A := ⟨gC, inv_one_add_abs_mem f⟩
  obtain ⟨h, hghg⟩ := hvnr.exists_mul_self g
  have hh_eq : ∀ x : X, h.1 x = 1 + |f x| := fun x ↦ by
    have hpos : (0 : F) < 1 + |f x| := add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg (f x))
    have hgx_ne : gC x ≠ 0 := inv_ne_zero hpos.ne'
    have hx : gC x * h.1 x * gC x = gC x := congrArg (fun k : A ↦ k.1 x) hghg
    have hmul : gC x * h.1 x = 1 :=
      mul_right_cancel₀ hgx_ne (by simpa [one_mul] using hx)
    have hinv : (1 + |f x|)⁻¹ * h.1 x = 1 := hmul
    calc h.1 x = (1 + |f x|) * ((1 + |f x|)⁻¹ * h.1 x) :=
          (mul_inv_cancel_left₀ hpos.ne' (h.1 x)).symm
      _ = 1 + |f x| := by rw [hinv, mul_one]
  have hf_mem : f ∈ A := by
    refine mem_of_forall_abs_le h.2 fun x ↦ ?_
    rw [hh_eq x, abs_of_pos (add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg (f x)))]
    exact le_add_of_nonneg_left zero_le_one
  exact hfA hf_mem

/-- Every von Neumann regular ordered intermediate ring $A(X, F)$ equals $C(X, F)$. -/
theorem eq_top_of_isVonNeumannRegular (hvnr : Ring.IsVonNeumannRegular A) : A = ⊤ :=
  by_contra fun hne ↦ not_isVonNeumannRegular_of_ne_top hne hvnr

end IsOrderedIntermediateRing

end ContinuousMap

/-! ### 4. Concrete witnesses -/

section OrderedFieldWitnesses

/-- Every discrete Hausdorff space (in particular `Bool`) is completely $F$-regular for every
totally ordered field $F$. -/
theorem Bool.isCompletelyFRegular (F : Type*) [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    [TopologicalSpace F] [OrderTopology F] : TopologicalSpace.IsCompletelyFRegular Bool F :=
  TopologicalSpace.IsCompletelyFRegular.of_zeroDimensionalSpace

/-- The bounded subring $B(\mathbb{R}, \mathbb{R})$ is a proper intermediate ring of
$C(\mathbb{R}, \mathbb{R})$. -/
theorem ContinuousMap.boundedSubringOf_real_ne_top :
    ContinuousMap.boundedSubringOf ℝ ℝ ≠ ⊤ := by
  intro heq
  have hmem : ContinuousMap.id ℝ ∈ ContinuousMap.boundedSubringOf ℝ ℝ :=
    heq ▸ Subring.mem_top _
  obtain ⟨lam, _, hlam⟩ := hmem
  have hle := hlam (lam + 1)
  simp only [ContinuousMap.id_apply] at hle
  linarith [le_abs_self (lam + 1)]

/-- Concrete witness on $\mathbb{R}$: the bounded subring $B(\mathbb{R}, \mathbb{R})$ is not von
Neumann regular. -/
theorem ContinuousMap.not_isVonNeumannRegular_boundedSubringOf_real :
    ¬ Ring.IsVonNeumannRegular (ContinuousMap.boundedSubringOf ℝ ℝ) :=
  ContinuousMap.IsOrderedIntermediateRing.not_isVonNeumannRegular_of_ne_top
    ContinuousMap.boundedSubringOf_real_ne_top

end OrderedFieldWitnesses
