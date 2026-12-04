module

public import Mathlib.Analysis.Complex.Basic

import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Algebra.LinearRecurrence.ExponentialPolynomial

/-!
# Power Sums over Semirings, Rings, and Ordered Fields

Given a commutative semiring $B$, a root parameter type $C$, and a map $\varphi : C \to B$, a
*power sum* over $B$ with characteristic roots in $C$ (denoted $B\mathcal{E}_C$ in the
Diophantine approximation literature) is a sequence $u : \mathbb{N} \to B$ of the form
$$u(n) = \sum_{i = 1}^{h} b_i \, \varphi(c_i)^n$$
with coefficients $b_i \in B$ and roots $c_i \in C$.

This module develops the reusable algebraic, uniqueness, arithmetic, and asymptotic theory of power
sums:

1. **Power sum predicate and subalgebra (`Bℰ_C`)**: `PaperLib.PowerSum.IsPowerSum`, closure under
   `0`, `1`, `+`, `-`, `*`, scalar multiplication, finite sums, forward shifts, arithmetic
   progressions, and ring homomorphisms; the `B`-subalgebra
   `PaperLib.PowerSum.powerSumSubalgebra B φ` inside `ℕ → B`; `Finsupp` compression
   `PaperLib.PowerSum.exists_finsupp_eq_of_isPowerSum`; and nondegeneracy of root sets
   `PaperLib.PowerSum.IsNondegenerateRoots` (`r₁ ≠ r₂ → r₁ + r₂ ≠ 0`, holding automatically for
   positive roots in ordered additive monoids).
2. **Linear independence and unique representations**: via
   `TauCeti.eq_zero_of_sum_eval_mul_pow_eq_zero`, distinct nonzero bases over a characteristic-zero
   domain have no nontrivial eventually vanishing linear relation
   (`PaperLib.PowerSum.eq_zero_of_eventually_sum_mul_pow_eq_zero`), while distinct positive bases
   over a strictly linearly ordered commutative ring have eventual constant strict sign and hence no
   nontrivial frequently vanishing relation
   (`PaperLib.PowerSum.eq_zero_of_frequently_sum_mul_pow_eq_zero_of_pos`). This yields a unique
   nonzero-root `Finsupp` representation
   `PaperLib.PowerSum.existsUnique_finsupp_nonzero_eq_of_isPowerSum` (with explicit $0^n$
   correction at $n = 0$) and canonical strictly decreasing positive-root representations
   (`PaperLib.PowerSum.exists_strictAnti_pos_eq_of_isPowerSum_nonneg`,
   `PaperLib.PowerSum.exists_strictAnti_pos_eq_of_isPowerSum_rat`).
3. **Minimal integer-root scaling denominator (`powerSumDenom`)**: for `ξ ∈ ℚℰ_ℚ`,
   `PaperLib.PowerSum.nonzeroRootSupport ξ` records the finite set of nonzero characteristic roots
   and `PaperLib.PowerSum.powerSumDenom ξ` is the least common multiple of their denominators,
   satisfying `PaperLib.PowerSum.one_le_powerSumDenom`, `PaperLib.PowerSum.powerSumDenom_pos`, and
   `PaperLib.PowerSum.isPowerSum_int_mul_pow_iff`.
4. **Dominant-root asymptotics and bounded `ℂℰ_ℚ` structure**: normalized limit
   `PaperLib.PowerSum.tendsto_norm_div_dominant_pow`, two-sided eventual bounds
   `PaperLib.PowerSum.eventually_norm_between_dominant`, eventual nonvanishing for roots of
   distinct absolute value `PaperLib.PowerSum.eventually_ne_zero_of_distinct_abs`, asymptotic
   periodicity `η m - (cPlus + cMinus * (-1)^m) → 0` for bounded sequences in `ℂℰ_ℚ`
   (`PaperLib.PowerSum.bounded_powerSum_complex_rat_asymptotics`), and concrete positive and
   negative witnesses (`2^n + 3^n ∈ ℚℰ_ℤ`, `(1/2)^n + (1/3)^n` with denominator `6`, and
   `¬ IsPowerSum ℚ id (fun n ↦ 1 / (n + 1 : ℚ))`).

## Main declarations

* `PaperLib.PowerSum.IsPowerSum`, `PaperLib.PowerSum.isPowerSum_def`,
  `PaperLib.PowerSum.powerSumSubalgebra`, `PaperLib.PowerSum.mem_powerSumSubalgebra_iff`,
  `PaperLib.PowerSum.exists_finsupp_eq_of_isPowerSum`, `PaperLib.PowerSum.IsNondegenerateRoots`,
  `PaperLib.PowerSum.IsNondegenerateRoots.of_pos`.
* `PaperLib.PowerSum.eq_zero_of_eventually_sum_mul_pow_eq_zero`,
  `PaperLib.PowerSum.eventually_pos_or_neg_sum_mul_pow_of_pos`,
  `PaperLib.PowerSum.eq_zero_of_frequently_sum_mul_pow_eq_zero_of_pos`,
  `PaperLib.PowerSum.existsUnique_finsupp_nonzero_eq_of_isPowerSum`,
  `PaperLib.PowerSum.exists_strictAnti_pos_eq_of_isPowerSum_nonneg`,
  `PaperLib.PowerSum.exists_strictAnti_pos_eq_of_isPowerSum_rat`.
* `PaperLib.PowerSum.nonzeroRootSupport`, `PaperLib.PowerSum.powerSumDenom`,
  `PaperLib.PowerSum.one_le_powerSumDenom`, `PaperLib.PowerSum.powerSumDenom_pos`,
  `PaperLib.PowerSum.isPowerSum_int_mul_pow_iff`.
* `PaperLib.PowerSum.tendsto_norm_div_dominant_pow`,
  `PaperLib.PowerSum.eventually_norm_between_dominant`,
  `PaperLib.PowerSum.eventually_ne_zero_of_distinct_abs`,
  `PaperLib.PowerSum.bounded_powerSum_complex_rat_asymptotics`,
  `PaperLib.PowerSum.not_isPowerSum_rat_recip_succ`.

## References

* P. Corvaja and U. Zannier, *Diophantine equations with power sums and Universal Hilbert Sets*,
  Indag. Math. (N.S.) **9** (1998), 317–332, `doi:10.1016/s0019-3577(98)80001-3`.
* Á. Pintér, *On the power values of power sums*, J. Number Theory **125** (2007), 412–423,
  `doi:10.1016/j.jnt.2006.12.009`.
* G. Everest, A. van der Poorten, I. Shparlinski, and T. Ward, *Recurrence Sequences*, Math.
  Surveys Monogr. **104**, Amer. Math. Soc., 2003, `doi:10.1090/surv/104`.
* T. N. Shorey and R. Tijdeman, *Exponential Diophantine Equations*, Cambridge Tracts in Math.
  **87**, Cambridge Univ. Press, 1986, `doi:10.1017/cbo9780511566042`.
-/

public section

open Filter Topology

namespace PaperLib.PowerSum

section BasicPredicate

variable {B C : Type*}

/-- A sequence `u : ℕ → B` is a *power sum* over a commutative semiring `B` with characteristic
roots parameterized by `φ : C → B` if `u n = ∑ i : Fin h, b i * φ (c i) ^ n` for some length
`h : ℕ`, coefficients `b : Fin h → B`, and roots `c : Fin h → C`. -/
@[expose] def IsPowerSum (B : Type*) [CommSemiring B] {C : Type*} (φ : C → B)
    (u : ℕ → B) : Prop :=
  ∃ (h : ℕ) (b : Fin h → B) (c : Fin h → C), u = fun n ↦ ∑ i, b i * φ (c i) ^ n

/-- Definitional characterization of `PaperLib.PowerSum.IsPowerSum`. -/
theorem isPowerSum_def (B : Type*) [CommSemiring B] {C : Type*} (φ : C → B) (u : ℕ → B) :
    IsPowerSum B φ u ↔
      ∃ (h : ℕ) (b : Fin h → B) (c : Fin h → C), u = fun n ↦ ∑ i, b i * φ (c i) ^ n :=
  Iff.rfl

/-- The zero sequence is a power sum (represented by the empty sum). -/
@[simp]
theorem isPowerSum_zero (B : Type*) [CommSemiring B] {C : Type*} (φ : C → B) :
    IsPowerSum B φ 0 :=
  ⟨0, Fin.elim0, Fin.elim0, by ext n; simp⟩

/-- Every pure exponential sequence `n ↦ φ c ^ n` is a power sum. -/
@[simp]
theorem isPowerSum_pow [CommSemiring B] (φ : C → B) (c : C) :
    IsPowerSum B φ (fun n ↦ φ c ^ n) :=
  ⟨1, ![1], ![c], by ext n; simp⟩

/-- Every single-term exponential sequence `n ↦ b * φ c ^ n` is a power sum. -/
theorem isPowerSum_mul_pow [CommSemiring B] (φ : C → B) (b : B) (c : C) :
    IsPowerSum B φ (fun n ↦ b * φ c ^ n) :=
  ⟨1, ![b], ![c], by ext n; simp⟩

/-- When `φ : C →* B` is a monoid homomorphism, the constant sequence `1` is a power sum. -/
@[simp]
theorem isPowerSum_one (B : Type*) [CommSemiring B] {C : Type*} [Monoid C] (φ : C →* B) :
    IsPowerSum B φ 1 := by
  refine ⟨1, ![1], ![1], ?_⟩
  ext n; simp

/-- When `φ : C →* B` is a monoid homomorphism, every constant sequence `n ↦ b` is a power sum. -/
@[simp]
theorem isPowerSum_const [CommSemiring B] [Monoid C] (φ : C →* B) (b : B) :
    IsPowerSum B φ (fun _ ↦ b) := by
  refine ⟨1, ![b], ![1], ?_⟩
  ext n; simp

/-- Power sums are closed under pointwise addition. -/
theorem IsPowerSum.add [CommSemiring B] {φ : C → B} {u v : ℕ → B}
    (hu : IsPowerSum B φ u) (hv : IsPowerSum B φ v) : IsPowerSum B φ (u + v) := by
  rcases hu with ⟨h₁, b₁, c₁, rfl⟩
  rcases hv with ⟨h₂, b₂, c₂, rfl⟩
  refine ⟨h₁ + h₂, Fin.append b₁ b₂, Fin.append c₁ c₂, ?_⟩
  ext n
  simp only [Pi.add_apply, Fin.sum_univ_add]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_
  · simp [Fin.append_left]
  · simp [Fin.append_right]

/-- Power sums are closed under scalar multiplication by elements of `B`. -/
theorem IsPowerSum.smul [CommSemiring B] {φ : C → B} (a : B) {u : ℕ → B}
    (hu : IsPowerSum B φ u) : IsPowerSum B φ (a • u) := by
  rcases hu with ⟨h, b, c, rfl⟩
  refine ⟨h, fun i ↦ a * b i, c, ?_⟩
  ext n; simp [Finset.mul_sum, mul_assoc]

/-- Power sums are closed under pointwise multiplication by a constant `a : B`. -/
theorem IsPowerSum.const_mul [CommSemiring B] {φ : C → B} (a : B) {u : ℕ → B}
    (hu : IsPowerSum B φ u) : IsPowerSum B φ (fun n ↦ a * u n) :=
  hu.smul a

/-- Over a commutative ring, power sums are closed under negation. -/
theorem IsPowerSum.neg [CommRing B] {φ : C → B} {u : ℕ → B} (hu : IsPowerSum B φ u) :
    IsPowerSum B φ (-u) := by
  rcases hu with ⟨h, b, c, rfl⟩
  refine ⟨h, fun i ↦ -b i, c, ?_⟩
  ext n; simp [Finset.sum_neg_distrib]

/-- Over a commutative ring, power sums are closed under pointwise subtraction. -/
theorem IsPowerSum.sub [CommRing B] {φ : C → B} {u v : ℕ → B}
    (hu : IsPowerSum B φ u) (hv : IsPowerSum B φ v) : IsPowerSum B φ (u - v) := by
  rw [sub_eq_add_neg]; exact hu.add hv.neg

/-- When `φ : C →* B` is a monoid homomorphism, power sums are closed under pointwise product. -/
theorem IsPowerSum.mul [CommSemiring B] [Monoid C] {φ : C →* B} {u v : ℕ → B}
    (hu : IsPowerSum B φ u) (hv : IsPowerSum B φ v) : IsPowerSum B φ (u * v) := by
  rcases hu with ⟨h₁, b₁, c₁, rfl⟩
  rcases hv with ⟨h₂, b₂, c₂, rfl⟩
  let e : Fin h₁ × Fin h₂ ≃ Fin (h₁ * h₂) := finProdFinEquiv
  refine ⟨h₁ * h₂, fun k ↦ b₁ (e.symm k).1 * b₂ (e.symm k).2,
    fun k ↦ c₁ (e.symm k).1 * c₂ (e.symm k).2, ?_⟩
  ext n
  simp only [Pi.mul_apply, map_mul, mul_pow]
  have hre : (∑ x : Fin (h₁ * h₂),
      b₁ (e.symm x).1 * b₂ (e.symm x).2 * (φ (c₁ (e.symm x).1) ^ n * φ (c₂ (e.symm x).2) ^ n)) =
      ∑ p : Fin h₁ × Fin h₂, b₁ p.1 * b₂ p.2 * (φ (c₁ p.1) ^ n * φ (c₂ p.2) ^ n) :=
    Equiv.sum_comp e.symm fun p : Fin h₁ × Fin h₂ ↦
      b₁ p.1 * b₂ p.2 * (φ (c₁ p.1) ^ n * φ (c₂ p.2) ^ n)
  rw [hre, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- When `φ : C →* B` is a monoid homomorphism, power sums are closed under natural powers. -/
theorem IsPowerSum.pow [CommSemiring B] [Monoid C] {φ : C →* B} {u : ℕ → B}
    (hu : IsPowerSum B φ u) (k : ℕ) : IsPowerSum B φ (u ^ k) := by
  induction k with
  | zero => simp [isPowerSum_one B φ]
  | succ k ih => simpa [pow_succ] using ih.mul hu

/-- Finite sums of power sums are power sums. -/
theorem IsPowerSum.finset_sum [CommSemiring B] {φ : C → B} {ι : Type*} (s : Finset ι)
    {f : ι → ℕ → B} (hf : ∀ i ∈ s, IsPowerSum B φ (f i)) :
    IsPowerSum B φ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [isPowerSum_zero B φ]
  | @insert a s has ih =>
    rw [Finset.sum_insert has]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Power sums are closed under forward index shifts `n ↦ u (n + k)`. -/
theorem IsPowerSum.shift [CommSemiring B] {φ : C → B} {u : ℕ → B}
    (hu : IsPowerSum B φ u) (k : ℕ) : IsPowerSum B φ (fun n ↦ u (n + k)) := by
  rcases hu with ⟨h, b, c, rfl⟩
  refine ⟨h, fun i ↦ b i * φ (c i) ^ k, c, ?_⟩
  ext n
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [pow_add, mul_comm (φ (c i) ^ n), mul_assoc]

/-- When `φ : C →* B` is a monoid homomorphism, power sums are closed under sampling along
arithmetic progressions `m ↦ u (s * m + r)`. -/
theorem IsPowerSum.comp_mul_add [CommSemiring B] [Monoid C] {φ : C →* B} {u : ℕ → B}
    (hu : IsPowerSum B φ u) (s r : ℕ) : IsPowerSum B φ (fun m ↦ u (s * m + r)) := by
  rcases hu with ⟨h, b, c, rfl⟩
  refine ⟨h, fun i ↦ b i * φ (c i) ^ r, fun i ↦ c i ^ s, ?_⟩
  ext m
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [map_pow, pow_add, pow_mul]
  ring

/-- Ring homomorphisms push power sums forward along `f`. -/
theorem IsPowerSum.map_ringHom {B' : Type*} [CommSemiring B] [CommSemiring B'] {φ : C → B}
    {u : ℕ → B} (f : B →+* B') (hu : IsPowerSum B φ u) : IsPowerSum B' (f ∘ φ) (f ∘ u) := by
  rcases hu with ⟨h, b, c, rfl⟩
  refine ⟨h, fun i ↦ f (b i), c, ?_⟩
  ext n; simp

/-- Precomposing the root parameterization `φ` with a map `g : C' → C` preserves power sums. -/
theorem IsPowerSum.of_comp [CommSemiring B] {C' : Type*} {φ : C → B} {g : C' → C} {u : ℕ → B}
    (hu : IsPowerSum B (φ ∘ g) u) : IsPowerSum B φ u := by
  rcases hu with ⟨h, b, c, rfl⟩
  exact ⟨h, b, fun i ↦ g (c i), rfl⟩

/-- The `B`-subalgebra `Bℰ_C` of `ℕ → B` generated by the exponential sequences `n ↦ φ c ^ n`
for `c : C`, where `φ : C →* B` is a monoid homomorphism. -/
@[expose] def powerSumSubalgebra (B : Type*) [CommSemiring B] {C : Type*} [Monoid C]
    (φ : C →* B) : Subalgebra B (ℕ → B) :=
  Algebra.adjoin B (Set.range fun c : C ↦ fun n : ℕ ↦ φ c ^ n)

/-- Definitional expansion of `PaperLib.PowerSum.powerSumSubalgebra`. -/
theorem powerSumSubalgebra_def (B : Type*) [CommSemiring B] {C : Type*} [Monoid C]
    (φ : C →* B) :
    powerSumSubalgebra B φ = Algebra.adjoin B (Set.range fun c : C ↦ fun n : ℕ ↦ φ c ^ n) :=
  rfl

/-- Membership in `PaperLib.PowerSum.powerSumSubalgebra B φ` is equivalent to
`PaperLib.PowerSum.IsPowerSum B φ`. -/
@[simp]
theorem mem_powerSumSubalgebra_iff [CommSemiring B] [Monoid C] {φ : C →* B} {u : ℕ → B} :
    u ∈ powerSumSubalgebra B φ ↔ IsPowerSum B φ u := by
  let S : Subalgebra B (ℕ → B) :=
    { carrier := {v | IsPowerSum B φ v}
      mul_mem' := fun hv hw ↦ hv.mul hw
      one_mem' := isPowerSum_one B φ
      add_mem' := fun hv hw ↦ hv.add hw
      zero_mem' := isPowerSum_zero B φ
      algebraMap_mem' := fun b ↦ isPowerSum_const φ b }
  have hle : powerSumSubalgebra B φ ≤ S := by
    rw [powerSumSubalgebra_def]
    refine Algebra.adjoin_le ?_
    rintro _ ⟨c, rfl⟩
    exact isPowerSum_pow φ c
  constructor
  · exact fun hu ↦ hle hu
  · rintro ⟨h, b, c, rfl⟩
    have hfun : (fun n : ℕ ↦ ∑ i : Fin h, b i * φ (c i) ^ n) =
        ∑ i : Fin h, algebraMap B (ℕ → B) (b i) * (fun n : ℕ ↦ φ (c i) ^ n) := by
      ext n; simp [Finset.sum_apply]
    rw [hfun, powerSumSubalgebra_def]
    refine Subalgebra.sum_mem _ fun i _ ↦ ?_
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (Algebra.subset_adjoin ⟨c i, rfl⟩)

/-- Every power sum `u` over `φ : C → B` can be represented by a finitely supported function
`p : B →₀ B` whose support lies in `Set.range φ`. -/
theorem exists_finsupp_eq_of_isPowerSum [CommSemiring B] {φ : C → B} {u : ℕ → B}
    (hu : IsPowerSum B φ u) :
    ∃ p : B →₀ B, (∀ c ∈ p.support, c ∈ Set.range φ) ∧
      u = fun n ↦ p.sum fun c b ↦ b * c ^ n := by
  classical
  rcases hu with ⟨h, b, c, rfl⟩
  let p : B →₀ B := ∑ i : Fin h, Finsupp.single (φ (c i)) (b i)
  refine ⟨p, ?_, ?_⟩
  · intro r hr
    have hsub := Finsupp.support_finsetSum (s := (Finset.univ : Finset (Fin h)))
      (f := fun i ↦ Finsupp.single (φ (c i)) (b i)) hr
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hsub
    exact ⟨c i, (Finset.mem_singleton.mp (Finsupp.support_single_subset hi)).symm⟩
  · ext n
    change (∑ i : Fin h, b i * φ (c i) ^ n) = p.sum fun r a ↦ a * r ^ n
    have hsum : p.sum (fun r a ↦ a * r ^ n) =
        ∑ i : Fin h, (Finsupp.single (φ (c i)) (b i)).sum fun r a ↦ a * r ^ n :=
      Finsupp.sum_finsetSum _ _ _ (fun r ↦ zero_mul (r ^ n))
        (fun r a₁ a₂ ↦ add_mul a₁ a₂ (r ^ n))
    rw [hsum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finsupp.sum_single_index (zero_mul _)]

/-- A sequence `u : ℕ → B` is a power sum over `φ` if and only if it is the `Finsupp.sum` of
some finitely supported coefficient map supported on `Set.range φ`. -/
theorem isPowerSum_iff_exists_finsupp [CommSemiring B] {φ : C → B} {u : ℕ → B} :
    IsPowerSum B φ u ↔
      ∃ p : B →₀ B, (∀ c ∈ p.support, c ∈ Set.range φ) ∧
        u = fun n ↦ p.sum fun c b ↦ b * c ^ n := by
  refine ⟨exists_finsupp_eq_of_isPowerSum, ?_⟩
  rintro ⟨p, hsupp, rfl⟩
  classical
  let e : Fin p.support.card ≃ p.support := p.support.equivFin.symm
  let c : Fin p.support.card → C := fun i ↦ Classical.choose (hsupp (e i).1 (e i).2)
  refine ⟨p.support.card, fun i ↦ p (e i).1, c, ?_⟩
  ext n
  have hc (i : Fin p.support.card) : φ (c i) = (e i).1 :=
    Classical.choose_spec (hsupp (e i).1 (e i).2)
  simp_rw [hc]
  rw [Finsupp.sum, ← Finset.sum_coe_sort p.support]
  exact (Equiv.sum_comp e fun x : p.support ↦ p x.1 * x.1 ^ n).symm

/-- A finite set of roots `s : Finset K` is *nondegenerate* (free of opposite pairs) if no two
distinct elements of `s` sum to zero. -/
@[expose] def IsNondegenerateRoots {K : Type*} [Add K] [Zero K] (s : Finset K) : Prop :=
  ∀ r₁ ∈ s, ∀ r₂ ∈ s, r₁ ≠ r₂ → r₁ + r₂ ≠ 0

/-- Definitional expansion of `PaperLib.PowerSum.IsNondegenerateRoots`. -/
theorem isNondegenerateRoots_def {K : Type*} [Add K] [Zero K] (s : Finset K) :
    IsNondegenerateRoots s ↔ ∀ r₁ ∈ s, ∀ r₂ ∈ s, r₁ ≠ r₂ → r₁ + r₂ ≠ 0 :=
  Iff.rfl

/-- Over an additive group, `IsNondegenerateRoots s` means no root equals the negative of another
distinct root in `s`. -/
theorem isNondegenerateRoots_iff_ne_neg {K : Type*} [AddGroup K] (s : Finset K) :
    IsNondegenerateRoots s ↔ ∀ r₁ ∈ s, ∀ r₂ ∈ s, r₁ ≠ r₂ → r₁ ≠ -r₂ := by
  simp [isNondegenerateRoots_def, add_eq_zero_iff_eq_neg]

/-- The empty root set is nondegenerate. -/
@[simp]
theorem isNondegenerateRoots_empty {K : Type*} [Add K] [Zero K] :
    IsNondegenerateRoots (∅ : Finset K) :=
  fun _ h ↦ False.elim (Finset.notMem_empty _ h)

/-- Every singleton root set is nondegenerate. -/
@[simp]
theorem isNondegenerateRoots_singleton {K : Type*} [Add K] [Zero K] (r : K) :
    IsNondegenerateRoots ({r} : Finset K) := by
  intro r₁ h₁ r₂ h₂ hne
  simp only [Finset.mem_singleton] at h₁ h₂
  exact False.elim (hne (h₁.trans h₂.symm))

/-- Nondegeneracy of root sets passes to subsets. -/
theorem IsNondegenerateRoots.mono {K : Type*} [Add K] [Zero K] {s₁ s₂ : Finset K}
    (hsub : s₁ ⊆ s₂) (hs₂ : IsNondegenerateRoots s₂) : IsNondegenerateRoots s₁ :=
  fun r₁ h₁ r₂ h₂ hne ↦ hs₂ r₁ (hsub h₁) r₂ (hsub h₂) hne

/-- Any finite set of strictly positive roots in a partially ordered additive monoid is
nondegenerate. -/
theorem IsNondegenerateRoots.of_pos {K : Type*} [AddMonoid K] [PartialOrder K]
    [AddLeftStrictMono K] {s : Finset K} (hpos : ∀ r ∈ s, 0 < r) :
    IsNondegenerateRoots s :=
  fun r₁ h₁ r₂ h₂ _ ↦ ((hpos r₁ h₁).trans (lt_add_of_pos_right r₁ (hpos r₂ h₂))).ne'

/-- In an additive commutative group with a linear order (`|r| = max r (-r)`), a finite set of
roots is nondegenerate if and only if distinct roots have distinct absolute values. -/
theorem isNondegenerateRoots_iff_injOn_abs {K : Type*} [AddCommGroup K] [LinearOrder K]
    (s : Finset K) :
    IsNondegenerateRoots s ↔ Set.InjOn abs (s : Set K) := by
  rw [isNondegenerateRoots_iff_ne_neg]
  constructor
  · intro hs r₁ hr₁ r₂ hr₂ habs
    by_contra hne
    rcases abs_eq_abs.mp habs with rfl | hneg
    · exact hne rfl
    · exact hs r₁ hr₁ r₂ hr₂ hne hneg
  · intro hinj r₁ hr₁ r₂ hr₂ hne hneg
    exact hne (hinj hr₁ hr₂ (by rw [hneg, abs_neg]))

end BasicPredicate

section LinearIndependence

/-- Distinct nonzero bases in a characteristic-zero integral domain admit no nontrivial power-sum
relation vanishing identically. -/
theorem eq_zero_of_sum_mul_pow_eq_zero {B : Type*} [CommRing B] [IsDomain B] [CharZero B]
    {s : Finset B} {b : B → B} (hs : ∀ θ ∈ s, θ ≠ 0)
    (h : ∀ n : ℕ, ∑ θ ∈ s, b θ * θ ^ n = 0) : ∀ θ ∈ s, b θ = 0 := by
  have hz := TauCeti.eq_zero_of_sum_eval_mul_pow_eq_zero hs
    (p := fun θ ↦ Polynomial.C (b θ)) (fun n ↦ by simpa using h n)
  intro θ hθ
  simpa using congrArg (fun p : Polynomial B ↦ p.coeff 0) (hz θ hθ)

/-- Distinct nonzero bases in a characteristic-zero integral domain admit no nontrivial power-sum
relation vanishing eventually as `n → ∞`. -/
theorem eq_zero_of_eventually_sum_mul_pow_eq_zero {B : Type*} [CommRing B] [IsDomain B]
    [CharZero B] {s : Finset B} {b : B → B} (hs : ∀ θ ∈ s, θ ≠ 0)
    (h : ∀ᶠ n in atTop, ∑ θ ∈ s, b θ * θ ^ n = 0) : ∀ θ ∈ s, b θ = 0 := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  have hshift : ∀ m : ℕ, ∑ θ ∈ s, (b θ * θ ^ N) * θ ^ m = 0 := by
    intro m
    calc
      ∑ θ ∈ s, (b θ * θ ^ N) * θ ^ m = ∑ θ ∈ s, b θ * θ ^ (m + N) := by
        refine Finset.sum_congr rfl fun θ _ ↦ ?_
        rw [mul_assoc, ← pow_add, add_comm N m]
      _ = 0 := hN (m + N) (Nat.le_add_left N m)
  have hbN := eq_zero_of_sum_mul_pow_eq_zero hs hshift
  intro θ hθ
  exact (mul_eq_zero.mp (hbN θ hθ)).resolve_right (pow_ne_zero N (hs θ hθ))

private lemma eventually_pos_of_step_lt {B : Type*} [CommRing B] [LinearOrder B]
    [IsStrictOrderedRing B] {θ₁ : B} (hθ₁ : 0 < θ₁) {u : ℕ → B} {N : ℕ}
    (hstep : ∀ n ≥ N, θ₁ * u n < u (n + 1)) :
    (∀ᶠ n in atTop, 0 < u n) ∨ (∀ᶠ n in atTop, u n < 0) := by
  by_cases hnonneg : ∃ n₀ ≥ N, 0 ≤ u n₀
  · obtain ⟨n₀, hn₀, hu₀⟩ := hnonneg
    have hpos_from (m : ℕ) : 0 < u (n₀ + 1 + m) := by
      induction m with
      | zero => exact lt_of_le_of_lt (mul_nonneg hθ₁.le hu₀) (hstep n₀ hn₀)
      | succ m ih =>
        simpa [Nat.add_assoc] using lt_trans (mul_pos hθ₁ ih) (hstep (n₀ + 1 + m) (by omega))
    left
    refine eventually_atTop.mpr ⟨n₀ + 1, fun n hn ↦ ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    exact hpos_from m
  · push Not at hnonneg
    exact Or.inr (eventually_atTop.mpr ⟨N, hnonneg⟩)

/-- A nontrivial power sum with strictly positive roots over a strictly linearly ordered
commutative ring is eventually strictly positive or eventually strictly negative. -/
theorem eventually_pos_or_neg_sum_mul_pow_of_pos {B : Type*} [CommRing B] [LinearOrder B]
    [IsStrictOrderedRing B] :
    ∀ (k : ℕ) {s : Finset B} {b : B → B}, s.card ≤ k → s.Nonempty →
      (∀ θ ∈ s, 0 < θ) → (∀ θ ∈ s, b θ ≠ 0) →
      (∀ᶠ n in atTop, 0 < ∑ θ ∈ s, b θ * θ ^ n) ∨
        (∀ᶠ n in atTop, ∑ θ ∈ s, b θ * θ ^ n < 0)
  | 0, s, _, hcard, hs, _, _ => by
    exfalso; have := Finset.card_pos.mpr hs; omega
  | k + 1, s, b, hcard, hs, hpos, hb => by
    classical
    let θ₁ : B := s.min' hs
    have hθ₁_mem : θ₁ ∈ s := s.min'_mem hs
    have hθ₁_pos : 0 < θ₁ := hpos θ₁ hθ₁_mem
    let s' : Finset B := s.erase θ₁
    by_cases hs' : s'.Nonempty
    · have hcard' : s'.card ≤ k := by
        have hlt : s'.card < s.card := Finset.card_erase_lt_of_mem hθ₁_mem
        omega
      let b' : B → B := fun θ ↦ b θ * (θ - θ₁)
      have hb' : ∀ θ ∈ s', b' θ ≠ 0 := fun θ hθ ↦ by
        have hmem := Finset.erase_subset _ _ hθ
        have hlt : θ₁ < θ := lt_of_le_of_ne (s.min'_le θ hmem) (Finset.mem_erase.mp hθ).1.symm
        exact mul_ne_zero (hb θ hmem) (sub_pos.mpr hlt).ne'
      let u : ℕ → B := fun n ↦ ∑ θ ∈ s, b θ * θ ^ n
      have hdiff (n : ℕ) : u (n + 1) - θ₁ * u n = ∑ θ ∈ s', b' θ * θ ^ n := by
        have halg : u (n + 1) - θ₁ * u n = ∑ θ ∈ s, b' θ * θ ^ n := by
          simp only [u, b', Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun θ _ ↦ ?_
          rw [pow_succ']; ring
        rw [halg, ← Finset.add_sum_erase s (fun θ ↦ b' θ * θ ^ n) hθ₁_mem]
        simp [b', s']
      rcases eventually_pos_or_neg_sum_mul_pow_of_pos k hcard' hs'
          (fun θ hθ ↦ hpos θ (Finset.erase_subset _ _ hθ)) hb' with hvp | hvn
      · obtain ⟨N, hN⟩ := eventually_atTop.mp hvp
        exact eventually_pos_of_step_lt hθ₁_pos fun n hn ↦ sub_pos.mp (hdiff n ▸ hN n hn)
      · obtain ⟨N, hN⟩ := eventually_atTop.mp hvn
        have hneg := eventually_pos_of_step_lt hθ₁_pos (u := fun n ↦ -u n) fun n hn ↦ by
          have := sub_neg.mp (hdiff n ▸ hN n hn)
          linarith
        exact hneg.symm.imp (fun h ↦ h.mono fun n hn ↦ neg_lt_zero.mp hn)
          (fun h ↦ h.mono fun n hn ↦ neg_pos.mp hn)
    · rw [Finset.not_nonempty_iff_eq_empty] at hs'
      have hs_eq : s = {θ₁} := by
        ext x; constructor
        · intro hx
          by_cases hne : x = θ₁
          · simp [hne]
          · have hmem : x ∈ s' := Finset.mem_erase.mpr ⟨hne, hx⟩
            rw [hs'] at hmem; exact False.elim (Finset.notMem_empty x hmem)
        · intro hx; rw [Finset.mem_singleton] at hx; exact hx ▸ hθ₁_mem
      rcases lt_or_gt_of_ne (hb θ₁ hθ₁_mem) with hneg | hpos_b
      · exact Or.inr (Eventually.of_forall fun n ↦ by
          rw [hs_eq, Finset.sum_singleton]; exact mul_neg_of_neg_of_pos hneg (pow_pos hθ₁_pos n))
      · exact Or.inl (Eventually.of_forall fun n ↦ by
          rw [hs_eq, Finset.sum_singleton]; exact mul_pos hpos_b (pow_pos hθ₁_pos n))

/-- Distinct strictly positive bases in a strictly linearly ordered commutative ring admit no
nontrivial power-sum relation vanishing infinitely often. -/
theorem eq_zero_of_frequently_sum_mul_pow_eq_zero_of_pos {B : Type*} [CommRing B] [LinearOrder B]
    [IsStrictOrderedRing B] {s : Finset B} {b : B → B} (hpos : ∀ θ ∈ s, 0 < θ)
    (hf : ∃ᶠ n in atTop, ∑ θ ∈ s, b θ * θ ^ n = 0) : ∀ θ ∈ s, b θ = 0 := by
  classical
  by_contra hnot
  push Not at hnot
  let t : Finset B := s.filter fun θ ↦ b θ ≠ 0
  have ht_ne : t.Nonempty := by
    obtain ⟨θ, hθ, hbθ⟩ := hnot
    exact ⟨θ, Finset.mem_filter.mpr ⟨hθ, hbθ⟩⟩
  have hsum (n : ℕ) : ∑ θ ∈ s, b θ * θ ^ n = ∑ θ ∈ t, b θ * θ ^ n := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun θ hθs hθt ↦ ?_
    have hb0 : b θ = 0 := by
      by_contra hbne; exact hθt (Finset.mem_filter.mpr ⟨hθs, hbne⟩)
    simp [hb0]
  have hev_nz : ∀ᶠ n in atTop, ∑ θ ∈ s, b θ * θ ^ n ≠ 0 := by
    rcases eventually_pos_or_neg_sum_mul_pow_of_pos t.card le_rfl ht_ne
        (fun θ hθ ↦ hpos θ (Finset.mem_filter.mp hθ).1)
        (fun θ hθ ↦ (Finset.mem_filter.mp hθ).2) with hvp | hvn
    · exact hvp.mono fun n hn ↦ by rw [hsum n]; exact hn.ne'
    · exact hvn.mono fun n hn ↦ by rw [hsum n]; exact hn.ne
  exact hf (by simpa using hev_nz)

/-- If a sequence `u : ℕ → B` agrees with `p.sum (fun c b ↦ b * c ^ n)` for all `n ≥ 1`, then for
every `n : ℕ` it equals `(u 0 - p.sum fun _ b ↦ b) * 0 ^ n + p.sum (fun c b ↦ b * c ^ n)`. -/
theorem eq_zero_pow_add_finsupp_sum_of_eq_ge_one {B : Type*} [CommRing B] {p : B →₀ B}
    {u : ℕ → B} (hu : ∀ n ≥ 1, u n = p.sum fun c b ↦ b * c ^ n) (n : ℕ) :
    u n = (u 0 - p.sum fun _ b ↦ b) * 0 ^ n + p.sum fun c b ↦ b * c ^ n := by
  cases n with
  | zero => simp
  | succ n => rw [zero_pow (Nat.succ_ne_zero n), mul_zero, zero_add]; exact hu _ (Nat.succ_pos n)

/-- Every power sum `u` over a characteristic-zero domain admits a unique finitely supported
coefficient map `p : B →₀ B` supported on nonzero elements of `Set.range φ` such that
`u n = p.sum (fun c b ↦ b * c ^ n)` for all `n ≥ 1`. -/
theorem existsUnique_finsupp_nonzero_eq_of_isPowerSum {B : Type*} [CommRing B] [IsDomain B]
    [CharZero B] {C : Type*} {φ : C → B} {u : ℕ → B} (hu : IsPowerSum B φ u) :
    ∃! p : B →₀ B, (∀ c ∈ p.support, c ≠ 0 ∧ c ∈ Set.range φ) ∧
      ∀ n ≥ 1, u n = p.sum fun c b ↦ b * c ^ n := by
  classical
  obtain ⟨q, hq_supp, rfl⟩ := exists_finsupp_eq_of_isPowerSum hu
  let p : B →₀ B := q.erase 0
  have hsplit_eq (n : ℕ) (hn : n ≥ 1) :
      q.sum (fun c b ↦ b * c ^ n) = p.sum (fun c b ↦ b * c ^ n) := by
    have hsplit := Finsupp.add_sum_erase' q 0 (fun c b ↦ b * c ^ n) (fun _ ↦ zero_mul _)
    have hz : q 0 * (0 : B) ^ n = 0 := by rw [zero_pow (Nat.pos_iff_ne_zero.mp hn), mul_zero]
    rw [← hsplit, hz, zero_add]
  refine ⟨p, ⟨fun c hc ↦ ?_, hsplit_eq⟩, ?_⟩
  · have hc' := Finset.mem_erase.mp (Finsupp.support_erase.subset hc)
    exact ⟨hc'.1, hq_supp c hc'.2⟩
  · rintro p' ⟨hp'_supp, hp'_eq⟩
    let s : Finset B := p'.support ∪ p.support
    have hs : ∀ θ ∈ s, θ ≠ 0 := by
      intro θ hθ
      rcases Finset.mem_union.mp hθ with h1 | h2
      · exact (hp'_supp θ h1).1
      · exact (Finset.mem_erase.mp (Finsupp.support_erase.subset h2)).1
    have hev : ∀ᶠ n in atTop, ∑ θ ∈ s, (p' θ - p θ) * θ ^ n = 0 := by
      refine eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
      have h1 : p'.sum (fun c b ↦ b * c ^ n) = ∑ θ ∈ s, p' θ * θ ^ n :=
        Finsupp.sum_of_support_subset p' Finset.subset_union_left _ (fun _ _ ↦ zero_mul _)
      have h2 : p.sum (fun c b ↦ b * c ^ n) = ∑ θ ∈ s, p θ * θ ^ n :=
        Finsupp.sum_of_support_subset p Finset.subset_union_right _ (fun _ _ ↦ zero_mul _)
      simp_rw [sub_mul, Finset.sum_sub_distrib, ← h1, ← h2, ← hp'_eq n hn, ← hsplit_eq n hn,
        sub_self]
    have hdiff := eq_zero_of_eventually_sum_mul_pow_eq_zero hs hev
    ext c
    by_cases hc : c ∈ s
    · exact sub_eq_zero.mp (hdiff c hc)
    · rw [Finsupp.notMem_support_iff.mp (fun h ↦ hc (Finset.mem_union_left _ h)),
        Finsupp.notMem_support_iff.mp (fun h ↦ hc (Finset.mem_union_right _ h))]

/-- If `0 ∉ Set.range φ`, the unique nonzero-root `Finsupp` of a power sum `u` over `φ`
represents `u n` at every `n : ℕ` including `n = 0`. -/
theorem eq_finsupp_sum_of_zero_notMem_range {B : Type*} [CommRing B] [IsDomain B] [CharZero B]
    {C : Type*} {φ : C → B} (h0 : (0 : B) ∉ Set.range φ) {u : ℕ → B}
    (hu : IsPowerSum B φ u) :
    ∃! p : B →₀ B, (∀ c ∈ p.support, c ≠ 0 ∧ c ∈ Set.range φ) ∧
      ∀ n : ℕ, u n = p.sum fun c b ↦ b * c ^ n := by
  obtain ⟨q, hq_supp, hq_eq⟩ := exists_finsupp_eq_of_isPowerSum hu
  have hq0 : ∀ c ∈ q.support, c ≠ 0 ∧ c ∈ Set.range φ := fun c hc ↦
    ⟨fun hcz ↦ h0 (hcz ▸ hq_supp c hc), hq_supp c hc⟩
  obtain ⟨p, hp_prop, hp_uniq⟩ := existsUnique_finsupp_nonzero_eq_of_isPowerSum hu
  have hqp : q = p := hp_uniq q ⟨hq0, fun n _ ↦ by rw [hq_eq]⟩
  refine ⟨p, ⟨hp_prop.1, fun n ↦ ?_⟩, fun p' hp' ↦ hp_uniq p' ⟨hp'.1, fun n _ ↦ hp'.2 n⟩⟩
  rw [← hqp, hq_eq]

/-- Over a strictly linearly ordered commutative ring, every power sum `u` over `φ` can be written
with strictly decreasing nonzero roots `d : Fin H → B` (and nonzero coefficients `b : Fin H → B`)
plus an explicit `b₀ * 0 ^ n` term. -/
theorem exists_strictAnti_eq_of_isPowerSum {B : Type*} [CommRing B] [LinearOrder B]
    [IsStrictOrderedRing B] {C : Type*} {φ : C → B} {u : ℕ → B} (hu : IsPowerSum B φ u) :
    ∃ (H : ℕ) (b₀ : B) (b d : Fin H → B),
      StrictAnti d ∧ (∀ i, d i ≠ 0) ∧ (∀ i, b i ≠ 0) ∧ (∀ i, d i ∈ Set.range φ) ∧
        ∀ n : ℕ, u n = b₀ * 0 ^ n + ∑ i, b i * d i ^ n := by
  obtain ⟨p, ⟨hp_supp, hp_eq⟩, _⟩ := existsUnique_finsupp_nonzero_eq_of_isPowerSum hu
  let H : ℕ := p.support.card
  let emb := p.support.orderEmbOfFin rfl
  let d : Fin H → B := fun i ↦ emb (Fin.rev i)
  have hd_mem (i : Fin H) : d i ∈ p.support := Finset.orderEmbOfFin_mem p.support rfl _
  refine ⟨H, u 0 - p.sum fun _ a ↦ a, fun i ↦ p (d i), d,
    fun _ _ hij ↦ emb.strictMono (Fin.rev_lt_rev.mpr hij),
    fun i ↦ (hp_supp _ (hd_mem i)).1, fun i ↦ Finsupp.mem_support_iff.mp (hd_mem i),
    fun i ↦ (hp_supp _ (hd_mem i)).2, fun n ↦ ?_⟩
  rw [eq_zero_pow_add_finsupp_sum_of_eq_ge_one hp_eq n]
  congr 1
  rw [Finsupp.sum, ← Finset.sum_coe_sort p.support]
  have h1 : (∑ x : p.support, p x.1 * x.1 ^ n) = ∑ j : Fin H, p (emb j) * emb j ^ n :=
    (Equiv.sum_comp (p.support.orderIsoOfFin rfl).toEquiv
      fun x : p.support ↦ p x.1 * x.1 ^ n).symm
  rw [h1]
  exact (Equiv.sum_comp Fin.revPerm fun j : Fin H ↦ p (emb j) * emb j ^ n).symm

/-- Over a strictly linearly ordered commutative ring, every power sum `u` whose parameterization
`φ : C → B` takes only nonnegative values admits a canonical representation with strictly
decreasing strictly positive roots `d : Fin H → B` and nonzero coefficients `b : Fin H → B`,
allowing `H = 0`. -/
theorem exists_strictAnti_pos_eq_of_isPowerSum_nonneg {B : Type*} [CommRing B] [LinearOrder B]
    [IsStrictOrderedRing B] {C : Type*} {φ : C → B} (hφ : ∀ c, 0 ≤ φ c) {u : ℕ → B}
    (hu : IsPowerSum B φ u) :
    ∃ (H : ℕ) (b₀ : B) (b d : Fin H → B),
      StrictAnti d ∧ (∀ i, 0 < d i) ∧ (∀ i, b i ≠ 0) ∧ (∀ i, d i ∈ Set.range φ) ∧
        ∀ n : ℕ, u n = b₀ * 0 ^ n + ∑ i, b i * d i ^ n := by
  obtain ⟨H, b₀, b, d, hd_anti, hd_ne, hb_ne, hd_rng, hu_eq⟩ :=
    exists_strictAnti_eq_of_isPowerSum hu
  refine ⟨H, b₀, b, d, hd_anti, fun i ↦ ?_, hb_ne, hd_rng, hu_eq⟩
  obtain ⟨c, hc⟩ := hd_rng i
  exact lt_of_le_of_ne (hc ▸ hφ c) (hd_ne i).symm

/-- Splitting an arbitrary power sum `u : ℕ → B` into even and odd indices (`2 * m + r`) reduces
every power sum in `Bℰ_B` to canonical ordered positive-root form. -/
theorem exists_strictAnti_pos_parity_eq_of_isPowerSum {B : Type*} [CommRing B] [LinearOrder B]
    [IsStrictOrderedRing B] {u : ℕ → B} (hu : IsPowerSum B id u) (r : ℕ) :
    ∃ (H : ℕ) (b₀ : B) (b d : Fin H → B),
      StrictAnti d ∧ (∀ i, 0 < d i) ∧ (∀ i, b i ≠ 0) ∧
        ∀ m : ℕ, u (2 * m + r) = b₀ * 0 ^ m + ∑ i, b i * d i ^ m := by
  have hsub : IsPowerSum B (Subtype.val : {x : B // 0 ≤ x} → B) (fun m ↦ u (2 * m + r)) := by
    rcases hu with ⟨h, c_coeff, c_root, rfl⟩
    refine ⟨h, fun i ↦ c_coeff i * c_root i ^ r,
      fun i ↦ ⟨c_root i ^ 2, sq_nonneg (c_root i)⟩, ?_⟩
    ext m
    simp only [id_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [pow_add, pow_mul]; ring
  obtain ⟨H, b₀, b, d, hd_anti, hd_pos, hb_ne, _, hu_eq⟩ :=
    exists_strictAnti_pos_eq_of_isPowerSum_nonneg (fun x : {x : B // 0 ≤ x} ↦ x.2) hsub
  exact ⟨H, b₀, b, d, hd_anti, hd_pos, hb_ne, hu_eq⟩

end LinearIndependence

section RationalDenom

private noncomputable def nonzeroRootFinsupp (ξ : ℕ → ℚ) : ℚ →₀ ℚ := by
  classical
  exact if h : IsPowerSum ℚ id ξ then
    Classical.choose (existsUnique_finsupp_nonzero_eq_of_isPowerSum h)
  else 0

private theorem nonzeroRootFinsupp_spec {ξ : ℕ → ℚ} (hξ : IsPowerSum ℚ id ξ) :
    (∀ c ∈ (nonzeroRootFinsupp ξ).support, c ≠ 0) ∧
      ∀ n ≥ 1, ξ n = (nonzeroRootFinsupp ξ).sum fun c b ↦ b * c ^ n := by
  classical
  have hspec := Classical.choose_spec (existsUnique_finsupp_nonzero_eq_of_isPowerSum hξ)
  simp only [nonzeroRootFinsupp, hξ, ↓reduceDIte]
  exact ⟨fun c hc ↦ (hspec.1.1 c hc).1, hspec.1.2⟩

private theorem nonzeroRootFinsupp_unique {ξ : ℕ → ℚ} (hξ : IsPowerSum ℚ id ξ)
    {p : ℚ →₀ ℚ} (hp0 : ∀ c ∈ p.support, c ≠ 0)
    (hpeq : ∀ n ≥ 1, ξ n = p.sum fun c b ↦ b * c ^ n) : p = nonzeroRootFinsupp ξ := by
  classical
  have hspec := Classical.choose_spec (existsUnique_finsupp_nonzero_eq_of_isPowerSum hξ)
  simp only [nonzeroRootFinsupp, hξ, ↓reduceDIte]
  exact hspec.2 p ⟨fun c hc ↦ ⟨hp0 c hc, ⟨c, rfl⟩⟩, hpeq⟩

/-- The finite set of nonzero characteristic roots of a rational power sum `ξ : ℕ → ℚ` (and `∅`
if `ξ` is not a power sum in `ℚℰ_ℚ`). -/
noncomputable def nonzeroRootSupport (ξ : ℕ → ℚ) : Finset ℚ :=
  (nonzeroRootFinsupp ξ).support

/-- Every element in `nonzeroRootSupport ξ` is nonzero. -/
theorem ne_zero_of_mem_nonzeroRootSupport {ξ : ℕ → ℚ} {c : ℚ}
    (hc : c ∈ nonzeroRootSupport ξ) : c ≠ 0 := by
  classical
  by_cases hξ : IsPowerSum ℚ id ξ
  · exact (nonzeroRootFinsupp_spec hξ).1 c hc
  · simp [nonzeroRootSupport, nonzeroRootFinsupp, hξ] at hc

/-- If `ξ` is a power sum over `φ : C → ℚ`, then every root in `nonzeroRootSupport ξ` lies in
`Set.range φ`. -/
theorem mem_range_of_mem_nonzeroRootSupport {C : Type*} {φ : C → ℚ} {ξ : ℕ → ℚ}
    (hξ : IsPowerSum ℚ φ ξ) {c : ℚ} (hc : c ∈ nonzeroRootSupport ξ) : c ∈ Set.range φ := by
  have hξid : IsPowerSum ℚ id ξ := hξ.of_comp (g := φ)
  obtain ⟨p, hp_prop, _⟩ := existsUnique_finsupp_nonzero_eq_of_isPowerSum hξ
  have hpeq : p = nonzeroRootFinsupp ξ :=
    nonzeroRootFinsupp_unique hξid (fun r hr ↦ (hp_prop.1 r hr).1) hp_prop.2
  rw [nonzeroRootSupport, ← hpeq] at hc
  exact (hp_prop.1 c hc).2

/-- Characterization of `nonzeroRootSupport ξ` from any nonzero-root `Finsupp` matching `ξ` on
`n ≥ 1`. -/
theorem nonzeroRootSupport_eq_of_finsupp {ξ : ℕ → ℚ} (hξ : IsPowerSum ℚ id ξ) {p : ℚ →₀ ℚ}
    (hp0 : ∀ c ∈ p.support, c ≠ 0) (hpeq : ∀ n ≥ 1, ξ n = p.sum fun c b ↦ b * c ^ n) :
    nonzeroRootSupport ξ = p.support := by
  rw [nonzeroRootSupport, ← nonzeroRootFinsupp_unique hξ hp0 hpeq]

/-- If `ξ` is not a power sum in `ℚℰ_ℚ`, then `nonzeroRootSupport ξ = ∅`. -/
theorem nonzeroRootSupport_eq_empty_of_not_isPowerSum {ξ : ℕ → ℚ}
    (hξ : ¬ IsPowerSum ℚ id ξ) : nonzeroRootSupport ξ = ∅ := by
  classical
  simp [nonzeroRootSupport, nonzeroRootFinsupp, hξ]

/-- Every `ξ ∈ ℚℰ_ℚ` admits a coefficient `Finsupp` whose support is `nonzeroRootSupport ξ`. -/
theorem exists_finsupp_support_eq_nonzeroRootSupport {ξ : ℕ → ℚ} (hξ : IsPowerSum ℚ id ξ) :
    ∃ p : ℚ →₀ ℚ, p.support = nonzeroRootSupport ξ ∧ (∀ c ∈ p.support, c ≠ 0) ∧
      ∀ n ≥ 1, ξ n = p.sum fun c b ↦ b * c ^ n :=
  ⟨nonzeroRootFinsupp ξ, rfl, nonzeroRootFinsupp_spec hξ⟩

/-- For the zero sequence, `nonzeroRootSupport 0 = ∅`. -/
@[simp]
theorem nonzeroRootSupport_zero : nonzeroRootSupport 0 = ∅ :=
  nonzeroRootSupport_eq_of_finsupp (isPowerSum_zero ℚ id) (p := 0) (by simp) fun _ _ ↦ by simp

/-- Canonical ordered positive-root representation for a rational power sum `ξ ∈ ℚℰ_ℚ` whose
nonzero roots are positive. -/
theorem exists_strictAnti_pos_eq_of_isPowerSum_rat {ξ : ℕ → ℚ} (hξ : IsPowerSum ℚ id ξ)
    (hpos : ∀ c ∈ nonzeroRootSupport ξ, 0 < c) :
    ∃ (H : ℕ) (b₀ : ℚ) (b d : Fin H → ℚ),
      StrictAnti d ∧ (∀ i, 0 < d i) ∧ (∀ i, b i ≠ 0) ∧
        ∀ n : ℕ, ξ n = b₀ * 0 ^ n + ∑ i, b i * d i ^ n := by
  obtain ⟨H, b₀, b, d, hd_anti, hd_ne, hb_ne, _, hξ_eq⟩ := exists_strictAnti_eq_of_isPowerSum hξ
  let p : ℚ →₀ ℚ := ∑ i : Fin H, Finsupp.single (d i) (b i)
  have hp_apply (i : Fin H) : p (d i) = b i := by
    rw [Finsupp.finsetSum_apply, Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hd_anti.injective.ne hji]
    · simp
  have hp_supp : p.support = Finset.univ.image d := by
    ext x; constructor
    · intro hx
      have hsub := Finsupp.support_finsetSum (s := (Finset.univ : Finset (Fin H)))
        (f := fun i ↦ Finsupp.single (d i) (b i)) hx
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hsub
      exact Finset.mem_image.mpr
        ⟨i, Finset.mem_univ i, (Finset.mem_singleton.mp (Finsupp.support_single_subset hi)).symm⟩
    · intro hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      rw [Finsupp.mem_support_iff, hp_apply i]; exact hb_ne i
  have hp0 : ∀ c ∈ p.support, c ≠ 0 := by
    intro c hc; rw [hp_supp] at hc
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hc; exact hd_ne i
  have hpeq : ∀ n ≥ 1, ξ n = p.sum fun c a ↦ a * c ^ n := by
    intro n hn
    rw [hξ_eq n, zero_pow (Nat.pos_iff_ne_zero.mp hn), mul_zero, zero_add]
    have hsum : p.sum (fun c a ↦ a * c ^ n) =
        ∑ i : Fin H, (Finsupp.single (d i) (b i)).sum fun c a ↦ a * c ^ n :=
      Finsupp.sum_finsetSum _ _ _ (fun r ↦ zero_mul (r ^ n))
        (fun r a₁ a₂ ↦ add_mul a₁ a₂ (r ^ n))
    rw [hsum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finsupp.sum_single_index (zero_mul _)]
  have hsupp_eq := nonzeroRootSupport_eq_of_finsupp hξ hp0 hpeq
  refine ⟨H, b₀, b, d, hd_anti, fun i ↦ hpos (d i) ?_, hb_ne, hξ_eq⟩
  rw [hsupp_eq, hp_supp]
  exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩

/-- The minimal positive integer denominator clearing all nonzero characteristic roots of
`ξ : ℕ → ℚ`, defined as the least common multiple of `Rat.den` over `nonzeroRootSupport ξ`. -/
@[expose] noncomputable def powerSumDenom (ξ : ℕ → ℚ) : ℕ :=
  (nonzeroRootSupport ξ).lcm Rat.den

/-- Definitional formula for `PaperLib.PowerSum.powerSumDenom`. -/
theorem powerSumDenom_def (ξ : ℕ → ℚ) :
    powerSumDenom ξ = (nonzeroRootSupport ξ).lcm Rat.den :=
  rfl

/-- For the zero sequence, `powerSumDenom 0 = 1`. -/
@[simp]
theorem powerSumDenom_zero : powerSumDenom 0 = 1 := by
  simp [powerSumDenom_def]

/-- `powerSumDenom ξ` is strictly positive for every sequence `ξ : ℕ → ℚ`. -/
theorem powerSumDenom_pos (ξ : ℕ → ℚ) : 0 < powerSumDenom ξ := by
  rw [powerSumDenom_def, Nat.pos_iff_ne_zero, Finset.lcm_ne_zero_iff]
  exact fun q _ ↦ q.den_nz

/-- `1 ≤ powerSumDenom ξ` for every sequence `ξ : ℕ → ℚ`. -/
theorem one_le_powerSumDenom (ξ : ℕ → ℚ) : 1 ≤ powerSumDenom ξ :=
  powerSumDenom_pos ξ

/-- Every nonzero characteristic root `c ∈ nonzeroRootSupport ξ` has denominator dividing
`powerSumDenom ξ`. -/
theorem den_dvd_powerSumDenom {ξ : ℕ → ℚ} {c : ℚ} (hc : c ∈ nonzeroRootSupport ξ) :
    c.den ∣ powerSumDenom ξ :=
  Finset.dvd_lcm hc

/-- For `ξ ∈ ℚℰ_ℚ` and a positive integer `D`, the rescaled sequence `n ↦ D^n * ξ n` lies in
`ℚℰ_ℤ` if and only if `powerSumDenom ξ ∣ D`. -/
theorem isPowerSum_int_mul_pow_iff {ξ : ℕ → ℚ} (hξ : IsPowerSum ℚ id ξ) {D : ℕ}
    (hD : 0 < D) :
    IsPowerSum ℚ (Int.castRingHom ℚ) (fun n ↦ (D : ℚ) ^ n * ξ n) ↔ powerSumDenom ξ ∣ D := by
  classical
  let p : ℚ →₀ ℚ := nonzeroRootFinsupp ξ
  obtain ⟨hp0, hpeq⟩ := nonzeroRootFinsupp_spec hξ
  constructor
  · intro hη
    obtain ⟨q, ⟨hq_supp, hq_eq⟩, _⟩ := existsUnique_finsupp_nonzero_eq_of_isPowerSum hη
    let f : ℚ ↪ ℚ := ⟨fun c ↦ (D : ℚ) * c, mul_right_injective₀ (Nat.cast_ne_zero.mpr hD.ne')⟩
    let p' : ℚ →₀ ℚ := p.embDomain f
    have hp'_supp : ∀ d ∈ p'.support, d ≠ 0 ∧ d ∈ Set.range (id : ℚ → ℚ) := by
      intro d hd
      rw [Finsupp.support_embDomain, Finset.mem_map] at hd
      obtain ⟨c, hc, rfl⟩ := hd
      exact ⟨mul_ne_zero (Nat.cast_ne_zero.mpr hD.ne') (hp0 c hc), ⟨_, rfl⟩⟩
    have hp'_eq : ∀ n ≥ 1, (D : ℚ) ^ n * ξ n = p'.sum fun d b ↦ b * d ^ n := by
      intro n hn
      rw [hpeq n hn, Finsupp.sum, Finset.mul_sum, Finsupp.sum_embDomain]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      simp [f, mul_pow]; ring
    have hη_id : IsPowerSum ℚ id (fun n ↦ (D : ℚ) ^ n * ξ n) := hη.of_comp (g := Int.castRingHom ℚ)
    obtain ⟨_, _, huniq⟩ := existsUnique_finsupp_nonzero_eq_of_isPowerSum hη_id
    have hp'_eq_q : p' = q := (huniq p' ⟨hp'_supp, hp'_eq⟩).trans
      (huniq q ⟨fun d hd ↦ ⟨(hq_supp d hd).1, ⟨d, rfl⟩⟩, hq_eq⟩).symm
    rw [powerSumDenom_def]
    refine Finset.lcm_dvd fun c hc ↦ ?_
    have hmem_p' : f c ∈ p'.support := by
      rw [Finsupp.support_embDomain]; exact Finset.mem_map.mpr ⟨c, hc, rfl⟩
    rw [hp'_eq_q] at hmem_p'
    obtain ⟨m, hm⟩ := (hq_supp (f c) hmem_p').2
    change ((m : ℤ) : ℚ) = (D : ℚ) * c at hm
    have hmul : (m : ℤ) * (c.den : ℤ) = (D : ℤ) * c.num := by
      have hq : (m : ℚ) * (c.den : ℚ) = (D : ℚ) * c.num := by
        calc (m : ℚ) * (c.den : ℚ) = (D : ℚ) * (c * (c.den : ℚ)) := by rw [hm]; ring
          _ = (D : ℚ) * c.num := by rw [Rat.mul_den_eq_num]
      exact_mod_cast hq
    have hdvd_nat : c.den ∣ D * c.num.natAbs := by
      have h := congrArg Int.natAbs hmul
      rw [Int.natAbs_mul, Int.natAbs_natCast, mul_comm, Int.natAbs_mul, Int.natAbs_natCast] at h
      exact ⟨m.natAbs, h.symm⟩
    exact c.reduced.symm.dvd_of_dvd_mul_right hdvd_nat
  · intro hdvd
    have hmul_int (c : ℚ) (hc : c ∈ nonzeroRootSupport ξ) :
        ∃ m : ℤ, ((m : ℤ) : ℚ) = (D : ℚ) * c := by
      obtain ⟨k, hk⟩ := (den_dvd_powerSumDenom hc).trans hdvd
      refine ⟨(k : ℤ) * c.num, ?_⟩
      calc (((k : ℤ) * c.num : ℤ) : ℚ) = (k : ℚ) * (c * c.den) := by
            push_cast; rw [Rat.mul_den_eq_num]
        _ = ((c.den * k : ℕ) : ℚ) * c := by push_cast; ring
        _ = (D : ℚ) * c := by rw [← hk]
    let b₀ : ℚ := ξ 0 - p.sum fun _ a ↦ a
    have hall (n : ℕ) :
        (D : ℚ) ^ n * ξ n =
          b₀ * ((0 : ℤ) : ℚ) ^ n +
            ∑ c ∈ nonzeroRootSupport ξ, p c * ((D : ℚ) * c) ^ n := by
      rw [eq_zero_pow_add_finsupp_sum_of_eq_ge_one hpeq n, mul_add]
      congr 1
      · cases n <;> simp [b₀, p]
      · change (D : ℚ) ^ n * ∑ c ∈ nonzeroRootSupport ξ, p c * c ^ n = _
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [mul_pow]; ring
    have hfun : (fun n ↦ ∑ c ∈ nonzeroRootSupport ξ, p c * ((D : ℚ) * c) ^ n) =
        ∑ c ∈ nonzeroRootSupport ξ, fun n ↦ p c * ((D : ℚ) * c) ^ n := by
      ext n; simp
    have hmain : IsPowerSum ℚ (Int.castRingHom ℚ)
        (fun n ↦ ∑ c ∈ nonzeroRootSupport ξ, p c * ((D : ℚ) * c) ^ n) := by
      rw [hfun]
      refine IsPowerSum.finset_sum (nonzeroRootSupport ξ) fun c hc ↦ ?_
      obtain ⟨m, hm⟩ := hmul_int c hc
      simpa [← hm] using isPowerSum_mul_pow (Int.castRingHom ℚ) (p c) m
    have hb₀ : IsPowerSum ℚ (Int.castRingHom ℚ) (fun n ↦ b₀ * ((0 : ℤ) : ℚ) ^ n) :=
      isPowerSum_mul_pow (Int.castRingHom ℚ) b₀ 0
    convert hb₀.add hmain using 1
    ext n
    simpa [Pi.add_apply] using hall n

/-- `powerSumDenom ξ` is the least positive integer `D` making `n ↦ D^n * ξ n` lie in `ℚℰ_ℤ`. -/
theorem powerSumDenom_le_of_isPowerSum_int_mul_pow {ξ : ℕ → ℚ} (hξ : IsPowerSum ℚ id ξ)
    {D : ℕ} (hD : 0 < D) (h : IsPowerSum ℚ (Int.castRingHom ℚ) (fun n ↦ (D : ℚ) ^ n * ξ n)) :
    powerSumDenom ξ ≤ D :=
  Nat.le_of_dvd hD ((isPowerSum_int_mul_pow_iff hξ hD).mp h)

/-- A rational power sum `ξ ∈ ℚℰ_ℚ` belongs to `ℚℰ_ℤ` if and only if `powerSumDenom ξ = 1`. -/
theorem powerSumDenom_eq_one_iff {ξ : ℕ → ℚ} (hξ : IsPowerSum ℚ id ξ) :
    powerSumDenom ξ = 1 ↔ IsPowerSum ℚ (Int.castRingHom ℚ) ξ := by
  have h1 := isPowerSum_int_mul_pow_iff hξ Nat.one_pos
  simpa using h1.symm

end RationalDenom

section Asymptotics

/-- If `d : Fin H → ℝ` (`H ≥ 1`) has a unique dominant root at index `0` (`d 0 ≠ 0` and
`|d i| < |d 0|` for all `i ≠ 0`), then `‖∑ i, b i * (d i : ℂ) ^ m‖ / |d 0| ^ m → ‖b 0‖`. -/
theorem tendsto_norm_div_dominant_pow {H : ℕ} [NeZero H] {d : Fin H → ℝ}
    (hdom : ∀ i ≠ 0, |d i| < |d 0|) (hd0 : d 0 ≠ 0) (b : Fin H → ℂ) :
    Tendsto (fun m ↦ ‖∑ i, b i * (d i : ℂ) ^ m‖ / |d 0| ^ m) atTop (𝓝 ‖b 0‖) := by
  have hd0_c : (d 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd0
  have hd0_abs_pos : 0 < |d 0| := abs_pos.mpr hd0
  have hterm (i : Fin H) (hi : i ≠ 0) :
      Tendsto (fun m : ℕ ↦ b i * ((d i : ℂ) / (d 0 : ℂ)) ^ m) atTop (𝓝 0) := by
    have hnorm : ‖(d i : ℂ) / (d 0 : ℂ)‖ < 1 := by
      rw [norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        div_lt_one hd0_abs_pos]
      exact hdom i hi
    simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hnorm).const_mul (b i)
  have hsum : Tendsto (fun m : ℕ ↦ b 0 + ∑ i ∈ Finset.univ.erase 0,
      b i * ((d i : ℂ) / (d 0 : ℂ)) ^ m) atTop (𝓝 (b 0)) := by
    have htail : Tendsto (fun m : ℕ ↦ ∑ i ∈ Finset.univ.erase 0,
        b i * ((d i : ℂ) / (d 0 : ℂ)) ^ m) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum (Finset.univ.erase 0) fun i hi ↦
        hterm i (Finset.ne_of_mem_erase hi)
    simpa using tendsto_const_nhds.add htail
  refine (hsum.norm).congr fun m ↦ ?_
  have hpow0 : (d 0 : ℂ) ^ m ≠ 0 := pow_ne_zero m hd0_c
  have hdiv : (∑ i : Fin H, b i * (d i : ℂ) ^ m) / (d 0 : ℂ) ^ m =
      b 0 + ∑ i ∈ Finset.univ.erase 0, b i * ((d i : ℂ) / (d 0 : ℂ)) ^ m := by
    rw [← Finset.add_sum_erase Finset.univ (fun i ↦ b i * (d i : ℂ) ^ m) (Finset.mem_univ 0),
      add_div, mul_div_cancel_right₀ _ hpow0, div_eq_mul_inv, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [div_pow, div_eq_mul_inv, mul_assoc]
  rw [← hdiv, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs]

/-- Specialization of `PaperLib.PowerSum.tendsto_norm_div_dominant_pow` to strictly decreasing
positive real roots `d : Fin H → ℝ`. -/
theorem tendsto_norm_div_dominant_pow_of_strictAnti_pos {H : ℕ} [NeZero H] {d : Fin H → ℝ}
    (hd : StrictAnti d) (hpos : ∀ i, 0 < d i) (b : Fin H → ℂ) :
    Tendsto (fun m ↦ ‖∑ i, b i * (d i : ℂ) ^ m‖ / (d 0) ^ m) atTop (𝓝 ‖b 0‖) := by
  have hdom : ∀ i ≠ 0, |d i| < |d 0| := fun i hi ↦ by
    rw [abs_of_pos (hpos i), abs_of_pos (hpos 0)]
    exact hd (Fin.pos_iff_ne_zero.mpr hi)
  simpa [abs_of_pos (hpos 0)] using tendsto_norm_div_dominant_pow hdom (hpos 0).ne' b

/-- If `d : Fin H → ℝ` (`H ≥ 1`) has a unique dominant root at index `0` (`d 0 ≠ 0` and
`|d i| < |d 0|` for `i ≠ 0`) and `b 0 ≠ 0`, then eventually
`(1 / 2) * ‖b 0‖ * |d 0| ^ m ≤ ‖∑ i, b i * (d i : ℂ) ^ m‖ ≤ 2 * ‖b 0‖ * |d 0| ^ m`. -/
theorem eventually_norm_between_dominant {H : ℕ} [NeZero H] {d : Fin H → ℝ}
    (hdom : ∀ i ≠ 0, |d i| < |d 0|) (hd0 : d 0 ≠ 0) {b : Fin H → ℂ} (hb0 : b 0 ≠ 0) :
    ∀ᶠ m in atTop,
      (1 / 2 : ℝ) * ‖b 0‖ * |d 0| ^ m ≤ ‖∑ i, b i * (d i : ℂ) ^ m‖ ∧
        ‖∑ i, b i * (d i : ℂ) ^ m‖ ≤ 2 * ‖b 0‖ * |d 0| ^ m := by
  have hb0_pos : 0 < ‖b 0‖ := norm_pos_iff.mpr hb0
  have hd0_pow_pos (m : ℕ) : 0 < |d 0| ^ m := pow_pos (abs_pos.mpr hd0) m
  have ht := tendsto_norm_div_dominant_pow hdom hd0 b
  have h1 : (1 / 2 : ℝ) * ‖b 0‖ < ‖b 0‖ := by linarith
  have h2 : ‖b 0‖ < 2 * ‖b 0‖ := by linarith
  have hlow : ∀ᶠ m in atTop, (1 / 2 : ℝ) * ‖b 0‖ ≤ ‖∑ i, b i * (d i : ℂ) ^ m‖ / |d 0| ^ m :=
    ht.eventually (le_mem_nhds h1)
  have hhigh : ∀ᶠ m in atTop, ‖∑ i, b i * (d i : ℂ) ^ m‖ / |d 0| ^ m ≤ 2 * ‖b 0‖ :=
    ht.eventually (ge_mem_nhds h2)
  filter_upwards [hlow, hhigh] with m hm1 hm2
  exact ⟨(le_div_iff₀ (hd0_pow_pos m)).mp hm1, (div_le_iff₀ (hd0_pow_pos m)).mp hm2⟩

/-- A complex power sum with `H ≥ 1` nonzero real roots of pairwise distinct absolute values and
nonzero coefficients is eventually nonzero. -/
theorem eventually_ne_zero_of_distinct_abs {H : ℕ} (hH : 1 ≤ H) {b : Fin H → ℂ}
    (hb : ∀ i, b i ≠ 0) {d : Fin H → ℝ} (hd0 : ∀ i, d i ≠ 0)
    (hd : ∀ i j, i ≠ j → |d i| ≠ |d j|) :
    ∀ᶠ n in atTop, ∑ i, b i * (d i : ℂ) ^ n ≠ 0 := by
  have hne : NeZero H := ⟨by omega⟩
  have huniv : (Finset.univ : Finset (Fin H)).Nonempty := ⟨0, Finset.mem_univ 0⟩
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i ↦ |d i|) huniv
  let σ : Fin H ≃ Fin H := Equiv.swap 0 i₀
  let d' : Fin H → ℝ := d ∘ σ
  let b' : Fin H → ℂ := b ∘ σ
  have hdom : ∀ i ≠ 0, |d' i| < |d' 0| := fun i hi ↦ by
    have hσne : σ i ≠ i₀ := fun heq ↦ hi (σ.injective (heq.trans (by simp [σ])))
    simpa [d', σ] using lt_of_le_of_ne (hi₀ (σ i) (Finset.mem_univ _)) (hd (σ i) i₀ hσne)
  have hd'0 : d' 0 ≠ 0 := by simpa [d', σ] using hd0 i₀
  have hb'0 : b' 0 ≠ 0 := by simpa [b', σ] using hb i₀
  filter_upwards [eventually_norm_between_dominant hdom hd'0 hb'0] with n ⟨hlow, _⟩
  have hsum_eq : ∑ i, b' i * (d' i : ℂ) ^ n = ∑ i, b i * (d i : ℂ) ^ n :=
    Equiv.sum_comp σ fun i ↦ b i * (d i : ℂ) ^ n
  have hpos_low : 0 < (1 / 2 : ℝ) * ‖b' 0‖ * |d' 0| ^ n := by positivity
  rw [← hsum_eq]
  exact norm_pos_iff.mp (lt_of_lt_of_le hpos_low hlow)

/-- Rational specialization of `PaperLib.PowerSum.eventually_ne_zero_of_distinct_abs`. -/
theorem eventually_ne_zero_of_distinct_abs_rat {H : ℕ} (hH : 1 ≤ H) {b : Fin H → ℚ}
    (hb : ∀ i, b i ≠ 0) {d : Fin H → ℚ} (hd0 : ∀ i, d i ≠ 0)
    (hd : ∀ i j, i ≠ j → |d i| ≠ |d j|) :
    ∀ᶠ n in atTop, ∑ i, b i * d i ^ n ≠ 0 := by
  filter_upwards [eventually_ne_zero_of_distinct_abs hH (fun i ↦ Rat.cast_ne_zero.mpr (hb i))
    (fun i ↦ Rat.cast_ne_zero.mpr (hd0 i))
    (fun i j hij heq ↦ hd i j hij (by exact_mod_cast heq))] with n hn heq
  apply hn
  have hcast : ((∑ i, b i * d i ^ n : ℚ) : ℂ) = ∑ i, (b i : ℂ) * ((d i : ℝ) : ℂ) ^ n := by
    push_cast; rfl
  rw [← hcast, heq, Rat.cast_zero]

/-- Integer specialization of `PaperLib.PowerSum.eventually_ne_zero_of_distinct_abs`. -/
theorem eventually_ne_zero_of_distinct_abs_int {H : ℕ} (hH : 1 ≤ H) {b : Fin H → ℤ}
    (hb : ∀ i, b i ≠ 0) {d : Fin H → ℤ} (hd0 : ∀ i, d i ≠ 0)
    (hd : ∀ i j, i ≠ j → |d i| ≠ |d j|) :
    ∀ᶠ n in atTop, ∑ i, b i * d i ^ n ≠ 0 := by
  filter_upwards [eventually_ne_zero_of_distinct_abs_rat hH (fun i ↦ Int.cast_ne_zero.mpr (hb i))
    (fun i ↦ Int.cast_ne_zero.mpr (hd0 i))
    (fun i j hij heq ↦ hd i j hij (by exact_mod_cast heq))] with n hn heq
  apply hn
  have hcast : ((∑ i, b i * d i ^ n : ℤ) : ℚ) = ∑ i, (b i : ℚ) * (d i : ℚ) ^ n := by
    push_cast; rfl
  rw [← hcast, heq, Int.cast_zero]

/-- Every eventually bounded complex power sum with rational characteristic roots
(`η ∈ ℂℰ_ℚ`) is asymptotically of the form `cPlus + cMinus * (-1) ^ m`. -/
theorem bounded_powerSum_complex_rat_asymptotics {η : ℕ → ℂ}
    (hη : η ∈ powerSumSubalgebra ℂ (Rat.castHom ℂ).toMonoidHom)
    (hbdd : ∃ M : ℝ, ∀ᶠ m in atTop, ‖η m‖ ≤ M) :
    ∃ cPlus cMinus : ℂ,
      Tendsto (fun m ↦ η m - (cPlus + cMinus * (-1 : ℂ) ^ m)) atTop (𝓝 0) := by
  classical
  have hps : IsPowerSum ℂ (Rat.castHom ℂ) η := mem_powerSumSubalgebra_iff.mp hη
  obtain ⟨p, ⟨hp_supp, hp_eq⟩, _⟩ := existsUnique_finsupp_nonzero_eq_of_isPowerSum hps
  obtain ⟨M, hM⟩ := hbdd
  have hnorm_le : ∀ r ∈ p.support, ‖r‖ ≤ 1 := by
    by_contra hgt
    push Not at hgt
    obtain ⟨r₀, hr₀_mem, hr₀_gt⟩ := hgt
    let S : Finset ℚ := p.support.preimage (Rat.cast : ℚ → ℂ) Rat.cast_injective.injOn
    have hS_mem {q : ℚ} (hq : q ∈ S) : (q : ℂ) ∈ p.support := Finset.mem_preimage.mp hq
    have hS_nz {q : ℚ} (hq : q ∈ S) : q ≠ 0 := fun hqz ↦
      (hp_supp _ (hS_mem hq)).1 (by simp [hqz])
    obtain ⟨q₀, hq₀_eq⟩ := (hp_supp r₀ hr₀_mem).2
    have hq₀_mem : q₀ ∈ S := Finset.mem_preimage.mpr <| by
      rw [Rat.coe_castHom] at hq₀_eq
      rwa [hq₀_eq]
    let S_sq : Finset ℚ := S.image fun q ↦ q ^ 2
    have hS_sq_ne : S_sq.Nonempty := ⟨q₀ ^ 2, Finset.mem_image_of_mem _ hq₀_mem⟩
    let d₀ : ℚ := S_sq.max' hS_sq_ne
    have hd₀_mem : d₀ ∈ S_sq := S_sq.max'_mem hS_sq_ne
    have hq₀_sq_gt : 1 < q₀ ^ 2 := by
      have h1 : (1 : ℝ) < |(q₀ : ℝ)| := by
        simpa [← hq₀_eq, Complex.norm_ratCast] using hr₀_gt
      have h2 : (1 : ℝ) < (q₀ : ℝ) ^ 2 := by nlinarith [sq_abs (q₀ : ℝ)]
      exact_mod_cast h2
    have hd₀_gt_one : 1 < d₀ :=
      lt_of_lt_of_le hq₀_sq_gt (S_sq.le_max' _ (Finset.mem_image_of_mem _ hq₀_mem))
    have hS_sq_pos : ∀ d ∈ S_sq, 0 < d := by
      intro d hd; obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hd; exact sq_pos_of_ne_zero (hS_nz hq)
    let c (r : ℕ) (d : ℚ) : ℂ := ∑ q ∈ S with q ^ 2 = d, p (q : ℂ) * (q : ℂ) ^ r
    have hsum_parity (r k : ℕ) (hk : 1 ≤ 2 * k + r) :
        η (2 * k + r) = ∑ d ∈ S_sq, c r d * (d : ℂ) ^ k := by
      rw [hp_eq (2 * k + r) hk, Finsupp.sum]
      have hpre : ∑ x ∈ p.support, p x * x ^ (2 * k + r) =
          ∑ q ∈ S, (p (q : ℂ) * (q : ℂ) ^ r) * ((q ^ 2 : ℚ) : ℂ) ^ k := by
        rw [← Finset.sum_preimage (Rat.cast : ℚ → ℂ) p.support Rat.cast_injective.injOn
          (fun x ↦ p x * x ^ (2 * k + r)) fun x hx hnot ↦ False.elim (hnot (hp_supp x hx).2)]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        push_cast; rw [pow_add, pow_mul]; ring
      rw [hpre, ← Finset.sum_fiberwise_of_maps_to (t := S_sq) (g := fun q ↦ q ^ 2)
        (fun q hq ↦ Finset.mem_image_of_mem _ hq)]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      rw [(Finset.mem_filter.mp hq).2]
    have hc_ne : c 0 d₀ ≠ 0 ∨ c 1 d₀ ≠ 0 := by
      obtain ⟨q₁, hq₁_mem, hq₁_sq⟩ := Finset.mem_image.mp hd₀_mem
      have hq₁_nz : q₁ ≠ 0 := hS_nz hq₁_mem
      have hq₁_p_nz : p (q₁ : ℂ) ≠ 0 := Finsupp.mem_support_iff.mp (hS_mem hq₁_mem)
      by_cases hneg_mem : -q₁ ∈ S
      · have hF : (S.filter fun q ↦ q ^ 2 = d₀) = {q₁, -q₁} := by
          ext q; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨_, hqsq⟩; exact sq_eq_sq_iff_eq_or_eq_neg.mp (hqsq.trans hq₁_sq.symm)
          · rintro (rfl | rfl)
            · exact ⟨hq₁_mem, hq₁_sq⟩
            · exact ⟨hneg_mem, by simpa using hq₁_sq⟩
        have hq_ne_neg : q₁ ≠ -q₁ := fun heq ↦ hq₁_nz (by linarith)
        have hc0 : c 0 d₀ = p (q₁ : ℂ) + p ((-q₁ : ℚ) : ℂ) := by
          simp [c, hF, Finset.sum_pair hq_ne_neg]
        have hc1 : c 1 d₀ = (q₁ : ℂ) * (p (q₁ : ℂ) - p ((-q₁ : ℚ) : ℂ)) := by
          simp only [c, hF, Finset.sum_pair hq_ne_neg, pow_one, Rat.cast_neg]; ring
        by_contra hboth
        push Not at hboth
        have h1 : p (q₁ : ℂ) + p ((-q₁ : ℚ) : ℂ) = 0 := hc0 ▸ hboth.1
        have h2 : p (q₁ : ℂ) - p ((-q₁ : ℚ) : ℂ) = 0 :=
          (mul_eq_zero.mp (hc1 ▸ hboth.2)).resolve_left (Rat.cast_ne_zero.mpr hq₁_nz)
        have hzero : 2 * p (q₁ : ℂ) = 0 := by
          calc 2 * p (q₁ : ℂ) = (p (q₁ : ℂ) + p ((-q₁ : ℚ) : ℂ)) +
              (p (q₁ : ℂ) - p ((-q₁ : ℚ) : ℂ)) := by ring
            _ = 0 := by rw [h1, h2, add_zero]
        exact hq₁_p_nz ((mul_eq_zero.mp hzero).resolve_left two_ne_zero)
      · have hF : (S.filter fun q ↦ q ^ 2 = d₀) = {q₁} := by
          ext q; simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨hq, hqsq⟩
            rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hqsq.trans hq₁_sq.symm) with rfl | rfl
            · rfl
            · exact False.elim (hneg_mem hq)
          · rintro rfl; exact ⟨hq₁_mem, hq₁_sq⟩
        left; simpa [c, hF] using hq₁_p_nz
    let H : ℕ := S_sq.card
    have hH_ne : NeZero H := ⟨(Finset.card_pos.mpr hS_sq_ne).ne'⟩
    let e0 : Fin H ≃ S_sq := S_sq.equivFin.symm
    let e : Fin H ≃ S_sq := (Equiv.swap 0 (e0.symm ⟨d₀, hd₀_mem⟩)).trans e0
    have he0 : (e 0).1 = d₀ := by simp [e]
    let d_real : Fin H → ℝ := fun i ↦ ((e i).1 : ℝ)
    have hdom : ∀ i ≠ 0, |d_real i| < |d_real 0| := by
      intro i hi
      have hval_ne : (e i).1 ≠ d₀ := fun heq ↦ hi (e.injective (Subtype.ext (heq.trans he0.symm)))
      have hlt : (e i).1 < d₀ := lt_of_le_of_ne (S_sq.le_max' _ (e i).2) hval_ne
      have hpos_i : (0 : ℝ) < d_real i := Rat.cast_pos.mpr (hS_sq_pos _ (e i).2)
      have hpos_0 : (0 : ℝ) < d₀ := Rat.cast_pos.mpr (lt_trans one_pos hd₀_gt_one)
      rw [show d_real 0 = (d₀ : ℝ) by simp [d_real, he0], abs_of_pos hpos_i, abs_of_pos hpos_0]
      exact Rat.cast_lt.mpr hlt
    have hd_real0 : d_real 0 ≠ 0 := by
      rw [show d_real 0 = (d₀ : ℝ) by simp [d_real, he0]]
      exact_mod_cast (lt_trans one_pos hd₀_gt_one).ne'
    have hd₀_real_gt : (1 : ℝ) < |d_real 0| := by
      rw [show d_real 0 = (d₀ : ℝ) by simp [d_real, he0],
        abs_of_pos (Rat.cast_pos.mpr (lt_trans one_pos hd₀_gt_one))]
      exact_mod_cast hd₀_gt_one
    have hcontra_seq (r : ℕ) (hc : c r d₀ ≠ 0) (hr : ∀ k ≥ 1, 1 ≤ 2 * k + r) : False := by
      let b : Fin H → ℂ := fun i ↦ c r (e i).1
      have hb0 : b 0 ≠ 0 := by simpa [b, he0] using hc
      have hsum_b (k : ℕ) : ∑ i : Fin H, b i * (d_real i : ℂ) ^ k =
          ∑ d ∈ S_sq, c r d * (d : ℂ) ^ k := by
        rw [← Finset.sum_coe_sort S_sq]
        exact Equiv.sum_comp e fun x : S_sq ↦ c r x.1 * (x.1 : ℂ) ^ k
      have hev_dom := eventually_norm_between_dominant hdom hd_real0 hb0
      have hgrow : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) * ‖b 0‖ * |d_real 0| ^ k) atTop atTop :=
        (tendsto_pow_atTop_atTop_of_one_lt hd₀_real_gt).const_mul_atTop (by positivity)
      have hbdd_g : ∀ᶠ k in atTop, ‖η (2 * k + r)‖ ≤ M :=
        (tendsto_atTop_mono (fun k ↦ by dsimp; omega) tendsto_id).eventually hM
      have hle_M : ∀ᶠ k in atTop, (1 / 2 : ℝ) * ‖b 0‖ * |d_real 0| ^ k ≤ M := by
        filter_upwards [eventually_ge_atTop 1, hbdd_g, hev_dom] with k hk hMk ⟨hlow, _⟩
        rw [hsum_b k, ← hsum_parity r k (hr k hk)] at hlow
        exact hlow.trans hMk
      obtain ⟨k, hk1, hk2⟩ := ((hgrow.eventually (eventually_gt_atTop M)).and hle_M).exists
      linarith
    rcases hc_ne with hc₀ | hc₁
    · exact hcontra_seq 0 hc₀ fun k hk ↦ by omega
    · exact hcontra_seq 1 hc₁ fun k _ ↦ by omega
  refine ⟨p 1, p (-1), ?_⟩
  let tail : Finset ℂ := (p.support.erase 1).erase (-1)
  have htail_lt : ∀ r ∈ tail, ‖r‖ < 1 := by
    intro r hr
    have hr1 : r ≠ -1 := (Finset.mem_erase.mp hr).1
    have hr2 : r ∈ p.support.erase 1 := (Finset.mem_erase.mp hr).2
    have hr3 : r ≠ 1 := (Finset.mem_erase.mp hr2).1
    have hr4 : r ∈ p.support := (Finset.mem_erase.mp hr2).2
    refine lt_of_le_of_ne (hnorm_le r hr4) fun hnorm1 ↦ ?_
    obtain ⟨q, rfl⟩ := (hp_supp r hr4).2
    have hq_abs : |q| = 1 := by exact_mod_cast (by simpa [Complex.norm_ratCast] using hnorm1 :
      |(q : ℝ)| = 1)
    rcases abs_eq (by norm_num : (0 : ℚ) ≤ 1) |>.mp hq_abs with rfl | rfl
    · exact hr3 (by simp)
    · exact hr1 (by simp)
  have hlim : Tendsto (fun m : ℕ ↦ ∑ r ∈ tail, p r * r ^ m) atTop (𝓝 0) := by
    have h := tendsto_finsetSum tail fun r hr ↦
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (htail_lt r hr)).const_mul (p r)
    simpa only [mul_zero, Finset.sum_const_zero] using h
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  rw [hp_eq m hm, Finsupp.sum]
  have hs1 : ∑ r ∈ p.support, p r * r ^ m = p 1 + ∑ r ∈ p.support.erase 1, p r * r ^ m := by
    by_cases h1 : (1 : ℂ) ∈ p.support
    · rw [← Finset.add_sum_erase _ _ h1, one_pow, mul_one]
    · rw [Finset.erase_eq_of_notMem h1, Finsupp.notMem_support_iff.mp h1, zero_add]
  have hs2 : ∑ r ∈ p.support.erase 1, p r * r ^ m =
      p (-1) * (-1 : ℂ) ^ m + ∑ r ∈ tail, p r * r ^ m := by
    by_cases hneg1 : (-1 : ℂ) ∈ p.support.erase 1
    · rw [← Finset.add_sum_erase _ _ hneg1]
    · rw [show tail = p.support.erase 1 from Finset.erase_eq_of_notMem hneg1,
        Finsupp.notMem_support_iff.mp (fun hmem ↦
          hneg1 (Finset.mem_erase.mpr ⟨by norm_num, hmem⟩)), zero_mul, zero_add]
  rw [hs1, hs2]; ring

end Asymptotics

section Witnesses

/-- Concrete positive witness: `n ↦ 2^n + 3^n` belongs to the power sum subalgebra `ℚℰ_ℤ`. -/
theorem two_pow_add_three_pow_mem_powerSumSubalgebra :
    (fun n : ℕ ↦ (2 : ℚ) ^ n + (3 : ℚ) ^ n) ∈
      powerSumSubalgebra ℚ (Int.castRingHom ℚ).toMonoidHom := by
  rw [mem_powerSumSubalgebra_iff]
  change IsPowerSum ℚ (Int.castRingHom ℚ)
    ((fun n : ℕ ↦ ((2 : ℤ) : ℚ) ^ n) + fun n : ℕ ↦ ((3 : ℤ) : ℚ) ^ n)
  exact (isPowerSum_pow (Int.castRingHom ℚ) (2 : ℤ)).add
    (isPowerSum_pow (Int.castRingHom ℚ) (3 : ℤ))

/-- Concrete positive witness: `n ↦ (1/2)^n + (1/3)^n` is in `ℚℰ_ℚ` with minimal scaling
denominator `6`. -/
theorem powerSumDenom_half_pow_add_third_pow :
    IsPowerSum ℚ id (fun n : ℕ ↦ (1 / 2 : ℚ) ^ n + (1 / 3 : ℚ) ^ n) ∧
      powerSumDenom (fun n : ℕ ↦ (1 / 2 : ℚ) ^ n + (1 / 3 : ℚ) ^ n) = 6 := by
  let ξ : ℕ → ℚ := fun n ↦ (1 / 2 : ℚ) ^ n + (1 / 3 : ℚ) ^ n
  have hξ : IsPowerSum ℚ id ξ :=
    (isPowerSum_pow (id : ℚ → ℚ) (1 / 2)).add (isPowerSum_pow (id : ℚ → ℚ) (1 / 3))
  let p : ℚ →₀ ℚ := Finsupp.single (1 / 2 : ℚ) 1 + Finsupp.single (1 / 3 : ℚ) 1
  have hsupp : p.support = {1 / 2, 1 / 3} := by
    ext x
    simp only [p, Finsupp.mem_support_iff, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply,
      Finset.mem_insert, Finset.mem_singleton, one_div]
    rcases eq_or_ne x (2⁻¹ : ℚ) with rfl | h1
    · constructor
      · intro _; left; rfl
      · intro _; norm_num
    · rcases eq_or_ne x (3⁻¹ : ℚ) with rfl | h2
      · constructor
        · intro _; right; rfl
        · intro _; norm_num
      · simp [h1.symm, h2.symm, h1, h2]
  have hp0 : ∀ c ∈ p.support, c ≠ 0 := by
    intro c hc; rw [hsupp] at hc
    rcases Finset.mem_insert.mp hc with rfl | hc'
    · norm_num
    · rw [Finset.mem_singleton.mp hc']; norm_num
  have hpeq : ∀ n ≥ 1, ξ n = p.sum fun c b ↦ b * c ^ n := by
    intro n _
    change (1 / 2 : ℚ) ^ n + (1 / 3 : ℚ) ^ n = p.sum fun c b ↦ b * c ^ n
    rw [Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ a₁ a₂ ↦ add_mul _ _ _),
      Finsupp.sum_single_index (zero_mul _), Finsupp.sum_single_index (zero_mul _),
      one_mul, one_mul]
  refine ⟨hξ, ?_⟩
  rw [powerSumDenom_def, nonzeroRootSupport_eq_of_finsupp hξ hp0 hpeq, hsupp,
    Finset.lcm_insert, Finset.lcm_singleton]
  have hd2 : (1 / 2 : ℚ).den = 2 := by rw [one_div, Rat.den_inv_of_ne_zero (by norm_num)]; norm_num
  have hd3 : (1 / 3 : ℚ).den = 3 := by rw [one_div, Rat.den_inv_of_ne_zero (by norm_num)]; norm_num
  rw [hd2, hd3]
  decide

-- Nondegeneracy witness and counterexample: `{1, 2}` is nondegenerate whereas `{1, -1}` is not.
example :
    IsNondegenerateRoots ({(1 : ℚ), 2} : Finset ℚ) ∧
      ¬ IsNondegenerateRoots ({(1 : ℚ), -1} : Finset ℚ) := by
  refine ⟨IsNondegenerateRoots.of_pos (fun r hr ↦ ?_), fun h ↦ ?_⟩
  · rcases Finset.mem_insert.mp hr with rfl | hr'
    · norm_num
    · rw [Finset.mem_singleton.mp hr']; norm_num
  · exact h 1 (Finset.mem_insert_self _ _) (-1)
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) (by norm_num) (by norm_num)

/-- Concrete negative witness: the harmonic reciprocal sequence `n ↦ 1 / (n + 1)` is not a power
sum in `ℚℰ_ℚ`. -/
theorem not_isPowerSum_rat_recip_succ : ¬ IsPowerSum ℚ id (fun n : ℕ ↦ 1 / (n + 1 : ℚ)) := by
  intro hu
  rcases hu with ⟨h, b, c, hu_eq⟩
  let M : ℕ := ∏ i : Fin h, (b i).den
  let D : ℕ := ∏ i : Fin h, (c i).den
  have hM_pos : 0 < M := Finset.prod_pos fun i _ ↦ (b i).den_pos
  have hD_pos : 0 < D := Finset.prod_pos fun i _ ↦ (c i).den_pos
  let n : ℕ := M * D
  have hval := congrFun hu_eq n
  simp only [id_eq] at hval
  have hterm_int (i : Fin h) : ∃ z : ℤ,
      ((z : ℤ) : ℚ) = (M : ℚ) * (D : ℚ) ^ n * (b i * c i ^ n) := by
    obtain ⟨kb, hkb⟩ := Finset.dvd_prod_of_mem (fun j : Fin h ↦ (b j).den) (Finset.mem_univ i)
    obtain ⟨kc, hkc⟩ := Finset.dvd_prod_of_mem (fun j : Fin h ↦ (c j).den) (Finset.mem_univ i)
    refine ⟨(kb : ℤ) * (b i).num * ((kc : ℤ) * (c i).num) ^ n, ?_⟩
    have hb_eq : (M : ℚ) * b i = ((kb : ℤ) * (b i).num : ℤ) := by
      calc (M : ℚ) * b i = (((b i).den * kb : ℕ) : ℚ) * b i := by
            change ((∏ j : Fin h, (b j).den : ℕ) : ℚ) * b i = _; rw [hkb]
        _ = (kb : ℚ) * (b i * (b i).den) := by push_cast; ring
        _ = ((kb : ℤ) * (b i).num : ℤ) := by rw [Rat.mul_den_eq_num]; push_cast; ring
    have hc_eq : (D : ℚ) * c i = ((kc : ℤ) * (c i).num : ℤ) := by
      calc (D : ℚ) * c i = (((c i).den * kc : ℕ) : ℚ) * c i := by
            change ((∏ j : Fin h, (c j).den : ℕ) : ℚ) * c i = _; rw [hkc]
        _ = (kc : ℚ) * (c i * (c i).den) := by push_cast; ring
        _ = ((kc : ℤ) * (c i).num : ℤ) := by rw [Rat.mul_den_eq_num]; push_cast; ring
    calc
      (((kb : ℤ) * (b i).num * ((kc : ℤ) * (c i).num) ^ n : ℤ) : ℚ) =
          ((M : ℚ) * b i) * ((D : ℚ) * c i) ^ n := by rw [hb_eq, hc_eq]; push_cast; rfl
      _ = (M : ℚ) * (D : ℚ) ^ n * (b i * c i ^ n) := by rw [mul_pow]; ring
  choose z hz using hterm_int
  let Z : ℤ := ∑ i : Fin h, z i
  have hsum_int : (M : ℚ) * (D : ℚ) ^ n / (n + 1 : ℚ) = (Z : ℚ) := by
    calc
      (M : ℚ) * (D : ℚ) ^ n / (n + 1 : ℚ) =
          (M : ℚ) * (D : ℚ) ^ n * ∑ i : Fin h, b i * c i ^ n := by
        rw [← hval, div_eq_mul_inv, one_div]
      _ = ∑ i : Fin h, (M : ℚ) * (D : ℚ) ^ n * (b i * c i ^ n) := by rw [Finset.mul_sum]
      _ = (Z : ℚ) := by
        simp only [Z, Int.cast_sum]
        exact Finset.sum_congr rfl fun i _ ↦ (hz i).symm
  have hdiv_nat : n + 1 ∣ M * D ^ n := by
    have hn0 : (n + 1 : ℚ) ≠ 0 := by positivity
    have hq : ((M * D ^ n : ℕ) : ℚ) = ((Z * (n + 1 : ℤ) : ℤ) : ℚ) := by
      calc
        ((M * D ^ n : ℕ) : ℚ) = (M : ℚ) * (D : ℚ) ^ n := by push_cast; rfl
        _ = (M : ℚ) * (D : ℚ) ^ n / (n + 1 : ℚ) * (n + 1 : ℚ) := by field_simp
        _ = ((Z * (n + 1 : ℤ) : ℤ) : ℚ) := by rw [hsum_int]; push_cast; rfl
    have hz_nat : (M * D ^ n : ℤ) = Z * (n + 1 : ℤ) := by exact_mod_cast hq
    exact Int.natCast_dvd_natCast.mp ⟨Z, by push_cast; linarith⟩
  have hcop_n : Nat.Coprime (n + 1) n := by simp
  have hcop_prod : Nat.Coprime (n + 1) (M * D ^ n) :=
    (Nat.coprime_mul_iff_right.mp hcop_n).1.mul_right
      ((Nat.coprime_mul_iff_right.mp hcop_n).2.pow_right n)
  have hdvd_gcd : n + 1 ∣ Nat.gcd (n + 1) (M * D ^ n) := Nat.dvd_gcd dvd_rfl hdiv_nat
  rw [hcop_prod] at hdvd_gcd
  have hle1 : n + 1 ≤ 1 := Nat.le_of_dvd Nat.one_pos hdvd_gcd
  have hnpos : 0 < n := Nat.mul_pos hM_pos hD_pos
  omega

-- Sharpness witness for `bounded_powerSum_complex_rat_asymptotics`: bounded oscillating sequence
-- `m ↦ 2 * (-1)^m + (1/2)^m` converges to `0 + 2 * (-1)^m`, while `m ↦ 2^m` is an unbounded
-- power sum in `ℂℰ_ℚ`.
example :
    ((fun m : ℕ ↦ (2 : ℂ) * (-1 : ℂ) ^ m + (1 / 2 : ℂ) ^ m) ∈
        powerSumSubalgebra ℂ (Rat.castHom ℂ).toMonoidHom ∧
      Tendsto (fun m : ℕ ↦ ((2 : ℂ) * (-1 : ℂ) ^ m + (1 / 2 : ℂ) ^ m) -
        (0 + (2 : ℂ) * (-1 : ℂ) ^ m)) atTop (𝓝 0)) ∧
    ((fun m : ℕ ↦ (2 : ℂ) ^ m) ∈ powerSumSubalgebra ℂ (Rat.castHom ℂ).toMonoidHom ∧
      ¬ ∃ M : ℝ, ∀ᶠ m in atTop, ‖(2 : ℂ) ^ m‖ ≤ M) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [mem_powerSumSubalgebra_iff]
    have h1 : IsPowerSum ℂ (Rat.castHom ℂ) (fun m : ℕ ↦ (2 : ℂ) * ((Rat.castHom ℂ) (-1)) ^ m) :=
      isPowerSum_mul_pow (Rat.castHom ℂ) (2 : ℂ) (-1 : ℚ)
    have h2 : IsPowerSum ℂ (Rat.castHom ℂ) (fun m : ℕ ↦ ((Rat.castHom ℂ) (1 / 2)) ^ m) :=
      isPowerSum_pow (Rat.castHom ℂ) (1 / 2 : ℚ)
    change IsPowerSum ℂ (Rat.castHom ℂ)
      ((fun m : ℕ ↦ (2 : ℂ) * (-1 : ℂ) ^ m) + fun m : ℕ ↦ (1 / 2 : ℂ) ^ m)
    simpa using h1.add h2
  · have hnorm : ‖(1 / 2 : ℂ)‖ < 1 := by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℚ) : ℂ) by norm_num, Complex.norm_ratCast]
      norm_num
    simpa [zero_add] using tendsto_pow_atTop_nhds_zero_of_norm_lt_one hnorm
  · rw [mem_powerSumSubalgebra_iff]
    simpa using isPowerSum_pow (Rat.castHom ℂ) (2 : ℚ)
  · rintro ⟨M, hM⟩
    have hpow : Tendsto (fun m : ℕ ↦ (2 : ℝ) ^ m) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt one_lt_two
    have hev : ∀ᶠ m in atTop, (2 : ℝ) ^ m ≤ M := by
      filter_upwards [hM] with m hm
      simpa [norm_pow] using hm
    obtain ⟨m, hm1, hm2⟩ := ((hpow.eventually (eventually_gt_atTop M)).and hev).exists
    linarith

end Witnesses

end PaperLib.PowerSum
