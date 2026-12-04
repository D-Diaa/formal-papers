module

public import PaperLib.NumberTheory.Chebotarev.Bauer.Density
public import PaperLib.NumberTheory.ClassFieldHecke.RayClassDensity

import TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.Contraction
import TauCeti.NumberTheory.ArithmeticDirichletSeries.ResidueDegree.NaturalDensity
import TauCeti.NumberTheory.Chebotarev.Crossing.CompositumFrobenius
import TauCeti.NumberTheory.Chebotarev.PrimeCounting.PrimesCongruent
import TauCeti.NumberTheory.Chebotarev.PrimeCounting.SplitsCompletely
import TauCeti.NumberTheory.NumberField.Frobenius.DecompositionGroup
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.RamificationInertia.Splitting

/-!
# Restricted Natural Density, Ray-Class Quotient Equidistribution, and Split-Inert Transfers

Let `K` be an algebraic number field. This module develops four interlocking density tools built
directly on `TauCeti.primeCount`, `NumberField.Set.HasNaturalDensity`,
`TauCeti.ClassFieldTheory.hasNaturalDensity_rayClassPrimeSet`, and
`NumberField.Chebotarev.hasNaturalDensity_frobeniusPrimeSet`:

1. **Restricted (conditional) natural density (`NumberField.Set.HasRestrictedNaturalDensity`)**:
   measures the asymptotic proportion of primes of `R ∩ S` inside a reference prime set `S`,
   together with the strict-natural-cutoff bridge `absNorm 𝔭 < N`, ratio conversion from absolute
   natural density, density-`1` reference simplification, Boolean and finite-symmetric-difference
   calculus, and the law of total restricted density over disjoint partitions.
2. **Ray-class quotient equidistribution (`TauCeti.ClassFieldTheory.rayClassHomFiber`)**:
   for any modulus `𝔪` of `K` and surjective group homomorphism `φ : RayClassGroup 𝔪 →* M`, proves
   that each prime fiber `rayClassHomFiber 𝔪 φ α` has natural density `1 / Nat.card M`, and the
   same restricted natural density inside any prime set of natural density `1`.
3. **Degree-one density `1` and exact `n`-to-`1` split-prime fiber transfer**:
   shows that primes of inertia degree `1` over `ℚ` (and, when `K/ℚ` is Galois, unramified primes
   of inertia degree `1`, equivalently primes lying over `splitCompletelyPrimeSet ℚ K`) have
   natural density `1` in `K`, and proves the exact counting identity
   `primeCount E {𝔓 | 𝔓.under (𝓞 K) ∈ R} x = [E : K] * primeCount K R x` and restricted-density
   transfer for subsets of `splitCompletelyPrimeSet K E`.
4. **Inert-prime and mod-`4` Chebotarev density for odd prime-degree Galois fields**:
   introduces `NumberField.Chebotarev.inertPrimes K`, characterizes inertness via full inertia
   degree `f = [K : ℚ]`, computes the natural density `([K : ℚ] - 1) / [K : ℚ]` of inert rational
   primes in a prime-degree Galois field `K/ℚ`, and using the `4`-th cyclotomic compositum
   `K(ζ₄)/ℚ` when `[K : ℚ]` is an odd prime proves that `{p ∈ inertPrimes K | N(p) % 4 = a}` has
   natural density `([K : ℚ] - 1) / (2 * [K : ℚ])` and restricted density `1 / 2` inside
   `inertPrimes K` for each `a ∈ {1, 3}`.

## Main declarations

- `NumberField.Set.HasRestrictedNaturalDensity`, `NumberField.Set.hasRestrictedNaturalDensity_def`,
  `NumberField.Set.HasRestrictedNaturalDensity.unique`,
  `NumberField.Set.primeCount_natCast_sub_one_eq_ncard_lt`,
  `NumberField.Set.hasRestrictedNaturalDensity_iff_tendsto_nat_lt`,
  `NumberField.Set.hasRestrictedNaturalDensity_iff_tendsto_ncard_lt`,
  `NumberField.Set.tendsto_primeCount_atTop_of_infinite`,
  `NumberField.Set.HasRestrictedNaturalDensity.of_hasNaturalDensity`,
  `NumberField.Set.hasRestrictedNaturalDensity_univ_iff`,
  `NumberField.Set.hasRestrictedNaturalDensity_iff_hasNaturalDensity_inter_of_one`,
  `NumberField.Set.hasRestrictedNaturalDensity_iff_of_hasNaturalDensity_one`,
  `NumberField.Set.HasRestrictedNaturalDensity.empty`,
  `NumberField.Set.HasRestrictedNaturalDensity.self`,
  `NumberField.Set.HasRestrictedNaturalDensity.nonneg`,
  `NumberField.Set.HasRestrictedNaturalDensity.le_one`,
  `NumberField.Set.HasRestrictedNaturalDensity.mono`,
  `NumberField.Set.HasRestrictedNaturalDensity.union`,
  `NumberField.Set.hasRestrictedNaturalDensity_biUnion_finset`,
  `NumberField.Set.HasRestrictedNaturalDensity.compl`,
  `NumberField.Set.HasRestrictedNaturalDensity.of_finite_symmDiff_left`,
  `NumberField.Set.hasRestrictedNaturalDensity_iff_of_finite_symmDiff_left`,
  `NumberField.Set.HasRestrictedNaturalDensity.of_finite_symmDiff_right`,
  `NumberField.Set.hasRestrictedNaturalDensity_iff_of_finite_symmDiff_right`,
  `NumberField.Set.HasRestrictedNaturalDensity.of_partition`:
  restricted natural density API and law of total restricted density.
- `TauCeti.ClassFieldTheory.rayClassHomFiber`, `TauCeti.ClassFieldTheory.rayClassHomFiber_def`,
  `TauCeti.ClassFieldTheory.mem_rayClassHomFiber_iff`,
  `TauCeti.ClassFieldTheory.disjoint_rayClassHomFiber`,
  `TauCeti.ClassFieldTheory.pairwiseDisjoint_rayClassHomFiber`,
  `TauCeti.ClassFieldTheory.hasNaturalDensity_rayClassHomFiber`,
  `TauCeti.ClassFieldTheory.hasRestrictedNaturalDensity_rayClassHomFiber_of_hasNaturalDensity_one`:
  ray-class quotient prime fibers and equidistribution.
- `NumberField.Set.hasNaturalDensity_higher_inertiaDeg_zero`,
  `NumberField.Set.hasNaturalDensity_inertiaDeg_eq_one`,
  `NumberField.Set.setOf_isUnramifiedAt_and_inertiaDeg_eq_one_eq_preimage_splitCompletely`,
  `NumberField.Set.hasNaturalDensity_isUnramifiedAt_and_inertiaDeg_eq_one`,
  `NumberField.Set.hasNaturalDensity_preimage_splitCompletely`,
  `NumberField.Set.primeCount_preimage_under_eq_finrank_mul`,
  `NumberField.Set.hasRestrictedNaturalDensity_preimage_under_iff`:
  degree-one density `1` and exact `n`-to-`1` split-prime fiber transfer.
- `NumberField.Chebotarev.inertPrimes`, `NumberField.Chebotarev.inertPrimes_def`,
  `NumberField.Chebotarev.mem_inertPrimes_iff`,
  `NumberField.Chebotarev.mem_inertPrimes_iff_exists_inertiaDeg_eq_finrank`,
  `NumberField.Chebotarev.hasNaturalDensity_splitCompletelyPrimeSet`,
  `NumberField.Chebotarev.hasNaturalDensity_inertPrimes`,
  `NumberField.Chebotarev.hasNaturalDensity_inertPrimes_mod_four`,
  `NumberField.Chebotarev.hasRestrictedNaturalDensity_mod_four_inertPrimes`:
  inert rational primes and joint inert + mod-`4` Chebotarev density.
- `NumberField.Set.hasNaturalDensity_oddPrimes_rat`,
  `NumberField.Set.hasRestrictedNaturalDensity_mod_four_oddPrimes_rat`,
  `NumberField.Set.exists_restrictedNaturalDensity_witness_rat`,
  `TauCeti.ClassFieldTheory.exists_rayClassHomFiber_witness_rat`:
  concrete `[Nontrivial]` witnesses over `ℚ`.
-/

public section

open Filter IsDedekindDomain NumberField NumberField.Chebotarev
open scoped NumberField symmDiff Topology

/-! ### Restricted (conditional) natural density -/

namespace NumberField.Set

section RestrictedDensity

variable {K : Type*} [Field K] [NumberField K]
variable {R R₁ R₂ S S₁ S₂ : Set (HeightOneSpectrum (𝓞 K))} {α β δ ε w₁ w₂ d₁ d₂ : ℝ}

/-- A set `R` of height-one primes of `𝓞 K` has **restricted natural density** `δ` inside a
reference prime set `S` when the ratio `π_{R ∩ S}(x) / π_S(x)` tends to `δ` as `x → ∞`. -/
def HasRestrictedNaturalDensity (R S : Set (HeightOneSpectrum (𝓞 K))) (δ : ℝ) : Prop :=
  Tendsto (fun x : ℝ ↦ TauCeti.primeCount K (R ∩ S) x / TauCeti.primeCount K S x)
    atTop (𝓝 δ)

/-- Definitional expansion of `HasRestrictedNaturalDensity`. -/
theorem hasRestrictedNaturalDensity_def :
    HasRestrictedNaturalDensity R S δ ↔
      Tendsto (fun x : ℝ ↦ TauCeti.primeCount K (R ∩ S) x / TauCeti.primeCount K S x)
        atTop (𝓝 δ) :=
  Iff.rfl

/-- A prime set has at most one restricted natural density inside `S`. -/
theorem HasRestrictedNaturalDensity.unique (hδ : HasRestrictedNaturalDensity R S δ)
    (hε : HasRestrictedNaturalDensity R S ε) : δ = ε :=
  tendsto_nhds_unique hδ hε

/-- Evaluating `TauCeti.primeCount K S` at the shifted real cutoff `(N : ℝ) - 1` counts the
height-one primes in `S` of absolute norm strictly less than `N`. -/
theorem primeCount_natCast_sub_one_eq_ncard_lt (S : Set (HeightOneSpectrum (𝓞 K))) (N : ℕ) :
    TauCeti.primeCount K S ((N : ℝ) - 1) =
      ({𝔭 ∈ S | Ideal.absNorm 𝔭.asIdeal < N}.ncard : ℝ) := by
  classical
  rw [TauCeti.primeCount_eq_card]
  have hset :
      (((TauCeti.primesLE K ((N : ℝ) - 1)).filter (· ∈ S) : Finset _) :
        Set (HeightOneSpectrum (𝓞 K))) =
      {𝔭 ∈ S | Ideal.absNorm 𝔭.asIdeal < N} := by
    ext 𝔭
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, TauCeti.mem_normLE]
    constructor
    · rintro ⟨hle, hS⟩
      refine ⟨hS, ?_⟩
      have h1 : ((Ideal.absNorm 𝔭.asIdeal + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by
        push_cast
        linarith
      exact Nat.lt_of_succ_le (Nat.cast_le.mp h1)
    · rintro ⟨hS, hlt⟩
      refine ⟨?_, hS⟩
      have h1 : ((Ideal.absNorm 𝔭.asIdeal + 1 : ℕ) : ℝ) ≤ (N : ℝ) :=
        Nat.cast_le.mpr (Nat.succ_le_of_lt hlt)
      push_cast at h1
      linarith
  rw [← hset, Set.ncard_coe_finset]

/-- Restricted natural density over real cutoffs `x → ∞` is equivalent to convergence along shifted
natural cutoffs `(N : ℝ) - 1` as `N → ∞`. -/
theorem hasRestrictedNaturalDensity_iff_tendsto_nat_lt :
    HasRestrictedNaturalDensity R S δ ↔
      Tendsto (fun N : ℕ ↦
        TauCeti.primeCount K (R ∩ S) ((N : ℝ) - 1) / TauCeti.primeCount K S ((N : ℝ) - 1))
        atTop (𝓝 δ) := by
  rw [hasRestrictedNaturalDensity_def]
  constructor
  · intro h
    have hshift : Tendsto (fun N : ℕ ↦ (N : ℝ) - 1) atTop atTop :=
      (tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_natCast_atTop_atTop).congr
        (fun N ↦ by ring)
    exact h.comp hshift
  · intro h
    have hfloor : Tendsto (fun x : ℝ ↦ ⌊x⌋₊ + 1) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro N
      refine ⟨(N : ℝ), fun x hx ↦ ?_⟩
      exact le_trans (Nat.le_floor hx) (Nat.le_succ _)
    refine (h.comp hfloor).congr fun x ↦ ?_
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    rw [← TauCeti.primeCount_eq_primeCount_natFloor (R ∩ S),
      ← TauCeti.primeCount_eq_primeCount_natFloor S]

/-- **Strict-natural-cutoff cardinality bridge.** `HasRestrictedNaturalDensity R S δ` holds if and
only if the ratio `#{𝔭 ∈ R ∩ S | N(𝔭) < N} / #{𝔭 ∈ S | N(𝔭) < N}` tends to `δ` as `N → ∞`. -/
theorem hasRestrictedNaturalDensity_iff_tendsto_ncard_lt :
    HasRestrictedNaturalDensity R S δ ↔
      Tendsto (fun N : ℕ ↦
        ({𝔭 ∈ R ∩ S | Ideal.absNorm 𝔭.asIdeal < N}.ncard : ℝ) /
          ({𝔭 ∈ S | Ideal.absNorm 𝔭.asIdeal < N}.ncard : ℝ))
        atTop (𝓝 δ) := by
  rw [hasRestrictedNaturalDensity_iff_tendsto_nat_lt]
  simp only [primeCount_natCast_sub_one_eq_ncard_lt]

/-- For any infinite set `S` of height-one primes of `𝓞 K`, `TauCeti.primeCount K S x → ∞` as
`x → ∞`. -/
theorem tendsto_primeCount_atTop_of_infinite (hS : S.Infinite) :
    Tendsto (TauCeti.primeCount K S) atTop atTop := by
  classical
  rw [tendsto_atTop_atTop]
  intro b
  obtain ⟨F, hFS, hFcard⟩ := hS.exists_subset_card_eq ⌈max b 0⌉₊
  refine ⟨((F.sup fun 𝔭 ↦ Ideal.absNorm 𝔭.asIdeal : ℕ) : ℝ), fun x hx ↦ ?_⟩
  have hsub : F ⊆ (TauCeti.primesLE K x).filter (· ∈ S) := by
    intro 𝔭 h𝔭
    rw [Finset.mem_filter, TauCeti.mem_normLE]
    refine ⟨?_, hFS h𝔭⟩
    exact le_trans
      (Nat.cast_le.mpr (Finset.le_sup (f := fun 𝔮 ↦ Ideal.absNorm 𝔮.asIdeal) h𝔭)) hx
  rw [TauCeti.primeCount_eq_card]
  calc
    b ≤ max b 0 := le_max_left b 0
    _ ≤ (⌈max b 0⌉₊ : ℝ) := Nat.le_ceil _
    _ = (F.card : ℝ) := by rw [hFcard]
    _ ≤ (((TauCeti.primesLE K x).filter (· ∈ S)).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hsub)

/-- If `R ∩ S` has natural density `α` and `S` has nonzero natural density `β`, then `R` has
restricted natural density `α / β` inside `S`. -/
theorem HasRestrictedNaturalDensity.of_hasNaturalDensity
    (hRS : HasNaturalDensity (R ∩ S) α) (hS : HasNaturalDensity S β) (hβ : β ≠ 0) :
    HasRestrictedNaturalDensity R S (α / β) := by
  rw [hasRestrictedNaturalDensity_def]
  rw [hasNaturalDensity_def] at hRS hS
  have hne : ∀ᶠ x : ℝ in atTop,
      TauCeti.primeCount K (Set.univ : Set (HeightOneSpectrum (𝓞 K))) x ≠ 0 :=
    ((TauCeti.tendsto_primeCount_univ_atTop K).eventually_gt_atTop 0).mono fun _ hx ↦ hx.ne'
  refine (hRS.div hS hβ).congr' (hne.mono fun x hx ↦ ?_)
  exact div_div_div_cancel_right₀ hx _ _

/-- Restricted natural density inside `Set.univ` coincides with ordinary natural density. -/
theorem hasRestrictedNaturalDensity_univ_iff :
    HasRestrictedNaturalDensity R Set.univ δ ↔ HasNaturalDensity R δ := by
  rw [hasRestrictedNaturalDensity_def, hasNaturalDensity_def, Set.inter_univ]

/-- Inside a reference set `S` of natural density `1`, `R` has restricted natural density `δ` if
and only if `R ∩ S` has natural density `δ`. -/
theorem hasRestrictedNaturalDensity_iff_hasNaturalDensity_inter_of_one
    (hS : HasNaturalDensity S 1) :
    HasRestrictedNaturalDensity R S δ ↔ HasNaturalDensity (R ∩ S) δ := by
  constructor
  · intro h
    have hSinf : S.Infinite := hS.infinite one_ne_zero
    rw [hasNaturalDensity_def]
    rw [hasRestrictedNaturalDensity_def] at h
    rw [hasNaturalDensity_def] at hS
    have hSpos : ∀ᶠ x : ℝ in atTop, TauCeti.primeCount K S x ≠ 0 :=
      ((tendsto_primeCount_atTop_of_infinite hSinf).eventually_gt_atTop 0).mono
        fun _ hx ↦ hx.ne'
    have hmul : Tendsto (fun x : ℝ ↦
        (TauCeti.primeCount K (R ∩ S) x / TauCeti.primeCount K S x) *
          (TauCeti.primeCount K S x / TauCeti.primeCount K Set.univ x))
        atTop (𝓝 (δ * 1)) := h.mul hS
    rw [mul_one] at hmul
    exact hmul.congr' (hSpos.mono fun x hx ↦ div_mul_div_cancel₀ hx)
  · intro h
    simpa only [div_one] using HasRestrictedNaturalDensity.of_hasNaturalDensity h hS one_ne_zero

/-- Inside a reference set `S` of natural density `1`, restricted natural density in `S` coincides
with ordinary natural density. -/
theorem hasRestrictedNaturalDensity_iff_of_hasNaturalDensity_one (hS : HasNaturalDensity S 1) :
    HasRestrictedNaturalDensity R S δ ↔ HasNaturalDensity R δ := by
  rw [hasRestrictedNaturalDensity_iff_hasNaturalDensity_inter_of_one hS]
  have hSc : HasNaturalDensity Sᶜ 0 := by
    simpa only [sub_self] using hS.compl
  refine hasNaturalDensity_iff_of_symmDiff (hSc.zero_of_subset fun 𝔭 h𝔭 ↦ ?_)
  simp only [Set.mem_symmDiff, Set.mem_inter_iff, Set.mem_compl_iff] at h𝔭 ⊢
  tauto

/-- The empty prime set has restricted natural density `0` inside any reference set `S`. -/
@[simp]
theorem HasRestrictedNaturalDensity.empty :
    HasRestrictedNaturalDensity (∅ : Set (HeightOneSpectrum (𝓞 K))) S 0 := by
  rw [hasRestrictedNaturalDensity_def, Set.empty_inter]
  simp only [TauCeti.primeCount_empty, zero_div]
  exact tendsto_const_nhds

/-- Every infinite prime set `S` has restricted natural density `1` inside itself. -/
theorem HasRestrictedNaturalDensity.self (hS : S.Infinite) :
    HasRestrictedNaturalDensity S S 1 := by
  rw [hasRestrictedNaturalDensity_def, Set.inter_self]
  have hne : ∀ᶠ x : ℝ in atTop, TauCeti.primeCount K S x ≠ 0 :=
    ((tendsto_primeCount_atTop_of_infinite hS).eventually_gt_atTop 0).mono fun _ hx ↦ hx.ne'
  exact tendsto_const_nhds.congr' (hne.mono fun _ hx ↦ (div_self hx).symm)

/-- A restricted natural density is nonnegative. -/
theorem HasRestrictedNaturalDensity.nonneg (h : HasRestrictedNaturalDensity R S δ) : 0 ≤ δ :=
  ge_of_tendsto h <| Eventually.of_forall fun x ↦
    div_nonneg (TauCeti.primeCount_nonneg (R ∩ S) x) (TauCeti.primeCount_nonneg S x)

/-- A restricted natural density is at most `1`. -/
theorem HasRestrictedNaturalDensity.le_one (h : HasRestrictedNaturalDensity R S δ) : δ ≤ 1 :=
  le_of_tendsto h <| Eventually.of_forall fun x ↦
    div_le_one_of_le₀ (TauCeti.primeCount_mono_set Set.inter_subset_right x)
      (TauCeti.primeCount_nonneg S x)

/-- Inclusion of prime sets orders their restricted natural densities inside `S`. -/
theorem HasRestrictedNaturalDensity.mono (hR : R₁ ⊆ R₂)
    (h₁ : HasRestrictedNaturalDensity R₁ S δ) (h₂ : HasRestrictedNaturalDensity R₂ S ε) :
    δ ≤ ε := by
  refine le_of_tendsto_of_tendsto h₁ h₂ (Eventually.of_forall fun x ↦ ?_)
  exact div_le_div_of_nonneg_right
    (TauCeti.primeCount_mono_set (Set.inter_subset_inter_left S hR) x)
    (TauCeti.primeCount_nonneg S x)

/-- Restricted natural density is additive on disjoint unions. -/
theorem HasRestrictedNaturalDensity.union (h₁ : HasRestrictedNaturalDensity R₁ S δ)
    (h₂ : HasRestrictedNaturalDensity R₂ S ε) (hdisj : Disjoint R₁ R₂) :
    HasRestrictedNaturalDensity (R₁ ∪ R₂) S (δ + ε) := by
  rw [hasRestrictedNaturalDensity_def] at h₁ h₂ ⊢
  have hdisj' : Disjoint (R₁ ∩ S) (R₂ ∩ S) :=
    hdisj.mono Set.inter_subset_left Set.inter_subset_left
  simpa only [Set.union_inter_distrib_right, TauCeti.primeCount_union hdisj', add_div] using
    h₁.add h₂

/-- Restricted natural density is additive on a finite family of pairwise disjoint prime sets. -/
theorem hasRestrictedNaturalDensity_biUnion_finset {ι : Type*} {s : Finset ι}
    {f : ι → Set (HeightOneSpectrum (𝓞 K))} {d : ι → ℝ}
    (hf : ∀ i ∈ s, HasRestrictedNaturalDensity (f i) S (d i))
    (hdisj : (s : Set ι).PairwiseDisjoint f) :
    HasRestrictedNaturalDensity (⋃ i ∈ s, f i) S (∑ i ∈ s, d i) := by
  rw [hasRestrictedNaturalDensity_def]
  have hdisj' : (s : Set ι).PairwiseDisjoint (fun i ↦ f i ∩ S) := fun i hi j hj hij ↦
    (hdisj hi hj hij).mono Set.inter_subset_left Set.inter_subset_left
  refine (tendsto_finsetSum s fun i hi ↦ hasRestrictedNaturalDensity_def.mp (hf i hi)).congr' ?_
  refine Eventually.of_forall fun x ↦ ?_
  have hunion : (⋃ i ∈ s, f i) ∩ S = ⋃ i ∈ s, (f i ∩ S) := by
    ext 𝔭
    simp only [Set.mem_inter_iff, Set.mem_iUnion, exists_and_right]
  change (∑ c ∈ s, TauCeti.primeCount K (f c ∩ S) x / TauCeti.primeCount K S x) =
    TauCeti.primeCount K ((⋃ i ∈ s, f i) ∩ S) x / TauCeti.primeCount K S x
  rw [hunion, TauCeti.primeCount_biUnion_finset s (fun i ↦ f i ∩ S) hdisj' x, Finset.sum_div]

/-- Inside an infinite reference set `S`, the complement `Rᶜ` of a set with restricted natural
density `δ` has restricted natural density `1 - δ`. -/
theorem HasRestrictedNaturalDensity.compl (hR : HasRestrictedNaturalDensity R S δ)
    (hS : S.Infinite) : HasRestrictedNaturalDensity Rᶜ S (1 - δ) := by
  rw [hasRestrictedNaturalDensity_def] at hR ⊢
  have hne : ∀ᶠ x : ℝ in atTop, TauCeti.primeCount K S x ≠ 0 :=
    ((tendsto_primeCount_atTop_of_infinite hS).eventually_gt_atTop 0).mono fun _ hx ↦ hx.ne'
  refine (tendsto_const_nhds.sub hR).congr' (hne.mono fun x hx ↦ ?_)
  have hdisj : Disjoint (R ∩ S) (Rᶜ ∩ S) :=
    Set.disjoint_left.mpr fun _ h₁ h₂ ↦ h₂.1 h₁.1
  have hunion : (R ∩ S) ∪ (Rᶜ ∩ S) = S := by
    rw [← Set.union_inter_distrib_right, Set.union_compl_self, Set.univ_inter]
  have hcount : TauCeti.primeCount K S x =
      TauCeti.primeCount K (R ∩ S) x + TauCeti.primeCount K (Rᶜ ∩ S) x := by
    conv_lhs => rw [← hunion]
    exact TauCeti.primeCount_union hdisj x
  change 1 - TauCeti.primeCount K (R ∩ S) x / TauCeti.primeCount K S x =
    TauCeti.primeCount K (Rᶜ ∩ S) x / TauCeti.primeCount K S x
  rw [← div_self hx, ← sub_div]
  have hsub : TauCeti.primeCount K S x - TauCeti.primeCount K (R ∩ S) x =
      TauCeti.primeCount K (Rᶜ ∩ S) x := by linarith
  rw [hsub]

/-- Modifying the numerator set `R` by finitely many primes preserves restricted natural density
inside an infinite reference set `S`. -/
theorem HasRestrictedNaturalDensity.of_finite_symmDiff_left
    (hR : HasRestrictedNaturalDensity R₂ S δ) (hfin : (R₁ ∆ R₂).Finite) (hS : S.Infinite) :
    HasRestrictedNaturalDensity R₁ S δ := by
  rw [hasRestrictedNaturalDensity_def] at hR ⊢
  have hfin' : ((R₁ ∩ S) ∆ (R₂ ∩ S)).Finite := hfin.subset fun 𝔭 h𝔭 ↦ by
    simp only [Set.mem_symmDiff, Set.mem_inter_iff] at h𝔭 ⊢
    tauto
  let C : ℝ := ∑ v ∈ hfin'.toFinset, ((R₁ ∩ S).indicator 1 v - (R₂ ∩ S).indicator 1 v)
  have hdiv : Tendsto (fun x : ℝ ↦ C / TauCeti.primeCount K S x) atTop (𝓝 0) :=
    (tendsto_primeCount_atTop_of_infinite hS).const_div_atTop C
  have hsum : Tendsto (fun x : ℝ ↦
      TauCeti.primeCount K (R₂ ∩ S) x / TauCeti.primeCount K S x +
        C / TauCeti.primeCount K S x) atTop (𝓝 (δ + 0)) := hR.add hdiv
  rw [add_zero] at hsum
  refine hsum.congr' ((TauCeti.eventually_primeCount_sub_eq hfin').mono fun x hx ↦ ?_)
  change TauCeti.primeCount K (R₂ ∩ S) x / TauCeti.primeCount K S x +
      C / TauCeti.primeCount K S x =
    TauCeti.primeCount K (R₁ ∩ S) x / TauCeti.primeCount K S x
  rw [← add_div]
  have hnum : TauCeti.primeCount K (R₂ ∩ S) x + C = TauCeti.primeCount K (R₁ ∩ S) x := by
    have : TauCeti.primeCount K (R₁ ∩ S) x - TauCeti.primeCount K (R₂ ∩ S) x = C := hx
    linarith
  rw [hnum]

/-- Two prime sets with finite symmetric difference have the same restricted natural densities
inside an infinite reference set `S`. -/
theorem hasRestrictedNaturalDensity_iff_of_finite_symmDiff_left
    (hfin : (R₁ ∆ R₂).Finite) (hS : S.Infinite) :
    HasRestrictedNaturalDensity R₁ S δ ↔ HasRestrictedNaturalDensity R₂ S δ :=
  ⟨fun h ↦ h.of_finite_symmDiff_left (symmDiff_comm R₁ R₂ ▸ hfin) hS,
    fun h ↦ h.of_finite_symmDiff_left hfin hS⟩

/-- Modifying an infinite reference set `S` by finitely many primes preserves restricted natural
density. -/
theorem HasRestrictedNaturalDensity.of_finite_symmDiff_right
    (hR : HasRestrictedNaturalDensity R S₂ δ) (hfin : (S₁ ∆ S₂).Finite) (hS₂ : S₂.Infinite) :
    HasRestrictedNaturalDensity R S₁ δ := by
  rw [hasRestrictedNaturalDensity_def] at hR ⊢
  have hfin_num : ((R ∩ S₁) ∆ (R ∩ S₂)).Finite := hfin.subset fun 𝔭 h𝔭 ↦ by
    simp only [Set.mem_symmDiff, Set.mem_inter_iff] at h𝔭 ⊢
    tauto
  let C₁ : ℝ := ∑ v ∈ hfin_num.toFinset, ((R ∩ S₁).indicator 1 v - (R ∩ S₂).indicator 1 v)
  let C₂ : ℝ := ∑ v ∈ hfin.toFinset, (S₁.indicator 1 v - S₂.indicator 1 v)
  have hinf := tendsto_primeCount_atTop_of_infinite hS₂
  have hne : ∀ᶠ x : ℝ in atTop, TauCeti.primeCount K S₂ x ≠ 0 :=
    (hinf.eventually_gt_atTop 0).mono fun _ hx ↦ hx.ne'
  have hnum : Tendsto (fun x : ℝ ↦
      TauCeti.primeCount K (R ∩ S₁) x / TauCeti.primeCount K S₂ x) atTop (𝓝 δ) := by
    have hadd : Tendsto (fun x : ℝ ↦
        TauCeti.primeCount K (R ∩ S₂) x / TauCeti.primeCount K S₂ x +
          C₁ / TauCeti.primeCount K S₂ x) atTop (𝓝 (δ + 0)) := hR.add (hinf.const_div_atTop C₁)
    rw [add_zero] at hadd
    refine hadd.congr' ((TauCeti.eventually_primeCount_sub_eq hfin_num).mono fun x hx ↦ ?_)
    change TauCeti.primeCount K (R ∩ S₂) x / TauCeti.primeCount K S₂ x +
        C₁ / TauCeti.primeCount K S₂ x =
      TauCeti.primeCount K (R ∩ S₁) x / TauCeti.primeCount K S₂ x
    rw [← add_div]
    have h1 : TauCeti.primeCount K (R ∩ S₂) x + C₁ = TauCeti.primeCount K (R ∩ S₁) x := by
      have : TauCeti.primeCount K (R ∩ S₁) x - TauCeti.primeCount K (R ∩ S₂) x = C₁ := hx
      linarith
    rw [h1]
  have hden : Tendsto (fun x : ℝ ↦
      TauCeti.primeCount K S₁ x / TauCeti.primeCount K S₂ x) atTop (𝓝 1) := by
    have hadd : Tendsto (fun x : ℝ ↦
        1 + C₂ / TauCeti.primeCount K S₂ x) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (hinf.const_div_atTop C₂)
    rw [add_zero] at hadd
    refine hadd.congr'
      ((hne.and (TauCeti.eventually_primeCount_sub_eq hfin)).mono fun x ⟨hxne, hx⟩ ↦ ?_)
    change 1 + C₂ / TauCeti.primeCount K S₂ x =
      TauCeti.primeCount K S₁ x / TauCeti.primeCount K S₂ x
    rw [← div_self hxne, ← add_div]
    have h2 : TauCeti.primeCount K S₂ x + C₂ = TauCeti.primeCount K S₁ x := by
      have : TauCeti.primeCount K S₁ x - TauCeti.primeCount K S₂ x = C₂ := hx
      linarith
    rw [h2]
  have hquot : Tendsto (fun x : ℝ ↦
      (TauCeti.primeCount K (R ∩ S₁) x / TauCeti.primeCount K S₂ x) /
        (TauCeti.primeCount K S₁ x / TauCeti.primeCount K S₂ x))
      atTop (𝓝 (δ / 1)) := hnum.div hden one_ne_zero
  rw [div_one] at hquot
  exact hquot.congr' (hne.mono fun x hx ↦ div_div_div_cancel_right₀ hx _ _)

/-- Two infinite reference sets with finite symmetric difference induce the same restricted natural
densities. -/
theorem hasRestrictedNaturalDensity_iff_of_finite_symmDiff_right
    (hfin : (S₁ ∆ S₂).Finite) (hS₁ : S₁.Infinite) (hS₂ : S₂.Infinite) :
    HasRestrictedNaturalDensity R S₁ δ ↔ HasRestrictedNaturalDensity R S₂ δ :=
  ⟨fun h ↦ h.of_finite_symmDiff_right (symmDiff_comm S₁ S₂ ▸ hfin) hS₁,
    fun h ↦ h.of_finite_symmDiff_right hfin hS₂⟩

/-- Helper factorization of the restricted ratio through a subset `S₁ ⊆ S`, valid pointwise even
when `primeCount K S₁ x = 0`. -/
private lemma primeCount_inter_div_eq_mul_of_subset (hsub : S₁ ⊆ S) (x : ℝ) :
    TauCeti.primeCount K (R ∩ S₁) x / TauCeti.primeCount K S x =
      (TauCeti.primeCount K (S₁ ∩ S) x / TauCeti.primeCount K S x) *
        (TauCeti.primeCount K (R ∩ S₁) x / TauCeti.primeCount K S₁ x) := by
  have hS₁S : S₁ ∩ S = S₁ := Set.inter_eq_left.mpr hsub
  rw [hS₁S]
  by_cases h0 : TauCeti.primeCount K S₁ x = 0
  · have hnum : TauCeti.primeCount K (R ∩ S₁) x = 0 :=
      le_antisymm
        (h0 ▸ TauCeti.primeCount_mono_set Set.inter_subset_right x)
        (TauCeti.primeCount_nonneg (R ∩ S₁) x)
    simp [h0, hnum]
  · rw [div_mul_div_cancel₀' h0]

/-- **Law of total restricted density.** If `S = S₁ ∪ S₂` is a disjoint partition into pieces of
restricted densities `w₁, w₂` inside `S`, and `R` has restricted densities `d₁, d₂` inside
`S₁, S₂` respectively, then `R` has restricted density `w₁ * d₁ + w₂ * d₂` inside `S`. -/
theorem HasRestrictedNaturalDensity.of_partition (hU : S = S₁ ∪ S₂) (hdisj : Disjoint S₁ S₂)
    (hw₁ : HasRestrictedNaturalDensity S₁ S w₁) (hw₂ : HasRestrictedNaturalDensity S₂ S w₂)
    (hd₁ : HasRestrictedNaturalDensity R S₁ d₁) (hd₂ : HasRestrictedNaturalDensity R S₂ d₂) :
    HasRestrictedNaturalDensity R S (w₁ * d₁ + w₂ * d₂) := by
  rw [hasRestrictedNaturalDensity_def] at hw₁ hw₂ hd₁ hd₂ ⊢
  have hsub₁ : S₁ ⊆ S := hU ▸ Set.subset_union_left
  have hsub₂ : S₂ ⊆ S := hU ▸ Set.subset_union_right
  have hdisjR : Disjoint (R ∩ S₁) (R ∩ S₂) :=
    hdisj.mono Set.inter_subset_right Set.inter_subset_right
  refine ((hw₁.mul hd₁).add (hw₂.mul hd₂)).congr fun x ↦ ?_
  rw [← primeCount_inter_div_eq_mul_of_subset hsub₁ x,
    ← primeCount_inter_div_eq_mul_of_subset hsub₂ x, ← add_div,
    ← TauCeti.primeCount_union hdisjR, ← Set.inter_union_distrib_left, ← hU]

end RestrictedDensity

end NumberField.Set

/-! ### Ray-class quotient equidistribution -/

namespace TauCeti.ClassFieldTheory

open TauCeti.GlobalNumberFields

section RayClassQuotient

variable {K : Type} [Field K] [NumberField K]

/-- The set of height-one primes `𝔭` of `𝓞 K` coprime to `𝔪` whose ray class maps to `α` under a
group homomorphism `φ : RayClassGroup 𝔪 →* M`. -/
def rayClassHomFiber (𝔪 : Modulus K) {M : Type*} [Group M] (φ : RayClassGroup 𝔪 →* M) (α : M) :
    Set (HeightOneSpectrum (𝓞 K)) :=
  {𝔭 | ∃ h : 𝔪.IsCoprimeTo 𝔭.asIdeal,
    φ (idealClass 𝔪 ⟨𝔭.asIdeal, Modulus.mem_integralIdealsPrimeTo.mpr h⟩) = α}

/-- Definitional expansion of `rayClassHomFiber 𝔪 φ α`. -/
theorem rayClassHomFiber_def (𝔪 : Modulus K) {M : Type*} [Group M]
    (φ : RayClassGroup 𝔪 →* M) (α : M) :
    rayClassHomFiber 𝔪 φ α =
      {𝔭 | ∃ h : 𝔪.IsCoprimeTo 𝔭.asIdeal,
        φ (idealClass 𝔪 ⟨𝔭.asIdeal, Modulus.mem_integralIdealsPrimeTo.mpr h⟩) = α} := by
  rw [rayClassHomFiber]

/-- Membership characterization for `rayClassHomFiber 𝔪 φ α`. -/
@[simp, grind =]
theorem mem_rayClassHomFiber_iff {𝔪 : Modulus K} {M : Type*} [Group M]
    {φ : RayClassGroup 𝔪 →* M} {α : M} {𝔭 : HeightOneSpectrum (𝓞 K)} :
    𝔭 ∈ rayClassHomFiber 𝔪 φ α ↔
      ∃ h : 𝔪.IsCoprimeTo 𝔭.asIdeal,
        φ (idealClass 𝔪 ⟨𝔭.asIdeal, Modulus.mem_integralIdealsPrimeTo.mpr h⟩) = α := by
  rw [rayClassHomFiber_def, Set.mem_ofPred_eq]

/-- Distinct target elements in `M` have disjoint ray-class homomorphism prime fibers. -/
theorem disjoint_rayClassHomFiber {𝔪 : Modulus K} {M : Type*} [Group M]
    {φ : RayClassGroup 𝔪 →* M} {α β : M} (h : α ≠ β) :
    Disjoint (rayClassHomFiber 𝔪 φ α) (rayClassHomFiber 𝔪 φ β) := by
  rw [Set.disjoint_left]
  rintro 𝔭 ⟨_, rfl⟩ ⟨_, hβ⟩
  exact h hβ

/-- The prime fibers of `φ : RayClassGroup 𝔪 →* M` are pairwise disjoint across `M`. -/
theorem pairwiseDisjoint_rayClassHomFiber (𝔪 : Modulus K) {M : Type*} [Group M]
    (φ : RayClassGroup 𝔪 →* M) :
    (Set.univ : Set M).PairwiseDisjoint (rayClassHomFiber 𝔪 φ) :=
  fun _ _ _ _ h ↦ disjoint_rayClassHomFiber h

/-- **Ray-class quotient equidistribution.** For any modulus `𝔪` of `K` and surjective group
homomorphism `φ : RayClassGroup 𝔪 →* M`, each prime fiber `rayClassHomFiber 𝔪 φ α` has natural
density `1 / Nat.card M`. -/
theorem hasNaturalDensity_rayClassHomFiber (𝔪 : Modulus K) {M : Type*} [Group M]
    (φ : RayClassGroup 𝔪 →* M) (hφ : Function.Surjective φ) (α : M) :
    NumberField.Set.HasNaturalDensity (rayClassHomFiber 𝔪 φ α) (1 / (Nat.card M : ℝ)) := by
  classical
  have : Finite M := Finite.of_surjective φ hφ
  let F : Finset (RayClassGroup 𝔪) := (Set.toFinite {c : RayClassGroup 𝔪 | φ c = α}).toFinset
  have hunion : rayClassHomFiber 𝔪 φ α = ⋃ c ∈ F, rayClassPrimeSet 𝔪 c := by
    ext 𝔭
    simp only [mem_rayClassHomFiber_iff, Set.mem_iUnion, Set.Finite.mem_toFinset,
      Set.mem_ofPred_eq, mem_rayClassPrimeSet_iff, F]
    constructor
    · rintro ⟨hcop, hα⟩
      exact ⟨idealClass 𝔪 ⟨𝔭.asIdeal, Modulus.mem_integralIdealsPrimeTo.mpr hcop⟩, hα, hcop, rfl⟩
    · rintro ⟨c, hc, hcop, rfl⟩
      exact ⟨hcop, hc⟩
  have hdisj : (F : Set (RayClassGroup 𝔪)).PairwiseDisjoint (rayClassPrimeSet 𝔪) :=
    fun c _ d _ hcd ↦ disjoint_rayClassPrimeSet hcd
  have hdens := NumberField.Set.hasNaturalDensity_biUnion_finset
    (s := F) (f := rayClassPrimeSet 𝔪)
    (d := fun _ ↦ 1 / (Nat.card (RayClassGroup 𝔪) : ℝ))
    (fun c _ ↦ hasNaturalDensity_rayClassPrimeSet 𝔪 c) hdisj
  rw [← hunion, Finset.sum_const, nsmul_eq_mul] at hdens
  obtain ⟨c₀, rfl⟩ := hφ α
  have hcard_F : F.card = Nat.card φ.ker := by
    rw [← Nat.card_eq_finsetCard]
    refine Nat.card_congr
      { toFun := fun x ↦ ⟨x.1 * c₀⁻¹, by
          have hx : φ x.1 = φ c₀ := (Set.Finite.mem_toFinset _).mp x.2
          simp [MonoidHom.mem_ker, hx]⟩
        invFun := fun k ↦ ⟨k.1 * c₀, by
          have hk : φ k.1 = 1 := k.2
          exact (Set.Finite.mem_toFinset _).mpr (by simp [hk])⟩
        left_inv := fun x ↦ Subtype.ext (inv_mul_cancel_right x.1 c₀)
        right_inv := fun k ↦ Subtype.ext (mul_inv_cancel_right k.1 c₀) }
  have hlagrange : Nat.card φ.ker * Nat.card M = Nat.card (RayClassGroup 𝔪) := by
    have hidx : φ.ker.index = Nat.card M := by
      rw [Subgroup.index_eq_card]
      exact Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φ hφ).toEquiv
    rw [← hidx]
    exact Subgroup.card_mul_index φ.ker
  have hMpos : (Nat.card M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hGpos : (Nat.card (RayClassGroup 𝔪) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hval : (F.card : ℝ) * (1 / (Nat.card (RayClassGroup 𝔪) : ℝ)) = 1 / (Nat.card M : ℝ) := by
    rw [hcard_F]
    have hlagR : (Nat.card φ.ker : ℝ) * (Nat.card M : ℝ) = (Nat.card (RayClassGroup 𝔪) : ℝ) := by
      exact_mod_cast hlagrange
    field_simp [hMpos, hGpos]
    linarith
  rwa [hval] at hdens

/-- Inside any reference set `S'` of natural density `1`, every prime fiber of a surjective
homomorphism `φ : RayClassGroup 𝔪 →* M` has restricted natural density `1 / Nat.card M`. -/
theorem hasRestrictedNaturalDensity_rayClassHomFiber_of_hasNaturalDensity_one
    (𝔪 : Modulus K) {M : Type*} [Group M] (φ : RayClassGroup 𝔪 →* M)
    (hφ : Function.Surjective φ) (α : M) {S' : Set (HeightOneSpectrum (𝓞 K))}
    (hS' : NumberField.Set.HasNaturalDensity S' 1) :
    NumberField.Set.HasRestrictedNaturalDensity (rayClassHomFiber 𝔪 φ α) S'
      (1 / (Nat.card M : ℝ)) :=
  (NumberField.Set.hasRestrictedNaturalDensity_iff_of_hasNaturalDensity_one hS').mpr
    (hasNaturalDensity_rayClassHomFiber 𝔪 φ hφ α)

end RayClassQuotient

end TauCeti.ClassFieldTheory

/-! ### Degree-one density `1` and exact `n`-to-`1` split-prime fiber transfer -/

namespace NumberField.Set

section DegreeOneAndSplitTransfer

/-- In any number field `K`, the height-one primes of inertia degree at least `2` over `ℚ` have
natural density `0`. -/
theorem hasNaturalDensity_higher_inertiaDeg_zero (K : Type*) [Field K] [NumberField K] :
    HasNaturalDensity {𝔭 : HeightOneSpectrum (𝓞 K) | 2 ≤ 𝔭.asIdeal.inertiaDeg (𝓞 ℚ)} 0 := by
  have heq :
      {𝔭 : HeightOneSpectrum (𝓞 K) | 2 ≤ 𝔭.asIdeal.inertiaDeg (𝓞 ℚ)} =
      TauCeti.higherDegreePrimes K := by
    ext 𝔭
    rw [Set.mem_ofPred_eq, TauCeti.mem_higherDegreePrimes,
      Ideal.inertiaDeg_ringOfIntegers_rat_eq_int]
    omega
  rw [heq]
  exact TauCeti.hasNaturalDensity_higherDegreePrimes

/-- In any number field `K`, the height-one primes of inertia degree `1` over `ℚ` have natural
density `1`. -/
theorem hasNaturalDensity_inertiaDeg_eq_one (K : Type*) [Field K] [NumberField K] :
    HasNaturalDensity {𝔭 : HeightOneSpectrum (𝓞 K) | 𝔭.asIdeal.inertiaDeg (𝓞 ℚ) = 1} 1 := by
  have heq :
      {𝔭 : HeightOneSpectrum (𝓞 K) | 𝔭.asIdeal.inertiaDeg (𝓞 ℚ) = 1} =
      {𝔭 : HeightOneSpectrum (𝓞 K) | 2 ≤ 𝔭.asIdeal.inertiaDeg (𝓞 ℚ)}ᶜ := by
    ext 𝔭
    have hpos : 0 < 𝔭.asIdeal.inertiaDeg (𝓞 ℚ) := Ideal.inertiaDeg_pos 𝔭.asIdeal (𝓞 ℚ)
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]
    omega
  rw [heq]
  simpa only [sub_zero] using (hasNaturalDensity_higher_inertiaDeg_zero K).compl

/-- In a finite Galois extension `K / ℚ`, a height-one prime `𝔭` of `𝓞 K` is unramified over `ℚ`
with inertia degree `1` if and only if its contraction to `𝓞 ℚ` splits completely in `K`. -/
theorem setOf_isUnramifiedAt_and_inertiaDeg_eq_one_eq_preimage_splitCompletely
    (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K] :
    {𝔭 : HeightOneSpectrum (𝓞 K) |
        Algebra.IsUnramifiedAt (𝓞 ℚ) 𝔭.asIdeal ∧ 𝔭.asIdeal.inertiaDeg (𝓞 ℚ) = 1} =
      {𝔭 : HeightOneSpectrum (𝓞 K) |
        𝔭.under (𝓞 ℚ) ∈ NumberField.Chebotarev.splitCompletelyPrimeSet ℚ K} := by
  ext 𝔭
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hur, hf⟩
    have hnr : 𝔭.under (𝓞 ℚ) ∉ ramifiedPrimes ℚ K :=
      (under_notMem_ramifiedPrimes_iff_isUnramifiedAt 𝔭).mpr hur
    rw [← degreeOnePrimeSet_sdiff_ramifiedPrimes_eq ℚ K]
    exact ⟨mem_degreeOnePrimeSet_iff.mpr ⟨𝔭, rfl, hf⟩, hnr⟩
  · intro hsp
    have hnr : 𝔭.under (𝓞 ℚ) ∉ ramifiedPrimes ℚ K := by
      rw [← degreeOnePrimeSet_sdiff_ramifiedPrimes_eq ℚ K] at hsp
      exact hsp.2
    have hur : Algebra.IsUnramifiedAt (𝓞 ℚ) 𝔭.asIdeal :=
      (under_notMem_ramifiedPrimes_iff_isUnramifiedAt 𝔭).mp hnr
    rw [mem_splitCompletelyPrimeSet_iff, IsFractionRing.finrank_eq (𝓞 ℚ) ℚ (𝓞 K) K] at hsp
    have : 𝔭.asIdeal.LiesOver (𝔭.under (𝓞 ℚ)).asIdeal := ⟨HeightOneSpectrum.under_asIdeal _ 𝔭⟩
    exact ⟨hur,
      (Ideal.ramificationIdx_eq_one_and_inertiaDeg_eq_one_of_ncard_primesOver_eq_finrank
        (𝔭.under (𝓞 ℚ)).asIdeal 𝔭.asIdeal hsp).2⟩

/-- In any number field `K`, the height-one primes of `𝓞 K` unramified over `ℚ` with
inertia degree `1` have natural density `1`. -/
theorem hasNaturalDensity_isUnramifiedAt_and_inertiaDeg_eq_one
    (K : Type*) [Field K] [NumberField K] :
    HasNaturalDensity
      {𝔭 : HeightOneSpectrum (𝓞 K) |
        Algebra.IsUnramifiedAt (𝓞 ℚ) 𝔭.asIdeal ∧ 𝔭.asIdeal.inertiaDeg (𝓞 ℚ) = 1} 1 := by
  refine (hasNaturalDensity_inertiaDeg_eq_one K).of_finite_symmDiff ?_
  have hfin :
      {𝔭 : HeightOneSpectrum (𝓞 K) | ¬ Algebra.IsUnramifiedAt (𝓞 ℚ) 𝔭.asIdeal}.Finite := by
    refine Set.Finite.of_finite_image ?_ HeightOneSpectrum.asIdeal_injective.injOn
    refine ((Algebra.finite_compl_unramifiedLocus (𝓞 ℚ) (𝓞 K)).image PrimeSpectrum.asIdeal).subset
      ?_
    rintro _ ⟨𝔭, h𝔭, rfl⟩
    exact ⟨⟨𝔭.asIdeal, 𝔭.isPrime⟩, h𝔭, rfl⟩
  refine hfin.subset fun 𝔭 h𝔭 ↦ ?_
  simp only [Set.mem_symmDiff, Set.mem_ofPred_eq] at h𝔭 ⊢
  tauto

/-- In a finite Galois extension `K / ℚ`, the height-one primes of `𝓞 K` lying over completely
split rational primes have natural density `1`. -/
theorem hasNaturalDensity_preimage_splitCompletely
    (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K] :
    HasNaturalDensity
      {𝔭 : HeightOneSpectrum (𝓞 K) |
        𝔭.under (𝓞 ℚ) ∈ NumberField.Chebotarev.splitCompletelyPrimeSet ℚ K} 1 := by
  rw [← setOf_isUnramifiedAt_and_inertiaDeg_eq_one_eq_preimage_splitCompletely K]
  exact hasNaturalDensity_isUnramifiedAt_and_inertiaDeg_eq_one K

/-- **Exact `n`-to-`1` split-prime fiber counting transfer.** For any extension `E / K` of number
fields and any set `R ⊆ splitCompletelyPrimeSet K E`, the preimage of `R` under prime contraction
has exactly `[E : K]` times as many primes below every real cutoff `x`. -/
theorem primeCount_preimage_under_eq_finrank_mul {K E : Type*} [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra K E] {R : Set (HeightOneSpectrum (𝓞 K))}
    (hR : R ⊆ NumberField.Chebotarev.splitCompletelyPrimeSet K E) (x : ℝ) :
    TauCeti.primeCount E {𝔓 : HeightOneSpectrum (𝓞 E) | 𝔓.under (𝓞 K) ∈ R} x =
      (Module.finrank K E : ℝ) * TauCeti.primeCount K R x := by
  refine primeCount_eq_mul_of_card_fiber
    (π := fun 𝔓 : HeightOneSpectrum (𝓞 E) ↦ 𝔓.under (𝓞 K))
    (fun _ h𝔓 ↦ h𝔓) ?_ ?_ x
  · intro 𝔓 h𝔓
    have hsp := hR h𝔓
    rw [mem_splitCompletelyPrimeSet_iff, IsFractionRing.finrank_eq (𝓞 K) K (𝓞 E) E] at hsp
    have : 𝔓.asIdeal.LiesOver (𝔓.under (𝓞 K)).asIdeal := ⟨HeightOneSpectrum.under_asIdeal _ 𝔓⟩
    have hf : 𝔓.asIdeal.inertiaDeg (𝓞 K) = 1 :=
      (Ideal.ramificationIdx_eq_one_and_inertiaDeg_eq_one_of_ncard_primesOver_eq_finrank
        (𝔓.under (𝓞 K)).asIdeal 𝔓.asIdeal hsp).2
    exact HeightOneSpectrum.absNorm_eq_absNorm_under_of_inertiaDeg_eq_one hf
  · intro 𝔭 h𝔭
    have hsp := hR h𝔭
    rw [mem_splitCompletelyPrimeSet_iff] at hsp
    have hdiv : ∀ 𝔓 : HeightOneSpectrum (𝓞 E),
        (𝔓.under (𝓞 K) = 𝔭 ∧ 𝔓 ∈ {𝔓 : HeightOneSpectrum (𝓞 E) | 𝔓.under (𝓞 K) ∈ R}) ↔
          𝔓.asIdeal ∣ Ideal.map (algebraMap (𝓞 K) (𝓞 E)) 𝔭.asIdeal := fun 𝔓 ↦ by
      rw [← Ideal.liesOver_iff_dvd_map 𝔓.isPrime.ne_top]
      exact ⟨fun ⟨h, _⟩ ↦ ⟨(congrArg HeightOneSpectrum.asIdeal h).symm⟩,
        fun h ↦ by
          have heq : 𝔓.under (𝓞 K) = 𝔭 := HeightOneSpectrum.ext h.over.symm
          exact ⟨heq, Set.mem_ofPred_eq.mpr (heq ▸ h𝔭)⟩⟩
    let e : {𝔓 : HeightOneSpectrum (𝓞 E) //
        𝔓.under (𝓞 K) = 𝔭 ∧ 𝔓 ∈ {𝔓 : HeightOneSpectrum (𝓞 E) | 𝔓.under (𝓞 K) ∈ R}} ≃
        𝔭.asIdeal.primesOver (𝓞 E) :=
      (Equiv.subtypeEquivRight hdiv).trans
        (HeightOneSpectrum.equivPrimesOver (𝓞 E) 𝔭.ne_bot)
    rw [Nat.card_congr e, Nat.card_coe_set_eq, hsp]

/-- **Split-prime restricted density transfer.** When the reference set `S` consists of primes of
`𝓞 K` that split completely in `E`, restricted natural density inside `S` equals restricted natural
density of the preimages inside `𝓞 E`. -/
theorem hasRestrictedNaturalDensity_preimage_under_iff {K E : Type*} [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra K E] {R S : Set (HeightOneSpectrum (𝓞 K))}
    (hS : S ⊆ NumberField.Chebotarev.splitCompletelyPrimeSet K E) {δ : ℝ} :
    HasRestrictedNaturalDensity R S δ ↔
      HasRestrictedNaturalDensity
        {𝔓 : HeightOneSpectrum (𝓞 E) | 𝔓.under (𝓞 K) ∈ R}
        {𝔓 : HeightOneSpectrum (𝓞 E) | 𝔓.under (𝓞 K) ∈ S} δ := by
  rw [hasRestrictedNaturalDensity_def, hasRestrictedNaturalDensity_def]
  have hinter :
      {𝔓 : HeightOneSpectrum (𝓞 E) | 𝔓.under (𝓞 K) ∈ R} ∩
        {𝔓 : HeightOneSpectrum (𝓞 E) | 𝔓.under (𝓞 K) ∈ S} =
      {𝔓 : HeightOneSpectrum (𝓞 E) | 𝔓.under (𝓞 K) ∈ R ∩ S} := by
    ext 𝔓
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
  have hdeg : (Module.finrank K E : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  simp_rw [hinter,
    primeCount_preimage_under_eq_finrank_mul (Set.inter_subset_right.trans hS),
    primeCount_preimage_under_eq_finrank_mul hS,
    mul_div_mul_left _ _ hdeg]

end DegreeOneAndSplitTransfer

end NumberField.Set

/-! ### Inert-prime and mod-`4` Chebotarev density for odd prime-degree Galois fields -/

namespace NumberField.Chebotarev

section InertPrimes

/-- The set of height-one primes `p` of `𝓞 ℚ` that remain inert (prime) in `𝓞 K`. -/
def inertPrimes (K : Type*) [Field K] [NumberField K] : Set (HeightOneSpectrum (𝓞 ℚ)) :=
  {p | (Ideal.map (algebraMap (𝓞 ℚ) (𝓞 K)) p.asIdeal).IsPrime}

/-- Definitional expansion of `inertPrimes K`. -/
theorem inertPrimes_def (K : Type*) [Field K] [NumberField K] :
    inertPrimes K = {p | (Ideal.map (algebraMap (𝓞 ℚ) (𝓞 K)) p.asIdeal).IsPrime} := by
  rw [inertPrimes]

/-- Membership characterization for `inertPrimes K`. -/
@[simp, grind =]
theorem mem_inertPrimes_iff {K : Type*} [Field K] [NumberField K]
    {p : HeightOneSpectrum (𝓞 ℚ)} :
    p ∈ inertPrimes K ↔ (Ideal.map (algebraMap (𝓞 ℚ) (𝓞 K)) p.asIdeal).IsPrime := by
  rw [inertPrimes_def, Set.mem_ofPred_eq]

/-- Mapping a height-one prime `p` of `𝓞 ℚ` to `𝓞 K` produces the principal ideal generated by
`Ideal.absNorm p.asIdeal`. -/
private lemma map_asIdeal_rat_eq_span_absNorm {K : Type*} [Field K] [NumberField K]
    (p : HeightOneSpectrum (𝓞 ℚ)) :
    Ideal.map (algebraMap (𝓞 ℚ) (𝓞 K)) p.asIdeal =
      Ideal.span {((Ideal.absNorm p.asIdeal : ℕ) : 𝓞 K)} := by
  have hp : p.asIdeal = Ideal.span {((Ideal.absNorm p.asIdeal : ℕ) : 𝓞 ℚ)} := by
    rw [Rat.HeightOneSpectrum.absNorm_asIdeal]
    exact Rat.HeightOneSpectrum.asIdeal_eq_span_natGenerator p
  conv_lhs => rw [hp]
  rw [Ideal.map_span, Set.image_singleton, map_natCast]

/-- A rational prime `p` is inert in `K` if and only if there is a prime of `𝓞 K` above `p` with
full inertia degree `Module.finrank ℚ K`. -/
theorem mem_inertPrimes_iff_exists_inertiaDeg_eq_finrank {K : Type*} [Field K] [NumberField K]
    {p : HeightOneSpectrum (𝓞 ℚ)} :
    p ∈ inertPrimes K ↔
      ∃ 𝔭 : HeightOneSpectrum (𝓞 K),
        𝔭.under (𝓞 ℚ) = p ∧ 𝔭.asIdeal.inertiaDeg (𝓞 ℚ) = Module.finrank ℚ K := by
  rw [mem_inertPrimes_iff]
  constructor
  · intro hprime
    have hne : Ideal.map (algebraMap (𝓞 ℚ) (𝓞 K)) p.asIdeal ≠ ⊥ := by
      rw [map_asIdeal_rat_eq_span_absNorm, Ne, Ideal.span_singleton_eq_bot, Nat.cast_eq_zero]
      exact (NumberField.HeightOneSpectrum.one_lt_absNorm p).ne_bot
    let 𝔭 : HeightOneSpectrum (𝓞 K) :=
      ⟨Ideal.map (algebraMap (𝓞 ℚ) (𝓞 K)) p.asIdeal, hprime, hne⟩
    have hunder : 𝔭.under (𝓞 ℚ) = p := by
      apply HeightOneSpectrum.ext
      have hle : p.asIdeal ≤ 𝔭.asIdeal.comap (algebraMap (𝓞 ℚ) (𝓞 K)) := Ideal.le_comap_map
      have hnt : 𝔭.asIdeal.comap (algebraMap (𝓞 ℚ) (𝓞 K)) ≠ ⊤ :=
        (Ideal.IsPrime.comap (algebraMap (𝓞 ℚ) (𝓞 K))).ne_top
      exact (p.isMaximal.eq_of_le hnt hle).symm
    have hnorm : Ideal.absNorm 𝔭.asIdeal = Ideal.absNorm p.asIdeal ^ Module.finrank ℚ K := by
      change Ideal.absNorm (Ideal.map (algebraMap (𝓞 ℚ) (𝓞 K)) p.asIdeal) = _
      rw [map_asIdeal_rat_eq_span_absNorm, Ideal.absNorm_span_natCast, RingOfIntegers.rank]
    have : 𝔭.asIdeal.LiesOver p.asIdeal := ⟨(congrArg HeightOneSpectrum.asIdeal hunder).symm⟩
    have hpow := Ideal.absNorm_pow_inertiaDeg p.asIdeal 𝔭.asIdeal
    rw [hnorm] at hpow
    have hgt1 : 1 < Ideal.absNorm p.asIdeal := NumberField.HeightOneSpectrum.one_lt_absNorm p
    exact ⟨𝔭, hunder, Nat.pow_right_injective hgt1 hpow⟩
  · rintro ⟨𝔭, rfl, hf⟩
    have : 𝔭.asIdeal.LiesOver (𝔭.under (𝓞 ℚ)).asIdeal := ⟨HeightOneSpectrum.under_asIdeal _ 𝔭⟩
    have hrat : TauCeti.rationalPrimeBelow 𝔭 = Ideal.absNorm (𝔭.under (𝓞 ℚ)).asIdeal := by
      rw [TauCeti.rationalPrimeBelow_def, ← Ideal.absNorm_under_ringOfIntegers_rat 𝔭.asIdeal]
      rfl
    have hnorm : Ideal.absNorm 𝔭.asIdeal = TauCeti.rationalPrimeBelow 𝔭 ^ Module.finrank ℚ K := by
      rw [hrat, ← hf, Ideal.absNorm_pow_inertiaDeg (𝔭.under (𝓞 ℚ)).asIdeal 𝔭.asIdeal]
    have hspan := TauCeti.asIdeal_eq_span_singleton_of_absNorm_eq_pow_finrank hnorm
    rw [hrat] at hspan
    rw [map_asIdeal_rat_eq_span_absNorm, ← hspan]
    exact 𝔭.isPrime

/-- For any finite Galois extension `L / K` of number fields, `splitCompletelyPrimeSet K L` has
natural density `1 / [L : K]`. -/
theorem hasNaturalDensity_splitCompletelyPrimeSet (K L : Type*) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [IsGalois K L] :
    NumberField.Set.HasNaturalDensity (splitCompletelyPrimeSet K L)
      (1 / (Module.finrank K L : ℝ)) := by
  rw [splitCompletelyPrimeSet_eq_frobeniusPrimeSet_one]
  exact hasNaturalDensity_frobeniusPrimeSet_one K L

/-- For an unramified rational prime `p` in a prime-degree Galois extension `K / ℚ`, `p` is inert
in `K` if and only if `p` does not split completely in `K`. -/
private lemma mem_inertPrimes_iff_notMem_splitCompletely_of_notMem_ramified
    {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K]
    (hprime : Nat.Prime (Module.finrank ℚ K)) {p : HeightOneSpectrum (𝓞 ℚ)}
    (hnr : p ∉ ramifiedPrimes ℚ K) :
    p ∈ inertPrimes K ↔ p ∉ splitCompletelyPrimeSet ℚ K := by
  have hur : ∀ (Q : Ideal (𝓞 K)) [Q.IsPrime] [Q.LiesOver p.asIdeal],
      Algebra.IsUnramifiedAt (𝓞 ℚ) Q := by
    by_contra h
    exact hnr ((mem_ramifiedPrimes_iff p).mpr h)
  obtain ⟨𝔭, rfl⟩ := HeightOneSpectrum.under_surjective (𝓞 ℚ) (𝓞 K) p
  have : 𝔭.asIdeal.LiesOver (𝔭.under (𝓞 ℚ)).asIdeal := ⟨HeightOneSpectrum.under_asIdeal _ 𝔭⟩
  have h𝔭ur : Algebra.IsUnramifiedAt (𝓞 ℚ) 𝔭.asIdeal := hur 𝔭.asIdeal
  obtain ⟨σ, hσ⟩ := NumberField.exists_isArithFrobAt ℚ 𝔭.asIdeal 𝔭.ne_bot
  have hord : orderOf σ = 𝔭.asIdeal.inertiaDeg (𝓞 ℚ) :=
    Ideal.orderOf_eq_inertiaDeg_of_isArithFrobAt 𝔭.asIdeal hσ
  have hdvd : orderOf σ ∣ Module.finrank ℚ K := by
    rw [← IsGalois.card_aut_eq_finrank ℚ K]
    exact orderOf_dvd_natCard σ
  constructor
  · intro hin hsp
    rw [mem_inertPrimes_iff_exists_inertiaDeg_eq_finrank] at hin
    obtain ⟨𝔮, h𝔮u, h𝔮f⟩ := hin
    have : 𝔮.asIdeal.LiesOver (𝔭.under (𝓞 ℚ)).asIdeal :=
      ⟨(congrArg HeightOneSpectrum.asIdeal h𝔮u).symm⟩
    rw [mem_splitCompletelyPrimeSet_iff, IsFractionRing.finrank_eq (𝓞 ℚ) ℚ (𝓞 K) K] at hsp
    have hf1 : 𝔮.asIdeal.inertiaDeg (𝓞 ℚ) = 1 :=
      (Ideal.ramificationIdx_eq_one_and_inertiaDeg_eq_one_of_ncard_primesOver_eq_finrank
        (𝔭.under (𝓞 ℚ)).asIdeal 𝔮.asIdeal hsp).2
    have := hprime.two_le
    omega
  · intro hnsp
    rw [mem_inertPrimes_iff_exists_inertiaDeg_eq_finrank]
    refine ⟨𝔭, rfl, ?_⟩
    rw [← hord]
    rcases hprime.eq_one_or_self_of_dvd (orderOf σ) hdvd with h1 | hself
    · exfalso
      apply hnsp
      rw [← degreeOnePrimeSet_sdiff_ramifiedPrimes_eq ℚ K]
      exact ⟨mem_degreeOnePrimeSet_iff.mpr ⟨𝔭, rfl, hord.symm.trans h1⟩, hnr⟩
    · exact hself

/-- **Natural density of inert rational primes in a prime-degree Galois field.** If `K / ℚ` is
Galois of prime degree `ℓ = [K : ℚ]`, then `inertPrimes K` has natural density `(ℓ - 1) / ℓ`. -/
theorem hasNaturalDensity_inertPrimes (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K]
    (hprime : Nat.Prime (Module.finrank ℚ K)) :
    NumberField.Set.HasNaturalDensity (inertPrimes K)
      (((Module.finrank ℚ K : ℝ) - 1) / (Module.finrank ℚ K : ℝ)) := by
  have hcompl := (hasNaturalDensity_splitCompletelyPrimeSet ℚ K).compl
  have hdeg : (Module.finrank ℚ K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hprime.ne_zero
  have hval : 1 - 1 / (Module.finrank ℚ K : ℝ) =
      ((Module.finrank ℚ K : ℝ) - 1) / (Module.finrank ℚ K : ℝ) := by
    field_simp [hdeg]
  rw [hval] at hcompl
  refine hcompl.of_finite_symmDiff ((ramifiedPrimes ℚ K).finite_toSet.subset fun p hp ↦ ?_)
  by_contra hnr
  have hiff := mem_inertPrimes_iff_notMem_splitCompletely_of_notMem_ramified hprime
    (fun hm ↦ hnr (Finset.mem_coe.mpr hm))
  simp only [Set.mem_symmDiff, Set.mem_compl_iff] at hp
  tauto

/-- For an odd-degree number field `K`, adjoining a primitive `4`-th root of unity produces a
quadratic extension `[CyclotomicField 4 K : K] = 2`. -/
private lemma finrank_cyclotomicField_four_eq_two (K : Type*) [Field K] [NumberField K]
    (hodd : Odd (Module.finrank ℚ K)) :
    Module.finrank K (CyclotomicField 4 K) = 2 := by
  let M := CyclotomicField 4 K
  have hcyc : IsCyclotomicExtension {4} K M := CyclotomicField.isCyclotomicExtension 4 K
  have hfinKM : FiniteDimensional K M :=
    IsCyclotomicExtension.finiteDimensional (S := {4}) (K := K) M
  have hgalKM : IsGalois K M :=
    IsCyclotomicExtension.isGalois (S := {4}) (K := K) (L := M)
  obtain ⟨ζ, hζ⟩ := IsCyclotomicExtension.exists_isPrimitiveRoot (S := {4}) K M
    (Set.mem_singleton 4) (by norm_num)
  have hle : Module.finrank K M ≤ 2 := by
    have hcard : Nat.card (M ≃ₐ[K] M) ≤ Nat.card (ZMod 4)ˣ :=
      Nat.card_le_card_of_injective _ (hζ.autToPow_injective K)
    rw [IsGalois.card_aut_eq_finrank K M, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
      at hcard
    exact hcard.trans (by decide)
  have hne1 : Module.finrank K M ≠ 1 := by
    intro h1
    have hbij : Function.Bijective (algebraMap K M) :=
      (Algebra.finrank_eq_one_iff_bijective_algebraMap (F := K) (E := M)).mp h1
    obtain ⟨ζ₀, hζ₀⟩ := hbij.2 ζ
    have hprim0 : IsPrimitiveRoot ζ₀ 4 := by
      have hζ' : IsPrimitiveRoot (algebraMap K M ζ₀) 4 := hζ₀.symm ▸ hζ
      exact hζ'.of_map_of_injective (algebraMap K M).injective
    let E : IntermediateField ℚ K := IntermediateField.adjoin ℚ {ζ₀}
    have hcycE : IsCyclotomicExtension {4} ℚ E :=
      hprim0.intermediateField_adjoin_isCyclotomicExtension (K := ℚ)
    have hirr : Irreducible (Polynomial.cyclotomic 4 ℚ) :=
      Polynomial.cyclotomic.irreducible_rat (by decide)
    have hdegE : Module.finrank ℚ E = 2 := by
      have htot := IsCyclotomicExtension.finrank (n := 4) E hirr
      simpa [show Nat.totient 4 = 2 by decide] using htot
    have hdvd : 2 ∣ Module.finrank ℚ K := by
      rw [← hdegE]
      exact ⟨Module.finrank E K, (Module.finrank_mul_finrank ℚ E K).symm⟩
    obtain ⟨k, hk⟩ := hodd
    omega
  have hpos : 0 < Module.finrank K M := Module.finrank_pos
  change Module.finrank K M = 2
  omega

/-- **Joint inert + mod-`4` Chebotarev density for odd prime-degree Galois fields.** Let `K / ℚ` be
Galois of odd prime degree `ℓ = [K : ℚ]`. For `a ∈ {1, 3}`, the rational primes that are inert in
`K` and satisfy `N(p) ≡ a (mod 4)` have natural density `(ℓ - 1) / (2 * ℓ)`. -/
theorem hasNaturalDensity_inertPrimes_mod_four (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K]
    (hprime : Nat.Prime (Module.finrank ℚ K)) (hodd : Odd (Module.finrank ℚ K)) {a : ℕ}
    (ha : a = 1 ∨ a = 3) :
    NumberField.Set.HasNaturalDensity
      {p : HeightOneSpectrum (𝓞 ℚ) | p ∈ inertPrimes K ∧ Ideal.absNorm p.asIdeal % 4 = a}
      (((Module.finrank ℚ K : ℝ) - 1) / (2 * (Module.finrank ℚ K : ℝ))) := by
  classical
  let M := CyclotomicField 4 K
  have hcyc : IsCyclotomicExtension {4} K M := CyclotomicField.isCyclotomicExtension 4 K
  have hfinKM : FiniteDimensional K M :=
    IsCyclotomicExtension.finiteDimensional (S := {4}) (K := K) M
  have hNFM : NumberField M := NumberField.of_module_finite K M
  have hgalQM : IsGalois ℚ M :=
    IsCyclotomicExtension.isGalois_of_isGalois_of_isCyclotomicExtension ℚ K M {4}
  obtain ⟨ζ, hζ⟩ := IsCyclotomicExtension.exists_isPrimitiveRoot (S := {4}) K M
    (Set.mem_singleton 4) (by norm_num)
  have hfin_two : Module.finrank K M = 2 := finrank_cyclotomicField_four_eq_two K hodd
  have hfinQM : Module.finrank ℚ M = Module.finrank ℚ K * 2 := by
    rw [← Module.finrank_mul_finrank ℚ K M, hfin_two]
  -- Construct the joint restriction isomorphism `Gal(M/ℚ) ≃* Gal(K/ℚ) × (ZMod 4)ˣ`.
  let ψ : Gal(M/ℚ) →* Gal(K/ℚ) × (ZMod 4)ˣ :=
    (AlgEquiv.restrictNormalHom K).prod (hζ.autToPow ℚ)
  have hψ_inj : Function.Injective ψ :=
    IsCyclotomicExtension.restrictNormalHom_prod_autToPow_injective ℚ K M 4 hζ
  have hcard_eq : Nat.card Gal(M/ℚ) = Nat.card (Gal(K/ℚ) × (ZMod 4)ˣ) := by
    rw [Nat.card_prod, IsGalois.card_aut_eq_finrank ℚ M, IsGalois.card_aut_eq_finrank ℚ K,
      hfinQM, Nat.card_eq_fintype_card (α := (ZMod 4)ˣ), ZMod.card_units_eq_totient]
    rfl
  have hψ_bij : Function.Bijective ψ :=
    (Nat.bijective_iff_injective_and_card ψ).mpr ⟨hψ_inj, hcard_eq⟩
  let e : Gal(M/ℚ) ≃* Gal(K/ℚ) × (ZMod 4)ˣ := MulEquiv.ofBijective ψ hψ_bij
  -- Both `Gal(K/ℚ)` (of prime order) and `(ZMod 4)ˣ` are abelian, hence so is `Gal(M/ℚ)`.
  have hcycK : IsCyclic Gal(K/ℚ) := by
    have : Fact (Nat.Prime (Nat.card Gal(K/ℚ))) :=
      ⟨by rwa [IsGalois.card_aut_eq_finrank ℚ K]⟩
    exact isCyclic_of_prime_card (α := Gal(K/ℚ)) rfl
  have hcommK : ∀ σ₁ σ₂ : Gal(K/ℚ), σ₁ * σ₂ = σ₂ * σ₁ :=
    fun σ₁ σ₂ ↦ (IsCyclic.commGroup (α := Gal(K/ℚ))).mul_comm σ₁ σ₂
  have hcommM : ∀ ρ₁ ρ₂ : Gal(M/ℚ), ρ₁ * ρ₂ = ρ₂ * ρ₁ := by
    intro ρ₁ ρ₂
    apply e.injective
    rw [map_mul, map_mul]
    ext1
    · exact hcommK _ _
    · exact mul_comm _ _
  -- Pick the unit `u : (ZMod 4)ˣ` corresponding to `a ∈ {1, 3}`.
  let u : (ZMod 4)ˣ := if a = 1 then 1 else -1
  have hu_val : (u : ZMod 4) = (a : ZMod 4) := by
    rcases ha with rfl | rfl
    · simp only [u, ↓reduceIte, Units.val_one, Nat.cast_one]
    · simp only [u, OfNat.ofNat_ne_one, ↓reduceIte, Units.val_neg, Units.val_one, Nat.cast_ofNat]
      decide
  have ha_mod : a % 4 = a := by
    rcases ha with rfl | rfl <;> decide
  -- Collect the Frobenius prime sets of `e.symm (σ, u)` over all `σ ≠ 1` in `Gal(K/ℚ)`.
  let S_gal : Finset Gal(K/ℚ) := Finset.univ.filter (fun σ : Gal(K/ℚ) ↦ σ ≠ 1)
  let f : Gal(K/ℚ) → Set (HeightOneSpectrum (𝓞 ℚ)) :=
    fun σ ↦ frobeniusPrimeSet ℚ M (ConjClasses.mk (e.symm (σ, u)))
  have hdisj : (S_gal : Set Gal(K/ℚ)).PairwiseDisjoint f := by
    intro σ₁ _ σ₂ _ hne
    refine disjoint_frobeniusPrimeSet fun hconj ↦ hne ?_
    have hconj' := ConjClasses.mk_eq_mk_iff_isConj.mp hconj
    obtain ⟨g, hg⟩ := isConj_iff.mp hconj'
    have heq : e.symm (σ₁, u) = e.symm (σ₂, u) := by
      have : g * e.symm (σ₁, u) * g⁻¹ = e.symm (σ₁, u) := by
        rw [hcommM g, mul_inv_cancel_right]
      exact this.symm.trans hg
    exact congrArg Prod.fst (e.symm.injective heq)
  have hdens_each : ∀ σ ∈ S_gal,
      NumberField.Set.HasNaturalDensity (f σ) (1 / (2 * (Module.finrank ℚ K : ℝ))) := by
    intro σ _
    have h := hasNaturalDensity_frobeniusPrimeSet ℚ M (ConjClasses.mk (e.symm (σ, u)))
    have h1 : Nat.card (ConjClasses.mk (e.symm (σ, u))).carrier = 1 := by
      rw [Nat.card_coe_set_eq, ConjClasses.ncard_carrier_mk_of_mem_center]
      exact Submonoid.mem_center_iff.mpr fun τ ↦ hcommM τ _
    rw [h1, Nat.cast_one, IsGalois.card_aut_eq_finrank ℚ M, hfinQM, Nat.cast_mul, Nat.cast_ofNat,
      mul_comm] at h
    exact h
  have hdens_union := NumberField.Set.hasNaturalDensity_biUnion_finset hdens_each hdisj
  have hcard_Sgal : S_gal.card = Module.finrank ℚ K - 1 := by
    have h1 : S_gal = Finset.univ.erase (1 : Gal(K/ℚ)) := by
      ext σ
      simp [S_gal]
    rw [h1, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank ℚ K]
  rw [Finset.sum_const, nsmul_eq_mul, hcard_Sgal] at hdens_union
  have hval : ((Module.finrank ℚ K - 1 : ℕ) : ℝ) * (1 / (2 * (Module.finrank ℚ K : ℝ))) =
      ((Module.finrank ℚ K : ℝ) - 1) / (2 * (Module.finrank ℚ K : ℝ)) := by
    rw [Nat.cast_sub hprime.one_lt.le, Nat.cast_one, mul_one_div]
  rw [hval] at hdens_union
  -- Compare `⋃ σ ∈ S_gal, f σ` with `{p | p ∈ inertPrimes K ∧ N(p) % 4 = a}` away from finitely
  -- many primes (`ramifiedPrimes ℚ M` and the primes dividing `4`).
  have hfin4 : {p : HeightOneSpectrum (𝓞 ℚ) | (4 : 𝓞 ℚ) ∈ p.asIdeal}.Finite := by
    have hne4 : Ideal.span {(4 : 𝓞 ℚ)} ≠ ⊥ := by
      rw [Ne, Ideal.span_singleton_eq_bot]
      exact_mod_cast (by norm_num : (4 : ℚ) ≠ 0)
    refine (Ideal.finite_factors hne4).subset fun p hp ↦ ?_
    rw [Set.mem_ofPred_eq, Ideal.dvd_span_singleton]
    exact hp
  refine hdens_union.of_finite_symmDiff
    (((ramifiedPrimes ℚ M).finite_toSet.union hfin4).subset fun p hp ↦ ?_)
  by_contra hgood
  rw [Set.mem_union, not_or] at hgood
  obtain ⟨hnrM, h4⟩ := hgood
  have hurM : ∀ (Q : Ideal (𝓞 M)) [Q.IsPrime] [Q.LiesOver p.asIdeal],
      Algebra.IsUnramifiedAt (𝓞 ℚ) Q := by
    by_contra h
    exact hnrM (Finset.mem_coe.mpr ((mem_ramifiedPrimes_iff p).mpr h))
  have hnrK : p ∉ ramifiedPrimes ℚ K := fun hK ↦
    hnrM (Finset.mem_coe.mpr (ramifiedPrimes_subset_ramifiedPrimes hK))
  have hiff_mem :
      (p ∈ {q : HeightOneSpectrum (𝓞 ℚ) | q ∈ inertPrimes K ∧ Ideal.absNorm q.asIdeal % 4 = a}) ↔
        p ∈ ⋃ σ ∈ S_gal, f σ := by
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter,
      Finset.mem_univ, true_and, f, S_gal]
    have hcomp_each : ∀ σ : Gal(K/ℚ),
        p ∈ frobeniusPrimeSet ℚ M (ConjClasses.mk (e.symm (σ, u))) ↔
          p ∈ frobeniusPrimeSet ℚ K (ConjClasses.mk σ) ∧
            Ideal.absNorm p.asIdeal % 4 = a := by
      intro σ
      rw [mem_frobeniusPrimeSet_mk_iff_restrictNormal_autToPow (L := K) h4 hurM hζ]
      have hpair : ψ (e.symm (σ, u)) = (σ, u) := e.apply_symm_apply (σ, u)
      have hfst : (e.symm (σ, u)).restrictNormal K = σ := congrArg Prod.fst hpair
      have hsnd : hζ.autToPow ℚ (e.symm (σ, u)) = u := congrArg Prod.snd hpair
      rw [hfst, hsnd, hu_val, eq_comm, ZMod.natCast_eq_natCast_iff', ha_mod]
    simp_rw [hcomp_each, exists_and_right]
    refine and_congr_left fun _ ↦ ?_
    rw [mem_inertPrimes_iff_notMem_splitCompletely_of_notMem_ramified hprime hnrK,
      splitCompletelyPrimeSet_eq_frobeniusPrimeSet_one]
    constructor
    · intro hn1
      have hurK : ∀ (Q : Ideal (𝓞 K)) [Q.IsPrime] [Q.LiesOver p.asIdeal],
          Algebra.IsUnramifiedAt (𝓞 ℚ) Q := by
        by_contra h
        exact hnrK ((mem_ramifiedPrimes_iff p).mpr h)
      obtain ⟨σ, hσ⟩ := ConjClasses.mk_surjective (artinSymbol p.asIdeal hurK)
      have hmem : p ∈ frobeniusPrimeSet ℚ K (ConjClasses.mk σ) :=
        mem_frobeniusPrimeSet_iff.mpr ⟨hurK, hσ.symm⟩
      refine ⟨σ, ?_, hmem⟩
      rintro rfl
      exact hn1 (by simpa [ConjClasses.one_eq_mk_one] using hmem)
    · rintro ⟨σ, hσne, hmem⟩ h1
      have heq : ConjClasses.mk σ = 1 := by
        by_contra hne
        exact Set.disjoint_left.mp (disjoint_frobeniusPrimeSet hne) hmem h1
      rw [ConjClasses.one_eq_mk_one, ConjClasses.mk_eq_mk_iff_isConj] at heq
      obtain ⟨g, hg⟩ := isConj_iff.mp heq
      have hσ1 : σ = 1 := by
        have hmul : g * σ * g⁻¹ = σ := by
          rw [hcommK g, mul_inv_cancel_right]
        exact hmul.symm.trans hg
      exact hσne hσ1
  simp only [Set.mem_symmDiff] at hp
  tauto

/-- **Restricted mod-`4` density inside inert rational primes.** For a Galois field `K / ℚ` of odd
prime degree and each `a ∈ {1, 3}`, the rational primes `p ≡ a (mod 4)` have restricted natural
density `1 / 2` inside `inertPrimes K`. -/
theorem hasRestrictedNaturalDensity_mod_four_inertPrimes (K : Type*) [Field K] [NumberField K]
    [IsGalois ℚ K] (hprime : Nat.Prime (Module.finrank ℚ K)) (hodd : Odd (Module.finrank ℚ K))
    {a : ℕ} (ha : a = 1 ∨ a = 3) :
    NumberField.Set.HasRestrictedNaturalDensity
      {p : HeightOneSpectrum (𝓞 ℚ) | Ideal.absNorm p.asIdeal % 4 = a}
      (inertPrimes K) (1 / 2) := by
  have hinter :
      {p : HeightOneSpectrum (𝓞 ℚ) | Ideal.absNorm p.asIdeal % 4 = a} ∩ inertPrimes K =
      {p : HeightOneSpectrum (𝓞 ℚ) | p ∈ inertPrimes K ∧ Ideal.absNorm p.asIdeal % 4 = a} := by
    ext p
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, and_comm]
  have hnum := hasNaturalDensity_inertPrimes_mod_four K hprime hodd ha
  rw [← hinter] at hnum
  have hden := hasNaturalDensity_inertPrimes K hprime
  have hdeg_pos : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := Nat.cast_pos.mpr hprime.pos
  have hsub_pos : (0 : ℝ) < (Module.finrank ℚ K : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := Nat.ofNat_le_cast.mpr hprime.two_le
    linarith
  have hden_ne : ((Module.finrank ℚ K : ℝ) - 1) / (Module.finrank ℚ K : ℝ) ≠ 0 :=
    div_ne_zero hsub_pos.ne' hdeg_pos.ne'
  have hratio := NumberField.Set.HasRestrictedNaturalDensity.of_hasNaturalDensity hnum hden hden_ne
  have hval :
      (((Module.finrank ℚ K : ℝ) - 1) / (2 * (Module.finrank ℚ K : ℝ))) /
        (((Module.finrank ℚ K : ℝ) - 1) / (Module.finrank ℚ K : ℝ)) = 1 / 2 := by
    field_simp [hdeg_pos.ne', hsub_pos.ne']
  rwa [hval] at hratio

end InertPrimes

end NumberField.Chebotarev

/-! ### Concrete `[Nontrivial]` witnesses over `ℚ` -/

namespace NumberField.Set

section RationalWitnesses

private noncomputable def ratPrimeOfPrime (p : ℕ) (hp : p.Prime) : HeightOneSpectrum (𝓞 ℚ) :=
  (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨p, hp⟩

private lemma absNorm_ratPrimeOfPrime (p : ℕ) (hp : p.Prime) :
    Ideal.absNorm (ratPrimeOfPrime p hp).asIdeal = p := by
  rw [Rat.HeightOneSpectrum.absNorm_asIdeal]
  exact congrArg Subtype.val
    ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).apply_symm_apply ⟨p, hp⟩)

/-- The set of odd rational primes in `HeightOneSpectrum (𝓞 ℚ)` has natural density `1`. -/
theorem hasNaturalDensity_oddPrimes_rat :
    HasNaturalDensity {p : HeightOneSpectrum (𝓞 ℚ) | Odd (Ideal.absNorm p.asIdeal)} 1 := by
  refine hasNaturalDensity_univ.of_finite_symmDiff ?_
  have hsub :
      {p : HeightOneSpectrum (𝓞 ℚ) | Odd (Ideal.absNorm p.asIdeal)} ∆ Set.univ ⊆
        {ratPrimeOfPrime 2 Nat.prime_two} := by
    intro p hp
    simp only [Set.mem_symmDiff, Set.mem_ofPred_eq, Set.mem_univ, not_true_eq_false, and_false,
      false_or, true_and] at hp
    have hprime : (Ideal.absNorm p.asIdeal).Prime := by
      rw [Rat.HeightOneSpectrum.absNorm_asIdeal]
      exact (Rat.HeightOneSpectrum.primesEquiv p).2
    have h2 : Ideal.absNorm p.asIdeal = 2 := by
      rcases hprime.eq_two_or_odd' with h2 | hodd
      · exact h2
      · exact (hp hodd).elim
    rw [Set.mem_singleton_iff]
    apply (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).injective
    apply Subtype.ext
    have hL : ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)) p : ℕ) = 2 := by
      change Rat.HeightOneSpectrum.natGenerator p = 2
      rw [← Rat.HeightOneSpectrum.absNorm_asIdeal, h2]
    have hR : ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ))
        (ratPrimeOfPrime 2 Nat.prime_two) : ℕ) = 2 := by
      change Rat.HeightOneSpectrum.natGenerator (ratPrimeOfPrime 2 Nat.prime_two) = 2
      rw [← Rat.HeightOneSpectrum.absNorm_asIdeal, absNorm_ratPrimeOfPrime]
    exact hL.trans hR.symm
  exact (Set.finite_singleton _).subset hsub

/-- Inside the odd rational primes, each residue class `a ∈ {1, 3}` modulo `4` has restricted
natural density `1 / 2`. -/
theorem hasRestrictedNaturalDensity_mod_four_oddPrimes_rat {a : ℕ} (ha : a = 1 ∨ a = 3) :
    HasRestrictedNaturalDensity
      {p : HeightOneSpectrum (𝓞 ℚ) | Ideal.absNorm p.asIdeal % 4 = a}
      {p : HeightOneSpectrum (𝓞 ℚ) | Odd (Ideal.absNorm p.asIdeal)} (1 / 2) := by
  rw [hasRestrictedNaturalDensity_iff_of_hasNaturalDensity_one hasNaturalDensity_oddPrimes_rat]
  have hu : IsUnit (a : ZMod 4) := by
    rcases ha with rfl | rfl
    · exact isUnit_one
    · exact isUnit_iff_exists_inv.mpr ⟨3, by decide⟩
  have ha_mod : a % 4 = a := by
    rcases ha with rfl | rfl <;> decide
  have h := NumberField.Chebotarev.hasNaturalDensity_primesCongruent 4 a hu
  rw [ha_mod, show Nat.totient 4 = 2 by decide, Nat.cast_ofNat] at h
  exact h

/-- **Concrete `[Nontrivial]` restricted-density witness over `ℚ`.** On `R = {p | N(p) % 4 = 1}`
and `S = {p | Odd (N(p))}`, `R` has restricted natural density `1 / 2` in `S` (and neither `0` nor
`1`), witnessed by the concrete primes `5 ∈ R ∩ S`, `3 ∈ S \ R`, and `2 ∉ S`. -/
theorem exists_restrictedNaturalDensity_witness_rat :
    ∃ (R S : Set (HeightOneSpectrum (𝓞 ℚ)))
      (p₁ p₃ p₂ : HeightOneSpectrum (𝓞 ℚ)),
      HasRestrictedNaturalDensity R S (1 / 2) ∧
        ¬ HasRestrictedNaturalDensity R S 0 ∧
        ¬ HasRestrictedNaturalDensity R S 1 ∧
        p₁ ∈ R ∩ S ∧ p₃ ∈ S ∧ p₃ ∉ R ∧ p₂ ∉ S := by
  refine ⟨{p | Ideal.absNorm p.asIdeal % 4 = 1}, {p | Odd (Ideal.absNorm p.asIdeal)},
    ratPrimeOfPrime 5 (by decide), ratPrimeOfPrime 3 (by decide),
    ratPrimeOfPrime 2 Nat.prime_two, ?_⟩
  have hhalf := hasRestrictedNaturalDensity_mod_four_oddPrimes_rat (Or.inl rfl)
  refine ⟨hhalf, fun h0 ↦ ?_, fun h1 ↦ ?_, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · have := hhalf.unique h0
    norm_num at this
  · have := hhalf.unique h1
    norm_num at this
  · rw [Set.mem_ofPred_eq, absNorm_ratPrimeOfPrime]
  · rw [Set.mem_ofPred_eq, absNorm_ratPrimeOfPrime]
    decide
  · rw [Set.mem_ofPred_eq, absNorm_ratPrimeOfPrime]
    decide
  · rw [Set.mem_ofPred_eq, absNorm_ratPrimeOfPrime]
    decide
  · rw [Set.mem_ofPred_eq, absNorm_ratPrimeOfPrime]
    decide

end RationalWitnesses

end NumberField.Set

namespace TauCeti.ClassFieldTheory

open TauCeti.GlobalNumberFields

/-- **Concrete `[Nontrivial]` ray-class quotient fiber witness over `ℚ`.** For the modulus
`(4)·∞` of `ℚ` and the identity homomorphism on `RayClassGroup (ratModulus 4 four_ne_zero)`, the
trivial class fiber has both natural density `1 / 2` and restricted natural density `1 / 2` inside
the odd rational primes. -/
theorem exists_rayClassHomFiber_witness_rat :
    ∃ α : RayClassGroup (ratModulus 4 four_ne_zero),
      NumberField.Set.HasNaturalDensity
        (rayClassHomFiber (ratModulus 4 four_ne_zero)
          (MonoidHom.id (RayClassGroup (ratModulus 4 four_ne_zero))) α) (1 / 2) ∧
      NumberField.Set.HasRestrictedNaturalDensity
        (rayClassHomFiber (ratModulus 4 four_ne_zero)
          (MonoidHom.id (RayClassGroup (ratModulus 4 four_ne_zero))) α)
        {p : HeightOneSpectrum (𝓞 ℚ) | Odd (Ideal.absNorm p.asIdeal)} (1 / 2) := by
  have hcard : Nat.card (RayClassGroup (ratModulus 4 four_ne_zero)) = 2 := by
    rw [Nat.card_congr (ratModulusEquivZMod 4 four_ne_zero).toEquiv,
      Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
    decide
  refine ⟨1, ?_, ?_⟩
  · have h := hasNaturalDensity_rayClassHomFiber (ratModulus 4 four_ne_zero)
      (MonoidHom.id _) Function.surjective_id 1
    rwa [hcard, Nat.cast_ofNat] at h
  · have h := hasRestrictedNaturalDensity_rayClassHomFiber_of_hasNaturalDensity_one
      (ratModulus 4 four_ne_zero) (MonoidHom.id _) Function.surjective_id 1
      NumberField.Set.hasNaturalDensity_oddPrimes_rat
    rwa [hcard, Nat.cast_ofNat] at h

end TauCeti.ClassFieldTheory
