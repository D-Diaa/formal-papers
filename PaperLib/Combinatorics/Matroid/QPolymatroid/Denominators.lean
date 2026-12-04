module

public import PaperLib.Combinatorics.Matroid.QPolymatroid.Basic

/-!
# Denominators, Induced Integer Ranks, Rescaling, and Equivalences for $q$-Polymatroids

This module extends `PaperLib.Combinatorics.Matroid.QPolymatroid.Basic` with:
- Total-rank aliases (`PaperLib.QPolymatroid.totalRank`), subadditivity
  (`PaperLib.QPolymatroid.rk_sup_le_add`), and line bounds
  (`PaperLib.QPolymatroid.rk_span_singleton_le_one`),
- Zero-polymatroid and uniform-$q$-matroid identities, plus `[0, 1]`-rescaling
  (`PaperLib.QPolymatroid.scale`),
- The induced integer rank function `PaperLib.QPolymatroid.tau` (`τ_μ(V) = μ · ρ(V)`),
- Principal denominator predicates (`PaperLib.QPolymatroid.IsPrincipalDenominator`) and
  characterizations,
- Equivalence and scaling-equivalence invariance lemmas for total rank, denominators, and
  principal denominators.

## Main definitions

- `PaperLib.QPolymatroid.totalRank`: total-rank alias on `PaperLib.QPolymatroid`.
- `PaperLib.QPolymatroid.scale`: rational rescaling of a $q$-polymatroid by a scalar `c ∈ [0, 1]`.
- `PaperLib.QPolymatroid.tau`: induced integer rank function `τ_μ` associated with a rational
  denominator `μ`.
- `PaperLib.QPolymatroid.IsPrincipalDenominator`: relational principal denominator predicate.

## Main results

- `PaperLib.QPolymatroid.rk_sup_le_add`, `PaperLib.QPolymatroid.rk_span_singleton_le_one`,
  `PaperLib.QPolymatroid.scale_rk`, `PaperLib.QPolymatroid.scale_totalRank`: subadditivity, line
  bounds, and rescaling identities.
- `PaperLib.QPolymatroid.cast_tau`, `PaperLib.QPolymatroid.tau_mono`,
  `PaperLib.QPolymatroid.tau_submod`: properties of the induced integer rank function `τ_μ`.
- `PaperLib.QPolymatroid.isPrincipalDenominator_principalDenominator`,
  `PaperLib.QPolymatroid.isDenominator_iff_of_isPrincipalDenominator`,
  `PaperLib.QPolymatroid.exists_isPrincipalDenominator`: characterization of denominators as
  positive integer multiples of the principal denominator.
- `PaperLib.QPolymatroid.IsEquiv.totalRank_eq`, `PaperLib.QPolymatroid.IsEquiv.isDenominator_iff`,
  `PaperLib.QPolymatroid.IsEquiv.isPrincipalDenominator_iff`,
  `PaperLib.QPolymatroid.IsScalingEquiv.eq_zero_iff`: equivalence and scaling-equivalence
  invariance lemmas.

## References

- J. Edmonds, *Submodular functions, matroids, and certain polyhedra* (2003), Combinatorial
  Optimization — Eureka, You Shrink!, Springer, pp. 11–26, doi:10.1007/3-540-36478-1_2.
- H. Gluesing-Luerssen and B. Jany, *$q$-polymatroids and their relation to rank-metric codes*
  (2022), Journal of Algebraic Combinatorics, doi:10.1007/s10801-022-01129-y.
- R. Lidl and H. Niederreiter, *Finite Fields* (1996), Cambridge University Press,
  doi:10.1017/cbo9780511525926.
- J. Oxley, *Matroid Theory* (2011), 2nd ed., Oxford University Press,
  doi:10.1093/acprof:oso/9780198566946.001.0001.
- K. Shiromoto, *Codes with the rank metric and matroids* (2018), Designs, Codes and
  Cryptography 87(8), 1765–1776, doi:10.1007/s10623-018-0576-0.
-/

public section

namespace PaperLib

namespace QPolymatroid

section RankAndScale

variable {F E : Type*} [Field F] [AddCommGroup E] [Module F E]

/-- Total rank `M.rk ⊤` of a $q$-polymatroid `M`. -/
abbrev totalRank (M : QPolymatroid F E) : ℚ :=
  M.rank

/-- Definitional unfolding of `PaperLib.QPolymatroid.totalRank`. -/
lemma totalRank_def (M : QPolymatroid F E) : M.totalRank = M.rk ⊤ :=
  M.rank_def

lemma rk_top_eq_totalRank (M : QPolymatroid F E) : M.rk ⊤ = M.totalRank :=
  rfl

/-- Every subspace has rank at most the total rank. -/
lemma rk_le_totalRank (M : QPolymatroid F E) (V : Submodule F E) : M.rk V ≤ M.totalRank :=
  M.rk_le_top V

/-- The total rank of a $q$-polymatroid is nonnegative. -/
lemma totalRank_nonneg (M : QPolymatroid F E) : 0 ≤ M.totalRank :=
  M.rk_nonneg ⊤

/-- The total rank of a $q$-polymatroid on a finite-dimensional space is bounded above by the
ambient dimension. -/
lemma totalRank_le_finrank [FiniteDimensional F E] (M : QPolymatroid F E) :
    M.totalRank ≤ Module.finrank F E := by
  rw [totalRank_def]
  have h := M.rk_le_finrank ⊤
  rwa [finrank_top] at h

/-- Subadditivity of the rank function with respect to subspace sums. -/
lemma rk_sup_le_add (M : QPolymatroid F E) (V W : Submodule F E) :
    M.rk (V ⊔ W) ≤ M.rk V + M.rk W := by
  linarith [M.rk_submod V W, M.rk_nonneg (V ⊓ W)]

/-- Every line (or zero span) has rank at most `1`. -/
lemma rk_span_singleton_le_one (M : QPolymatroid F E) (x : E) :
    M.rk (Submodule.span F {x}) ≤ 1 := by
  refine (M.rk_le_finrank _).trans ?_
  by_cases hx : x = 0
  · subst hx
    rw [Submodule.span_zero_singleton, finrank_bot]
    norm_num
  · rw [finrank_span_singleton hx]
    norm_num

/-- If adjoining the span of every vector of `W` leaves the rank of `V` unchanged, then adjoining
all of `W` also leaves the rank of `V` unchanged. -/
theorem rk_sup_span_singleton_eq_of_forall [FiniteDimensional F E] (M : QPolymatroid F E)
    {V W : Submodule F E} (h : ∀ x ∈ W, M.rk (V ⊔ Submodule.span F {x}) = M.rk V) :
    M.rk (V ⊔ W) = M.rk V :=
  M.rk_sup_eq_of_forall_mem h

/-- If adjoining `X` to `V` and adjoining `Y` to `V` each preserve the rank of `V`, then adjoining
`X ⊔ Y` preserves the rank of `V`. -/
theorem rk_sup_sup_eq_of_eq (M : QPolymatroid F E) {V X Y : Submodule F E}
    (hVX : M.rk V = M.rk (V ⊔ X)) (hVY : M.rk V = M.rk (V ⊔ Y)) :
    M.rk (V ⊔ X ⊔ Y) = M.rk V :=
  M.rk_sup_sup_eq hVX.symm hVY.symm

section
omit [Field F] [AddCommGroup E] [Module F E]

/-- The total rank of `PaperLib.QPolymatroid.zero F E` is `0`. -/
lemma zero_totalRank (F E : Type*) [Field F] [AddCommGroup E] [Module F E] :
    (zero F E).totalRank = 0 :=
  zero_rk ⊤

end

/-- A $q$-polymatroid equals `zero F E` if and only if it is trivial. -/
lemma eq_zero_iff_isTrivial (M : QPolymatroid F E) :
    M = zero F E ↔ M.IsTrivial := by
  refine ⟨fun h ↦ h ▸ isTrivial_zero F E, fun h ↦ ?_⟩
  ext V
  exact h V

/-- A $q$-polymatroid is the zero $q$-polymatroid if and only if its total rank is `0`. -/
lemma eq_zero_iff_totalRank_eq_zero (M : QPolymatroid F E) :
    M = zero F E ↔ M.totalRank = 0 := by
  rw [eq_zero_iff_isTrivial, isTrivial_iff_rk_top_eq_zero, totalRank_def]

/-- A $q$-polymatroid is nontrivial if and only if its total rank is strictly positive. -/
lemma ne_zero_iff_totalRank_pos (M : QPolymatroid F E) :
    M ≠ zero F E ↔ 0 < M.totalRank := by
  rw [ne_eq, eq_zero_iff_totalRank_eq_zero]
  exact ⟨fun h ↦ lt_of_le_of_ne M.totalRank_nonneg (Ne.symm h), ne_of_gt⟩

/-- Rank of a subspace in the uniform $q$-matroid `uniform F E k` written as a cast from `ℕ`. -/
lemma uniform_rk_natCast [FiniteDimensional F E] (k : ℕ) (V : Submodule F E) :
    (uniform F E k).rk V = ((min k (Module.finrank F V) : ℕ) : ℚ) := by
  rw [uniform_rk, Nat.cast_min]

/-- Total rank of the uniform $q$-matroid `uniform F E k` written as a cast from `ℕ`. -/
lemma uniform_totalRank [FiniteDimensional F E] (k : ℕ) :
    (uniform F E k).totalRank = ((min k (Module.finrank F E) : ℕ) : ℚ) := by
  rw [totalRank_def, uniform_rk, finrank_top]
  norm_cast

/-- The uniform $q$-matroid of threshold `0` coincides with `zero F E`. -/
@[simp]
lemma uniform_zero [FiniteDimensional F E] : uniform F E 0 = zero F E := by
  ext V
  simp

/-- A uniform $q$-matroid with positive rank parameter on a nontrivial vector space is
nontrivial. -/
lemma uniform_ne_zero [FiniteDimensional F E] [Nontrivial E] {k : ℕ} (hk : 0 < k) :
    uniform F E k ≠ zero F E := by
  rw [ne_zero_iff_totalRank_pos, uniform_totalRank, Nat.cast_pos]
  exact lt_min hk Module.finrank_pos

/-- Rescale a $q$-polymatroid by a rational scalar `c ∈ [0, 1]`. -/
@[expose]
def scale (M : QPolymatroid F E) (c : ℚ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) : QPolymatroid F E where
  rk := fun V ↦ c * M.rk V
  rk_nonneg := fun V ↦ mul_nonneg hc0 (M.rk_nonneg V)
  rk_le_finrank' := fun V hV ↦
    (mul_le_of_le_one_left (M.rk_nonneg V) hc1).trans (M.rk_le_finrank V)
  rk_mono' := fun _ _ h ↦ mul_le_mul_of_nonneg_left (M.rk_mono h) hc0
  rk_submod' := fun V W ↦ by
    rw [← mul_add, ← mul_add]
    exact mul_le_mul_of_nonneg_left (M.rk_submod V W) hc0

@[simp]
lemma scale_rk (M : QPolymatroid F E) (c : ℚ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (V : Submodule F E) :
    (M.scale c hc0 hc1).rk V = c * M.rk V :=
  rfl

/-- The total rank of `M.scale c hc0 hc1` equals `c * M.totalRank`. -/
lemma scale_totalRank (M : QPolymatroid F E) (c : ℚ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    (M.scale c hc0 hc1).totalRank = c * M.totalRank :=
  rfl

end RankAndScale

section DenominatorsAndTau

variable {F E : Type*} [Field F] [AddCommGroup E] [Module F E]

/-- Multiplying any subspace rank by a denominator yields a natural number. -/
lemma IsDenominator.exists_nat_mul {M : QPolymatroid F E} {μ : ℚ} (hμ : M.IsDenominator μ)
    (V : Submodule F E) : ∃ n : ℕ, μ * M.rk V = n :=
  hμ.2 V

/-- Positive integer multiples of a denominator are again denominators. -/
lemma IsDenominator.nat_mul {M : QPolymatroid F E} {μ : ℚ} (hμ : M.IsDenominator μ)
    {k : ℕ} (hk : 0 < k) : M.IsDenominator (k * μ) :=
  hμ.nsmul hk

/-- Every denominator of a nontrivial $q$-polymatroid satisfies `1 ≤ μ`, over any field `F`. -/
theorem IsDenominator.one_le_of_ne_zero [FiniteDimensional F E] {M : QPolymatroid F E} {μ : ℚ}
    (hM : M ≠ zero F E) (hμ : M.IsDenominator μ) : 1 ≤ μ :=
  M.one_le_of_isDenominator_of_not_isTrivial ((eq_zero_iff_isTrivial M).not.mp hM) hμ

/-- The integer-valued scaled rank function `V ↦ (μ * M.rk V).num.toNat`. When `μ` is a
denominator of `M`, its rational cast equals `μ * M.rk V`. -/
@[expose]
def tau (M : QPolymatroid F E) (μ : ℚ) (V : Submodule F E) : ℕ :=
  (μ * M.rk V).num.toNat

/-- Definitional unfolding of `PaperLib.QPolymatroid.tau`. -/
lemma tau_def (M : QPolymatroid F E) (μ : ℚ) (V : Submodule F E) :
    M.tau μ V = (μ * M.rk V).num.toNat :=
  rfl

/-- Casting `M.tau μ V` to `ℚ` recovers `μ * M.rk V` whenever `μ` is a denominator of `M`. -/
@[grind =]
theorem cast_tau {M : QPolymatroid F E} {μ : ℚ} (hμ : M.IsDenominator μ)
    (V : Submodule F E) : (M.tau μ V : ℚ) = μ * M.rk V := by
  obtain ⟨n, hn⟩ := hμ.exists_nat_mul V
  rw [tau_def, hn, Rat.num_natCast, Int.toNat_natCast]

@[simp]
lemma tau_bot (M : QPolymatroid F E) (μ : ℚ) : M.tau μ ⊥ = 0 := by
  simp [tau_def]

/-- Monotonicity of `M.tau μ` when `μ` is a denominator of `M`. -/
lemma tau_mono {M : QPolymatroid F E} {μ : ℚ} (hμ : M.IsDenominator μ) :
    Monotone (M.tau μ) := by
  intro V W hVW
  rw [← Nat.cast_le (α := ℚ), cast_tau hμ, cast_tau hμ]
  exact mul_le_mul_of_nonneg_left (M.rk_mono hVW) hμ.pos.le

/-- Submodularity of `M.tau μ` when `μ` is a denominator of `M`. -/
theorem tau_submod {M : QPolymatroid F E} {μ : ℚ} (hμ : M.IsDenominator μ)
    (V W : Submodule F E) :
    M.tau μ (V ⊔ W) + M.tau μ (V ⊓ W) ≤ M.tau μ V + M.tau μ W := by
  rw [← Nat.cast_le (α := ℚ)]
  push_cast
  simp only [cast_tau hμ]
  rw [← mul_add, ← mul_add]
  exact mul_le_mul_of_nonneg_left (M.rk_submod V W) hμ.pos.le

/-- Dimension upper bound `(M.tau μ V : ℚ) ≤ μ * Module.finrank F V` for any finite-dimensional
subspace `V`. -/
lemma tau_le_mul_finrank {M : QPolymatroid F E} {μ : ℚ} (hμ : M.IsDenominator μ)
    (V : Submodule F E) [Module.Finite F V] : (M.tau μ V : ℚ) ≤ μ * Module.finrank F V := by
  rw [cast_tau hμ]
  exact mul_le_mul_of_nonneg_left (M.rk_le_finrank V) hμ.pos.le

/-- `μ` is the principal denominator of `M` if `M = zero F E` and `μ = 1`, or `M` is nontrivial
and `μ` is its least denominator. -/
@[expose]
def IsPrincipalDenominator (M : QPolymatroid F E) (μ : ℚ) : Prop :=
  (M = zero F E ∧ μ = 1) ∨
    (M ≠ zero F E ∧ M.IsDenominator μ ∧ ∀ ν, M.IsDenominator ν → μ ≤ ν)

/-- Definitional unfolding of `PaperLib.QPolymatroid.IsPrincipalDenominator`. -/
lemma isPrincipalDenominator_def (M : QPolymatroid F E) (μ : ℚ) :
    M.IsPrincipalDenominator μ ↔
      (M = zero F E ∧ μ = 1) ∨
        (M ≠ zero F E ∧ M.IsDenominator μ ∧ ∀ ν, M.IsDenominator ν → μ ≤ ν) :=
  Iff.rfl

/-- A principal denominator of `M` is in particular a denominator of `M`. -/
lemma IsPrincipalDenominator.isDenominator {M : QPolymatroid F E} {μ : ℚ}
    (h : M.IsPrincipalDenominator μ) : M.IsDenominator μ := by
  rcases h with ⟨rfl, rfl⟩ | ⟨_, hμ, _⟩
  · exact ⟨zero_lt_one, fun V ↦ ⟨0, by simp⟩⟩
  · exact hμ

/-- Principal denominators are unique. -/
lemma IsPrincipalDenominator.unique {M : QPolymatroid F E} {μ₁ μ₂ : ℚ}
    (h₁ : M.IsPrincipalDenominator μ₁) (h₂ : M.IsPrincipalDenominator μ₂) : μ₁ = μ₂ := by
  rcases h₁ with ⟨hM, rfl⟩ | ⟨hM, hμ₁, hmin₁⟩
  · rcases h₂ with ⟨_, rfl⟩ | ⟨hM', _⟩
    · rfl
    · exact absurd hM hM'
  · rcases h₂ with ⟨hM', _⟩ | ⟨_, hμ₂, hmin₂⟩
    · exact absurd hM' hM
    · exact le_antisymm (hmin₁ μ₂ hμ₂) (hmin₂ μ₁ hμ₁)

/-- Every principal denominator satisfies `1 ≤ μ`. -/
lemma IsPrincipalDenominator.one_le [FiniteDimensional F E] {M : QPolymatroid F E} {μ : ℚ}
    (h : M.IsPrincipalDenominator μ) : 1 ≤ μ := by
  rcases h with ⟨_, rfl⟩ | ⟨hM, hμ, _⟩
  · exact le_rfl
  · exact hμ.one_le_of_ne_zero hM

@[simp]
lemma isPrincipalDenominator_zero_iff {μ : ℚ} :
    (zero F E).IsPrincipalDenominator μ ↔ μ = 1 :=
  ⟨fun h ↦ h.unique (Or.inl ⟨rfl, rfl⟩), fun h ↦ Or.inl ⟨rfl, h⟩⟩

/-- A $q$-polymatroid is a $q$-matroid if and only if its principal denominator is `1`. -/
theorem isQMatroid_iff_isPrincipalDenominator_one [FiniteDimensional F E] (M : QPolymatroid F E) :
    M.IsQMatroid ↔ M.IsPrincipalDenominator 1 := by
  rw [isQMatroid_iff_isDenominator_one]
  refine ⟨fun h ↦ ?_, fun h ↦ h.isDenominator⟩
  by_cases hM : M = zero F E
  · exact Or.inl ⟨hM, rfl⟩
  · exact Or.inr ⟨hM, h, fun ν hν ↦ hν.one_le_of_ne_zero hM⟩

/-- A $q$-polymatroid is a $q$-matroid if and only if all subspace ranks are natural numbers. -/
theorem isQMatroid_iff_forall_exists_nat (M : QPolymatroid F E) :
    M.IsQMatroid ↔ ∀ V, ∃ n : ℕ, M.rk V = n :=
  M.isQMatroid_iff

/-- A $q$-matroid has `1` as a denominator. -/
lemma IsQMatroid.isDenominator {M : QPolymatroid F E} (hM : M.IsQMatroid) :
    M.IsDenominator 1 :=
  (isQMatroid_iff_isDenominator_one M).mp hM

/-- The zero $q$-polymatroid `zero F E` is a $q$-matroid. -/
theorem isQMatroid_zero : (zero F E).IsQMatroid :=
  (isQMatroid_iff _).mpr fun V ↦ ⟨0, zero_rk V⟩

/-- Every uniform $q$-matroid `uniform F E k` is a $q$-matroid. -/
theorem isQMatroid_uniform [FiniteDimensional F E] (k : ℕ) : (uniform F E k).IsQMatroid :=
  uniform_isQMatroid F E k

section FiniteField

variable [Finite F] [FiniteDimensional F E]

/-- Over a finite field `F`, the denominators of a nontrivial $q$-polymatroid are precisely the
positive integer multiples of its principal denominator. -/
theorem isDenominator_iff_of_isPrincipalDenominator {M : QPolymatroid F E} {μ ν : ℚ}
    (hM : M ≠ zero F E) (hμ : M.IsPrincipalDenominator μ) :
    M.IsDenominator ν ↔ ∃ k : ℕ, 0 < k ∧ ν = k * μ := by
  have hM' : ¬ M.IsTrivial := (eq_zero_iff_isTrivial M).not.mp hM
  have hμ_eq : μ = M.principalDenominator := by
    refine hμ.unique ?_
    exact Or.inr ⟨hM, M.isDenominator_principalDenominator,
      fun δ hδ ↦ M.principalDenominator_le_of_isDenominator hM' hδ⟩
  rw [hμ_eq]
  exact M.isDenominator_iff_exists_nat_mul hM' ν

/-- Every $q$-polymatroid over a finite field `F` admits a principal denominator. -/
theorem exists_isPrincipalDenominator (M : QPolymatroid F E) :
    ∃ μ, M.IsPrincipalDenominator μ := by
  by_cases hM : M = zero F E
  · exact ⟨1, Or.inl ⟨hM, rfl⟩⟩
  · have hM' : ¬ M.IsTrivial := (eq_zero_iff_isTrivial M).not.mp hM
    exact ⟨M.principalDenominator, Or.inr ⟨hM, M.isDenominator_principalDenominator,
      fun ν hν ↦ M.principalDenominator_le_of_isDenominator hM' hν⟩⟩

/-- The chosen `principalDenominator` satisfies `IsPrincipalDenominator`. -/
theorem isPrincipalDenominator_principalDenominator (M : QPolymatroid F E) :
    M.IsPrincipalDenominator M.principalDenominator := by
  by_cases hM : M = zero F E
  · have htr : M.IsTrivial := (eq_zero_iff_isTrivial M).mp hM
    exact Or.inl ⟨hM, M.principalDenominator_of_isTrivial htr⟩
  · have hM' : ¬ M.IsTrivial := (eq_zero_iff_isTrivial M).not.mp hM
    exact Or.inr ⟨hM, M.isDenominator_principalDenominator,
      fun ν hν ↦ M.principalDenominator_le_of_isDenominator hM' hν⟩

/-- Characterization of equality with `M.principalDenominator`. -/
lemma principalDenominator_eq_iff {M : QPolymatroid F E} {μ : ℚ} :
    M.principalDenominator = μ ↔ M.IsPrincipalDenominator μ :=
  ⟨fun h ↦ h ▸ M.isPrincipalDenominator_principalDenominator,
    fun h ↦ M.isPrincipalDenominator_principalDenominator.unique h⟩

/-- The principal denominator is at least `1`. -/
lemma one_le_principalDenominator (M : QPolymatroid F E) :
    1 ≤ M.principalDenominator :=
  M.isPrincipalDenominator_principalDenominator.one_le

@[simp]
lemma principalDenominator_zero : (zero F E).principalDenominator = 1 :=
  principalDenominator_eq_iff.mpr (isPrincipalDenominator_zero_iff.mpr rfl)

@[simp]
lemma principalDenominator_uniform (k : ℕ) :
    (uniform F E k).principalDenominator = 1 :=
  (isQMatroid_iff_principalDenominator_eq_one (uniform F E k)).mp (isQMatroid_uniform k)

end FiniteField

end DenominatorsAndTau

section EquivalenceHelpers

variable {F E₁ E₂ : Type*} [Field F]
  [AddCommGroup E₁] [Module F E₁] [AddCommGroup E₂] [Module F E₂]

/-- Existential characterization of `PaperLib.QPolymatroid.IsEquiv`. -/
lemma isEquiv_iff_exists (M₁ : QPolymatroid F E₁) (M₂ : QPolymatroid F E₂) :
    M₁.IsEquiv M₂ ↔
      ∃ α : E₁ ≃ₗ[F] E₂, ∀ V : Submodule F E₁, M₂.rk (V.map (α : E₁ →ₗ[F] E₂)) = M₁.rk V :=
  ⟨fun ⟨e⟩ ↦ ⟨e.toLinearEquiv, e.rk_map⟩, fun ⟨α, h⟩ ↦ ⟨⟨α, h⟩⟩⟩

/-- Existential characterization of `PaperLib.QPolymatroid.IsScalingEquiv`. -/
lemma isScalingEquiv_iff_exists (M₁ : QPolymatroid F E₁) (M₂ : QPolymatroid F E₂) :
    M₁.IsScalingEquiv M₂ ↔
      ∃ (α : E₁ ≃ₗ[F] E₂) (a : ℚ), 0 < a ∧
        ∀ V : Submodule F E₁, M₂.rk (V.map (α : E₁ →ₗ[F] E₂)) = a * M₁.rk V :=
  ⟨fun ⟨e⟩ ↦ ⟨e.toLinearEquiv, e.factor, e.factor_pos, e.rk_map⟩,
    fun ⟨α, a, ha, h⟩ ↦ ⟨⟨α, a, ha, h⟩⟩⟩

private lemma isScalingEquiv_eq_zero_imp {A B : Type*}
    [AddCommGroup A] [Module F A] [AddCommGroup B] [Module F B]
    {N₁ : QPolymatroid F A} {N₂ : QPolymatroid F B}
    (h : N₁.IsScalingEquiv N₂) (h0 : N₁ = zero F A) : N₂ = zero F B := by
  obtain ⟨α, a, _, hmap⟩ := (isScalingEquiv_iff_exists N₁ N₂).mp h
  subst h0
  ext W
  have heq := hmap (W.map (α.symm : B →ₗ[F] A))
  have hsymm : (W.map (α.symm : B →ₗ[F] A)).map (α : A →ₗ[F] B) = W := by
    rw [← Submodule.map_comp]
    convert Submodule.map_id W
    ext x
    simp
  rw [hsymm] at heq
  rw [heq, zero_rk, mul_zero, zero_rk]

/-- Scaling equivalence preserves being the zero $q$-polymatroid. -/
lemma IsScalingEquiv.eq_zero_iff {M₁ : QPolymatroid F E₁} {M₂ : QPolymatroid F E₂}
    (h : M₁.IsScalingEquiv M₂) : M₁ = zero F E₁ ↔ M₂ = zero F E₂ :=
  ⟨isScalingEquiv_eq_zero_imp h, isScalingEquiv_eq_zero_imp h.symm⟩

/-- Equivalent $q$-polymatroids are scaling-equivalent with scale factor `1`. -/
lemma IsEquiv.isScalingEquiv {M₁ : QPolymatroid F E₁} {M₂ : QPolymatroid F E₂}
    (h : M₁.IsEquiv M₂) : M₁.IsScalingEquiv M₂ :=
  let ⟨α, hmap⟩ := (isEquiv_iff_exists M₁ M₂).mp h
  ⟨⟨α, 1, zero_lt_one, fun V ↦ by rw [one_mul, hmap V]⟩⟩

/-- Equivalent $q$-polymatroids have equal total ranks. -/
lemma IsEquiv.totalRank_eq {M₁ : QPolymatroid F E₁} {M₂ : QPolymatroid F E₂}
    (h : M₁.IsEquiv M₂) : M₁.totalRank = M₂.totalRank := by
  obtain ⟨α, hmap⟩ := (isEquiv_iff_exists M₁ M₂).mp h
  have htop : (⊤ : Submodule F E₁).map (α : E₁ →ₗ[F] E₂) = ⊤ := by
    rw [Submodule.map_top]
    exact LinearEquiv.range α
  rw [totalRank_def, totalRank_def, ← htop, hmap ⊤]

/-- Equivalence preserves being the zero $q$-polymatroid. -/
lemma IsEquiv.eq_zero_iff {M₁ : QPolymatroid F E₁} {M₂ : QPolymatroid F E₂}
    (h : M₁.IsEquiv M₂) : M₁ = zero F E₁ ↔ M₂ = zero F E₂ :=
  h.isScalingEquiv.eq_zero_iff

/-- Equivalent $q$-polymatroids have the same denominators. -/
theorem IsEquiv.isDenominator_iff {M₁ : QPolymatroid F E₁} {M₂ : QPolymatroid F E₂}
    (h : M₁.IsEquiv M₂) (μ : ℚ) : M₁.IsDenominator μ ↔ M₂.IsDenominator μ :=
  let ⟨e⟩ := h
  e.isDenominator_iff μ

/-- Equivalent $q$-polymatroids have the same principal denominator. -/
theorem IsEquiv.isPrincipalDenominator_iff {M₁ : QPolymatroid F E₁} {M₂ : QPolymatroid F E₂}
    (h : M₁.IsEquiv M₂) (μ : ℚ) :
    M₁.IsPrincipalDenominator μ ↔ M₂.IsPrincipalDenominator μ := by
  simp only [isPrincipalDenominator_def, ne_eq, h.eq_zero_iff, h.isDenominator_iff]

end EquivalenceHelpers

end QPolymatroid

end PaperLib
