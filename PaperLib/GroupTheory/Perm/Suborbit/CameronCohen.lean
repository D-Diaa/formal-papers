module

public import PaperLib.GroupTheory.Perm.Suborbit.Basic
public import PaperLib.GroupTheory.Perm.Suborbit.Derangement

/-!
# Diagonal Fixed-Point Second Moment, the Cameron–Cohen Bound, and Frobenius Equality

For a group action of `G` on a set `Ω`, `PaperLib.GroupTheory.Perm.Suborbit.CameronCohen` applies
Burnside's orbit-counting formula to the diagonal action on `Ω × Ω` to compute the second
fixed-point moment in terms of the permutational rank `PaperLib.MulAction.permutationalRank G Ω`,
derives the exact quadratic deficit identity and the 1992 Cameron–Cohen lower bound
`(r(G, Ω) - 1) / |Ω|` on `PaperLib.MulAction.derangementProportion`, characterizes equality in both
general transitive and faithful transitive settings (bridging to regular actions and
`PaperLib.MulAction.IsFrobeniusAction` / `TauCeti.IsTISubgroup`), and establishes the uniform
nontrivial subdegree structure of finite Frobenius permutation actions, all under standard Lean
axioms.

## Main definitions

- `PaperLib.MulAction.cameronCohenBound`, `PaperLib.MulAction.realCameronCohenBound`: rational and
  real Cameron–Cohen lower bounds `(r(G, Ω) - 1) / |Ω|` on the derangement proportion.

## Main results

- `PaperLib.MulAction.fixedBy_prod`, `PaperLib.MulAction.ncard_fixedBy_prod_self`,
  `PaperLib.MulAction.sum_sq_ncard_fixedBy_eq_permutationalRank_mul_natCard`,
  `PaperLib.MulAction.sum_sq_mul_ncard_fixedCountSet_eq_permutationalRank_mul_natCard`: diagonal
  fixed-point product decomposition `(Ω₁ × Ω₂)^g = Ω₁^g × Ω₂^g` and Burnside second-moment
  formulas `∑_{g ∈ G} |Ω^g|^2 = ∑_{i = 0}^{|Ω|} i^2 |F_i(G, Ω)| = r(G, Ω) |G|`.
- `PaperLib.MulAction.natCard_mul_ncard_derangementSet_eq`,
  `PaperLib.MulAction.permutationalRank_sub_one_mul_natCard_le`,
  `PaperLib.MulAction.cameronCohenBound_le_derangementProportion`,
  `PaperLib.MulAction.realCameronCohenBound_le_realDerangementProportion`,
  `PaperLib.MulAction.one_div_natCard_le_derangementProportion_of_isMultiplyPretransitive_two`:
  equivariant invariance, the exact quadratic deficit identity
  `|Ω| |D(G, Ω)| = (r(G, Ω) - 1) |G| + ∑_{i = 2}^{|Ω| - 1} (i - 1)(|Ω| - i) |F_i(G, Ω)|`,
  the Cameron–Cohen lower bound, and the `2`-pretransitive corollary `1 / |Ω| ≤ δ(G, Ω)`.
- Equality characterizations in `PaperLib.MulAction`:
  `derangementProportion_eq_cameronCohenBound_iff_fixedCountSet_eq_empty`,
  `derangementProportion_eq_cameronCohenBound_iff_ncard_fixedBy`,
  `derangementProportion_eq_cameronCohenBound_iff_ncard_fixedBy_le_one`,
  `derangementProportion_eq_cameronCohenBound_iff_isTISubgroup_stabilizer`,
  `derangementProportion_eq_cameronCohenBound_iff_isCancelSMul_or_isFrobeniusAction`,
  `derangementProportion_eq_cameronCohenBound_iff_isFrobeniusAction`: exact equality
  characterizations in the Cameron–Cohen inequality for general transitive actions, faithful
  transitive actions, and non-regular faithful transitive actions.
- `PaperLib.MulAction.IsFrobeniusAction.finite_group`,
  `PaperLib.MulAction.IsFrobeniusAction.two_le_natCard_stabilizer`,
  `PaperLib.MulAction.IsFrobeniusAction.subdegree_eq_natCard_stabilizer_of_ne`,
  `PaperLib.MulAction.IsFrobeniusAction.minSubdegree_eq_natCard_stabilizer`,
  `PaperLib.MulAction.IsFrobeniusAction.two_le_minSubdegree`,
  `PaperLib.MulAction.IsFrobeniusAction.natCard_eq_one_add_permutationalRank_sub_one_mul`,
  `PaperLib.MulAction.IsFrobeniusAction.natCard_stabilizer_dvd_natCard_sub_one`: finiteness,
  uniform nontrivial subdegree `|G_α| = d_G ≥ 2`, degree partition `|Ω| = 1 + (r - 1) |G_α|`, and
  divisibility `|G_α| ∣ |Ω| - 1` for Frobenius permutation actions on finite sets.

## References

- P. J. Cameron and A. M. Cohen, *On the number of fixed point free elements in a permutation
  group*, Discrete Math. (1992), doi:10.1016/0012-365x(92)90540-v.
- J. D. Dixon and B. Mortimer, *Permutation Groups*, Graduate Texts in Mathematics 163,
  Springer-Verlag, New York, 1996, doi:10.1007/978-1-4612-0731-3.
- H. Wielandt, *Finite Permutation Groups*, Academic Press, 1964, ISBN `978-0-12-749650-4`.
-/

public section

namespace PaperLib.MulAction

open Function
open _root_.MulAction

/-! ### 1. Diagonal Fixed Points and Second Fixed-Point Moment -/

section SecondMoment

/-- An ordered pair in `Ω₁ × Ω₂` is fixed by `g` under the diagonal action if and only if both
coordinates are fixed by `g`. -/
theorem fixedBy_prod (G Ω₁ Ω₂ : Type*) [Monoid G] [MulAction G Ω₁] [MulAction G Ω₂] (g : G) :
    fixedBy (Ω₁ × Ω₂) g = fixedBy Ω₁ g ×ˢ fixedBy Ω₂ g := by
  ext ⟨x, y⟩
  simp [mem_fixedBy, Prod.ext_iff]

attribute [local simp, local grind =] fixedBy_prod

/-- The fixed-point set of `g` for the diagonal action on `Ω × Ω` has `Set.ncard` equal to
`(fixedBy Ω g).ncard ^ 2`. -/
theorem ncard_fixedBy_prod_self (G Ω : Type*) [Monoid G] [MulAction G Ω] (g : G) :
    (fixedBy (Ω × Ω) g).ncard = (fixedBy Ω g).ncard ^ 2 := by
  rw [fixedBy_prod, Set.ncard_prod, sq]

/-- **Diagonal Burnside second-moment identity**: for a finite group `G` acting on a finite set
`Ω`, summing `(fixedBy Ω g).ncard ^ 2` over `g : G` yields `permutationalRank G Ω * Nat.card G`. -/
theorem sum_sq_ncard_fixedBy_eq_permutationalRank_mul_natCard (G Ω : Type*)
    [Group G] [Fintype G] [MulAction G Ω] [Finite Ω] :
    ∑ g : G, (fixedBy Ω g).ncard ^ 2 = permutationalRank G Ω * Nat.card G := by
  classical
  let _ : Fintype (Ω × Ω) := Fintype.ofFinite (Ω × Ω)
  let _ : Fintype (orbitRel.Quotient G (Ω × Ω)) := Fintype.ofFinite _
  calc
    ∑ g : G, (fixedBy Ω g).ncard ^ 2
        = ∑ g : G, Fintype.card (fixedBy (Ω × Ω) g) := by
          refine Finset.sum_congr rfl fun g _ ↦ ?_
          rw [← ncard_fixedBy_prod_self, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    _ = Fintype.card (orbitRel.Quotient G (Ω × Ω)) * Fintype.card G :=
          sum_card_fixedBy_eq_card_orbits_mul_card_group G (Ω × Ω)
    _ = permutationalRank G Ω * Nat.card G := by
          rw [permutationalRank_def, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]

/-- **Level-set second fixed-point moment**: for a finite group `G` acting on a finite set `Ω`,
`∑_{i = 0}^{|Ω|} i^2 · |F_i(G, Ω)| = r(G, Ω) · |G|`. -/
theorem sum_sq_mul_ncard_fixedCountSet_eq_permutationalRank_mul_natCard (G Ω : Type*)
    [Group G] [Finite G] [MulAction G Ω] [Finite Ω] :
    ∑ i ∈ Finset.range (Nat.card Ω + 1), i ^ 2 * (fixedCountSet G Ω i).ncard =
      permutationalRank G Ω * Nat.card G := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  have hmaps : ((Finset.univ : Finset G) : Set G).MapsTo (fun g : G ↦ (fixedBy Ω g).ncard)
      (Finset.range (Nat.card Ω + 1)) := fun g _ ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Set.ncard_le_card (fixedBy Ω g)))
  rw [← sum_sq_ncard_fixedBy_eq_permutationalRank_mul_natCard G Ω,
    ← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hconst : ∑ g ∈ {g ∈ (Finset.univ : Finset G) | (fixedBy Ω g).ncard = i},
      (fixedBy Ω g).ncard ^ 2 =
      ∑ _g ∈ {g ∈ (Finset.univ : Finset G) | (fixedBy Ω g).ncard = i}, i ^ 2 :=
    Finset.sum_congr rfl fun g hg ↦ by rw [(Finset.mem_filter.mp hg).2]
  rw [hconst, Finset.sum_const, smul_eq_mul, mul_comm, Set.ncard_eq_toFinset_card']
  congr 2; ext g; simp

end SecondMoment

/-! ### 2. Exact Deficit Identity and the Cameron–Cohen Bound -/

section CameronCohenBound

/-- The rational Cameron–Cohen lower bound `(r(G, Ω) - 1) / |Ω|` on the derangement proportion of
a group action `G` on `Ω`. -/
noncomputable def cameronCohenBound (G Ω : Type*) [Group G] [MulAction G Ω] : ℚ :=
  ((permutationalRank G Ω : ℚ) - 1) / (Nat.card Ω : ℚ)

/-- The real Cameron–Cohen lower bound `(r(G, Ω) - 1) / |Ω|` on the derangement proportion of a
group action `G` on `Ω`. -/
noncomputable def realCameronCohenBound (G Ω : Type*) [Group G] [MulAction G Ω] : ℝ :=
  ((permutationalRank G Ω : ℝ) - 1) / (Nat.card Ω : ℝ)

/-- Definitional unfolding of `PaperLib.MulAction.cameronCohenBound`. -/
theorem cameronCohenBound_def (G Ω : Type*) [Group G] [MulAction G Ω] :
    cameronCohenBound G Ω = ((permutationalRank G Ω : ℚ) - 1) / (Nat.card Ω : ℚ) := by rfl

/-- Definitional unfolding of `PaperLib.MulAction.realCameronCohenBound`. -/
theorem realCameronCohenBound_def (G Ω : Type*) [Group G] [MulAction G Ω] :
    realCameronCohenBound G Ω = ((permutationalRank G Ω : ℝ) - 1) / (Nat.card Ω : ℝ) := by rfl

@[simp, grind =]
theorem cast_cameronCohenBound (G Ω : Type*) [Group G] [MulAction G Ω] :
    ((cameronCohenBound G Ω : ℚ) : ℝ) = realCameronCohenBound G Ω := by
  simp [cameronCohenBound_def, realCameronCohenBound_def]

/-- On any finite nonempty set `Ω`, `cameronCohenBound G Ω` is nonnegative. -/
theorem cameronCohenBound_nonneg {G Ω : Type*} [Group G] [MulAction G Ω]
    [Finite Ω] [Nonempty Ω] :
    0 ≤ cameronCohenBound G Ω := by
  rw [cameronCohenBound_def]
  have hr : (1 : ℚ) ≤ permutationalRank G Ω :=
    Nat.one_le_cast.mpr (permutationalRank_pos (G := G) (Ω := Ω))
  exact div_nonneg (sub_nonneg.mpr hr) (Nat.cast_nonneg _)

/-- On any finite nonempty set `Ω`, `realCameronCohenBound G Ω` is nonnegative. -/
theorem realCameronCohenBound_nonneg {G Ω : Type*} [Group G] [MulAction G Ω]
    [Finite Ω] [Nonempty Ω] :
    0 ≤ realCameronCohenBound G Ω := by
  rw [← cast_cameronCohenBound]
  exact Rat.cast_nonneg.mpr cameronCohenBound_nonneg

/-- Equivariant invariance of `PaperLib.MulAction.cameronCohenBound` along a surjective map
`σ : G → H` and a `σ`-equivariant bijection `f : Ω ≃ Ω'`. -/
theorem cameronCohenBound_congr {G H Ω Ω' : Type*} [Group G] [Group H]
    [MulAction G Ω] [MulAction H Ω'] {σ : G → H} (hσ : Surjective σ) (f : Ω ≃ Ω')
    (hf : ∀ (g : G) (x : Ω), f (g • x) = σ g • f x) :
    cameronCohenBound G Ω = cameronCohenBound H Ω' := by
  rw [cameronCohenBound_def, cameronCohenBound_def, permutationalRank_congr hσ f hf,
    Nat.card_congr f]

/-- Equivariant invariance of `PaperLib.MulAction.realCameronCohenBound` along a surjective map
`σ : G → H` and a `σ`-equivariant bijection `f : Ω ≃ Ω'`. -/
theorem realCameronCohenBound_congr {G H Ω Ω' : Type*} [Group G] [Group H]
    [MulAction G Ω] [MulAction H Ω'] {σ : G → H} (hσ : Surjective σ) (f : Ω ≃ Ω')
    (hf : ∀ (g : G) (x : Ω), f (g • x) = σ g • f x) :
    realCameronCohenBound G Ω = realCameronCohenBound H Ω' := by
  rw [← cast_cameronCohenBound, ← cast_cameronCohenBound, cameronCohenBound_congr hσ f hf]

/-- For any `2`-pretransitive action on a finite nontrivial set `Ω`, `cameronCohenBound G Ω`
simplifies to `1 / |Ω|`. -/
theorem cameronCohenBound_eq_one_div_of_isMultiplyPretransitive_two {G Ω : Type*}
    [Group G] [MulAction G Ω] [Finite Ω] [Nontrivial Ω] [IsMultiplyPretransitive G Ω 2] :
    cameronCohenBound G Ω = 1 / (Nat.card Ω : ℚ) := by
  rw [cameronCohenBound_def,
    permutationalRank_eq_two_iff_isMultiplyPretransitive_two.mpr inferInstance]
  norm_num

/-- **Exact quadratic deficit identity**: for any transitive action of a finite group `G` on a
finite nonempty set `Ω`,
`|Ω| · |D(G, Ω)| = (r(G, Ω) - 1) · |G| + ∑_{i = 2}^{|Ω| - 1} (i - 1)(|Ω| - i) · |F_i(G, Ω)|`. -/
theorem natCard_mul_ncard_derangementSet_eq {G Ω : Type*}
    [Group G] [Finite G] [MulAction G Ω] [Finite Ω] [Nonempty Ω] [IsPretransitive G Ω] :
    Nat.card Ω * (derangementSet G Ω).ncard =
      (permutationalRank G Ω - 1) * Nat.card G +
        ∑ i ∈ Finset.Ico 2 (Nat.card Ω),
          (i - 1) * (Nat.card Ω - i) * (fixedCountSet G Ω i).ncard := by
  set n := Nat.card Ω
  set r := permutationalRank G Ω
  have hr1 : 1 ≤ r := permutationalRank_pos (G := G) (Ω := Ω)
  have hE0 : (∑ i ∈ Finset.range (n + 1), ((fixedCountSet G Ω i).ncard : ℤ)) = Nat.card G := by
    exact_mod_cast (natCard_eq_sum_ncard_fixedCountSet G Ω).symm
  have hE1 : (∑ i ∈ Finset.range (n + 1), (i : ℤ) * ((fixedCountSet G Ω i).ncard : ℤ)) =
      Nat.card G := by
    exact_mod_cast (natCard_eq_sum_mul_ncard_fixedCountSet G Ω).symm
  have hE2 : (∑ i ∈ Finset.range (n + 1), (i : ℤ) ^ 2 * ((fixedCountSet G Ω i).ncard : ℤ)) =
      (r : ℤ) * Nat.card G := by
    exact_mod_cast sum_sq_mul_ncard_fixedCountSet_eq_permutationalRank_mul_natCard G Ω
  let P : ℕ → ℤ := fun i ↦ ((i : ℤ) - 1) * ((i : ℤ) - n) * ((fixedCountSet G Ω i).ncard : ℤ)
  have hP_sum : ∑ i ∈ Finset.range (n + 1), P i = ((r : ℤ) - 1) * Nat.card G := by
    have hexp : ∑ i ∈ Finset.range (n + 1), P i =
        (∑ i ∈ Finset.range (n + 1), (i : ℤ) ^ 2 * ((fixedCountSet G Ω i).ncard : ℤ)) -
          ((n : ℤ) + 1) *
            (∑ i ∈ Finset.range (n + 1), (i : ℤ) * ((fixedCountSet G Ω i).ncard : ℤ)) +
          (n : ℤ) * (∑ i ∈ Finset.range (n + 1), ((fixedCountSet G Ω i).ncard : ℤ)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by dsimp [P]; ring
    rw [hexp, hE2, hE1, hE0]
    ring
  have hrange : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
    ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  have h0 : (0 : ℕ) ∉ Finset.Icc 1 n := by simp
  have hP0 : P 0 = (n : ℤ) * ((derangementSet G Ω).ncard : ℤ) := by
    dsimp [P]
    rw [fixedCountSet_zero_eq_derangementSet]
    ring
  have hP_Icc : ∑ i ∈ Finset.Icc 1 n, P i =
      -∑ i ∈ Finset.Ico 2 n, ((i : ℤ) - 1) * ((n : ℤ) - i) * ((fixedCountSet G Ω i).ncard : ℤ) := by
    have hneg : ∑ i ∈ Finset.Icc 1 n, P i =
        -∑ i ∈ Finset.Icc 1 n,
          ((i : ℤ) - 1) * ((n : ℤ) - i) * ((fixedCountSet G Ω i).ncard : ℤ) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by dsimp [P]; ring
    rw [hneg, neg_inj]
    symm
    refine Finset.sum_subset (fun i hi ↦ ?_) fun i hi hni ↦ ?_
    · rw [Finset.mem_Ico] at hi
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · rw [Finset.mem_Icc] at hi
      rw [Finset.mem_Ico] at hni
      have hi_end : i = 1 ∨ i = n := by omega
      rcases hi_end with rfl | rfl <;> simp
  rw [hrange, Finset.sum_insert h0, hP0, hP_Icc] at hP_sum
  have hZ : (n : ℤ) * ((derangementSet G Ω).ncard : ℤ) =
      (((r - 1 : ℕ) : ℤ) * (Nat.card G : ℤ) +
        ∑ i ∈ Finset.Ico 2 n,
          (((i - 1) * (n - i) * (fixedCountSet G Ω i).ncard : ℕ) : ℤ)) := by
    rw [Nat.cast_sub hr1, Nat.cast_one]
    have hcast_sum :
        (∑ i ∈ Finset.Ico 2 n,
            (((i - 1) * (n - i) * (fixedCountSet G Ω i).ncard : ℕ) : ℤ)) =
          ∑ i ∈ Finset.Ico 2 n,
            ((i : ℤ) - 1) * ((n : ℤ) - i) * ((fixedCountSet G Ω i).ncard : ℤ) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_Ico] at hi
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ i), Nat.cast_one,
        Nat.cast_sub (by omega : i ≤ n)]
    rw [hcast_sum]
    omega
  exact_mod_cast hZ

/-- **Cameron–Cohen cardinality bound**: for a transitive action of a finite group `G` on a finite
nonempty set `Ω`, `(permutationalRank G Ω - 1) * Nat.card G ≤ Nat.card Ω * |D(G, Ω)|`. -/
theorem permutationalRank_sub_one_mul_natCard_le {G Ω : Type*}
    [Group G] [Finite G] [MulAction G Ω] [Finite Ω] [Nonempty Ω] [IsPretransitive G Ω] :
    (permutationalRank G Ω - 1) * Nat.card G ≤ Nat.card Ω * (derangementSet G Ω).ncard := by
  rw [natCard_mul_ncard_derangementSet_eq]
  exact Nat.le_add_right _ _

/-- **Cameron–Cohen Theorem (1992)**: for any transitive action of a finite group `G` on a finite
nonempty set `Ω`, the rational derangement proportion satisfies
`cameronCohenBound G Ω ≤ derangementProportion G Ω`. -/
theorem cameronCohenBound_le_derangementProportion {G Ω : Type*}
    [Group G] [Finite G] [MulAction G Ω] [Finite Ω] [Nonempty Ω] [IsPretransitive G Ω] :
    cameronCohenBound G Ω ≤ derangementProportion G Ω := by
  have hΩ : (0 : ℚ) < Nat.card Ω := Nat.cast_pos.mpr Nat.card_pos
  have hG : (0 : ℚ) < Nat.card G := Nat.cast_pos.mpr Nat.card_pos
  have hr : 1 ≤ permutationalRank G Ω := permutationalRank_pos (G := G) (Ω := Ω)
  have hr_cast : ((permutationalRank G Ω : ℚ) - 1) =
      ((permutationalRank G Ω - 1 : ℕ) : ℚ) := by
    rw [Nat.cast_sub hr, Nat.cast_one]
  rw [cameronCohenBound_def, derangementProportion_def, Nat.card_coe_set_eq, div_le_div_iff₀ hΩ hG,
    hr_cast, mul_comm ((derangementSet G Ω).ncard : ℚ)]
  exact_mod_cast permutationalRank_sub_one_mul_natCard_le (G := G) (Ω := Ω)

/-- **Cameron–Cohen Theorem (real form)**: for any transitive action of a finite group `G` on a
finite nonempty set `Ω`, `realCameronCohenBound G Ω ≤ realDerangementProportion G Ω`. -/
theorem realCameronCohenBound_le_realDerangementProportion {G Ω : Type*}
    [Group G] [Finite G] [MulAction G Ω] [Finite Ω] [Nonempty Ω] [IsPretransitive G Ω] :
    realCameronCohenBound G Ω ≤ realDerangementProportion G Ω := by
  rw [← cast_cameronCohenBound, ← cast_derangementProportion]
  exact Rat.cast_le.mpr cameronCohenBound_le_derangementProportion

/-- For any `2`-pretransitive action of a finite group `G` on a finite nontrivial set `Ω`, at least
a `1 / |Ω|` proportion of the elements of `G` are derangements. -/
theorem one_div_natCard_le_derangementProportion_of_isMultiplyPretransitive_two {G Ω : Type*}
    [Group G] [Finite G] [MulAction G Ω] [Finite Ω] [Nontrivial Ω]
    [IsMultiplyPretransitive G Ω 2] :
    1 / (Nat.card Ω : ℚ) ≤ derangementProportion G Ω := by
  have _ : IsPretransitive G Ω := isPretransitive_of_is_two_pretransitive
  rw [← cameronCohenBound_eq_one_div_of_isMultiplyPretransitive_two (G := G)]
  exact cameronCohenBound_le_derangementProportion

end CameronCohenBound

/-! ### 3. Equality Characterizations in the Cameron–Cohen Bound -/

section EqualityCharacterization

private lemma derangementProportion_eq_cameronCohenBound_iff_natCard_mul_eq {G Ω : Type*}
    [Group G] [Finite G] [MulAction G Ω] [Finite Ω] [Nonempty Ω] :
    derangementProportion G Ω = cameronCohenBound G Ω ↔
      Nat.card Ω * (derangementSet G Ω).ncard = (permutationalRank G Ω - 1) * Nat.card G := by
  have hΩ : (Nat.card Ω : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hG : (Nat.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hr : 1 ≤ permutationalRank G Ω := permutationalRank_pos (G := G) (Ω := Ω)
  have hr_cast : ((permutationalRank G Ω : ℚ) - 1) =
      ((permutationalRank G Ω - 1 : ℕ) : ℚ) := by
    rw [Nat.cast_sub hr, Nat.cast_one]
  rw [derangementProportion_def, cameronCohenBound_def, Nat.card_coe_set_eq, div_eq_div_iff hG hΩ,
    hr_cast, mul_comm ((derangementSet G Ω).ncard : ℚ)]
  exact_mod_cast Iff.rfl

/-- **Level-set equality characterization**: for a transitive action of a finite group `G` on a
finite nonempty set `Ω`, equality `derangementProportion G Ω = cameronCohenBound G Ω` holds if and
only if `fixedCountSet G Ω i = ∅` for every `2 ≤ i < Nat.card Ω`. -/
theorem derangementProportion_eq_cameronCohenBound_iff_fixedCountSet_eq_empty {G Ω : Type*}
    [Group G] [Finite G] [MulAction G Ω] [Finite Ω] [Nonempty Ω] [IsPretransitive G Ω] :
    derangementProportion G Ω = cameronCohenBound G Ω ↔
      ∀ i ∈ Finset.Ico 2 (Nat.card Ω), fixedCountSet G Ω i = ∅ := by
  rw [derangementProportion_eq_cameronCohenBound_iff_natCard_mul_eq,
    natCard_mul_ncard_derangementSet_eq, Nat.add_eq_left, Finset.sum_eq_zero_iff]
  refine forall_congr' fun i ↦ imp_congr_right fun hi ↦ ?_
  rw [Finset.mem_Ico] at hi
  have hcoef : (i - 1) * (Nat.card Ω - i) ≠ 0 :=
    mul_ne_zero (by omega) (by omega)
  rw [mul_eq_zero, or_iff_right hcoef, Set.ncard_eq_zero (Set.toFinite _)]

/-- **Elementwise equality characterization**: for a transitive action of a finite group `G` on a
finite nonempty set `Ω`, equality `derangementProportion G Ω = cameronCohenBound G Ω` holds if and
only if every `g : G` fixes `0`, `1`, or `Nat.card Ω` points of `Ω`. -/
theorem derangementProportion_eq_cameronCohenBound_iff_ncard_fixedBy {G Ω : Type*}
    [Group G] [Finite G] [MulAction G Ω] [Finite Ω] [Nonempty Ω] [IsPretransitive G Ω] :
    derangementProportion G Ω = cameronCohenBound G Ω ↔
      ∀ g : G, (fixedBy Ω g).ncard = 0 ∨ (fixedBy Ω g).ncard = 1 ∨
        (fixedBy Ω g).ncard = Nat.card Ω := by
  rw [derangementProportion_eq_cameronCohenBound_iff_fixedCountSet_eq_empty]
  refine ⟨fun hempty g ↦ ?_, fun hfix i hi ↦ Set.eq_empty_iff_forall_notMem.mpr fun g hg ↦ ?_⟩
  · have hle : (fixedBy Ω g).ncard ≤ Nat.card Ω := Set.ncard_le_card (fixedBy Ω g)
    by_contra hnot
    have hmemIco : (fixedBy Ω g).ncard ∈ Finset.Ico 2 (Nat.card Ω) := by
      rw [Finset.mem_Ico]; omega
    have hg : g ∈ fixedCountSet G Ω (fixedBy Ω g).ncard := mem_fixedCountSet_iff.mpr rfl
    rw [hempty _ hmemIco] at hg
    exact hg
  · rw [Finset.mem_Ico] at hi
    have hgi : (fixedBy Ω g).ncard = i := mem_fixedCountSet_iff.mp hg
    rcases hfix g with h0 | h1 | hn <;> omega

/-- For a faithful transitive action of a finite group `G` on a finite nontrivial set `Ω`, equality
`derangementProportion G Ω = cameronCohenBound G Ω` holds if and only if every nonidentity element
of `G` fixes at most one point of `Ω`. -/
theorem derangementProportion_eq_cameronCohenBound_iff_ncard_fixedBy_le_one {G Ω : Type*}
    [Group G] [Finite G] [MulAction G Ω] [Finite Ω] [Nontrivial Ω]
    [IsPretransitive G Ω] [FaithfulSMul G Ω] :
    derangementProportion G Ω = cameronCohenBound G Ω ↔
      ∀ g : G, g ≠ 1 → (fixedBy Ω g).ncard ≤ 1 := by
  rw [derangementProportion_eq_cameronCohenBound_iff_ncard_fixedBy]
  refine ⟨fun h g hg1 ↦ ?_, fun h g ↦ ?_⟩
  · rcases h g with h0 | h1 | hn
    · omega
    · omega
    · have hg_mem : g ∈ fixedCountSet G Ω (Nat.card Ω) := mem_fixedCountSet_iff.mpr hn
      rw [fixedCountSet_natCard_eq_singleton_one] at hg_mem
      exact (hg1 (Set.mem_singleton_iff.mp hg_mem)).elim
  · by_cases hg1 : g = 1
    · subst hg1
      exact Or.inr (Or.inr (mem_fixedCountSet_iff.mp (one_mem_fixedCountSet_natCard G Ω)))
    · have hle := h g hg1
      omega

/-- For a faithful transitive action of a finite group `G` on a finite nontrivial set `Ω`, equality
`derangementProportion G Ω = cameronCohenBound G Ω` holds if and only if any point stabilizer
`stabilizer G α` is a trivial-intersection subgroup (`TauCeti.IsTISubgroup`). -/
theorem derangementProportion_eq_cameronCohenBound_iff_isTISubgroup_stabilizer {G Ω : Type*}
    [Group G] [Finite G] [MulAction G Ω] [Finite Ω] [Nontrivial Ω]
    [IsPretransitive G Ω] [FaithfulSMul G Ω] (α : Ω) :
    derangementProportion G Ω = cameronCohenBound G Ω ↔
      TauCeti.IsTISubgroup (stabilizer G α) := by
  rw [derangementProportion_eq_cameronCohenBound_iff_ncard_fixedBy_le_one,
    isTISubgroup_stabilizer_iff_ncard_fixedBy_le_one α]

private lemma isCancelSMul_of_stabilizer_eq_bot {G Ω : Type*} [Group G] [MulAction G Ω]
    [IsPretransitive G Ω] {α : Ω} (hbot : stabilizer G α = ⊥) :
    IsCancelSMul G Ω where
  right_cancel' g₁ g₂ x h := by
    obtain ⟨u, rfl⟩ := exists_smul_eq G α x
    have hmem : u⁻¹ * g₂⁻¹ * g₁ * u ∈ stabilizer G α := by
      rw [mem_stabilizer_iff, mul_smul, mul_smul, mul_smul, inv_smul_eq_iff, inv_smul_eq_iff, h]
    have hone : u⁻¹ * g₂⁻¹ * g₁ * u = 1 := Subgroup.mem_bot.mp (hbot ▸ hmem)
    calc
      g₁ = g₂ * u * (u⁻¹ * g₂⁻¹ * g₁ * u) * u⁻¹ := by group
      _ = g₂ := by rw [hone]; group

/-- **Cameron–Cohen faithful equality dichotomy**: for a faithful transitive action of a finite
group `G` on a finite nontrivial set `Ω`, equality
`derangementProportion G Ω = cameronCohenBound G Ω` holds if and only if the action is either free
(hence regular, `IsCancelSMul G Ω`) or a Frobenius permutation action (`IsFrobeniusAction G Ω`). -/
theorem derangementProportion_eq_cameronCohenBound_iff_isCancelSMul_or_isFrobeniusAction
    {G Ω : Type*} [Group G] [Finite G] [MulAction G Ω] [Finite Ω] [Nontrivial Ω]
    [IsPretransitive G Ω] [FaithfulSMul G Ω] :
    derangementProportion G Ω = cameronCohenBound G Ω ↔
      IsCancelSMul G Ω ∨ IsFrobeniusAction G Ω := by
  obtain ⟨α⟩ : Nonempty Ω := inferInstance
  rw [derangementProportion_eq_cameronCohenBound_iff_isTISubgroup_stabilizer α]
  refine ⟨fun hTI ↦ ?_, ?_⟩
  · by_cases hbot : stabilizer G α = ⊥
    · exact Or.inl (isCancelSMul_of_stabilizer_eq_bot hbot)
    · refine Or.inr ((isFrobeniusAction_iff_isFrobeniusComplement_stabilizer α).mpr
        ⟨hbot, ?_, hTI⟩)
      obtain ⟨β, hβα⟩ := exists_ne α
      obtain ⟨g, rfl⟩ := exists_smul_eq G α β
      exact fun htop ↦ hβα (mem_stabilizer_iff.mp (htop ▸ Subgroup.mem_top g))
  · rintro (hcancel | hFrob)
    · have _ : IsCancelSMul G Ω := hcancel
      rw [IsCancelSMul.stabilizer_eq_bot (G := G) α]
      exact TauCeti.IsTISubgroup.bot
    · exact ((isFrobeniusAction_iff_isFrobeniusComplement_stabilizer α).mp hFrob).isTISubgroup

/-- **Cameron–Cohen Frobenius equality theorem**: among faithful non-regular transitive actions of
a finite group `G` on a finite nontrivial set `Ω` (`stabilizer G α ≠ ⊥`), equality
`derangementProportion G Ω = cameronCohenBound G Ω` holds if and only if `IsFrobeniusAction G Ω`. -/
theorem derangementProportion_eq_cameronCohenBound_iff_isFrobeniusAction
    {G Ω : Type*} [Group G] [Finite G] [MulAction G Ω] [Finite Ω] [Nontrivial Ω]
    [IsPretransitive G Ω] [FaithfulSMul G Ω] {α : Ω} (hreg : stabilizer G α ≠ ⊥) :
    derangementProportion G Ω = cameronCohenBound G Ω ↔ IsFrobeniusAction G Ω := by
  rw [derangementProportion_eq_cameronCohenBound_iff_isCancelSMul_or_isFrobeniusAction]
  refine ⟨fun h ↦ h.resolve_left fun hc ↦ ?_, Or.inr⟩
  have _ : IsCancelSMul G Ω := hc
  exact hreg (IsCancelSMul.stabilizer_eq_bot (G := G) α)

end EqualityCharacterization

/-! ### 4. Subdegree Structure of Finite Frobenius Permutation Actions -/

namespace IsFrobeniusAction

/-- Any group admitting a Frobenius permutation action on a finite set `Ω` is finite. -/
theorem finite_group (G Ω : Type*) [Group G] [MulAction G Ω] [Finite Ω]
    [hF : IsFrobeniusAction G Ω] : Finite G := by
  have _ : FaithfulSMul G Ω := hF.faithfulSMul
  exact Finite.of_injective (toPermHom G Ω) toPerm_injective

/-- Every point stabilizer of a Frobenius permutation action on a finite set has cardinality at
least `2`. -/
theorem two_le_natCard_stabilizer {G Ω : Type*} [Group G] [MulAction G Ω] [Finite Ω]
    [hF : IsFrobeniusAction G Ω] (α : Ω) :
    2 ≤ Nat.card (stabilizer G α) := by
  have _ : Finite G := finite_group G Ω
  obtain ⟨g, hg1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp (stabilizer_ne_bot (G := G) α)
  have _ : Nontrivial (stabilizer G α) := ⟨⟨g, 1, hg1⟩⟩
  exact Finite.one_lt_card

/-- Every nontrivial suborbit of a Frobenius permutation action has subdegree equal to
`Nat.card (stabilizer G α)`. -/
theorem subdegree_eq_natCard_stabilizer_of_ne {G Ω : Type*} [Group G] [MulAction G Ω]
    [hF : IsFrobeniusAction G Ω] {α : Ω} {o : Suborbit G α} (ho : o ≠ trivialSuborbit G α) :
    subdegree o = Nat.card (stabilizer G α) := by
  induction o using Quotient.inductionOn' with | h β =>
  rw [Quotient.mk''_eq_mk] at ho ⊢
  have hβα : β ≠ α := mt suborbitMk_eq_trivialSuborbit_iff.mpr ho
  have hbot : Nat.card ↥(⊥ : Subgroup G) = 1 := Nat.card_unique
  rw [subdegree_mk_eq_natCard_orbit, natCard_stabilizer_eq_subdegree_mk_mul_natCard_inf α β,
    inf_stabilizer_eq_bot_of_ne hβα.symm, hbot, mul_one]

/-- In a Frobenius permutation action on a finite set `Ω`, the minimal nontrivial subdegree
`minSubdegree G Ω` equals `Nat.card (stabilizer G α)` for every `α : Ω`. -/
theorem minSubdegree_eq_natCard_stabilizer {G Ω : Type*} [Group G] [MulAction G Ω] [Finite Ω]
    [hF : IsFrobeniusAction G Ω] (α : Ω) :
    minSubdegree G Ω = Nat.card (stabilizer G α) := by
  have _ : Nontrivial Ω := hF.nontrivial
  have _ : IsPretransitive G Ω := hF.isPretransitive
  obtain ⟨o, ho, hsub⟩ := exists_suborbit_ne_trivial_subdegree_eq_minSubdegree (G := G) α
  rw [← hsub, subdegree_eq_natCard_stabilizer_of_ne ho]

/-- Every Frobenius permutation action on a finite set has minimal nontrivial subdegree at least
`2`. -/
theorem two_le_minSubdegree {G Ω : Type*} [Group G] [MulAction G Ω] [Finite Ω]
    [hF : IsFrobeniusAction G Ω] :
    2 ≤ minSubdegree G Ω := by
  have _ : Nontrivial Ω := hF.nontrivial
  obtain ⟨α⟩ : Nonempty Ω := inferInstance
  rw [minSubdegree_eq_natCard_stabilizer α]
  exact two_le_natCard_stabilizer α

/-- **Frobenius degree partition**: in a Frobenius permutation action on a finite set `Ω`,
`Nat.card Ω = 1 + (permutationalRank G Ω - 1) * Nat.card (stabilizer G α)`. -/
theorem natCard_eq_one_add_permutationalRank_sub_one_mul {G Ω : Type*} [Group G] [MulAction G Ω]
    [Finite Ω] [hF : IsFrobeniusAction G Ω] (α : Ω) :
    Nat.card Ω = 1 + (permutationalRank G Ω - 1) * Nat.card (stabilizer G α) := by
  classical
  have _ : IsPretransitive G Ω := hF.isPretransitive
  let _ : Fintype (Suborbit G α) := Fintype.ofFinite (Suborbit G α)
  rw [← sum_subdegree_eq_natCard (G := G) (α := α),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (trivialSuborbit G α)),
    subdegree_trivialSuborbit]
  have hconst : ∑ o ∈ Finset.univ.erase (trivialSuborbit G α), subdegree o =
      ∑ _o ∈ Finset.univ.erase (trivialSuborbit G α), Nat.card (stabilizer G α) :=
    Finset.sum_congr rfl fun o ho ↦
      subdegree_eq_natCard_stabilizer_of_ne (Finset.ne_of_mem_erase ho)
  rw [hconst, Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, ← Nat.card_eq_fintype_card, ← permutationalRank_eq_natCard_suborbit G α]

/-- In a Frobenius permutation action on a finite set `Ω`, the stabilizer order
`Nat.card (stabilizer G α)` divides `Nat.card Ω - 1`. -/
theorem natCard_stabilizer_dvd_natCard_sub_one {G Ω : Type*} [Group G] [MulAction G Ω]
    [Finite Ω] [hF : IsFrobeniusAction G Ω] (α : Ω) :
    Nat.card (stabilizer G α) ∣ Nat.card Ω - 1 := by
  rw [natCard_eq_one_add_permutationalRank_sub_one_mul (G := G) α, Nat.add_sub_cancel_left]
  exact dvd_mul_left _ _

end IsFrobeniusAction

end PaperLib.MulAction
