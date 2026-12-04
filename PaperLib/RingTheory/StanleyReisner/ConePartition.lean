module

public import PaperLib.RingTheory.StanleyDepth.MonomialCone
public import PaperLib.RingTheory.StanleyReisner.MonomialSize

import PaperLib.AlgebraicGeometry.Scheme.StanleyReisner.CoordinateSubspace

/-!
# Boolean Interval Partitions, Disjoint Products, and Variable Extension

Combinatorial cone-partition machinery for monomial ideals over fields: Boolean interval
partitions of squarefree monomial supports (Herzog–Vladoiu–Zheng, *J. Algebra* **322**, 2009),
disjoint-union and disjoint-variable product decompositions of exponent cone partitions, existence
of finite exponent cone partitions for monomial ideal subquotients, and exact variable-extension
identities for `stanleyDepth` of monomial ideals, quotients, and subquotients, all proved under
standard Lean axioms.

## Main declarations

- `MvPolynomial.finsetIndicatorExp`, `MvPolynomial.memExponentCone_finsetIndicatorExp_iff`,
  `MvPolynomial.IsBooleanIntervalPartition`,
  `MvPolynomial.IsBooleanIntervalPartition.isExponentConePartition_support`,
  `MvPolynomial.IsBooleanIntervalPartition.le_stanleyDepth_ideal`,
  `MvPolynomial.IsBooleanIntervalPartition.le_stanleyDepth_quotient`,
  `MvPolynomial.one_le_stanleyDepth_ideal_of_isSquarefree`: Boolean interval partitions and
  lower bounds on Stanley depth.
- `MvPolynomial.isMonomialIdeal_map_rename`, `MvPolynomial.isMonomialIdeal_comap_rename`,
  `MvPolynomial.monomial_one_mem_map_rename_iff`, `MvPolynomial.monomial_one_mem_comap_rename_iff`,
  `MvPolynomial.isSquarefreeMonomialIdeal_map_rename`,
  `MvPolynomial.isSquarefreeMonomialIdeal_comap_rename`: monomial and squarefree monomial ideal
  stability under `MvPolynomial.rename`.
- `MvPolynomial.exists_isExponentConePartition_biUnion_of_pairwiseDisjoint`,
  `MvPolynomial.IsExponentConePartition.piecewise`,
  `MvPolynomial.exists_isExponentConePartition_subquotient`,
  `MvPolynomial.exists_isExponentConePartition_ideal`,
  `MvPolynomial.le_stanleyDepth_ideal_inf_disjoint`: disjoint-union, disjoint-variable product,
  and monomial-ideal/subquotient exponent cone partitions.
- `MvPolynomial.stanleyDepth_ideal_map_rename_subtype`,
  `MvPolynomial.stanleyDepth_quotient_map_rename_subtype`,
  `MvPolynomial.stanleyDepth_monomialSubquotient_map_rename_subtype`: exact variable-extension
  formulas for Stanley depth of monomial ideals, quotients, and subquotients.
-/

public section

namespace MvPolynomial

/-! ### 1. Boolean interval partitions and squarefree support cones -/

section BooleanInterval

/-- Indicator exponent vector `∑ i ∈ S, single i 1` associated to a finite variable set `S`. -/
noncomputable def finsetIndicatorExp {σ : Type*} (S : Finset σ) : σ →₀ ℕ :=
  S.sum fun i ↦ Finsupp.single i 1

/-- Definitional formula for `MvPolynomial.finsetIndicatorExp`. -/
lemma finsetIndicatorExp_def {σ : Type*} (S : Finset σ) :
    finsetIndicatorExp S = S.sum fun i ↦ Finsupp.single i 1 := by rfl

@[simp, grind =]
theorem finsetIndicatorExp_apply {σ : Type*} [DecidableEq σ] (S : Finset σ) (i : σ) :
    finsetIndicatorExp S i = if i ∈ S then 1 else 0 := by
  simp [finsetIndicatorExp_def, Finset.sum_apply', Finsupp.single_apply]

@[simp]
theorem support_finsetIndicatorExp {σ : Type*} (S : Finset σ) :
    (finsetIndicatorExp S).support = S :=
  support_finset_sum_single_one S

/-- `finsetIndicatorExp S ≤ γ` holds iff `S ⊆ γ.support`. -/
theorem finsetIndicatorExp_le_iff {σ : Type*} {S : Finset σ} {γ : σ →₀ ℕ} :
    finsetIndicatorExp S ≤ γ ↔ S ⊆ γ.support := by
  rw [finsetIndicatorExp_def, finset_sum_single_one_le_iff, Finset.coe_subset]

/-- Under `A ⊆ B`, `γ` lies in the cone `finsetIndicatorExp A + ℕ^B` iff `A ⊆ γ.support ⊆ B`. -/
theorem memExponentCone_finsetIndicatorExp_iff {σ : Type*} {A B : Finset σ} (hAB : A ⊆ B)
    {γ : σ →₀ ℕ} :
    MemExponentCone (finsetIndicatorExp A) B γ ↔ A ⊆ γ.support ∧ γ.support ⊆ B := by
  classical
  rw [memExponentCone_iff, finsetIndicatorExp_le_iff]
  refine and_congr_right fun hA ↦ ⟨fun hB i hi ↦ ?_, fun hB i hlt ↦ ?_⟩
  · by_cases hiA : i ∈ A
    · exact hAB hiA
    · refine hB i ?_
      rw [finsetIndicatorExp_apply, ite_eq_right hiA]
      exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
  · have hpos : 0 < γ i := lt_of_le_of_lt (Nat.zero_le _) hlt
    exact hB (Finsupp.mem_support_iff.mpr (Nat.ne_of_gt hpos))

/-- `IsBooleanIntervalPartition E A B` asserts that the closed Boolean intervals `[A i, B i]`
for `i : Fin r` form a pairwise disjoint cover of `E : Set (Finset σ)`. -/
def IsBooleanIntervalPartition {σ : Type*} (E : Set (Finset σ)) {r : ℕ}
    (A B : Fin r → Finset σ) : Prop :=
  (∀ i : Fin r, A i ⊆ B i) ∧
    (∀ (i : Fin r) (S : Finset σ), A i ⊆ S → S ⊆ B i → S ∈ E) ∧
    (∀ S ∈ E, ∃! i : Fin r, A i ⊆ S ∧ S ⊆ B i)

/-- Definitional formula for `MvPolynomial.IsBooleanIntervalPartition`. -/
lemma isBooleanIntervalPartition_def {σ : Type*} (E : Set (Finset σ)) {r : ℕ}
    (A B : Fin r → Finset σ) :
    IsBooleanIntervalPartition E A B =
      ((∀ i : Fin r, A i ⊆ B i) ∧
        (∀ (i : Fin r) (S : Finset σ), A i ⊆ S → S ⊆ B i → S ∈ E) ∧
        (∀ S ∈ E, ∃! i : Fin r, A i ⊆ S ∧ S ⊆ B i)) := by rfl

@[simp, grind =]
theorem isBooleanIntervalPartition_iff {σ : Type*} {E : Set (Finset σ)} {r : ℕ}
    {A B : Fin r → Finset σ} :
    IsBooleanIntervalPartition E A B ↔
      (∀ i : Fin r, A i ⊆ B i) ∧
        (∀ (i : Fin r) (S : Finset σ), A i ⊆ S → S ⊆ B i → S ∈ E) ∧
        (∀ S ∈ E, ∃! i : Fin r, A i ⊆ S ∧ S ⊆ B i) := by rfl

/-- Every Boolean interval partition of `Ebool : Set (Finset σ)` lifts to an exponent cone
partition of `{γ : σ →₀ ℕ | γ.support ∈ Ebool}` with the same upper sets `B`. -/
theorem IsBooleanIntervalPartition.isExponentConePartition_support {σ : Type*}
    {Ebool : Set (Finset σ)} {r : ℕ} {A B : Fin r → Finset σ}
    (hP : IsBooleanIntervalPartition Ebool A B) :
    IsExponentConePartition {γ : σ →₀ ℕ | γ.support ∈ Ebool}
      (fun i ↦ finsetIndicatorExp (A i)) B := by
  refine ⟨fun i γ hcone ↦ ?_, fun γ hγ ↦ ?_⟩
  · obtain ⟨hA, hB⟩ := (memExponentCone_finsetIndicatorExp_iff (hP.1 i)).mp hcone
    exact hP.2.1 i γ.support hA hB
  · obtain ⟨i, ⟨hAi, hBi⟩, huniq⟩ := hP.2.2 γ.support hγ
    refine ⟨i, (memExponentCone_finsetIndicatorExp_iff (hP.1 i)).mpr ⟨hAi, hBi⟩, fun j hj ↦ ?_⟩
    obtain ⟨hAj, hBj⟩ := (memExponentCone_finsetIndicatorExp_iff (hP.1 j)).mp hj
    exact huniq j ⟨hAj, hBj⟩

/-- For a squarefree monomial ideal `I` over a field, `monomial γ 1 ∈ I` depends only on
`γ.support` and holds iff `γ.support ∉ stanleyReisnerComplex I`. -/
theorem IsSquarefreeMonomialIdeal.monomial_one_mem_iff_support {K σ : Type*} [Field K]
    {I : Ideal (MvPolynomial σ K)} (hI : IsSquarefreeMonomialIdeal I) {γ : σ →₀ ℕ} :
    monomial γ (1 : K) ∈ I ↔ (γ.support : Set σ) ∉ stanleyReisnerComplex I := by
  classical
  have heq : I = stanleyReisnerIdeal K (stanleyReisnerComplex I) :=
    (isSquarefreeMonomialIdeal_iff_stanleyReisnerIdeal_eq.mp hI).symm
  conv_lhs => rw [heq]
  rw [mem_stanleyReisnerIdeal_iff, support_monomial, ite_eq_right one_ne_zero]
  simp

/-- A Boolean interval partition of non-faces of `stanleyReisnerComplex J` bounds
`stanleyDepth J` from below. -/
theorem IsBooleanIntervalPartition.le_stanleyDepth_ideal {K σ : Type*} [Field K]
    {J : Ideal (MvPolynomial σ K)} (hJ : IsSquarefreeMonomialIdeal J) {r : ℕ}
    {A B : Fin r → Finset σ}
    (hP : IsBooleanIntervalPartition
      {S : Finset σ | (S : Set σ) ∉ stanleyReisnerComplex J} A B) :
    decompStanleyDepth B ≤
      stanleyDepth (submoduleMultigradedPiece (multigradedPiece K σ)
        (J : Submodule (MvPolynomial σ K) (MvPolynomial σ K))) := by
  have hcone := hP.isExponentConePartition_support
  have hset : {γ : σ →₀ ℕ | γ.support ∈ {S : Finset σ | (S : Set σ) ∉ stanleyReisnerComplex J}} =
      {γ : σ →₀ ℕ | monomial γ (1 : K) ∈ J} := by
    ext γ; simp [hJ.monomial_one_mem_iff_support]
  rw [hset] at hcone
  exact hcone.le_stanleyDepth_ideal hJ.isMonomialIdeal

/-- A Boolean interval partition of faces of `stanleyReisnerComplex I` bounds
`stanleyDepth (S ⧸ I)` from below. -/
theorem IsBooleanIntervalPartition.le_stanleyDepth_quotient {K σ : Type*} [Field K]
    {I : Ideal (MvPolynomial σ K)} (hI : IsSquarefreeMonomialIdeal I) {r : ℕ}
    {A B : Fin r → Finset σ}
    (hP : IsBooleanIntervalPartition
      {S : Finset σ | (S : Set σ) ∈ stanleyReisnerComplex I} A B) :
    decompStanleyDepth B ≤
      stanleyDepth (quotientMultigradedPiece (multigradedPiece K σ)
        (I : Submodule (MvPolynomial σ K) (MvPolynomial σ K))) := by
  have hcone := hP.isExponentConePartition_support
  have hset : {γ : σ →₀ ℕ | γ.support ∈ {S : Finset σ | (S : Set σ) ∈ stanleyReisnerComplex I}} =
      {γ : σ →₀ ℕ | monomial γ (1 : K) ∉ I} := by
    ext γ; simp [hI.monomial_one_mem_iff_support]
  rw [hset] at hcone
  exact hcone.le_stanleyDepth_quotient hI.isMonomialIdeal

/-- Transporting a Boolean interval partition along a bijection `e : σ ≃ τ`. -/
theorem IsBooleanIntervalPartition.map_equiv {σ τ : Type*} (e : σ ≃ τ) {E : Set (Finset σ)}
    {r : ℕ} {A B : Fin r → Finset σ} (hP : IsBooleanIntervalPartition E A B) :
    IsBooleanIntervalPartition ((Finset.map e.toEmbedding) '' E)
      (fun i ↦ (A i).map e.toEmbedding) (fun i ↦ (B i).map e.toEmbedding) := by
  refine ⟨fun i ↦ Finset.map_subset_map.mpr (hP.1 i), fun i T hAT hTB ↦ ?_, ?_⟩
  · refine ⟨T.map e.symm.toEmbedding, ?_, ?_⟩
    · refine hP.2.1 i _ (fun x hx ↦ ?_) (fun x hx ↦ ?_)
      · have hx' : e x ∈ T := hAT (Finset.mem_map_of_mem _ hx)
        simpa using Finset.mem_map_of_mem e.symm.toEmbedding hx'
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
        have hy' := hTB hy
        obtain ⟨b, hb, hbe⟩ := Finset.mem_map.mp hy'
        have hxy : e b = e (e.symm y) := hbe.trans (e.apply_symm_apply y).symm
        exact (e.injective hxy) ▸ hb
    · ext t; simp only [Finset.mem_map, Equiv.toEmbedding_apply]
      refine ⟨?_, fun ht ↦ ⟨e.symm t, ⟨t, ht, rfl⟩, e.apply_symm_apply t⟩⟩
      rintro ⟨x, ⟨y, hy, rfl⟩, rfl⟩
      simpa using hy
  · rintro _ ⟨S, hSE, rfl⟩
    obtain ⟨i, ⟨hAS, hSB⟩, huniq⟩ := hP.2.2 S hSE
    refine ⟨i, ⟨Finset.map_subset_map.mpr hAS, Finset.map_subset_map.mpr hSB⟩, fun j ⟨hjA, hjB⟩ ↦
      huniq j ⟨Finset.map_subset_map.mp hjA, Finset.map_subset_map.mp hjB⟩⟩

/-- Every proper squarefree monomial ideal `I ≠ ⊤` over a field on finitely many variables has
Stanley depth at least `1` (partitioning by singleton intervals `[S, S]`). -/
theorem one_le_stanleyDepth_ideal_of_isSquarefree {K σ : Type*} [Field K] [Finite σ]
    {I : Ideal (MvPolynomial σ K)} (hI : IsSquarefreeMonomialIdeal I) (hI_top : I ≠ ⊤) :
    1 ≤ stanleyDepth (submoduleMultigradedPiece (multigradedPiece K σ)
      (I : Submodule (MvPolynomial σ K) (MvPolynomial σ K))) := by
  classical
  have := Fintype.ofFinite σ
  let Ebool : Finset (Finset σ) :=
    Finset.univ.filter fun S : Finset σ ↦ (S : Set σ) ∉ stanleyReisnerComplex I
  let eqv : Fin Ebool.card ≃ ↥Ebool :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe Ebool)).symm
  let A : Fin Ebool.card → Finset σ := fun i ↦ (eqv i).1
  have hP : IsBooleanIntervalPartition {S : Finset σ | (S : Set σ) ∉ stanleyReisnerComplex I}
      A A := by
    refine ⟨fun _ ↦ Finset.Subset.rfl, fun i S h1 h2 ↦ ?_, fun S hS ↦ ?_⟩
    · rw [Finset.Subset.antisymm h2 h1]
      exact (Finset.mem_filter.mp (eqv i).2).2
    · have hSE : S ∈ Ebool := Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS⟩
      let i₀ := eqv.symm ⟨S, hSE⟩
      have hi₀ : A i₀ = S := congrArg Subtype.val (eqv.apply_symm_apply ⟨S, hSE⟩)
      refine ⟨i₀, ⟨hi₀.le, hi₀.ge⟩, fun j ⟨h1, h2⟩ ↦ ?_⟩
      exact eqv.injective (Subtype.ext ((Finset.Subset.antisymm h2 h1).symm.trans hi₀.symm))
  refine le_trans ?_ (hP.le_stanleyDepth_ideal hI)
  rw [le_decompStanleyDepth_iff]
  intro i
  have hmem : ((A i : Finset σ) : Set σ) ∉ stanleyReisnerComplex I :=
    (Finset.mem_filter.mp (eqv i).2).2
  have hne : (A i).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty.mp hemp] at hmem
    apply hI_top
    rw [Ideal.eq_top_iff_one, ← C_1, ← monomial_zero', hI.monomial_one_mem_iff_support]
    simpa using hmem
  exact Nat.one_le_cast.mpr (Finset.one_le_card.mpr hne)

end BooleanInterval

/-! ### 2. Disjoint unions and disjoint-variable products of cone partitions -/

section DisjointUnionAndProduct

private lemma monomial_one_mem_span_monomial_image_iff {R σ : Type*} [CommSemiring R]
    [Nontrivial R] {S : Set (σ →₀ ℕ)} {β : σ →₀ ℕ} :
    monomial β (1 : R) ∈ Ideal.span ((fun α : σ →₀ ℕ ↦ monomial α (1 : R)) '' S) ↔
      ∃ α ∈ S, α ≤ β := by
  classical
  rw [mem_ideal_span_monomial_image, support_monomial, ite_eq_right one_ne_zero]
  simp

/-- Pushing a monomial ideal forward along `MvPolynomial.rename f` yields a monomial ideal. -/
theorem isMonomialIdeal_map_rename {R σ τ : Type*} [CommSemiring R] (f : τ → σ)
    {I : Ideal (MvPolynomial τ R)} (hI : IsMonomialIdeal I) :
    IsMonomialIdeal (Ideal.map (rename f).toRingHom I) := by
  rw [hI.eq_span_monomial, Ideal.map_span]
  have himg : (rename f).toRingHom ''
      ((fun α : τ →₀ ℕ ↦ monomial α (1 : R)) '' {α : τ →₀ ℕ | monomial α (1 : R) ∈ I}) =
      (fun β : σ →₀ ℕ ↦ monomial β (1 : R)) ''
        ((fun α : τ →₀ ℕ ↦ α.mapDomain f) '' {α : τ →₀ ℕ | monomial α (1 : R) ∈ I}) := by
    ext p
    simp only [Set.mem_image, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      exists_exists_and_eq_and]
    exact exists_congr fun α ↦ and_congr_right fun _ ↦ by rw [rename_monomial]
  rw [himg]
  exact isMonomialIdeal_span_monomial_image _

/-- Monomial membership criterion for `Ideal.map (rename f) I` when `f` is injective. -/
theorem monomial_one_mem_map_rename_iff {R σ τ : Type*} [CommSemiring R] [Nontrivial R]
    {f : τ → σ} (hf : Function.Injective f) {I : Ideal (MvPolynomial τ R)} (hI : IsMonomialIdeal I)
    {γ : σ →₀ ℕ} :
    monomial γ (1 : R) ∈ Ideal.map (rename f).toRingHom I ↔
      monomial (γ.comapDomain f hf.injOn) (1 : R) ∈ I := by
  have heq : Ideal.map (rename f).toRingHom I =
      Ideal.span ((fun β : σ →₀ ℕ ↦ monomial β (1 : R)) ''
        ((fun α : τ →₀ ℕ ↦ α.mapDomain f) '' {α : τ →₀ ℕ | monomial α (1 : R) ∈ I})) := by
    conv_lhs => rw [hI.eq_span_monomial, Ideal.map_span]
    congr 1; ext p
    simp only [Set.mem_image, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, exists_exists_and_eq_and]
    exact exists_congr fun α ↦ and_congr_right fun _ ↦ by rw [rename_monomial]
  rw [heq, monomial_one_mem_span_monomial_image_iff]
  simp only [Set.mem_image, Set.mem_ofPred_eq, exists_exists_and_eq_and]
  refine ⟨fun ⟨α, hα, hle⟩ ↦ ?_, fun hγ ↦ ⟨γ.comapDomain f hf.injOn, hγ, ?_⟩⟩
  · refine monomial_one_mem_of_le (fun t ↦ ?_) hα
    rw [Finsupp.comapDomain_apply]
    have hft := hle (f t)
    rwa [Finsupp.mapDomain_apply_of_injective hf α t] at hft
  · intro x
    by_cases hx : x ∈ Set.range f
    · obtain ⟨t, rfl⟩ := hx
      rw [Finsupp.mapDomain_apply_of_injective hf, Finsupp.comapDomain_apply]
    · rw [Finsupp.mapDomain_of_notMem_range _ x hx]
      exact Nat.zero_le _

private lemma comapDomain_subtypeVal_eq_subtypeDomain {σ : Type*} (p : σ → Prop)
    (γ : σ →₀ ℕ) :
    γ.comapDomain (Subtype.val : Subtype p → σ) Subtype.val_injective.injOn =
      γ.subtypeDomain p := by
  ext x; rfl

private lemma monomial_one_mem_map_rename_subtype_iff {R σ : Type*} [CommSemiring R] [Nontrivial R]
    (p : σ → Prop) {I : Ideal (MvPolynomial (Subtype p) R)}
    (hI : IsMonomialIdeal I) (γ : σ →₀ ℕ) :
    monomial γ (1 : R) ∈ Ideal.map (rename (Subtype.val : Subtype p → σ)).toRingHom I ↔
      monomial (γ.subtypeDomain p) (1 : R) ∈ I := by
  rw [monomial_one_mem_map_rename_iff Subtype.val_injective hI,
    comapDomain_subtypeVal_eq_subtypeDomain]

/-- Pulling a monomial ideal back along an injective `MvPolynomial.rename f` yields a monomial
ideal. -/
theorem isMonomialIdeal_comap_rename {R σ τ : Type*} [CommSemiring R]
    {f : τ → σ} (hf : Function.Injective f) {I : Ideal (MvPolynomial σ R)}
    (hI : IsMonomialIdeal I) :
    IsMonomialIdeal (Ideal.comap (rename f).toRingHom I) := by
  rw [isMonomialIdeal_iff]
  intro p hp γ hγ
  change rename f p ∈ I at hp
  have hsupp : γ.mapDomain f ∈ (rename f p).support := by
    rw [mem_support_iff, coeff_rename_mapDomain f hf p γ]
    exact mem_support_iff.mp hγ
  have hmem := hI.mem_iff.mp hp _ hsupp
  change rename f (monomial γ (1 : R)) ∈ I
  rwa [rename_monomial]

/-- Monomial membership criterion for `Ideal.comap (rename f) I`. -/
theorem monomial_one_mem_comap_rename_iff {R σ τ : Type*} [CommSemiring R]
    (f : τ → σ) {I : Ideal (MvPolynomial σ R)} {γ : τ →₀ ℕ} :
    monomial γ (1 : R) ∈ Ideal.comap (rename f).toRingHom I ↔
      monomial (γ.mapDomain f) (1 : R) ∈ I := by
  change rename f (monomial γ (1 : R)) ∈ I ↔ _
  rw [rename_monomial]

/-- Pushing a squarefree monomial ideal forward along an injective `rename f` preserves
squarefreeness. -/
theorem isSquarefreeMonomialIdeal_map_rename {R σ τ : Type*} [CommSemiring R]
    {f : τ → σ} (hf : Function.Injective f) {I : Ideal (MvPolynomial τ R)}
    (hI : IsSquarefreeMonomialIdeal I) :
    IsSquarefreeMonomialIdeal (Ideal.map (rename f).toRingHom I) := by
  rw [isSquarefreeMonomialIdeal_iff] at hI ⊢
  obtain ⟨s, rfl⟩ := hI
  let emb : τ ↪ σ := ⟨f, hf⟩
  refine ⟨(Finset.map emb) '' s, ?_⟩
  rw [Ideal.map_span]
  congr 1
  ext p
  simp only [Set.mem_image, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, exists_exists_and_eq_and]
  refine exists_congr fun t ↦ and_congr_right fun _ ↦ ?_
  rw [squarefreeMonomial_eq_monomial, squarefreeMonomial_eq_monomial, rename_monomial]
  have hmap : (t.sum fun i ↦ Finsupp.single i 1).mapDomain f =
      (t.map emb).sum fun i ↦ Finsupp.single i 1 := by
    change Finsupp.mapDomain.addMonoidHom f (∑ i ∈ t, Finsupp.single i 1) =
      ∑ i ∈ t.map emb, Finsupp.single i 1
    rw [map_sum, Finset.sum_map]
    exact Finset.sum_congr rfl fun x _ ↦ Finsupp.mapDomain_single
  rw [hmap]

/-- Pulling a squarefree monomial ideal back along an injective `rename f` preserves
squarefreeness. -/
theorem isSquarefreeMonomialIdeal_comap_rename {R σ τ : Type*} [CommSemiring R] [Nontrivial R]
    {f : τ → σ} (hf : Function.Injective f) {I : Ideal (MvPolynomial σ R)}
    (hI : IsSquarefreeMonomialIdeal I) :
    IsSquarefreeMonomialIdeal (Ideal.comap (rename f).toRingHom I) := by
  classical
  let J : Ideal (MvPolynomial τ R) := Ideal.comap (rename f).toRingHom I
  have hJ : IsMonomialIdeal J := isMonomialIdeal_comap_rename hf hI.isMonomialIdeal
  let s : Set (Finset τ) := {t : Finset τ | squarefreeMonomial R t ∈ J}
  have hJ_eq : J = Ideal.span ((squarefreeMonomial R) '' s) := by
    refine le_antisymm ?_ (Ideal.span_le.mpr ?_)
    · rw [hJ.eq_span_monomial, Ideal.span_le]
      rintro _ ⟨α, hα, rfl⟩
      have hαI : monomial (α.mapDomain f) (1 : R) ∈ I :=
        (monomial_one_mem_comap_rename_iff f).mp hα
      have hrad : monomial (finsetIndicatorExp α.support) (1 : R) ∈ J := by
        rw [monomial_one_mem_comap_rename_iff, finsetIndicatorExp_def]
        have hsum_eq : (α.support.sum fun x ↦ Finsupp.single x 1).mapDomain f =
            finsetIndicatorExp (α.support.map ⟨f, hf⟩) := by
          change Finsupp.mapDomain.addMonoidHom f (∑ x ∈ α.support, Finsupp.single x 1) = _
          rw [map_sum, finsetIndicatorExp_def, Finset.sum_map]
          exact Finset.sum_congr rfl fun x _ ↦ Finsupp.mapDomain_single
        rw [hsum_eq]
        obtain ⟨s', hs'⟩ := isSquarefreeMonomialIdeal_iff.mp hI
        rw [hs'] at hαI ⊢
        simp_rw [squarefreeMonomial_eq_monomial, ← finsetIndicatorExp_def] at hαI ⊢
        simp only [← Set.image_image (g := fun γ : σ →₀ ℕ ↦ monomial γ (1 : R))
          (f := finsetIndicatorExp), monomial_one_mem_span_monomial_image_iff,
          Set.mem_image, exists_exists_and_eq_and] at hαI ⊢
        obtain ⟨t, ht, hle⟩ := hαI
        refine ⟨t, ht, ?_⟩
        rw [finsetIndicatorExp_le_iff] at hle ⊢
        rw [support_finsetIndicatorExp]
        intro y hy
        have hy' := hle hy
        rw [Finsupp.mem_support_iff] at hy'
        by_cases hyr : y ∈ Set.range f
        · obtain ⟨x, rfl⟩ := hyr
          rw [Finsupp.mapDomain_apply_of_injective hf α x] at hy'
          exact Finset.mem_map_of_mem ⟨f, hf⟩ (Finsupp.mem_support_iff.mpr hy')
        · exact False.elim (hy' (Finsupp.mapDomain_of_notMem_range α y hyr))
      have hmem_s : α.support ∈ s := by
        simpa [s, squarefreeMonomial_eq_monomial, finsetIndicatorExp_def] using hrad
      have hle_ind : finsetIndicatorExp α.support ≤ α :=
        finsetIndicatorExp_le_iff.mpr Finset.Subset.rfl
      have hsq_mem : monomial (finsetIndicatorExp α.support) (1 : R) ∈
          Ideal.span ((squarefreeMonomial R) '' s) := by
        refine Ideal.subset_span ⟨α.support, hmem_s, ?_⟩
        rw [squarefreeMonomial_eq_monomial, finsetIndicatorExp_def]
      exact monomial_one_mem_of_le hle_ind hsq_mem
    · rintro _ ⟨t, ht, rfl⟩; exact ht
  rw [isSquarefreeMonomialIdeal_iff]
  exact ⟨s, hJ_eq⟩

/-- Finite disjoint union of exponent sets preserves exponent cone partitions and lower bounds on
`decompStanleyDepth`. -/
theorem exists_isExponentConePartition_biUnion_of_pairwiseDisjoint {σ κ : Type*} [Finite κ]
    {E : κ → Set (σ →₀ ℕ)} (hdisj : Pairwise (Function.onFun Disjoint E)) {d : ℕ∞}
    (hpart : ∀ k : κ, ∃ (r : ℕ) (α : Fin r → (σ →₀ ℕ)) (Z : Fin r → Finset σ),
      IsExponentConePartition (E k) α Z ∧ d ≤ decompStanleyDepth Z) :
    ∃ (r : ℕ) (α : Fin r → (σ →₀ ℕ)) (Z : Fin r → Finset σ),
      IsExponentConePartition (⋃ k : κ, E k) α Z ∧ d ≤ decompStanleyDepth Z := by
  classical
  have _ := Fintype.ofFinite κ
  choose r α Z hP hd using hpart
  let R := ∑ k : κ, r k
  let e : (k : κ) × Fin (r k) ≃ Fin R := Fintype.equivFinOfCardEq (by simp [R])
  let α' : Fin R → (σ →₀ ℕ) := fun idx ↦ α (e.symm idx).1 (e.symm idx).2
  let Z' : Fin R → Finset σ := fun idx ↦ Z (e.symm idx).1 (e.symm idx).2
  refine ⟨R, α', Z', ⟨fun idx γ hcone ↦ ?_, fun γ hγ ↦ ?_⟩, ?_⟩
  · exact Set.mem_iUnion.mpr ⟨(e.symm idx).1, (hP (e.symm idx).1).1 (e.symm idx).2 γ hcone⟩
  · obtain ⟨k, hγk⟩ := Set.mem_iUnion.mp hγ
    obtain ⟨j, hj, hj_uniq⟩ := (hP k).2 γ hγk
    have hα_eq : α' (e ⟨k, j⟩) = α k j := by dsimp [α']; rw [e.symm_apply_apply]
    have hZ_eq : Z' (e ⟨k, j⟩) = Z k j := by dsimp [Z']; rw [e.symm_apply_apply]
    refine ⟨e ⟨k, j⟩, by dsimp only; rw [hα_eq, hZ_eq]; exact hj, fun idx hidx ↦ ?_⟩
    rcases hidx_eq : e.symm idx with ⟨k', j'⟩
    have hidx' : MemExponentCone (α k' j') (Z k' j') γ := by
      have ha : α' idx = α k' j' := by dsimp [α']; rw [hidx_eq]
      have hz : Z' idx = Z k' j' := by dsimp [Z']; rw [hidx_eq]
      dsimp only at hidx
      rwa [ha, hz] at hidx
    have hk' : k' = k := by
      by_contra hne
      have hmemk' : γ ∈ E k' := (hP k').1 j' γ hidx'
      exact Set.disjoint_left.mp (hdisj hne) hmemk' hγk
    subst hk'
    have hj' : j' = j := hj_uniq j' hidx'
    subst hj'
    exact (e.apply_symm_apply idx).symm.trans (congrArg e hidx_eq)
  · rw [le_decompStanleyDepth_iff]
    intro idx
    exact (hd (e.symm idx).1).trans ((le_decompStanleyDepth_iff.mp le_rfl) (e.symm idx).2)

/-- Disjoint-variable product of two exponent cone partitions along a domain predicate
`p : σ → Prop`, using `Finsupp.piecewise` and `Finsupp.subtypeDomain`. -/
theorem IsExponentConePartition.piecewise {σ : Type*} [DecidableEq σ] (p : σ → Prop)
    [DecidablePred p] {E₁ : Set (Subtype p →₀ ℕ)} {E₂ : Set ({a // ¬ p a} →₀ ℕ)}
    {r₁ r₂ : ℕ} {α₁ : Fin r₁ → (Subtype p →₀ ℕ)} {Z₁ : Fin r₁ → Finset (Subtype p)}
    {α₂ : Fin r₂ → ({a // ¬ p a} →₀ ℕ)} {Z₂ : Fin r₂ → Finset {a // ¬ p a}}
    (hP₁ : IsExponentConePartition E₁ α₁ Z₁) (hP₂ : IsExponentConePartition E₂ α₂ Z₂) :
    let α : Fin (r₁ * r₂) → (σ →₀ ℕ) := fun idx ↦
      (α₁ (finProdFinEquiv.symm idx).1).piecewise (α₂ (finProdFinEquiv.symm idx).2)
    let Z : Fin (r₁ * r₂) → Finset σ := fun idx ↦
      (Z₁ (finProdFinEquiv.symm idx).1).map (.subtype p) ∪
        (Z₂ (finProdFinEquiv.symm idx).2).map (.subtype (¬ p ·))
    IsExponentConePartition
      {γ : σ →₀ ℕ | γ.subtypeDomain p ∈ E₁ ∧ γ.subtypeDomain (¬ p ·) ∈ E₂} α Z ∧
      decompStanleyDepth Z = decompStanleyDepth Z₁ + decompStanleyDepth Z₂ := by
  intro α Z
  have hmem_iff : ∀ (i : Fin r₁) (j : Fin r₂) (γ : σ →₀ ℕ),
      MemExponentCone ((α₁ i).piecewise (α₂ j))
        ((Z₁ i).map (.subtype p) ∪ (Z₂ j).map (.subtype (¬ p ·))) γ ↔
        MemExponentCone (α₁ i) (Z₁ i) (γ.subtypeDomain p) ∧
        MemExponentCone (α₂ j) (Z₂ j) (γ.subtypeDomain (¬ p ·)) := by
    intro i j γ
    simp only [memExponentCone_iff, Finsupp.le_def, Finsupp.piecewise_apply,
      Finsupp.subtypeDomain_apply, Finset.mem_union, Finset.mem_map, Function.Embedding.coe_subtype,
      Subtype.exists]
    refine ⟨fun ⟨hle, hsupp⟩ ↦ ⟨⟨fun a ↦ ?_, fun a ha ↦ ?_⟩, ⟨fun b ↦ ?_, fun b hb ↦ ?_⟩⟩,
      fun ⟨⟨hle₁, hsupp₁⟩, ⟨hle₂, hsupp₂⟩⟩ ↦ ⟨fun k ↦ ?_, fun k hk ↦ ?_⟩⟩
    · simpa [a.2] using hle a.1
    · rcases hsupp a.1 (by simpa [a.2] using ha) with ⟨x, hx, hxmem, hxa⟩ | ⟨x, hx, _, hxa⟩
      · exact (show (⟨x, hx⟩ : Subtype p) = a from Subtype.ext hxa) ▸ hxmem
      · exact absurd (hxa ▸ a.2) hx
    · simpa [b.2] using hle b.1
    · rcases hsupp b.1 (by simpa [b.2] using hb) with ⟨x, hx, _, hxb⟩ | ⟨x, hx, hxmem, hxb⟩
      · exact absurd (hxb ▸ hx) b.2
      · exact (show (⟨x, hx⟩ : {c // ¬ p c}) = b from Subtype.ext hxb) ▸ hxmem
    · by_cases hk : p k
      · simp only [dite_eq_left hk]; exact hle₁ ⟨k, hk⟩
      · simp only [dite_eq_right hk]; exact hle₂ ⟨k, hk⟩
    · by_cases hk' : p k
      · simp only [dite_eq_left hk'] at hk
        exact Or.inl ⟨k, hk', hsupp₁ ⟨k, hk'⟩ hk, rfl⟩
      · simp only [dite_eq_right hk'] at hk
        exact Or.inr ⟨k, hk', hsupp₂ ⟨k, hk'⟩ hk, rfl⟩
  refine ⟨⟨fun idx γ hcone ↦ ?_, fun γ hγ ↦ ?_⟩, ?_⟩
  · have hm := (hmem_iff _ _ γ).mp hcone
    exact ⟨hP₁.1 _ _ hm.1, hP₂.1 _ _ hm.2⟩
  · obtain ⟨i, hi, hi_uniq⟩ := hP₁.2 _ hγ.1
    obtain ⟨j, hj, hj_uniq⟩ := hP₂.2 _ hγ.2
    refine ⟨finProdFinEquiv (i, j), ?_, fun idx hidx ↦ ?_⟩
    · simp only [α, Z, Equiv.symm_apply_apply]
      exact (hmem_iff i j γ).mpr ⟨hi, hj⟩
    · have hm := (hmem_iff _ _ γ).mp hidx
      have hfst : (finProdFinEquiv.symm idx).1 = i := hi_uniq _ hm.1
      have hsnd : (finProdFinEquiv.symm idx).2 = j := hj_uniq _ hm.2
      have hpair : finProdFinEquiv.symm idx = (i, j) := Prod.ext hfst hsnd
      exact (finProdFinEquiv.apply_symm_apply idx).symm.trans (congrArg finProdFinEquiv hpair)
  · have hcard : ∀ (i : Fin r₁) (j : Fin r₂),
        ((Z₁ i).map (.subtype p) ∪ (Z₂ j).map (.subtype (¬ p ·))).card =
          (Z₁ i).card + (Z₂ j).card := fun i j ↦ by
      rw [Finset.card_union_of_disjoint, Finset.card_map, Finset.card_map]
      rw [Finset.disjoint_left]
      rintro x hx1 hx2
      simp only [Finset.mem_map, Function.Embedding.coe_subtype, Subtype.exists] at hx1 hx2
      obtain ⟨a, ha, _, rfl⟩ := hx1
      obtain ⟨b, hb, _, hba⟩ := hx2
      exact hb (hba ▸ ha)
    by_cases hr₁ : r₁ = 0
    · subst hr₁
      simp [decompStanleyDepth_def]
    by_cases hr₂ : r₂ = 0
    · subst hr₂
      simp [decompStanleyDepth_def]
    have _ : Nonempty (Fin r₁) := ⟨⟨0, Nat.pos_of_ne_zero hr₁⟩⟩
    have _ : Nonempty (Fin r₂) := ⟨⟨0, Nat.pos_of_ne_zero hr₂⟩⟩
    obtain ⟨i₀, hi₀⟩ := Finite.exists_min (fun i : Fin r₁ ↦ ((Z₁ i).card : ℕ∞))
    obtain ⟨j₀, hj₀⟩ := Finite.exists_min (fun j : Fin r₂ ↦ ((Z₂ j).card : ℕ∞))
    have hd1 : decompStanleyDepth Z₁ = ((Z₁ i₀).card : ℕ∞) :=
      le_antisymm (iInf_le _ i₀) (le_iInf hi₀)
    have hd2 : decompStanleyDepth Z₂ = ((Z₂ j₀).card : ℕ∞) :=
      le_antisymm (iInf_le _ j₀) (le_iInf hj₀)
    rw [hd1, hd2, ← Nat.cast_add]
    refine le_antisymm ?_ (le_iInf fun idx ↦ ?_)
    · have hid := iInf_le (fun idx : Fin (r₁ * r₂) ↦ ((Z idx).card : ℕ∞))
        (finProdFinEquiv (i₀, j₀))
      dsimp only [Z] at hid
      simp only [Equiv.symm_apply_apply] at hid
      rw [hcard i₀ j₀, Nat.cast_add] at hid
      exact hid
    · dsimp only [Z]
      rw [hcard, Nat.cast_add]
      exact add_le_add (hi₀ (finProdFinEquiv.symm idx).1) (hj₀ (finProdFinEquiv.symm idx).2)

private lemma mem_colon_monomial_ge_bound_iff {K σ : Type*} [Field K] [Finite σ] {x₀ : σ}
    {I : Ideal (MvPolynomial σ K)}
    {M : ℕ} (hM : ∀ α ∈ minimalMonomialFinset I, α x₀ ≤ M)
    {p : σ → Prop} (hp_eq : p = (· ≠ x₀))
    {γ : σ →₀ ℕ} (hγM : M ≤ γ x₀) :
    monomial ((γ.subtypeDomain p).mapDomain (Subtype.val : Subtype p → σ) +
        Finsupp.single x₀ M) (1 : K) ∈ I ↔ monomial γ (1 : K) ∈ I := by
  classical
  subst hp_eq
  have hsplit : (γ.subtypeDomain (· ≠ x₀)).mapDomain (Subtype.val : {a // a ≠ x₀} → σ) +
      Finsupp.single x₀ (γ x₀) = γ := by
    ext y
    by_cases hy : y = x₀
    · rw [hy]
      have hnot : x₀ ∉ Set.range (Subtype.val : {a // a ≠ x₀} → σ) := by simp
      rw [Finsupp.add_apply, Finsupp.mapDomain_of_notMem_range _ x₀ hnot,
        Finsupp.single_eq_same, zero_add]
    · rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hy, add_zero]
      have hy' : y = (⟨y, hy⟩ : {a // a ≠ x₀}).1 := rfl
      conv_lhs => rw [hy', Finsupp.mapDomain_apply_of_injective Subtype.val_injective]
      rfl
  refine ⟨fun hcol ↦ monomial_one_mem_of_le (fun y ↦ ?_) hcol, fun hγI ↦ ?_⟩
  · conv_rhs => rw [← hsplit]
    rw [Finsupp.add_apply, Finsupp.add_apply]
    by_cases hy : y = x₀
    · rw [hy]; simp only [Finsupp.single_eq_same]; gcongr
    · rw [Finsupp.single_eq_of_ne hy, Finsupp.single_eq_of_ne hy]
  · obtain ⟨α, hα_min, hα_le⟩ := exists_minimalMonomialExponents_le
      (mem_monomialUpperSet_iff.mpr hγI)
    have hαM : α x₀ ≤ M := hM α (mem_minimalMonomialFinset_iff.mpr hα_min)
    refine monomial_one_mem_of_le (fun y ↦ ?_) hα_min.prop
    by_cases hy : y = x₀
    · rw [hy]
      have hnot : x₀ ∉ Set.range (Subtype.val : {a // a ≠ x₀} → σ) := by simp
      rw [Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.mapDomain_of_notMem_range _ x₀ hnot, zero_add]
      exact hαM
    · rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hy, add_zero]
      have hy' : y = (⟨y, hy⟩ : {a // a ≠ x₀}).1 := rfl
      conv_rhs => rw [hy', Finsupp.mapDomain_apply_of_injective Subtype.val_injective]
      exact hα_le y

private lemma exists_conePartition_subquotient_of_finite_aux :
    ∀ (n : ℕ) {K σ : Type*} [Field K] [Fintype σ], Fintype.card σ = n →
      ∀ (I J : Ideal (MvPolynomial σ K)), IsMonomialIdeal I → IsMonomialIdeal J →
        ∃ (r : ℕ) (α : Fin r → (σ →₀ ℕ)) (Z : Fin r → Finset σ),
          IsExponentConePartition
            {γ : σ →₀ ℕ | monomial γ (1 : K) ∈ J ∧ monomial γ (1 : K) ∉ I} α Z := by
  intro n
  induction n with
  | zero =>
    intro K σ _ _ hcard I J _ _
    have _ : IsEmpty σ := Fintype.card_eq_zero_iff.mp hcard
    by_cases h0 : (1 : MvPolynomial σ K) ∈ J ∧ (1 : MvPolynomial σ K) ∉ I
    · refine ⟨1, ![0], ![∅], fun _ γ _ ↦ ?_, fun γ _ ↦ ?_⟩
      · change monomial γ (1 : K) ∈ J ∧ monomial γ (1 : K) ∉ I
        rw [Subsingleton.elim γ 0, monomial_zero', C_1]
        exact h0
      · exact ⟨0, ⟨fun _ ↦ Nat.zero_le _, fun k _ ↦ False.elim (IsEmpty.false k)⟩,
          fun j _ ↦ Fin.eq_zero j⟩
    · refine ⟨0, Fin.elim0, Fin.elim0, fun i ↦ i.elim0, fun γ hγ ↦ ?_⟩
      exfalso; apply h0
      change monomial γ (1 : K) ∈ J ∧ monomial γ (1 : K) ∉ I at hγ
      rwa [Subsingleton.elim γ 0, monomial_zero', C_1] at hγ
  | succ n ih =>
    intro K σ _ _ hcard I J hI hJ
    classical
    obtain ⟨x₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card σ)
    let p : σ → Prop := (· ≠ x₀)
    let _ : Fintype (Subtype p) := inferInstance
    have hcard_p : Fintype.card (Subtype p) = n := by
      have hcompl := Fintype.card_subtype_compl (fun x : σ ↦ x = x₀)
      have hsing : Fintype.card {x : σ // x = x₀} = 1 := Fintype.card_unique
      change Fintype.card {x : σ // ¬ x = x₀} = n
      omega
    let MJ : ℕ := (minimalMonomialFinset J).sup fun α ↦ α x₀
    let MI : ℕ := (minimalMonomialFinset I).sup fun α ↦ α x₀
    let M : ℕ := max MJ MI
    let slice : Ideal (MvPolynomial σ K) → ℕ → Ideal (MvPolynomial (Subtype p) K) := fun L k ↦
      Ideal.comap (rename (Subtype.val : Subtype p → σ)).toRingHom
        (L.colon ({monomial (Finsupp.single x₀ k) (1 : K)} : Set (MvPolynomial σ K)))
    have hslice_mon : ∀ {L : Ideal (MvPolynomial σ K)}, IsMonomialIdeal L →
        ∀ k : ℕ, IsMonomialIdeal (slice L k) := fun hL k ↦
      isMonomialIdeal_comap_rename Subtype.val_injective
        (hL.isMonomialIdeal_colon_singleton_monomial (Finsupp.single x₀ k))
    let E_k : Fin (M + 1) → Set (σ →₀ ℕ) := fun k ↦
      {γ : σ →₀ ℕ | (monomial γ (1 : K) ∈ J ∧ monomial γ (1 : K) ∉ I) ∧
        if (k : ℕ) < M then γ x₀ = k else M ≤ γ x₀}
    have hdisj : Pairwise (Function.onFun Disjoint E_k) := fun i j hij ↦ by
      dsimp only [Function.onFun]
      rw [Set.disjoint_left]
      rintro γ ⟨_, hi⟩ ⟨_, hj⟩
      by_cases hiM : (i : ℕ) < M <;> by_cases hjM : (j : ℕ) < M
      · rw [ite_eq_left hiM] at hi; rw [ite_eq_left hjM] at hj
        exact hij (Fin.ext (hi.symm.trans hj))
      · rw [ite_eq_left hiM] at hi; rw [ite_eq_right hjM] at hj; omega
      · rw [ite_eq_right hiM] at hi; rw [ite_eq_left hjM] at hj; omega
      · rw [ite_eq_right hiM] at hi; rw [ite_eq_right hjM] at hj
        exact hij (Fin.ext (by omega))
    have hUnion : (⋃ k : Fin (M + 1), E_k k) =
        {γ : σ →₀ ℕ | monomial γ (1 : K) ∈ J ∧ monomial γ (1 : K) ∉ I} := by
      ext γ
      simp only [Set.mem_iUnion, E_k, Set.mem_ofPred_eq]
      refine ⟨fun ⟨k, hk, _⟩ ↦ hk, fun hγ ↦ ?_⟩
      by_cases hlt : γ x₀ < M
      · exact ⟨⟨γ x₀, by omega⟩, hγ, by simp [hlt]⟩
      · exact ⟨Fin.last M, hγ, by simp; omega⟩
    have hE_slice : ∀ k : Fin (M + 1), ∃ (r : ℕ) (α : Fin r → (σ →₀ ℕ)) (Z : Fin r → Finset σ),
        IsExponentConePartition (E_k k) α Z ∧ (0 : ℕ∞) ≤ decompStanleyDepth Z := by
      intro k
      obtain ⟨r₁, α₁, Z₁, hP₁⟩ := ih hcard_p (slice I k) (slice J k)
        (hslice_mon hI k) (hslice_mon hJ k)
      let x₀' : {a // ¬ p a} := ⟨x₀, not_not.mpr rfl⟩
      let E₂ : Set ({a // ¬ p a} →₀ ℕ) :=
        {δ : {a // ¬ p a} →₀ ℕ | if (k : ℕ) < M then δ x₀' = k else M ≤ δ x₀'}
      have hP₂ : ∃ (r₂ : ℕ) (α₂ : Fin r₂ → ({a // ¬ p a} →₀ ℕ))
          (Z₂ : Fin r₂ → Finset {a // ¬ p a}), IsExponentConePartition E₂ α₂ Z₂ := by
        by_cases hkM : (k : ℕ) < M
        · refine ⟨1, ![Finsupp.single x₀' k], ![∅], fun i δ hcone ↦ ?_, fun δ hδ ↦ ?_⟩
          · rw [Fin.eq_zero i] at hcone
            obtain ⟨hle, hsupp⟩ := memExponentCone_iff.mp hcone
            have heq : δ x₀' = k := by
              have h1 := hle x₀'
              simp only [Matrix.cons_val_zero, Finsupp.single_eq_same] at h1
              by_contra hne
              have hlt : (![Finsupp.single x₀' (k : ℕ)] 0) x₀' < δ x₀' := by
                simp only [Matrix.cons_val_zero, Finsupp.single_eq_same]; omega
              have hmem_z := hsupp x₀' hlt
              simp at hmem_z
            simpa [E₂, hkM] using heq
          · simp only [E₂, Set.mem_ofPred_eq, ite_eq_left hkM] at hδ
            refine ⟨0, memExponentCone_iff.mpr ⟨fun a ↦ ?_, fun a ha ↦ ?_⟩, fun j _ ↦ Fin.eq_zero j⟩
            · have ha0 : a = x₀' := Subtype.ext (not_ne_iff.mp a.2)
              subst ha0; simp [hδ]
            · have ha0 : a = x₀' := Subtype.ext (not_ne_iff.mp a.2)
              subst ha0; simp [hδ] at ha
        · refine ⟨1, ![Finsupp.single x₀' M], ![{x₀'}], fun i δ hcone ↦ ?_, fun δ hδ ↦ ?_⟩
          · rw [Fin.eq_zero i] at hcone
            obtain ⟨hle, _⟩ := memExponentCone_iff.mp hcone
            have h1 := hle x₀'
            simp only [Matrix.cons_val_zero, Finsupp.single_eq_same] at h1
            simpa [E₂, hkM] using h1
          · simp only [E₂, Set.mem_ofPred_eq, ite_eq_right hkM] at hδ
            refine ⟨0, memExponentCone_iff.mpr ⟨fun a ↦ ?_, fun a _ ↦ ?_⟩, fun j _ ↦ Fin.eq_zero j⟩
            · have ha0 : a = x₀' := Subtype.ext (not_ne_iff.mp a.2)
              subst ha0; simp [hδ]
            · have ha0 : a = x₀' := Subtype.ext (not_ne_iff.mp a.2)
              subst ha0; exact Finset.mem_singleton_self _
      obtain ⟨r₂, α₂, Z₂, hP₂⟩ := hP₂
      obtain ⟨hprod, _⟩ := hP₁.piecewise p hP₂
      have hE_eq : {γ : σ →₀ ℕ | γ.subtypeDomain p ∈
            {γ₁ | monomial γ₁ (1 : K) ∈ slice J k ∧ monomial γ₁ (1 : K) ∉ slice I k} ∧
          γ.subtypeDomain (¬ p ·) ∈ E₂} = E_k k := by
        ext γ
        simp only [Set.mem_ofPred_eq, E₂, E_k, x₀', Finsupp.subtypeDomain_apply, slice,
          Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_monomial,
          Submodule.mem_colon_singleton, smul_eq_mul, monomial_mul_monomial, mul_one]
        have hsplit : (γ.subtypeDomain p).mapDomain (Subtype.val : Subtype p → σ) +
            Finsupp.single x₀ (γ x₀) = γ := by
          ext y
          by_cases hy : y = x₀
          · rw [hy]
            have hnot : x₀ ∉ Set.range (Subtype.val : Subtype p → σ) := by simp [p]
            rw [Finsupp.add_apply, Finsupp.mapDomain_of_notMem_range _ x₀ hnot,
              Finsupp.single_eq_same, zero_add]
          · rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hy, add_zero]
            have hy' : y = (⟨y, hy⟩ : Subtype p).1 := rfl
            conv_lhs => rw [hy', Finsupp.mapDomain_apply_of_injective Subtype.val_injective]
            rfl
        by_cases hkM : (k : ℕ) < M
        · simp only [ite_eq_left hkM]
          refine ⟨fun ⟨⟨hJcol, hIcol⟩, heq⟩ ↦ ⟨⟨?_, ?_⟩, heq⟩,
            fun ⟨⟨hγJ, hγI⟩, heq⟩ ↦ ⟨⟨?_, ?_⟩, heq⟩⟩
          · rw [← heq, hsplit] at hJcol; exact hJcol
          · rw [← heq, hsplit] at hIcol; exact hIcol
          · rw [← heq, hsplit]; exact hγJ
          · rw [← heq, hsplit]; exact hγI
        · have hk_eq : (k : ℕ) = M := by omega
          have hMJ : ∀ α ∈ minimalMonomialFinset J, α x₀ ≤ M := fun α hα ↦
            (Finset.le_sup (f := fun β : σ →₀ ℕ ↦ β x₀) hα).trans (le_max_left MJ MI)
          have hMI : ∀ α ∈ minimalMonomialFinset I, α x₀ ≤ M := fun α hα ↦
            (Finset.le_sup (f := fun β : σ →₀ ℕ ↦ β x₀) hα).trans (le_max_right MJ MI)
          simp only [hk_eq, lt_self_iff_false, ↓reduceIte]
          refine ⟨fun ⟨⟨hJcol, hIcol⟩, hle⟩ ↦ ⟨⟨?_, ?_⟩, hle⟩,
            fun ⟨⟨hγJ, hγI⟩, hle⟩ ↦ ⟨⟨?_, ?_⟩, hle⟩⟩
          · exact (mem_colon_monomial_ge_bound_iff hMJ (p := p) rfl hle).mp hJcol
          · exact mt (mem_colon_monomial_ge_bound_iff hMI (p := p) rfl hle).mpr hIcol
          · exact (mem_colon_monomial_ge_bound_iff hMJ (p := p) rfl hle).mpr hγJ
          · exact mt (mem_colon_monomial_ge_bound_iff hMI (p := p) rfl hle).mp hγI
      rw [hE_eq] at hprod
      exact ⟨_, _, _, hprod, zero_le⟩
    obtain ⟨r, α, Z, hP, _⟩ :=
      exists_isExponentConePartition_biUnion_of_pairwiseDisjoint hdisj hE_slice
    rw [hUnion] at hP
    exact ⟨r, α, Z, hP⟩

/-- Every monomial ideal subquotient `J / (I ⊓ J)` over a field on finitely many variables admits
an exponent cone partition. -/
theorem exists_isExponentConePartition_subquotient {K σ : Type*} [Field K] [Finite σ]
    {I J : Ideal (MvPolynomial σ K)} (hI : IsMonomialIdeal I) (hJ : IsMonomialIdeal J) :
    ∃ (r : ℕ) (α : Fin r → (σ →₀ ℕ)) (Z : Fin r → Finset σ),
      IsExponentConePartition
        {γ : σ →₀ ℕ | monomial γ (1 : K) ∈ J ∧ monomial γ (1 : K) ∉ I} α Z := by
  have _ := Fintype.ofFinite σ
  exact exists_conePartition_subquotient_of_finite_aux (Fintype.card σ) rfl I J hI hJ

/-- Every monomial ideal over a field on finitely many variables admits an exponent cone
partition. -/
theorem exists_isExponentConePartition_ideal {K σ : Type*} [Field K] [Finite σ]
    {I : Ideal (MvPolynomial σ K)} (hI : IsMonomialIdeal I) :
    ∃ (r : ℕ) (α : Fin r → (σ →₀ ℕ)) (Z : Fin r → Finset σ),
      IsExponentConePartition {γ : σ →₀ ℕ | monomial γ (1 : K) ∈ I} α Z := by
  obtain ⟨r, α, Z, hP⟩ := exists_isExponentConePartition_subquotient isMonomialIdeal_bot hI
  have hset : {γ : σ →₀ ℕ | monomial γ (1 : K) ∈ I ∧ monomial γ (1 : K) ∉ (⊥ : Ideal _)} =
      {γ : σ →₀ ℕ | monomial γ (1 : K) ∈ I} := by
    ext γ; simp
  rw [hset] at hP
  exact ⟨r, α, Z, hP⟩

private lemma exists_optimal_conePartition_ideal {K σ : Type*} [Field K] [Finite σ]
    {I : Ideal (MvPolynomial σ K)} (hI : IsMonomialIdeal I) (hI_bot : I ≠ ⊥) :
    ∃ (r : ℕ) (α : Fin r → (σ →₀ ℕ)) (Z : Fin r → Finset σ),
      IsExponentConePartition {γ : σ →₀ ℕ | monomial γ (1 : K) ∈ I} α Z ∧
        decompStanleyDepth Z =
          stanleyDepth (submoduleMultigradedPiece (multigradedPiece K σ)
            (I : Submodule (MvPolynomial σ K) (MvPolynomial σ K))) := by
  classical
  have _ := Fintype.ofFinite σ
  let s := stanleyDepth (submoduleMultigradedPiece (multigradedPiece K σ)
    (I : Submodule (MvPolynomial σ K) (MvPolynomial σ K)))
  have hnt : Nontrivial ↥(I : Submodule (MvPolynomial σ K) (MvPolynomial σ K)) := by
    obtain ⟨f, hfI, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI_bot
    exact ⟨⟨⟨f, hfI⟩, 0, fun h ↦ hf0 (congrArg Subtype.val h)⟩⟩
  have hle_card : s ≤ (Fintype.card σ : ℕ∞) := stanleyDepth_le_card _
  cases hs : s with
  | top =>
    exfalso; rw [hs] at hle_card; exact absurd hle_card (by simp)
  | coe k =>
    by_cases hk0 : k = 0
    · obtain ⟨r, α, Z, hP⟩ := exists_isExponentConePartition_ideal hI
      have hle0 : decompStanleyDepth Z ≤ (0 : ℕ∞) := by
        simpa [s, hs, hk0] using hP.le_stanleyDepth_ideal hI
      refine ⟨r, α, Z, hP, ?_⟩
      change decompStanleyDepth Z = s
      rw [hs, hk0]
      exact le_antisymm hle0 zero_le
    · have hlt : ((k - 1 : ℕ) : ℕ∞) < s := by rw [hs, Nat.cast_lt]; omega
      rw [show s = stanleyDepth _ from rfl, stanleyDepth_ideal_eq_sSup_conePartition hI,
        lt_sSup_iff] at hlt
      obtain ⟨d, ⟨r, α, Z, hP, rfl⟩, hlt_d⟩ := hlt
      have hle_d : decompStanleyDepth Z ≤ s := hP.le_stanleyDepth_ideal hI
      refine ⟨r, α, Z, hP, le_antisymm hle_d ?_⟩
      change s ≤ decompStanleyDepth Z
      rw [hs]
      cases hd : decompStanleyDepth Z with
      | top => exact le_top
      | coe m =>
        rw [hd, Nat.cast_lt] at hlt_d
        exact Nat.cast_le.mpr (by omega)

private lemma stanleyDepth_le_add_of_partition_eq {K σ : Type*} [Field K] [Finite σ]
    (p : σ → Prop)
    {I₁ : Ideal (MvPolynomial (Subtype p) K)} {I₂ : Ideal (MvPolynomial {a // ¬ p a} K)}
    (hI₁ : IsMonomialIdeal I₁) (hI₂ : IsMonomialIdeal I₂)
    {I : Ideal (MvPolynomial σ K)} (hI : IsMonomialIdeal I)
    (hE : {γ : σ →₀ ℕ | monomial γ (1 : K) ∈ I} =
      {γ : σ →₀ ℕ | monomial (γ.subtypeDomain p) (1 : K) ∈ I₁ ∧
        monomial (γ.subtypeDomain (¬ p ·)) (1 : K) ∈ I₂}) :
    stanleyDepth (submoduleMultigradedPiece (multigradedPiece K (Subtype p))
        (I₁ : Submodule (MvPolynomial (Subtype p) K) (MvPolynomial (Subtype p) K))) +
      stanleyDepth (submoduleMultigradedPiece (multigradedPiece K {a // ¬ p a})
        (I₂ : Submodule (MvPolynomial {a // ¬ p a} K) (MvPolynomial {a // ¬ p a} K))) ≤
      stanleyDepth (submoduleMultigradedPiece (multigradedPiece K σ)
        (I : Submodule (MvPolynomial σ K) (MvPolynomial σ K))) := by
  classical
  by_cases h1 : I₁ = ⊥
  · subst h1
    have hE_emp : {γ : σ →₀ ℕ | monomial γ (1 : K) ∈ I} = ∅ := by
      rw [hE]; ext γ; simp
    have htop : stanleyDepth (submoduleMultigradedPiece (multigradedPiece K σ)
        (I : Submodule (MvPolynomial σ K) (MvPolynomial σ K))) = ⊤ := by
      rw [stanleyDepth_ideal_eq_sSup_conePartition hI]
      refine le_antisymm le_top (le_sSup ⟨0, Fin.elim0, Fin.elim0,
        ⟨fun i ↦ i.elim0, fun γ hγ ↦ False.elim (by rw [hE_emp] at hγ; exact hγ)⟩,
        (decompStanleyDepth_zero Fin.elim0).symm⟩)
    rw [htop]; exact le_top
  by_cases h2 : I₂ = ⊥
  · subst h2
    have hE_emp : {γ : σ →₀ ℕ | monomial γ (1 : K) ∈ I} = ∅ := by
      rw [hE]; ext γ; simp
    have htop : stanleyDepth (submoduleMultigradedPiece (multigradedPiece K σ)
        (I : Submodule (MvPolynomial σ K) (MvPolynomial σ K))) = ⊤ := by
      rw [stanleyDepth_ideal_eq_sSup_conePartition hI]
      refine le_antisymm le_top (le_sSup ⟨0, Fin.elim0, Fin.elim0,
        ⟨fun i ↦ i.elim0, fun γ hγ ↦ False.elim (by rw [hE_emp] at hγ; exact hγ)⟩,
        (decompStanleyDepth_zero Fin.elim0).symm⟩)
    rw [htop]; exact le_top
  obtain ⟨r₁, α₁, Z₁, hP₁, hd₁⟩ := exists_optimal_conePartition_ideal hI₁ h1
  obtain ⟨r₂, α₂, Z₂, hP₂, hd₂⟩ := exists_optimal_conePartition_ideal hI₂ h2
  obtain ⟨hP, hd⟩ := hP₁.piecewise p hP₂
  have hE_eq : {γ : σ →₀ ℕ | γ.subtypeDomain p ∈ {γ₁ : Subtype p →₀ ℕ | monomial γ₁ (1 : K) ∈ I₁} ∧
      γ.subtypeDomain (¬ p ·) ∈ {γ₂ : {a // ¬ p a} →₀ ℕ | monomial γ₂ (1 : K) ∈ I₂}} =
      {γ : σ →₀ ℕ | monomial γ (1 : K) ∈ I} := by
    rw [hE]; rfl
  have hP' : IsExponentConePartition {γ : σ →₀ ℕ | monomial γ (1 : K) ∈ I}
      (fun idx ↦ (α₁ (finProdFinEquiv.symm idx).1).piecewise (α₂ (finProdFinEquiv.symm idx).2))
      (fun idx ↦ (Z₁ (finProdFinEquiv.symm idx).1).map (.subtype p) ∪
        (Z₂ (finProdFinEquiv.symm idx).2).map (.subtype (¬ p ·))) :=
    hE_eq ▸ hP
  rw [← hd₁, ← hd₂, ← hd]
  exact hP'.le_stanleyDepth_ideal hI

/-- Disjoint-variable ideal intersection Stanley-depth lower bound: for `T : Set σ` and monomial
ideals `J₁ ⊆ MvPolynomial ↥T K` and `J₂ ⊆ MvPolynomial ↥Tᶜ K`,
`sdepth(J₁) + sdepth(J₂) ≤ sdepth(J₁ S ⊓ J₂ S)`. -/
theorem le_stanleyDepth_ideal_inf_disjoint {K σ : Type*} [Field K] [Finite σ] (T : Set σ)
    {J₁ : Ideal (MvPolynomial ↥T K)} {J₂ : Ideal (MvPolynomial ↥Tᶜ K)}
    (hJ₁ : IsMonomialIdeal J₁) (hJ₂ : IsMonomialIdeal J₂) :
    stanleyDepth (submoduleMultigradedPiece (multigradedPiece K ↥T)
        (J₁ : Submodule (MvPolynomial ↥T K) (MvPolynomial ↥T K))) +
      stanleyDepth (submoduleMultigradedPiece (multigradedPiece K ↥Tᶜ)
        (J₂ : Submodule (MvPolynomial ↥Tᶜ K) (MvPolynomial ↥Tᶜ K))) ≤
      stanleyDepth (submoduleMultigradedPiece (multigradedPiece K σ)
        (((Ideal.map (rename (Subtype.val : ↥T → σ)).toRingHom J₁ ⊓
          Ideal.map (rename (Subtype.val : ↥Tᶜ → σ)).toRingHom J₂ : Ideal (MvPolynomial σ K)) :
          Submodule (MvPolynomial σ K) (MvPolynomial σ K)))) := by
  classical
  let J₁ext := Ideal.map (rename (Subtype.val : ↥T → σ)).toRingHom J₁
  let J₂ext := Ideal.map (rename (Subtype.val : ↥Tᶜ → σ)).toRingHom J₂
  have hI : IsMonomialIdeal (J₁ext ⊓ J₂ext) :=
    (isMonomialIdeal_map_rename _ hJ₁).inf (isMonomialIdeal_map_rename _ hJ₂)
  refine stanleyDepth_le_add_of_partition_eq (· ∈ T) hJ₁ hJ₂ hI ?_
  ext γ
  simp only [Set.mem_ofPred_eq, Ideal.mem_inf]
  change (monomial γ (1 : K) ∈ J₁ext ∧ monomial γ (1 : K) ∈ J₂ext) ↔ _
  rw [monomial_one_mem_map_rename_subtype_iff (· ∈ T) hJ₁ γ,
    monomial_one_mem_map_rename_subtype_iff (· ∈ Tᶜ) hJ₂ γ]
  rfl

end DisjointUnionAndProduct

/-! ### 3. Variable extension for Stanley depth of monomial ideals, quotients, and subquotients -/

section VariableExtension

private lemma isExponentConePartition_restrict_subtype {σ : Type*} [Finite σ] (T : Set σ)
    (E₁ : Set (↥T →₀ ℕ)) (hE₁ : E₁.Nonempty)
    {r : ℕ} {α : Fin r → (σ →₀ ℕ)} {Z : Fin r → Finset σ}
    (hP : IsExponentConePartition {γ : σ →₀ ℕ | γ.subtypeDomain (· ∈ T) ∈ E₁} α Z) :
    ∃ (r' : ℕ) (α' : Fin r' → (↥T →₀ ℕ)) (Z' : Fin r' → Finset ↥T),
      IsExponentConePartition E₁ α' Z' ∧
        decompStanleyDepth Z ≤ decompStanleyDepth Z' + (Nat.card ↥Tᶜ : ℕ∞) := by
  classical
  have _ := Fintype.ofFinite σ
  let β : ↥Tᶜ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun b ↦
    Finset.univ.sup fun i : Fin r ↦ α i b.1
  let Jfin : Finset (Fin r) := Finset.univ.filter fun i : Fin r ↦
    ∀ b : ↥Tᶜ, α i b.1 < β b → b.1 ∈ Z i
  let eJ : Fin Jfin.card ≃ ↥Jfin := (Fintype.equivFinOfCardEq (Fintype.card_coe Jfin)).symm
  let α' : Fin Jfin.card → (↥T →₀ ℕ) := fun j ↦ (α (eJ j).1).subtypeDomain (· ∈ T)
  let Z' : Fin Jfin.card → Finset ↥T := fun j ↦ (Z (eJ j).1).subtype (· ∈ T)
  have hsub_iff : ∀ (i : Fin r) (γ₁ : ↥T →₀ ℕ),
      MemExponentCone (α i) (Z i) (γ₁.piecewise β) ↔
        MemExponentCone ((α i).subtypeDomain (· ∈ T)) ((Z i).subtype (· ∈ T)) γ₁ ∧
          i ∈ Jfin := by
    intro i γ₁
    have hle_β : ∀ b : ↥Tᶜ, α i b.1 ≤ β b := fun b ↦ by
      change α i b.1 ≤ Finset.univ.sup fun j : Fin r ↦ α j b.1
      exact Finset.le_sup (f := fun j : Fin r ↦ α j b.1) (Finset.mem_univ i)
    simp only [memExponentCone_iff, Finsupp.le_def, Finsupp.piecewise_apply,
      Finsupp.subtypeDomain_apply, Finset.mem_subtype, Jfin, Finset.mem_filter,
      Finset.mem_univ, true_and]
    refine ⟨fun ⟨hle, hsupp⟩ ↦ ⟨⟨fun t ↦ by simpa [t.2] using hle t.1, fun t ht ↦ ?_⟩,
        fun b hb ↦ ?_⟩,
      fun ⟨⟨hle₁, hsupp₁⟩, hiJ⟩ ↦ ⟨fun x ↦ ?_, fun x hx ↦ ?_⟩⟩
    · exact hsupp t.1 (by simpa [t.2] using ht)
    · exact hsupp b.1 (by simpa [show ¬ b.1 ∈ T from b.2] using hb)
    · by_cases hx : x ∈ T
      · rw [dite_eq_left hx]; exact hle₁ ⟨x, hx⟩
      · rw [dite_eq_right hx]; exact hle_β ⟨x, hx⟩
    · by_cases hxT : x ∈ T
      · rw [dite_eq_left hxT] at hx; exact hsupp₁ ⟨x, hxT⟩ hx
      · rw [dite_eq_right hxT] at hx; exact hiJ ⟨x, hxT⟩ hx
  have hP' : IsExponentConePartition E₁ α' Z' := by
    refine ⟨fun j γ₁ hcone ↦ ?_, fun γ₁ hγ₁ ↦ ?_⟩
    · have hmem := (hsub_iff (eJ j).1 γ₁).mpr ⟨hcone, Finset.mem_coe.mp (eJ j).2⟩
      have hmem_ext := hP.1 (eJ j).1 (γ₁.piecewise β) hmem
      simpa using hmem_ext
    · obtain ⟨i, hi, hi_uniq⟩ := hP.2 (γ₁.piecewise β) (by simpa using hγ₁)
      obtain ⟨hi1, hi2⟩ := (hsub_iff i γ₁).mp hi
      let j₀ := eJ.symm ⟨i, hi2⟩
      have hj₀ : (eJ j₀).1 = i := congrArg Subtype.val (eJ.apply_symm_apply ⟨i, hi2⟩)
      refine ⟨j₀, by simpa [α', Z', hj₀] using hi1, fun j hj ↦ ?_⟩
      have hjm := (hsub_iff (eJ j).1 γ₁).mpr ⟨hj, (eJ j).2⟩
      exact eJ.injective (Subtype.ext ((hi_uniq (eJ j).1 hjm).trans hj₀.symm))
  obtain ⟨γ₀, hγ₀⟩ := hE₁
  obtain ⟨j₀, _, _⟩ := hP'.2 γ₀ hγ₀
  have _ : Nonempty (Fin Jfin.card) := ⟨j₀⟩
  obtain ⟨jm, hjm⟩ := Finite.exists_min (fun j : Fin Jfin.card ↦ ((Z' j).card : ℕ∞))
  have hd' : decompStanleyDepth Z' = ((Z' jm).card : ℕ∞) :=
    le_antisymm (iInf_le _ jm) (le_iInf hjm)
  have hcard_le : (Z (eJ jm).1).card ≤ (Z' jm).card + Nat.card ↥Tᶜ := by
    let S := Z (eJ jm).1
    change S.card ≤ (Z' jm).card + Nat.card ↥Tᶜ
    have hsplit := (S.card_filter_add_card_filter_not (fun x : σ ↦ x ∈ T)).symm
    have h1 : (S.filter (· ∈ T)).card = (Z' jm).card := (Finset.card_subtype (· ∈ T) S).symm
    have h2 : (S.filter (· ∉ T)).card ≤ Nat.card ↥Tᶜ := by
      rw [← Finset.card_subtype (fun x : σ ↦ x ∉ T) S, Nat.card_eq_fintype_card]
      exact Finset.card_le_univ _
    omega
  refine ⟨Jfin.card, α', Z', hP', ?_⟩
  rw [hd']
  refine (iInf_le (fun i : Fin r ↦ ((Z i).card : ℕ∞)) (eJ jm).1).trans ?_
  exact_mod_cast hcard_le

private lemma sSup_conePartition_lift_subtype_eq {σ : Type*} [Finite σ] (T : Set σ)
    (E₁ : Set (↥T →₀ ℕ)) (hE₁ : E₁.Nonempty)
    (hpart : ∃ (r₁ : ℕ) (α₁ : Fin r₁ → (↥T →₀ ℕ)) (Z₁ : Fin r₁ → Finset ↥T),
      IsExponentConePartition E₁ α₁ Z₁) :
    sSup {d : ℕ∞ | ∃ (r : ℕ) (α : Fin r → (σ →₀ ℕ)) (Z : Fin r → Finset σ),
        IsExponentConePartition {γ : σ →₀ ℕ | γ.subtypeDomain (· ∈ T) ∈ E₁} α Z ∧
          d = decompStanleyDepth Z} =
      sSup {d : ℕ∞ | ∃ (r : ℕ) (α : Fin r → (↥T →₀ ℕ)) (Z : Fin r → Finset ↥T),
        IsExponentConePartition E₁ α Z ∧ d = decompStanleyDepth Z} + (Nat.card ↥Tᶜ : ℕ∞) := by
  classical
  have _ := Fintype.ofFinite σ
  let S := sSup {d : ℕ∞ | ∃ (r : ℕ) (α : Fin r → (σ →₀ ℕ)) (Z : Fin r → Finset σ),
    IsExponentConePartition {γ : σ →₀ ℕ | γ.subtypeDomain (· ∈ T) ∈ E₁} α Z ∧
      d = decompStanleyDepth Z}
  let S₁ := sSup {d : ℕ∞ | ∃ (r : ℕ) (α : Fin r → (↥T →₀ ℕ)) (Z : Fin r → Finset ↥T),
    IsExponentConePartition E₁ α Z ∧ d = decompStanleyDepth Z}
  refine le_antisymm (sSup_le ?_) ?_
  · rintro _ ⟨r, α, Z, hP, rfl⟩
    obtain ⟨r', α', Z', hP', hle⟩ := isExponentConePartition_restrict_subtype T E₁ hE₁ hP
    have hmem : decompStanleyDepth Z' ∈
        {d : ℕ∞ | ∃ (r : ℕ) (α : Fin r → (↥T →₀ ℕ)) (Z : Fin r → Finset ↥T),
          IsExponentConePartition E₁ α Z ∧ d = decompStanleyDepth Z} :=
      ⟨r', α', Z', hP', rfl⟩
    exact hle.trans (add_le_add (le_sSup hmem) le_rfl)
  · obtain ⟨γ₀, hγ₀⟩ := hE₁
    have hP₂ : IsExponentConePartition (Set.univ : Set (↥Tᶜ →₀ ℕ))
        ![(0 : ↥Tᶜ →₀ ℕ)] ![Finset.univ] := by
      refine ⟨fun _ _ _ ↦ Set.mem_univ _, fun δ _ ↦ ⟨0, ?_, fun j _ ↦ Fin.eq_zero j⟩⟩
      exact memExponentCone_iff.mpr ⟨fun _ ↦ Nat.zero_le _, fun k _ ↦ Finset.mem_univ k⟩
    have hExt : ∀ (r₁ : ℕ) (α₁ : Fin r₁ → (↥T →₀ ℕ)) (Z₁ : Fin r₁ → Finset ↥T),
        IsExponentConePartition E₁ α₁ Z₁ →
          decompStanleyDepth Z₁ + (Nat.card ↥Tᶜ : ℕ∞) ≤ S := fun r₁ α₁ Z₁ hP₁ ↦ by
      obtain ⟨hprod, hdepth⟩ := hP₁.piecewise (· ∈ T) hP₂
      have hE_eq : {γ : σ →₀ ℕ | γ.subtypeDomain (· ∈ T) ∈ E₁ ∧
          γ.subtypeDomain (· ∉ T) ∈ (Set.univ : Set (↥Tᶜ →₀ ℕ))} =
          {γ : σ →₀ ℕ | γ.subtypeDomain (· ∈ T) ∈ E₁} := by
        ext γ; simp
      rw [hE_eq] at hprod
      have hcard_Z₂ : decompStanleyDepth (σ := ↥Tᶜ) ![Finset.univ] = (Nat.card ↥Tᶜ : ℕ∞) := by
        simp [Nat.card_eq_fintype_card]
      rw [hcard_Z₂] at hdepth
      exact hdepth ▸ le_sSup ⟨r₁ * 1, _, _, hprod, rfl⟩
    have hS₁_le : S₁ ≤ (Fintype.card ↥T : ℕ∞) := sSup_le fun d ⟨r₁, α₁, Z₁, hP₁, hd⟩ ↦ by
      subst hd
      obtain ⟨i₀, _, _⟩ := hP₁.2 γ₀ hγ₀
      exact (iInf_le _ i₀).trans (by exact_mod_cast Finset.card_le_univ (Z₁ i₀))
    change S₁ + (Nat.card ↥Tᶜ : ℕ∞) ≤ S
    cases hS₁_eq : S₁ with
    | top =>
      exfalso; rw [hS₁_eq] at hS₁_le; exact absurd hS₁_le (by simp)
    | coe k =>
      by_cases hk0 : k = 0
      · subst hk0
        obtain ⟨r₁, α₁, Z₁, hP₁⟩ := hpart
        have hd_le : (0 : ℕ∞) + (Nat.card ↥Tᶜ : ℕ∞) ≤ decompStanleyDepth Z₁ +
            (Nat.card ↥Tᶜ : ℕ∞) := add_le_add zero_le le_rfl
        exact hd_le.trans (hExt r₁ α₁ Z₁ hP₁)
      · have hlt : ((k - 1 : ℕ) : ℕ∞) < S₁ := by rw [hS₁_eq, Nat.cast_lt]; omega
        rw [show S₁ = sSup _ from rfl, lt_sSup_iff] at hlt
        obtain ⟨d, ⟨r₁, α₁, Z₁, hP₁, rfl⟩, hlt_d⟩ := hlt
        have hkd : (k : ℕ∞) ≤ decompStanleyDepth Z₁ := by
          cases hd : decompStanleyDepth Z₁ with
          | top => exact le_top
          | coe m => rw [hd, Nat.cast_lt] at hlt_d; rw [Nat.cast_le]; omega
        exact (add_le_add hkd le_rfl).trans (hExt r₁ α₁ Z₁ hP₁)

/-- Exact variable-extension identity for Stanley depth of a monomial subquotient
(`J S ⧸ (I S ⊓ J S)`): extending `I, J ⊆ MvPolynomial ↥T K` to `MvPolynomial σ K` increases
`stanleyDepth` by `Nat.card ↥Tᶜ`. -/
theorem stanleyDepth_monomialSubquotient_map_rename_subtype {K σ : Type*} [Field K] [Finite σ]
    (T : Set σ) {I J : Ideal (MvPolynomial ↥T K)} (hI : IsMonomialIdeal I)
    (hJ : IsMonomialIdeal J) :
    let Iext : Ideal (MvPolynomial σ K) := Ideal.map (rename (Subtype.val : ↥T → σ)).toRingHom I
    let Jext : Ideal (MvPolynomial σ K) := Ideal.map (rename (Subtype.val : ↥T → σ)).toRingHom J
    stanleyDepth (quotientMultigradedPiece
        (submoduleMultigradedPiece (multigradedPiece K σ)
          (Jext : Submodule (MvPolynomial σ K) (MvPolynomial σ K)))
        (Submodule.comap (Jext : Submodule (MvPolynomial σ K) (MvPolynomial σ K)).subtype
          (Iext : Submodule (MvPolynomial σ K) (MvPolynomial σ K)))) =
      stanleyDepth (quotientMultigradedPiece
        (submoduleMultigradedPiece (multigradedPiece K ↥T)
          (J : Submodule (MvPolynomial ↥T K) (MvPolynomial ↥T K)))
        (Submodule.comap (J : Submodule (MvPolynomial ↥T K) (MvPolynomial ↥T K)).subtype
          (I : Submodule (MvPolynomial ↥T K) (MvPolynomial ↥T K)))) +
        (Nat.card ↥Tᶜ : ℕ∞) := by
  classical
  intro Iext Jext
  let E₁ : Set (↥T →₀ ℕ) := {γ₁ : ↥T →₀ ℕ | monomial γ₁ (1 : K) ∈ J ∧ monomial γ₁ (1 : K) ∉ I}
  by_cases hE₁ : E₁.Nonempty
  · have hIext : IsMonomialIdeal Iext := isMonomialIdeal_map_rename _ hI
    have hJext : IsMonomialIdeal Jext := isMonomialIdeal_map_rename _ hJ
    rw [stanleyDepth_monomialSubquotient_eq_sSup_conePartition hIext hJext,
      stanleyDepth_monomialSubquotient_eq_sSup_conePartition hI hJ]
    have hset : {γ : σ →₀ ℕ | monomial γ (1 : K) ∈ Jext ∧ monomial γ (1 : K) ∉ Iext} =
        {γ : σ →₀ ℕ | γ.subtypeDomain (· ∈ T) ∈ E₁} := by
      ext γ
      simp only [Set.mem_ofPred_eq, E₁, Jext, Iext,
        monomial_one_mem_map_rename_subtype_iff (· ∈ T) hJ γ,
        monomial_one_mem_map_rename_subtype_iff (· ∈ T) hI γ]
    rw [hset]
    exact sSup_conePartition_lift_subtype_eq T E₁ hE₁
      (exists_isExponentConePartition_subquotient hI hJ)
  · rw [Set.not_nonempty_iff_eq_empty] at hE₁
    have hJI : J ≤ I := hJ.monomialUpperSet_subset_iff.mp fun γ₁ hγ₁ ↦ by
      by_contra hnot
      have hmem : γ₁ ∈ E₁ := ⟨hγ₁, hnot⟩
      rw [hE₁] at hmem; exact hmem
    have hJIext : Jext ≤ Iext := Ideal.map_mono hJI
    have hsub1 : Subsingleton (↥(J : Submodule (MvPolynomial ↥T K) (MvPolynomial ↥T K)) ⧸
        Submodule.comap (J : Submodule (MvPolynomial ↥T K) (MvPolynomial ↥T K)).subtype
          (I : Submodule (MvPolynomial ↥T K) (MvPolynomial ↥T K))) := by
      refine Submodule.Quotient.subsingleton_iff.mpr (eq_top_iff.mpr fun ⟨x, hx⟩ _ ↦ ?_)
      exact Submodule.mem_comap.mpr (hJI hx)
    have hsub2 : Subsingleton (↥(Jext : Submodule (MvPolynomial σ K) (MvPolynomial σ K)) ⧸
        Submodule.comap (Jext : Submodule (MvPolynomial σ K) (MvPolynomial σ K)).subtype
          (Iext : Submodule (MvPolynomial σ K) (MvPolynomial σ K))) := by
      refine Submodule.Quotient.subsingleton_iff.mpr (eq_top_iff.mpr fun ⟨x, hx⟩ _ ↦ ?_)
      exact Submodule.mem_comap.mpr (hJIext hx)
    rw [stanleyDepth_of_subsingleton, stanleyDepth_of_subsingleton]
    simp

/-- Exact variable-extension identity for Stanley depth of a monomial ideal (`[HVZ]` Lemma 3.6):
extending `I ⊆ MvPolynomial ↥T K` to `MvPolynomial σ K` increases `stanleyDepth` by
`Nat.card ↥Tᶜ`. -/
theorem stanleyDepth_ideal_map_rename_subtype {K σ : Type*} [Field K] [Finite σ] (T : Set σ)
    {I : Ideal (MvPolynomial ↥T K)} (hI : IsMonomialIdeal I) :
    stanleyDepth (submoduleMultigradedPiece (multigradedPiece K σ)
        (Ideal.map (rename (Subtype.val : ↥T → σ)).toRingHom I : Submodule (MvPolynomial σ K)
          (MvPolynomial σ K))) =
      stanleyDepth (submoduleMultigradedPiece (multigradedPiece K ↥T)
        (I : Submodule (MvPolynomial ↥T K) (MvPolynomial ↥T K))) +
        (Nat.card ↥Tᶜ : ℕ∞) := by
  classical
  let Iext := Ideal.map (rename (Subtype.val : ↥T → σ)).toRingHom I
  have hIext : IsMonomialIdeal Iext := isMonomialIdeal_map_rename _ hI
  by_cases hIbot : I = ⊥
  · subst hIbot
    have hbot : Iext = ⊥ := by simp [Iext]
    have _ : Subsingleton ↥((⊥ : Ideal (MvPolynomial ↥T K)) :
        Submodule (MvPolynomial ↥T K) (MvPolynomial ↥T K)) := inferInstance
    have _ : Subsingleton ↥(Iext : Submodule (MvPolynomial σ K) (MvPolynomial σ K)) := by
      rw [hbot]; exact inferInstance
    change stanleyDepth (submoduleMultigradedPiece (multigradedPiece K σ)
      (Iext : Submodule (MvPolynomial σ K) (MvPolynomial σ K))) = _
    rw [stanleyDepth_of_subsingleton, stanleyDepth_of_subsingleton]
    simp
  · obtain ⟨f, hfI, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hIbot
    obtain ⟨γ₀, hγ₀⟩ := MvPolynomial.support_nonempty.mpr hf0
    have hE₁ : {γ₁ : ↥T →₀ ℕ | monomial γ₁ (1 : K) ∈ I}.Nonempty :=
      ⟨γ₀, hI.mem_iff.mp hfI γ₀ hγ₀⟩
    rw [stanleyDepth_ideal_eq_sSup_conePartition hIext, stanleyDepth_ideal_eq_sSup_conePartition hI]
    have hset : {γ : σ →₀ ℕ | monomial γ (1 : K) ∈ Iext} =
        {γ : σ →₀ ℕ | γ.subtypeDomain (· ∈ T) ∈ {γ₁ : ↥T →₀ ℕ | monomial γ₁ (1 : K) ∈ I}} := by
      ext γ
      simp only [Set.mem_ofPred_eq, Iext, monomial_one_mem_map_rename_subtype_iff (· ∈ T) hI γ]
    rw [hset]
    exact sSup_conePartition_lift_subtype_eq T _ hE₁ (exists_isExponentConePartition_ideal hI)

/-- Exact variable-extension identity for Stanley depth of a monomial quotient (`[HVZ]` Lemma 3.6):
extending `I ⊆ MvPolynomial ↥T K` to `MvPolynomial σ K` increases `stanleyDepth` of the quotient
ring by `Nat.card ↥Tᶜ`. -/
theorem stanleyDepth_quotient_map_rename_subtype {K σ : Type*} [Field K] [Finite σ] (T : Set σ)
    {I : Ideal (MvPolynomial ↥T K)} (hI : IsMonomialIdeal I) :
    stanleyDepth (quotientMultigradedPiece (multigradedPiece K σ)
        (Ideal.map (rename (Subtype.val : ↥T → σ)).toRingHom I : Submodule (MvPolynomial σ K)
          (MvPolynomial σ K))) =
      stanleyDepth (quotientMultigradedPiece (multigradedPiece K ↥T)
        (I : Submodule (MvPolynomial ↥T K) (MvPolynomial ↥T K))) +
        (Nat.card ↥Tᶜ : ℕ∞) := by
  classical
  let Iext := Ideal.map (rename (Subtype.val : ↥T → σ)).toRingHom I
  have hIext : IsMonomialIdeal Iext := isMonomialIdeal_map_rename _ hI
  by_cases hItop : I = ⊤
  · subst hItop
    have htop : Iext = ⊤ := Ideal.map_top _
    have _ : Subsingleton (MvPolynomial ↥T K ⧸ (⊤ : Ideal (MvPolynomial ↥T K))) :=
      Submodule.Quotient.subsingleton_iff.mpr rfl
    have _ : Subsingleton (MvPolynomial σ K ⧸ Iext) :=
      Submodule.Quotient.subsingleton_iff.mpr htop
    change stanleyDepth (quotientMultigradedPiece (multigradedPiece K σ)
      (Iext : Submodule (MvPolynomial σ K) (MvPolynomial σ K))) = _
    rw [stanleyDepth_of_subsingleton, stanleyDepth_of_subsingleton]
    simp
  · have hE₁ : {γ₁ : ↥T →₀ ℕ | monomial γ₁ (1 : K) ∉ I}.Nonempty := by
      refine ⟨0, fun h0 ↦ hItop ((Ideal.eq_top_iff_one I).mpr ?_)⟩
      rw [monomial_zero', C_1] at h0
      exact h0
    have hpart₁ : ∃ (r₁ : ℕ) (α₁ : Fin r₁ → (↥T →₀ ℕ)) (Z₁ : Fin r₁ → Finset ↥T),
        IsExponentConePartition {γ₁ : ↥T →₀ ℕ | monomial γ₁ (1 : K) ∉ I} α₁ Z₁ := by
      obtain ⟨r₁, α₁, Z₁, hP⟩ := exists_isExponentConePartition_subquotient hI isMonomialIdeal_top
      have hset : {γ₁ : ↥T →₀ ℕ | monomial γ₁ (1 : K) ∈ (⊤ : Ideal _) ∧ monomial γ₁ (1 : K) ∉ I} =
          {γ₁ : ↥T →₀ ℕ | monomial γ₁ (1 : K) ∉ I} := by
        ext γ₁; simp
      exact ⟨r₁, α₁, Z₁, hset ▸ hP⟩
    rw [stanleyDepth_quotient_eq_sSup_conePartition hIext,
      stanleyDepth_quotient_eq_sSup_conePartition hI]
    have hset : {γ : σ →₀ ℕ | monomial γ (1 : K) ∉ Iext} =
        {γ : σ →₀ ℕ | γ.subtypeDomain (· ∈ T) ∈ {γ₁ : ↥T →₀ ℕ | monomial γ₁ (1 : K) ∉ I}} := by
      ext γ
      simp only [Set.mem_ofPred_eq, Iext, monomial_one_mem_map_rename_subtype_iff (· ∈ T) hI γ]
    rw [hset]
    exact sSup_conePartition_lift_subtype_eq T _ hE₁ hpart₁

end VariableExtension

end MvPolynomial
