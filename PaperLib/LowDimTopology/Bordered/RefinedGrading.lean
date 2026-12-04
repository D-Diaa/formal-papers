module

public import TauCeti.LowDimTopology.Bordered.StrandsAlgebra.Occupancy
public import TauCeti.LowDimTopology.Bordered.StrandsAlgebra.RefinedGrading
public import TauCeti.LowDimTopology.Bordered.StrandsAlgebra.StrandCount

/-!
# Occupancy Summands and Refined Gradings of Matched Strands Algebras

This module bridges the unital occupancy summand algebras
`TauCeti.StrandsAlgebra.strandSummand` and `TauCeti.StrandsAlgebra.matchedSummand`, the submodule
strand-count filtration `TauCeti.StrandsAlgebra.strandCountPart` and its zero- and one-strand
bases, and the refined grading `TauCeti.MatchedGradingRefinement` valued in Lipshitz, Ozsváth and
Thurston's group $G(\mathcal{Z})$.

## Main declarations

* `TauCeti.StrandsAlgebra.strandSummand_toSubmodule_eq_strandCountPart`,
  `TauCeti.StrandsAlgebra.matchedSummand_toSubmodule_eq`: identification of the unital occupancy
  summands with the strand-count submodules.
* `TauCeti.StrandsAlgebra.matchedSummandOneStrandBasis`,
  `TauCeti.StrandsAlgebra.finrank_matchedSummand_one`: explicit pair-and-chord basis and rank of
  the unital one-strand matched summand `matchedSummand R M 1`.
* `TauCeti.StrandsAlgebra.matchedSummandZeroAlgEquiv`,
  `TauCeti.StrandsAlgebra.matchedSummandZeroBasis`,
  `TauCeti.StrandsAlgebra.finrank_matchedSummand_zero`: algebra isomorphism
  `matchedSummand R M 0 ≃ₐ[R] R` and singleton basis of the zero-strand matched summand.
* `TauCeti.StrandsAlgebra.matchedSummandDifferential_eq_zero_of_le_one`,
  `TauCeti.StrandsAlgebra.matchedSummand_eq_bot_of_card_image_lt`: vanishing of the restricted
  differential for `k ≤ 1` strands and vanishing of `matchedSummand R M k` above the number of
  matched pairs.
* `TauCeti.StrandGradingGroup.matchedGradingGroup`,
  `TauCeti.StrandGradingGroup.matchedLambda`,
  `TauCeti.StrandGradingGroup.matchedLambda_mem_center`: the refined grading group
  `gPrime ⊓ matchedSubgroup M` and its distinguished central Maslov element.
* `TauCeti.MatchedGradingRefinement.matchedSummandGradedPart`,
  `TauCeti.MatchedGradingRefinement.mul_mem_matchedSummandGradedPart`,
  `TauCeti.MatchedGradingRefinement.one_mem_matchedSummandGradedPart`,
  `TauCeti.MatchedGradingRefinement.matchedSummandDifferential_mem_matchedSummandGradedPart`,
  `TauCeti.MatchedGradingRefinement.iSup_matchedSummandGradedPart`,
  `TauCeti.MatchedGradingRefinement.iSupIndep_matchedSummandGradedPart`,
  `TauCeti.MatchedGradingRefinement.isInternal_matchedSummandGradedPart`: internal direct-sum
  grading of `matchedSummand R M #s₀` over `matchedGradingGroup M` with degree-`λ⁻¹` differential.
-/

public section

noncomputable section

open Finset

namespace TauCeti

namespace StrandsAlgebra

open StrandDiagram

/-! ### Occupancy summand structure, vanishing bounds, and zero/one-strand bases -/

section OccupancyStructure

variable (R α : Type*) [CommSemiring R] [LinearOrder α] [Fintype α]

/-- The underlying `R`-submodule of the `k`-strand non-unital subalgebra `strandSummand R α k`
coincides with `strandCountPart R k`. -/
@[simp, grind =]
theorem strandSummand_toSubmodule_eq_strandCountPart (k : ℕ) :
    (strandSummand R α k).toSubmodule = strandCountPart R k := by
  ext x
  simp only [NonUnitalSubalgebra.mem_toSubmodule, mem_strandSummand, mem_strandCountPart,
    Finsupp.mem_support_iff]

variable {α} {β : Type*} (M : α → β)

/-- The underlying `R`-submodule of `matchedSummand R M k` is the intersection of the matched
subalgebra with `strandCountPart R k`. -/
@[simp, grind =]
theorem matchedSummand_toSubmodule_eq (k : ℕ) :
    (matchedSummand R M k).toSubmodule =
      (matchedSubalgebra R M).toSubmodule ⊓ strandCountPart R k := by
  ext x
  rw [Submodule.mem_inf, NonUnitalSubalgebra.mem_toSubmodule,
    NonUnitalSubalgebra.mem_toSubmodule, mem_matchedSummand,
    ← strandSummand_toSubmodule_eq_strandCountPart, NonUnitalSubalgebra.mem_toSubmodule]

/-- The restricted differential on `matchedSummand R M k` vanishes whenever `k ≤ 1`, since a
diagram with at most one strand has no crossings. -/
@[simp]
theorem matchedSummandDifferential_eq_zero_of_le_one {k : ℕ} (hk : k ≤ 1) :
    matchedSummandDifferential R M k = 0 := by
  ext x : 1
  apply Subtype.ext
  rw [coe_matchedSummandDifferential, LinearMap.zero_apply, ZeroMemClass.coe_zero]
  have hx : (x : StrandsAlgebra R α) ∈ strandCountPart R k := by
    rw [← strandSummand_toSubmodule_eq_strandCountPart]
    exact (mem_matchedSummand.1 x.2).2
  exact differential_eq_zero_of_mem_strandCountPart hk hx

/-- The restricted differential on the zero-strand matched summand vanishes. -/
theorem matchedSummandDifferential_zero_strands :
    matchedSummandDifferential R M 0 = 0 :=
  matchedSummandDifferential_eq_zero_of_le_one R M (Nat.zero_le 1)

/-- The restricted differential on the one-strand matched summand vanishes. -/
theorem matchedSummandDifferential_one_strand :
    matchedSummandDifferential R M 1 = 0 :=
  matchedSummandDifferential_eq_zero_of_le_one R M le_rfl

section UpperBound

variable [DecidableEq β]

private lemma eq_zero_of_mem_matchedSummand_of_card_image_lt {k : ℕ} (hk : #(univ.image M) < k)
    {x : StrandsAlgebra R α} (hx : x ∈ matchedSummand R M k) : x = 0 := by
  obtain ⟨hxM, hxk⟩ := mem_matchedSummand.1 hx
  refine (basis R α).repr.injective (Finsupp.ext fun φ ↦ ?_)
  rw [map_zero, Finsupp.coe_zero, Pi.zero_apply]
  by_contra hφ
  have hinj : Set.InjOn M (φ.source : Set α) := ((mem_matchedSubalgebra.1 hxM).1 φ hφ).1
  have hcard : #φ.source = k := mem_strandSummand.1 hxk φ hφ
  have hle : #(φ.source.image M) ≤ #(univ.image M) :=
    card_le_card (image_subset_image (subset_univ φ.source))
  rw [card_image_of_injOn hinj, hcard] at hle
  exact hk.not_ge hle

/-- Every diagram in `matchedSubalgebra R M` has `M` injective on its source, so `matchedSummand`
vanishes in strand count strictly exceeding the number of matched pairs in the image of `M`. -/
theorem matchedSummand_eq_bot_of_card_image_lt {k : ℕ} (hk : #(univ.image M) < k) :
    matchedSummand R M k = ⊥ :=
  eq_bot_iff.2 fun _ hx ↦
    eq_zero_of_mem_matchedSummand_of_card_image_lt R M hk hx ▸ zero_mem ⊥

/-- When `k` exceeds the number of matched pairs in the image of `M`, the `k`-strand matched
summand is a subsingleton. -/
theorem subsingleton_matchedSummand_of_card_image_lt {k : ℕ} (hk : #(univ.image M) < k) :
    Subsingleton (matchedSummand R M k) :=
  ⟨fun x y ↦ Subtype.ext <|
    (eq_zero_of_mem_matchedSummand_of_card_image_lt R M hk x.2).trans
      (eq_zero_of_mem_matchedSummand_of_card_image_lt R M hk y.2).symm⟩

end UpperBound

section OneStrandBasis

variable [DecidableEq β]

/-- The basis of the unital one-strand matched summand `matchedSummand R M 1`, indexed by the
matched pairs in `Set.range M` together with the upward chords `i < j` in `α`. -/
def matchedSummandOneStrandBasis :
    Module.Basis (Set.range M ⊕ {p : α × α // p.1 < p.2}) R (matchedSummand R M 1) :=
  (oneStrandBasis R M).map (LinearEquiv.ofEq _ _ (matchedSummand_toSubmodule_eq R M 1).symm)

/-- Definitional equation for `matchedSummandOneStrandBasis` via `oneStrandBasis` and the
submodule equality `matchedSummand_toSubmodule_eq`. -/
theorem matchedSummandOneStrandBasis_def :
    matchedSummandOneStrandBasis R M =
      (oneStrandBasis R M).map
        (LinearEquiv.ofEq _ _ (matchedSummand_toSubmodule_eq R M 1).symm) := by rfl

/-- Coercing a basis element of `matchedSummandOneStrandBasis R M` to `StrandsAlgebra R α`
recovers the corresponding element of `oneStrandFamily R M`. -/
@[simp, grind =]
theorem coe_matchedSummandOneStrandBasis (i : Set.range M ⊕ {p : α × α // p.1 < p.2}) :
    ((matchedSummandOneStrandBasis R M i : matchedSummand R M 1) : StrandsAlgebra R α) =
      oneStrandFamily R M i := by
  simp [matchedSummandOneStrandBasis_def]

/-- The rank of the unital one-strand matched summand `matchedSummand R M 1` is the number of
matched pairs in the range of `M` plus the number of chords `i < j` of `α`. -/
theorem finrank_matchedSummand_one [StrongRankCondition R] :
    Module.finrank R (matchedSummand R M 1) =
      Fintype.card (Set.range M) + Fintype.card {p : α × α // p.1 < p.2} := by
  rw [Module.finrank_eq_card_basis (matchedSummandOneStrandBasis R M), Fintype.card_sum]

end OneStrandBasis

section ZeroStrand

variable {R M}

private lemma eq_idOn_empty_of_card_source_eq_zero {φ : StrandDiagram α} (h : #φ.source = 0) :
    φ = idOn ∅ := by
  have hs : φ.source = ∅ := card_eq_zero.1 h
  ext i
  rw [idOn_apply, apply_eq_none_of_notMem_source (by simp [hs])]
  simp

variable [DecidableEq β] (R M)

/-- The empty-set matched idempotent `matchedIdem R M ∅` is the basis element of the empty
diagram `idOn ∅`. -/
@[simp]
theorem matchedIdem_empty :
    matchedIdem R M (∅ : Finset β) = (of (idOn ∅) : StrandsAlgebra R α) := by
  have hfilter : ({S : Finset α | S.image M = ∅ ∧ #S = #(∅ : Finset β)} : Finset (Finset α)) =
      {∅} := by
    ext S
    simp
  rw [matchedIdem_def, hfilter, sum_singleton, idem_def]

/-- The unit of the zero-strand matched summand is the empty-set idempotent `matchedIdem R M ∅`. -/
@[simp]
theorem matchedSummandOne_zero :
    matchedSummandOne R M 0 = matchedIdem R M ∅ := by
  have hfilter :
      ({s ∈ (univ.image M).powerset | #s = 0} : Finset (Finset β)) = {∅} := by
    ext s
    simp +contextual [card_eq_zero]
  rw [matchedSummandOne_def, hfilter, sum_singleton]

private lemma coe_eq_repr_idOn_empty_smul (x : matchedSummand R M 0) :
    (x : StrandsAlgebra R α) =
      (basis R α).repr (x : StrandsAlgebra R α) (idOn ∅) • matchedSummandOne R M 0 := by
  refine (basis R α).repr.injective (Finsupp.ext fun φ ↦ ?_)
  rw [matchedSummandOne_zero, matchedIdem_empty, map_smul, basis_repr_of, Finsupp.smul_apply,
    smul_eq_mul, Finsupp.single_apply]
  by_cases hφ : φ = idOn ∅
  · subst hφ
    simp
  · rw [ite_eq_right (Ne.symm hφ), mul_zero]
    by_contra hne
    exact hφ (eq_idOn_empty_of_card_source_eq_zero
      (mem_strandSummand.1 (mem_matchedSummand.1 x.2).2 φ hne))

private lemma eq_repr_idOn_empty_smul_one (x : matchedSummand R M 0) :
    x = (basis R α).repr (x : StrandsAlgebra R α) (idOn ∅) • (1 : matchedSummand R M 0) :=
  Subtype.ext (coe_eq_repr_idOn_empty_smul R M x)

private lemma repr_algebraMap_matchedSummand_zero (r : R) :
    (basis R α).repr ((algebraMap R (matchedSummand R M 0) r : matchedSummand R M 0) :
      StrandsAlgebra R α) (idOn ∅) = r := by
  rw [Algebra.algebraMap_eq_smul_one]
  change (basis R α).repr (r • matchedSummandOne R M 0) (idOn ∅) = r
  rw [matchedSummandOne_zero, matchedIdem_empty, map_smul, basis_repr_of, Finsupp.smul_apply,
    Finsupp.single_eq_same, smul_eq_mul, mul_one]

/-- The zero-strand matched summand `matchedSummand R M 0` is canonically isomorphic as a unital
`R`-algebra to `R`, via the coefficient of the empty strand diagram `idOn ∅`. -/
def matchedSummandZeroAlgEquiv : matchedSummand R M 0 ≃ₐ[R] R :=
  AlgEquiv.ofAlgHom
    { toFun x := (basis R α).repr (x : StrandsAlgebra R α) (idOn ∅)
      map_one' := by simp
      map_mul' x y := by
        conv_lhs => rw [eq_repr_idOn_empty_smul_one R M x, eq_repr_idOn_empty_smul_one R M y]
        rw [smul_mul_smul_comm, one_mul, ← Algebra.algebraMap_eq_smul_one,
          repr_algebraMap_matchedSummand_zero]
      map_zero' := by simp
      map_add' x y := by simp
      commutes' r := repr_algebraMap_matchedSummand_zero R M r }
    (Algebra.ofId R (matchedSummand R M 0))
    (AlgHom.ext fun r ↦ repr_algebraMap_matchedSummand_zero R M r)
    (AlgHom.ext fun x ↦ by
      simpa [Algebra.algebraMap_eq_smul_one] using (eq_repr_idOn_empty_smul_one R M x).symm)

/-- Underlying function of `matchedSummandZeroAlgEquiv R M`, extracting the `idOn ∅`-coefficient. -/
theorem matchedSummandZeroAlgEquiv_def :
    (matchedSummandZeroAlgEquiv R M : matchedSummand R M 0 → R) =
      fun x : matchedSummand R M 0 ↦ (basis R α).repr (x : StrandsAlgebra R α) (idOn ∅) := by rfl

/-- Applying `matchedSummandZeroAlgEquiv R M` extracts the coefficient of `idOn ∅`. -/
@[simp, grind =]
theorem matchedSummandZeroAlgEquiv_apply (x : matchedSummand R M 0) :
    matchedSummandZeroAlgEquiv R M x = (basis R α).repr (x : StrandsAlgebra R α) (idOn ∅) := by rfl

/-- The inverse of `matchedSummandZeroAlgEquiv R M` sends `r : R` to
`algebraMap R (matchedSummand R M 0) r`. -/
@[simp, grind =]
theorem matchedSummandZeroAlgEquiv_symm_apply (r : R) :
    (matchedSummandZeroAlgEquiv R M).symm r = algebraMap R (matchedSummand R M 0) r := by rfl

/-- Singleton `R`-basis of the zero-strand matched summand `matchedSummand R M 0`, sending the
unique index to the unit `1`. -/
def matchedSummandZeroBasis : Module.Basis Unit R (matchedSummand R M 0) :=
  (Module.Basis.singleton Unit R).map (matchedSummandZeroAlgEquiv R M).symm.toLinearEquiv

/-- Definitional equation for `matchedSummandZeroBasis` via `Module.Basis.singleton` and
`(matchedSummandZeroAlgEquiv R M).symm`. -/
theorem matchedSummandZeroBasis_def :
    matchedSummandZeroBasis R M =
      (Module.Basis.singleton Unit R).map (matchedSummandZeroAlgEquiv R M).symm.toLinearEquiv := by
  rfl

/-- Evaluating the singleton basis `matchedSummandZeroBasis R M` at `u : Unit` yields `1`. -/
@[simp, grind =]
theorem matchedSummandZeroBasis_apply (u : Unit) :
    matchedSummandZeroBasis R M u = 1 := by
  simp [matchedSummandZeroBasis_def]

end ZeroStrand

/-- The zero-strand matched summand `matchedSummand R M 0` is free of rank `1`. -/
theorem finrank_matchedSummand_zero [StrongRankCondition R] :
    Module.finrank R (matchedSummand R M 0) = 1 := by
  classical
  rw [Module.finrank_eq_card_basis (matchedSummandZeroBasis R M), Fintype.card_unit]

end OccupancyStructure

end StrandsAlgebra

/-! ### Refined grading group and internal direct-sum decomposition of `matchedSummand` -/

namespace StrandGradingGroup

variable {α β : Type*} [LinearOrder α] [Fintype α] [DecidableEq β]

/-- The refined grading subgroup $G(M) = G' \cap \mathrm{matchedSubgroup}(M)$ of Lipshitz,
Ozsváth and Thurston, consisting of elements in `gPrime` whose boundary cancels along every fibre
of `M`. -/
def matchedGradingGroup (M : α → β) : Subgroup (StrandGradingGroup α) :=
  gPrime ⊓ matchedSubgroup M

/-- Definitional equation for `matchedGradingGroup M` as `gPrime ⊓ matchedSubgroup M`. -/
theorem matchedGradingGroup_def (M : α → β) :
    matchedGradingGroup M = gPrime ⊓ matchedSubgroup M := by rfl

/-- Membership characterization for `matchedGradingGroup M`: an element lies in `G(M)` iff it
belongs to both `gPrime` and `matchedSubgroup M`. -/
@[simp, grind =]
theorem mem_matchedGradingGroup_iff {M : α → β} {g : StrandGradingGroup α} :
    g ∈ matchedGradingGroup M ↔ g ∈ gPrime ∧ g ∈ matchedSubgroup M :=
  Iff.rfl

/-- The distinguished Maslov generator `λ` bundled in `matchedGradingGroup M`. -/
def matchedLambda (M : α → β) : matchedGradingGroup M :=
  ⟨lambda, mem_matchedGradingGroup_iff.2 ⟨lambda_mem_gPrime, lambda_mem_matchedSubgroup M⟩⟩

/-- Definitional equation bundling `lambda` as an element of `matchedGradingGroup M`. -/
theorem matchedLambda_def (M : α → β) :
    matchedLambda M =
      ⟨lambda, mem_matchedGradingGroup_iff.2
        ⟨lambda_mem_gPrime, lambda_mem_matchedSubgroup M⟩⟩ := by rfl

/-- Coercing `matchedLambda M` to `StrandGradingGroup α` recovers `lambda`. -/
@[simp, grind =]
theorem coe_matchedLambda (M : α → β) :
    ((matchedLambda M : matchedGradingGroup M) : StrandGradingGroup α) = lambda := by rfl

/-- The Maslov element `matchedLambda M` lies in the center of `matchedGradingGroup M`. -/
theorem matchedLambda_mem_center (M : α → β) :
    matchedLambda M ∈ Subgroup.center (matchedGradingGroup M) := by
  rw [Subgroup.mem_center_iff]
  intro g
  apply Subtype.ext
  exact Subgroup.mem_center_iff.1 lambda_mem_center (g : StrandGradingGroup α)

/-- The inverse Maslov element `(matchedLambda M)⁻¹` lies in the center of
`matchedGradingGroup M`. -/
theorem inv_matchedLambda_mem_center (M : α → β) :
    (matchedLambda M)⁻¹ ∈ Subgroup.center (matchedGradingGroup M) :=
  inv_mem (matchedLambda_mem_center M)

end StrandGradingGroup

namespace MatchedGradingRefinement

open StrandGradingGroup StrandDiagram StrandsAlgebra

variable {α β : Type*} [LinearOrder α] [Fintype α] [DecidableEq β]
  {M : α → β} {s₀ : Finset β} (ψ : MatchedGradingRefinement M s₀)

/-- The homogeneous submodule of the unital occupancy algebra `matchedSummand R M #s₀` in degree
`g : matchedGradingGroup M` determined by the grading refinement `ψ`. -/
def matchedSummandGradedPart (R : Type*) [CommSemiring R] (g : matchedGradingGroup M) :
    Submodule R (matchedSummand R M #s₀) :=
  (ψ.gradedPart R (g : StrandGradingGroup α)).comap (matchedSummand R M #s₀).toSubmodule.subtype

/-- Definitional equation for `ψ.matchedSummandGradedPart R g` as the pullback of
`ψ.gradedPart R g` along the inclusion of `matchedSummand R M #s₀`. -/
theorem matchedSummandGradedPart_def (R : Type*) [CommSemiring R] (g : matchedGradingGroup M) :
    ψ.matchedSummandGradedPart R g =
      (ψ.gradedPart R (g : StrandGradingGroup α)).comap
        (matchedSummand R M #s₀).toSubmodule.subtype := by rfl

/-- Membership characterization for `ψ.matchedSummandGradedPart R g`: an element of
`matchedSummand R M #s₀` has degree `g` iff its coercion lies in `ψ.gradedPart R g`. -/
@[simp, grind =]
theorem mem_matchedSummandGradedPart_iff {R : Type*} [CommSemiring R]
    {g : matchedGradingGroup M} {x : matchedSummand R M #s₀} :
    x ∈ ψ.matchedSummandGradedPart R g ↔
      (x : StrandsAlgebra R α) ∈ ψ.gradedPart R (g : StrandGradingGroup α) :=
  Iff.rfl

/-- Multiplication in `matchedSummand R M #s₀` is graded over `matchedGradingGroup M`. -/
theorem mul_mem_matchedSummandGradedPart {R : Type*} [CommSemiring R]
    {g h : matchedGradingGroup M} {a b : matchedSummand R M #s₀}
    (ha : a ∈ ψ.matchedSummandGradedPart R g) (hb : b ∈ ψ.matchedSummandGradedPart R h) :
    a * b ∈ ψ.matchedSummandGradedPart R (g * h) := by
  rw [mem_matchedSummandGradedPart_iff] at ha hb ⊢
  exact ψ.mul_mem_gradedPart ha hb

/-- Every matched idempotent `I(s)` with `#s = #s₀`, bundled in `matchedSummand R M #s₀`, is
homogeneous of refined degree `1`. -/
theorem matchedIdem_mem_matchedSummandGradedPart {R : Type*} [CommSemiring R] {s : Finset β}
    (hs : #s = #s₀) :
    (⟨matchedIdem R M s, hs ▸ matchedIdem_mem_matchedSummand M s⟩ : matchedSummand R M #s₀) ∈
      ψ.matchedSummandGradedPart R 1 := by
  rw [mem_matchedSummandGradedPart_iff, Subgroup.coe_one]
  exact ψ.matchedIdem_mem_gradedPart s

/-- The algebra unit of `matchedSummand R M #s₀` lies in refined degree `1`. -/
theorem one_mem_matchedSummandGradedPart (R : Type*) [CommSemiring R] :
    (1 : matchedSummand R M #s₀) ∈ ψ.matchedSummandGradedPart R 1 := by
  rw [mem_matchedSummandGradedPart_iff, coe_matchedSummand_one, matchedSummandOne_def,
    Subgroup.coe_one]
  exact Submodule.sum_mem _ fun s _ ↦ ψ.matchedIdem_mem_gradedPart s

/-- The restricted differential on `matchedSummand R M #s₀` has central refined degree
`(matchedLambda M)⁻¹`. -/
theorem matchedSummandDifferential_mem_matchedSummandGradedPart {R : Type*} [CommSemiring R]
    {g : matchedGradingGroup M} {a : matchedSummand R M #s₀}
    (ha : a ∈ ψ.matchedSummandGradedPart R g) :
    matchedSummandDifferential R M #s₀ a ∈
      ψ.matchedSummandGradedPart R ((matchedLambda M)⁻¹ * g) := by
  rw [mem_matchedSummandGradedPart_iff] at ha ⊢
  rw [coe_matchedSummandDifferential, Subgroup.coe_mul, Subgroup.coe_inv, coe_matchedLambda]
  exact ψ.differential_mem_gradedPart ha

private lemma proj_repr_apply {R : Type*} [CommSemiring R] [Fintype (StrandDiagram α)]
    [DecidableEq (StrandGradingGroup α)] (x : StrandsAlgebra R α) (g : StrandGradingGroup α)
    (χ : StrandDiagram α) :
    (basis R α).repr
        (∑ φ : StrandDiagram α, if ψ.grading φ = g then (basis R α).repr x φ • of φ else 0) χ =
      if ψ.grading χ = g then (basis R α).repr x χ else 0 := by
  rw [map_sum, Finset.sum_apply']
  have hterm (φ : StrandDiagram α) :
      (basis R α).repr (if ψ.grading φ = g then (basis R α).repr x φ • of φ else 0) χ =
        if φ = χ then (if ψ.grading χ = g then (basis R α).repr x χ else 0) else 0 := by
    by_cases hφ : φ = χ
    · subst hφ
      by_cases hg : ψ.grading φ = g <;> simp [hg]
    · by_cases hg : ψ.grading φ = g <;> simp [hg, hφ]
  simp [hterm]

/-- The homogeneous submodules `ψ.matchedSummandGradedPart R g` over `g : matchedGradingGroup M`
span the entire unital occupancy summand `matchedSummand R M #s₀`. -/
theorem iSup_matchedSummandGradedPart (R : Type*) [CommSemiring R] :
    ⨆ g : matchedGradingGroup M, ψ.matchedSummandGradedPart R g = ⊤ := by
  classical
  let := Fintype.ofFinite (StrandDiagram α)
  refine eq_top_iff.2 fun x _ ↦ ?_
  obtain ⟨hxM, hxs⟩ := mem_matchedSummand.1 x.2
  let p (g : StrandGradingGroup α) : StrandsAlgebra R α :=
    ∑ φ : StrandDiagram α, if ψ.grading φ = g then (basis R α).repr (x : StrandsAlgebra R α) φ •
      of φ else 0
  have hp_mem (g : StrandGradingGroup α) : p g ∈ matchedSummand R M #s₀ := by
    refine mem_matchedSummand.2 ⟨mem_matchedSubalgebra.2 ⟨fun χ hχ ↦ ?_, fun χ a b hab ↦ ?_⟩,
      mem_strandSummand.2 fun χ hχ ↦ ?_⟩
    · rw [proj_repr_apply] at hχ
      exact (mem_matchedSubalgebra.1 hxM).1 χ (by split_ifs at hχ <;> simp_all)
    · rw [proj_repr_apply, proj_repr_apply, ψ.grading_swapHorizontal χ hab,
        (mem_matchedSubalgebra.1 hxM).2 χ a b hab]
    · rw [proj_repr_apply] at hχ
      exact mem_strandSummand.1 hxs χ (by split_ifs at hχ <;> simp_all)
  have hp_grad (g : matchedGradingGroup M) :
      (⟨p g, hp_mem g⟩ : matchedSummand R M #s₀) ∈ ψ.matchedSummandGradedPart R g := by
    rw [mem_matchedSummandGradedPart_iff, ψ.mem_gradedPart]
    intro χ hχ
    rw [Finsupp.mem_support_iff, proj_repr_apply] at hχ
    by_contra hne
    simp [hne] at hχ
  let S : Finset (StrandGradingGroup α) :=
    (((basis R α).repr (x : StrandsAlgebra R α)).support).image ψ.grading
  have hS (g : StrandGradingGroup α) (hg : g ∈ S) : g ∈ matchedGradingGroup M := by
    obtain ⟨φ, hφ, rfl⟩ := mem_image.1 hg
    rw [Finsupp.mem_support_iff] at hφ
    have hinj := (mem_matchedSubalgebra.1 hxM).1 φ hφ
    have hcard := mem_strandSummand.1 hxs φ hφ
    exact ψ.grading_mem_gPrime_inf_matchedSubgroup hinj.1 hinj.2 hcard
  have hx_eq : x = ∑ g ∈ S.attach, ⟨p g.1, hp_mem g.1⟩ := by
    apply Subtype.ext
    change (matchedSummand R M #s₀).toSubmodule.subtype x =
      (matchedSummand R M #s₀).toSubmodule.subtype (∑ g ∈ S.attach, ⟨p g.1, hp_mem g.1⟩)
    rw [map_sum]
    refine (basis R α).repr.injective (Finsupp.ext fun χ ↦ ?_)
    rw [map_sum, Finset.sum_apply']
    simp only [Submodule.coe_subtype, p, proj_repr_apply]
    by_cases hχ : (basis R α).repr (x : StrandsAlgebra R α) χ = 0
    · simp [hχ]
    · have hmem : ψ.grading χ ∈ S :=
        mem_image_of_mem ψ.grading (Finsupp.mem_support_iff.2 hχ)
      rw [sum_attach S (fun g ↦ if ψ.grading χ = g then
        (basis R α).repr (x : StrandsAlgebra R α) χ else 0), sum_ite_eq, ite_eq_left hmem]
  rw [hx_eq]
  exact Submodule.sum_mem _ fun g _ ↦
    Submodule.mem_iSup_of_mem ⟨g.1, hS g.1 g.2⟩ (hp_grad ⟨g.1, hS g.1 g.2⟩)

/-- The homogeneous submodules `ψ.matchedSummandGradedPart R g` are independent over
`matchedGradingGroup M`. -/
theorem iSupIndep_matchedSummandGradedPart (R : Type*) [CommSemiring R] :
    iSupIndep (ψ.matchedSummandGradedPart R) := by
  refine iSupIndep_def.2 fun g ↦ Submodule.disjoint_def.2 fun x hxg hxother ↦ ?_
  let K : Submodule R (matchedSummand R M #s₀) :=
    { carrier := {y | ∀ φ, ψ.grading φ = g →
        (basis R α).repr (y : StrandsAlgebra R α) φ = 0}
      add_mem' {y z} hy hz φ hφ := by simp [hy φ hφ, hz φ hφ]
      zero_mem' φ _ := by simp
      smul_mem' r y hy φ hφ := by simp [hy φ hφ] }
  have hle : (⨆ (h : matchedGradingGroup M) (_ : h ≠ g), ψ.matchedSummandGradedPart R h) ≤ K := by
    refine iSup₂_le fun h hne y hy φ hφ ↦ ?_
    by_contra hsupp
    have hgrad := ψ.mem_gradedPart.1 (ψ.mem_matchedSummandGradedPart_iff.1 hy) φ
      (Finsupp.mem_support_iff.2 hsupp)
    exact hne (Subtype.ext (hgrad.symm.trans hφ))
  have hxK : x ∈ K := hle hxother
  apply Subtype.ext
  refine (basis R α).repr.injective (Finsupp.ext fun φ ↦ ?_)
  rw [ZeroMemClass.coe_zero, map_zero, Finsupp.coe_zero, Pi.zero_apply]
  by_cases hφ : ψ.grading φ = g
  · exact hxK φ hφ
  · by_contra hsupp
    exact hφ (ψ.mem_gradedPart.1 (ψ.mem_matchedSummandGradedPart_iff.1 hxg) φ
      (Finsupp.mem_support_iff.2 hsupp))

/-- Over a commutative ring, the unital occupancy algebra `matchedSummand R M #s₀` is the internal
direct sum of its refined homogeneous parts over `matchedGradingGroup M`. -/
theorem isInternal_matchedSummandGradedPart {R : Type*} [CommRing R]
    [DecidableEq (matchedGradingGroup M)] :
    DirectSum.IsInternal (ψ.matchedSummandGradedPart R) :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (ψ.iSupIndep_matchedSummandGradedPart R) (ψ.iSup_matchedSummandGradedPart R)

end MatchedGradingRefinement

end TauCeti
