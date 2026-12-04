module

public import PaperLib.AlgebraicTopology.SimplicialComplex.EulerPoincare

/-!
# Simplicial Morse Inequalities, Free Simplices, and Cocycle-Rank Bounds

Exact chain-rank decompositions, weak and strong simplicial Morse inequalities, free (maximal)
simplices and their face counts, cocycle ranks, and free-simplex lower bounds on simplicial Betti
numbers over arbitrary division rings `𝔽`, together with hollow-triangle and filled-triangle
sharpness witnesses on `Fin 3`.

## Main declarations

- `AbstractSimplicialComplex.faceCount_eq_bettiNumber_add_boundaryRanks`,
  `AbstractSimplicialComplex.bettiNumber_le_faceCount`,
  `AbstractSimplicialComplex.faceCount_zero_le_bettiNumber_add_faceCount_one`,
  `AbstractSimplicialComplex.faceCount_succ_le_bettiNumber_add_adjacent`,
  `AbstractSimplicialComplex.faceCount_sub_adjacent_le_bettiNumber`,
  `AbstractSimplicialComplex.sum_alternating_faceCount_sub_bettiNumber`,
  `AbstractSimplicialComplex.sum_alternating_bettiNumber_le_sum_alternating_faceCount`.
- `AbstractSimplicialComplex.IsFreeSimplex`,
  `AbstractSimplicialComplex.isFreeSimplex_iff_forall_insert_notMem`,
  `AbstractSimplicialComplex.isFreeSimplex_realizationCell_iff_forall_not_subset`,
  `AbstractSimplicialComplex.freeSimplexCount`,
  `AbstractSimplicialComplex.freeSimplexCount_le_faceCount`,
  `AbstractSimplicialComplex.freeSimplexCount_eq_card_filter`.
- `AbstractSimplicialComplex.cocycleRank`,
  `AbstractSimplicialComplex.cocycleRank_eq_bettiNumber_add_outBoundaryRank`,
  `AbstractSimplicialComplex.cocycleRank_zero_eq_bettiNumber`,
  `AbstractSimplicialComplex.cocycleRank_le_bettiNumber_add_faceCount_prev`,
  `AbstractSimplicialComplex.finrank_range_boundary_add_freeSimplexCount_le`,
  `AbstractSimplicialComplex.freeSimplexCount_le_cocycleRank`,
  `AbstractSimplicialComplex.freeSimplexCount_zero_le_bettiNumber`,
  `AbstractSimplicialComplex.freeSimplexCount_succ_le_bettiNumber_add_faceCount`.
- `AbstractSimplicialComplex.isFreeSimplex_standardSuccSimplexBoundary_iff`,
  `AbstractSimplicialComplex.isFreeSimplex_top_iff`,
  `AbstractSimplicialComplex.freeSimplexCount_standardSuccSimplexBoundary_one`,
  `AbstractSimplicialComplex.freeSimplexCount_top_fin_three_one`,
  `AbstractSimplicialComplex.freeSimplexCount_top_fin_three_two`,
  `AbstractSimplicialComplex.cocycleRank_standardSuccSimplexBoundary_one_one`,
  `AbstractSimplicialComplex.cocycleRank_top_fin_three_one`,
  `AbstractSimplicialComplex.cocycleRank_top_fin_three_two`,
  `AbstractSimplicialComplex.exists_freeSimplexCount_one_pos_fin_three`,
  `AbstractSimplicialComplex.exists_freeSimplexCount_one_eq_zero_fin_three`.
-/

@[expose] public section

noncomputable section

universe u v

namespace AbstractSimplicialComplex

/-! ### 1. Exact rank decomposition and simplicial Morse inequalities -/

section MorseInequalities

private theorem finrank_range_orderedOutBoundary_zero {ι : Type u} [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} (𝔽 : Type v) [DivisionRing 𝔽] :
    Module.finrank 𝔽 (LinearMap.range (K.orderedOutBoundary 𝔽 0)) = 0 := by
  rw [orderedOutBoundary_zero, LinearMap.range_zero, finrank_bot]

variable {ι : Type u} [LinearOrder ι] {K : AbstractSimplicialComplex ι}
  [Finite (TauCeti.SetLike.Face K)] (𝔽 : Type v) [DivisionRing 𝔽]

/-- Exact chain-module rank decomposition for a complex `K` with finitely many faces over a
division ring `𝔽`: `f_n(K) = β_n(K; 𝔽) + \mathrm{rank}(∂_n) + \mathrm{rank}(∂_n^{\mathrm{out}})`.
-/
theorem faceCount_eq_bettiNumber_add_boundaryRanks (n : ℕ) :
    K.faceCount n =
      K.bettiNumber 𝔽 n +
        Module.finrank 𝔽
          (LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) 𝔽 n)) +
        Module.finrank 𝔽 (LinearMap.range (K.orderedOutBoundary 𝔽 n)) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (K.orderedOutBoundary 𝔽 n)
  let Bsub : Submodule 𝔽 (LinearMap.ker (K.orderedOutBoundary 𝔽 n)) :=
    (LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) 𝔽 n)).comap
      (LinearMap.ker (K.orderedOutBoundary 𝔽 n)).subtype
  have h2 := Submodule.finrank_quotient_add_finrank Bsub
  have hmap : Bsub.map (LinearMap.ker (K.orderedOutBoundary 𝔽 n)).subtype =
      LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) 𝔽 n) := by
    rw [Submodule.map_comap_subtype, inf_eq_right.mpr (K.boundary_le_ker_orderedOutBoundary 𝔽 n)]
  let eB : Bsub ≃ₗ[𝔽]
      LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) 𝔽 n) :=
    (Submodule.equivMapOfInjective _ (Submodule.subtype_injective _) Bsub).trans
      (LinearEquiv.ofEq _ _ hmap)
  have hquot : Module.finrank 𝔽 (LinearMap.ker (K.orderedOutBoundary 𝔽 n) ⧸ Bsub) =
      K.bettiNumber 𝔽 n := (K.bettiNumber_def 𝔽 n).symm
  rw [← finrank_orderedSimplicialChain (K := K) 𝔽 n, ← h1, ← h2, hquot, eB.finrank_eq]; omega

/-- Weak simplicial Morse inequality in degree `n`: `β_n(K; 𝔽) ≤ f_n(K)`. -/
theorem bettiNumber_le_faceCount (n : ℕ) : K.bettiNumber 𝔽 n ≤ K.faceCount n := by
  have h := K.faceCount_eq_bettiNumber_add_boundaryRanks 𝔽 n; omega

private theorem finrank_range_boundary_le_faceCount_succ (n : ℕ) :
    Module.finrank 𝔽 (LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) 𝔽 n)) ≤
      K.faceCount (n + 1) :=
  (LinearMap.finrank_range_le _).trans_eq (finrank_orderedSimplicialChain (K := K) 𝔽 (n + 1))

private theorem finrank_range_orderedOutBoundary_succ_le_faceCount (n : ℕ) :
    Module.finrank 𝔽 (LinearMap.range (K.orderedOutBoundary 𝔽 (n + 1))) ≤ K.faceCount n := by
  change Module.finrank 𝔽
      (LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) 𝔽 n)) ≤ K.faceCount n
  exact (Submodule.finrank_le _).trans_eq (finrank_orderedSimplicialChain (K := K) 𝔽 n)

/-- Degree-`0` lower Betti bound: `f_0(K) ≤ β_0(K; 𝔽) + f_1(K)`. -/
theorem faceCount_zero_le_bettiNumber_add_faceCount_one :
    K.faceCount 0 ≤ K.bettiNumber 𝔽 0 + K.faceCount 1 := by
  have h := K.faceCount_eq_bettiNumber_add_boundaryRanks 𝔽 0
  have hout := finrank_range_orderedOutBoundary_zero (K := K) 𝔽
  have hb : Module.finrank 𝔽
      (LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) 𝔽 0)) ≤ K.faceCount 1 :=
    finrank_range_boundary_le_faceCount_succ (K := K) 𝔽 0
  omega

/-- Positive-degree adjacent-face bound: `f_{n + 1}(K) ≤ β_{n + 1}(K; 𝔽) + f_n(K) + f_{n + 2}(K)`.
-/
theorem faceCount_succ_le_bettiNumber_add_adjacent (n : ℕ) :
    K.faceCount (n + 1) ≤ K.bettiNumber 𝔽 (n + 1) + K.faceCount n + K.faceCount (n + 2) := by
  have h := K.faceCount_eq_bettiNumber_add_boundaryRanks 𝔽 (n + 1)
  have hin : Module.finrank 𝔽
      (LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) 𝔽 (n + 1))) ≤
        K.faceCount (n + 2) :=
    finrank_range_boundary_le_faceCount_succ (K := K) 𝔽 (n + 1)
  have hout := finrank_range_orderedOutBoundary_succ_le_faceCount (K := K) 𝔽 n
  omega

/-- Integer-difference form of the adjacent-face Betti lower bound:
`f_{n + 1}(K) - f_n(K) - f_{n + 2}(K) ≤ β_{n + 1}(K; 𝔽)`. -/
theorem faceCount_sub_adjacent_le_bettiNumber (n : ℕ) :
    (K.faceCount (n + 1) : ℤ) - (K.faceCount n : ℤ) - (K.faceCount (n + 2) : ℤ) ≤
      (K.bettiNumber 𝔽 (n + 1) : ℤ) := by
  have h := K.faceCount_succ_le_bettiNumber_add_adjacent 𝔽 n; omega

/-- Exact alternating-sum identity for simplicial Morse differences:
`∑_{j = 0}^k (-1)^{k - j} (f_j(K) - β_j(K; 𝔽)) = \mathrm{rank}(∂_k)`. -/
theorem sum_alternating_faceCount_sub_bettiNumber :
    ∀ k : ℕ,
      ∑ j ∈ Finset.range (k + 1),
          (-1 : ℤ) ^ (k - j) * ((K.faceCount j : ℤ) - (K.bettiNumber 𝔽 j : ℤ)) =
        (Module.finrank 𝔽
          (LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) 𝔽 k)) : ℤ)
  | 0 => by
    have h0 := K.faceCount_eq_bettiNumber_add_boundaryRanks 𝔽 0
    have hout := finrank_range_orderedOutBoundary_zero (K := K) 𝔽
    simp only [zero_add, Finset.sum_range_one, Nat.sub_self, pow_zero, one_mul]; omega
  | k + 1 => by
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul]
    have hshift :
        ∑ j ∈ Finset.range (k + 1),
            (-1 : ℤ) ^ (k + 1 - j) * ((K.faceCount j : ℤ) - (K.bettiNumber 𝔽 j : ℤ)) =
          -(∑ j ∈ Finset.range (k + 1),
            (-1 : ℤ) ^ (k - j) * ((K.faceCount j : ℤ) - (K.bettiNumber 𝔽 j : ℤ))) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [show k + 1 - j = (k - j) + 1 by omega, pow_succ]; ring
    have hstep := K.faceCount_eq_bettiNumber_add_boundaryRanks 𝔽 (k + 1)
    have hout : Module.finrank 𝔽 (LinearMap.range (K.orderedOutBoundary 𝔽 (k + 1))) =
        Module.finrank 𝔽
          (LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) 𝔽 k)) := rfl
    rw [hshift, sum_alternating_faceCount_sub_bettiNumber k]; omega

/-- Strong simplicial Morse inequality in degree `k`:
`∑_{j = 0}^k (-1)^{k - j} β_j(K; 𝔽) ≤ ∑_{j = 0}^k (-1)^{k - j} f_j(K)`. -/
theorem sum_alternating_bettiNumber_le_sum_alternating_faceCount (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), (-1 : ℤ) ^ (k - j) * (K.bettiNumber 𝔽 j : ℤ) ≤
      ∑ j ∈ Finset.range (k + 1), (-1 : ℤ) ^ (k - j) * (K.faceCount j : ℤ) := by
  have h := K.sum_alternating_faceCount_sub_bettiNumber 𝔽 k
  have hdiff :
      (∑ j ∈ Finset.range (k + 1), (-1 : ℤ) ^ (k - j) * (K.faceCount j : ℤ)) -
        (∑ j ∈ Finset.range (k + 1), (-1 : ℤ) ^ (k - j) * (K.bettiNumber 𝔽 j : ℤ)) =
      ∑ j ∈ Finset.range (k + 1),
        (-1 : ℤ) ^ (k - j) * ((K.faceCount j : ℤ) - (K.bettiNumber 𝔽 j : ℤ)) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  omega

end MorseInequalities

/-! ### 2. Free (maximal) simplices -/

section FreeSimplices

variable {ι : Type u}

/-- A finite vertex set `σ` is a free (maximal) simplex of `K` if `σ ∈ K` and no face of `K`
strictly contains `σ`. -/
def IsFreeSimplex (K : AbstractSimplicialComplex ι) (σ : Finset ι) : Prop :=
  σ ∈ K ∧ ∀ τ ∈ K, σ ⊆ τ → τ = σ

/-- Definitional characterization of `AbstractSimplicialComplex.IsFreeSimplex`. -/
theorem isFreeSimplex_def (K : AbstractSimplicialComplex ι) (σ : Finset ι) :
    K.IsFreeSimplex σ ↔ σ ∈ K ∧ ∀ τ ∈ K, σ ⊆ τ → τ = σ := Iff.rfl

/-- Characterization of `K.IsFreeSimplex σ`: `σ ∈ K` and every face of `K` containing `σ` equals
`σ`. -/
@[simp, grind =]
theorem isFreeSimplex_iff {K : AbstractSimplicialComplex ι} {σ : Finset ι} :
    K.IsFreeSimplex σ ↔ σ ∈ K ∧ ∀ τ ∈ K, σ ⊆ τ → τ = σ := Iff.rfl

/-- A face `σ ∈ K` is free if and only if no codimension-`1` coface `insert v σ` (`v ∉ σ`)
belongs to `K`. -/
theorem isFreeSimplex_iff_forall_insert_notMem [DecidableEq ι]
    {K : AbstractSimplicialComplex ι} {σ : Finset ι} :
    K.IsFreeSimplex σ ↔ σ ∈ K ∧ ∀ v : ι, v ∉ σ → insert v σ ∉ K := by
  rw [isFreeSimplex_iff]
  refine ⟨fun ⟨hσ, hmax⟩ ↦ ⟨hσ, fun v hv hins ↦ ?_⟩, fun ⟨hσ, hno⟩ ↦ ⟨hσ, fun τ hτ hστ ↦ ?_⟩⟩
  · exact hv (hmax (insert v σ) hins (Finset.subset_insert v σ) ▸ Finset.mem_insert_self v σ)
  · by_contra hne
    obtain ⟨v, hvτ, hvσ⟩ :=
      Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨hστ, Ne.symm hne⟩)
    exact hno v hvσ (K.isRelLowerSet_faces.mem_of_le hτ
      (Finset.insert_subset hvτ hστ) (Finset.insert_nonempty v σ))

/-- An `n`-cell `c : K.RealizationCell n` is a free simplex if and only if it is contained in no
`(n + 1)`-cell of `K`. -/
theorem isFreeSimplex_realizationCell_iff_forall_not_subset
    {K : AbstractSimplicialComplex ι} {n : ℕ} {c : K.RealizationCell n} :
    K.IsFreeSimplex c.1.1 ↔ ∀ c' : K.RealizationCell (n + 1), ¬ c.1.1 ⊆ c'.1.1 := by
  classical
  constructor
  · intro hc c' hsub
    have hcard := congrArg Finset.card ((isFreeSimplex_iff.mp hc).2 c'.1.1 c'.1.2 hsub)
    rw [c'.2, c.2] at hcard; omega
  · intro hno
    rw [isFreeSimplex_iff_forall_insert_notMem]
    refine ⟨c.1.2, fun v hv hins ↦ ?_⟩
    exact hno ⟨⟨insert v c.1.1, hins⟩, by rw [Finset.card_insert_of_notMem hv, c.2]⟩
      (Finset.subset_insert v c.1.1)

/-- The number of free (maximal) `n`-dimensional simplices of `K` (taking value `0` when
infinite). -/
def freeSimplexCount (K : AbstractSimplicialComplex ι) (n : ℕ) : ℕ :=
  Set.ncard {σ : Finset ι | K.IsFreeSimplex σ ∧ σ.card = n + 1}

/-- Definitional equation for `AbstractSimplicialComplex.freeSimplexCount`. -/
theorem freeSimplexCount_def (K : AbstractSimplicialComplex ι) (n : ℕ) :
    K.freeSimplexCount n = Set.ncard {σ : Finset ι | K.IsFreeSimplex σ ∧ σ.card = n + 1} := rfl

private theorem finite_faces_of_finite_face {K : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)] : K.faces.Finite := by
  have himg : K.faces = Subtype.val '' (Set.univ : Set (TauCeti.SetLike.Face K)) := by
    ext σ; exact ⟨fun hσ ↦ ⟨⟨σ, hσ⟩, trivial, rfl⟩, fun ⟨τ, _, hτ⟩ ↦ hτ ▸ τ.2⟩
  exact himg ▸ Set.finite_univ.image Subtype.val

/-- For `K` with finitely many faces, the number of free `n`-simplices is at most `f_n(K)`. -/
theorem freeSimplexCount_le_faceCount {K : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)] (n : ℕ) :
    K.freeSimplexCount n ≤ K.faceCount n := by
  have hfin : {σ : Finset ι | σ ∈ K ∧ σ.card = n + 1}.Finite :=
    (finite_faces_of_finite_face (K := K)).subset fun _ h ↦ h.1
  rw [freeSimplexCount_def, faceCount_def, PreAbstractSimplicialComplex.faceCount_def]
  exact Set.ncard_le_ncard (fun _ h ↦ ⟨(isFreeSimplex_iff.mp h.1).1, h.2⟩) hfin

/-- For `K` with finitely many faces, `K.freeSimplexCount n` counts free `(n + 1)`-vertex faces
in `hK.toFinset`. -/
theorem freeSimplexCount_eq_card_filter (K : AbstractSimplicialComplex ι)
    [DecidablePred K.IsFreeSimplex] (hK : K.faces.Finite) (n : ℕ) :
    K.freeSimplexCount n =
      (hK.toFinset.filter fun σ ↦ K.IsFreeSimplex σ ∧ σ.card = n + 1).card := by
  have heq : {σ : Finset ι | K.IsFreeSimplex σ ∧ σ.card = n + 1} =
      ((hK.toFinset.filter fun σ ↦ K.IsFreeSimplex σ ∧ σ.card = n + 1) : Set (Finset ι)) := by
    ext σ; simp only [Set.mem_ofPred_eq, Finset.coe_filter, Set.Finite.mem_toFinset]
    exact ⟨fun ⟨hf, hc⟩ ↦ ⟨(isFreeSimplex_iff.mp hf).1, hf, hc⟩, fun ⟨_, hf, hc⟩ ↦ ⟨hf, hc⟩⟩
  rw [freeSimplexCount_def, heq, Set.ncard_coe_finset]

private def freeRealizationCellEquiv (K : AbstractSimplicialComplex ι) (n : ℕ) :
    {c : K.RealizationCell n // K.IsFreeSimplex c.1.1} ≃
      {σ : Finset ι // K.IsFreeSimplex σ ∧ σ.card = n + 1} where
  toFun c := ⟨c.1.1.1, c.2, c.1.2⟩
  invFun σ := ⟨⟨⟨σ.1, (isFreeSimplex_iff.mp σ.2.1).1⟩, σ.2.2⟩, σ.2.1⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem natCard_freeRealizationCell_eq_freeSimplexCount
    (K : AbstractSimplicialComplex ι) (n : ℕ) :
    Nat.card {c : K.RealizationCell n // K.IsFreeSimplex c.1.1} = K.freeSimplexCount n := by
  rw [Nat.card_congr (freeRealizationCellEquiv K n), freeSimplexCount_def, Set.ncard_ofPred]

end FreeSimplices

/-! ### 3. Cocycle rank and free-simplex lower bounds on Betti numbers -/

section CocycleRank

variable {ι : Type u} [LinearOrder ι]

/-- The `n`-th simplicial cocycle rank `z^n(K; 𝔽) = f_n(K) - \mathrm{rank}(∂_n)` of `K` over a
division ring `𝔽` (the codimension of `n`-boundaries in `n`-chains when `K` has finitely many
faces). -/
def cocycleRank (K : AbstractSimplicialComplex ι) (𝔽 : Type v) [DivisionRing 𝔽] (n : ℕ) : ℕ :=
  K.faceCount n -
    Module.finrank 𝔽 (LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) 𝔽 n))

/-- Definitional equation for `AbstractSimplicialComplex.cocycleRank`. -/
theorem cocycleRank_def (K : AbstractSimplicialComplex ι) (𝔽 : Type v) [DivisionRing 𝔽] (n : ℕ) :
    K.cocycleRank 𝔽 n =
      K.faceCount n -
        Module.finrank 𝔽
          (LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) 𝔽 n)) := rfl

private theorem boundary_apply_freeSimplex_eq_zero {K : AbstractSimplicialComplex ι}
    (𝔽 : Type v) [DivisionRing 𝔽] {n : ℕ} (x : TauCeti.OrderedSimplicialChain K 𝔽 (n + 1))
    {c : K.RealizationCell n} (hc : K.IsFreeSimplex c.1.1) :
    TauCeti.OrderedSimplicialChain.boundary (K := K) 𝔽 n x c = 0 := by
  have hnot := isFreeSimplex_realizationCell_iff_forall_not_subset.mp hc
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, Finsupp.add_apply, hf, hg, add_zero]
  | single c' a =>
    have hsmul : Finsupp.single c' a = a • Finsupp.single c' (1 : 𝔽) := by
      simp [Finsupp.smul_single]
    rw [hsmul, map_smul, TauCeti.OrderedSimplicialChain.boundary_single_one, Finsupp.smul_apply,
      TauCeti.OrderedSimplicialChain.boundaryCell_apply_eq_zero_of_not_subset 𝔽 c' c (hnot c'),
      smul_zero]

variable {K : AbstractSimplicialComplex ι} [Finite (TauCeti.SetLike.Face K)]
  (𝔽 : Type v) [DivisionRing 𝔽]

/-- Exact decomposition of the `n`-th cocycle rank:
`z^n(K; 𝔽) = β_n(K; 𝔽) + \mathrm{rank}(∂_n^{\mathrm{out}})`. -/
theorem cocycleRank_eq_bettiNumber_add_outBoundaryRank (n : ℕ) :
    K.cocycleRank 𝔽 n =
      K.bettiNumber 𝔽 n + Module.finrank 𝔽 (LinearMap.range (K.orderedOutBoundary 𝔽 n)) := by
  rw [cocycleRank_def, K.faceCount_eq_bettiNumber_add_boundaryRanks 𝔽 n]; omega

/-- In degree `0`, the cocycle rank equals the `0`-th Betti number `β_0(K; 𝔽)`. -/
@[simp, grind =]
theorem cocycleRank_zero_eq_bettiNumber : K.cocycleRank 𝔽 0 = K.bettiNumber 𝔽 0 := by
  rw [K.cocycleRank_eq_bettiNumber_add_outBoundaryRank 𝔽 0,
    finrank_range_orderedOutBoundary_zero (K := K) 𝔽, add_zero]

/-- In positive degree `n + 1`, the cocycle rank is bounded above by `β_{n + 1}(K; 𝔽) + f_n(K)`. -/
theorem cocycleRank_le_bettiNumber_add_faceCount_prev (n : ℕ) :
    K.cocycleRank 𝔽 (n + 1) ≤ K.bettiNumber 𝔽 (n + 1) + K.faceCount n := by
  rw [K.cocycleRank_eq_bettiNumber_add_outBoundaryRank 𝔽 (n + 1)]
  exact Nat.add_le_add_left (finrank_range_orderedOutBoundary_succ_le_faceCount (K := K) 𝔽 n) _

/-- Every `n`-boundary vanishes on every free `n`-simplex, so
`\mathrm{rank}(∂_n) + f_n^{\mathrm{free}}(K) ≤ f_n(K)`. -/
theorem finrank_range_boundary_add_freeSimplexCount_le (n : ℕ) :
    Module.finrank 𝔽
        (LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) 𝔽 n)) +
      K.freeSimplexCount n ≤ K.faceCount n := by
  let p : K.RealizationCell n → Prop := fun c ↦ K.IsFreeSimplex c.1.1
  let res : TauCeti.OrderedSimplicialChain K 𝔽 n →ₗ[𝔽] ({c : K.RealizationCell n // p c} →₀ 𝔽) :=
    { toFun := Finsupp.subtypeDomain p
      map_add' := fun _ _ ↦ Finsupp.subtypeDomain_add
      map_smul' := fun _ _ ↦ by ext c; simp }
  have hsurj : Function.Surjective res := fun g ↦
    ⟨Finsupp.mapDomain Subtype.val g, by
      ext c; exact Finsupp.mapDomain_apply_of_injective Subtype.val_injective g c⟩
  have hle : LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) 𝔽 n) ≤
      LinearMap.ker res := by
    rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker]; ext c
    exact boundary_apply_freeSimplex_eq_zero (K := K) 𝔽 x c.2
  have hrank := LinearMap.finrank_range_add_finrank_ker res
  have hrange : LinearMap.range res = ⊤ := LinearMap.range_eq_top.mpr hsurj
  let := Fintype.ofFinite {c : K.RealizationCell n // p c}
  have hfree : Module.finrank 𝔽 ({c : K.RealizationCell n // p c} →₀ 𝔽) = K.freeSimplexCount n := by
    rw [Module.finrank_finsupp_self, ← Nat.card_eq_fintype_card,
      natCard_freeRealizationCell_eq_freeSimplexCount]
  rw [hrange, finrank_top, hfree, finrank_orderedSimplicialChain (K := K) 𝔽 n] at hrank
  have hmono := Submodule.finrank_mono hle
  omega

/-- The number of free `n`-simplices is at most the `n`-th cocycle rank `z^n(K; 𝔽)`. -/
theorem freeSimplexCount_le_cocycleRank (n : ℕ) : K.freeSimplexCount n ≤ K.cocycleRank 𝔽 n := by
  have h := K.finrank_range_boundary_add_freeSimplexCount_le 𝔽 n; rw [cocycleRank_def]; omega

/-- In degree `0`, the number of isolated (free) vertices is at most `β_0(K; 𝔽)`. -/
theorem freeSimplexCount_zero_le_bettiNumber : K.freeSimplexCount 0 ≤ K.bettiNumber 𝔽 0 := by
  rw [← K.cocycleRank_zero_eq_bettiNumber 𝔽]; exact K.freeSimplexCount_le_cocycleRank 𝔽 0

/-- In positive degree `n + 1`, the number of free `(n + 1)`-simplices is bounded above by
`β_{n + 1}(K; 𝔽) + f_n(K)`. -/
theorem freeSimplexCount_succ_le_bettiNumber_add_faceCount (n : ℕ) :
    K.freeSimplexCount (n + 1) ≤ K.bettiNumber 𝔽 (n + 1) + K.faceCount n :=
  (K.freeSimplexCount_le_cocycleRank 𝔽 (n + 1)).trans
    (K.cocycleRank_le_bettiNumber_add_faceCount_prev 𝔽 n)

end CocycleRank

/-! ### 4. Concrete free-simplex and cocycle-rank witnesses on `Fin 3` -/

section Witnesses

/-- In the boundary complex `standardSuccSimplexBoundary n` on `Fin (n + 2)`, a face `σ` is free
if and only if `σ.card = n + 1`. -/
theorem isFreeSimplex_standardSuccSimplexBoundary_iff {n : ℕ} {σ : Finset (Fin (n + 2))} :
    (standardSuccSimplexBoundary n).IsFreeSimplex σ ↔ σ.card = n + 1 := by
  rw [isFreeSimplex_iff]
  constructor
  · rintro ⟨hσ, hmax⟩
    have hlt : σ.card < n + 2 := by
      simpa using Finset.card_lt_card (mem_standardSuccSimplexBoundary_iff.mp hσ).2
    by_contra hne
    obtain ⟨v, _, hvσ⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := σ) (t := Finset.univ) (by simpa using hlt)
    have hcard_ins : (insert v σ).card = σ.card + 1 := Finset.card_insert_of_notMem hvσ
    have hins : insert v σ ∈ standardSuccSimplexBoundary n :=
      mem_standardSuccSimplexBoundary_iff.mpr ⟨Finset.insert_nonempty v σ,
        Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun h ↦ by
          have hc := congrArg Finset.card h; rw [hcard_ins, Finset.card_fin] at hc; omega⟩⟩
    exact hvσ (hmax (insert v σ) hins (Finset.subset_insert v σ) ▸ Finset.mem_insert_self v σ)
  · intro hcard
    have hσ : σ ∈ standardSuccSimplexBoundary n :=
      mem_standardSuccSimplexBoundary_iff.mpr ⟨Finset.card_pos.mp (by omega),
        Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun h ↦ by
          have hc := congrArg Finset.card h; rw [hcard, Finset.card_fin] at hc; omega⟩⟩
    refine ⟨hσ, fun τ hτ hστ ↦ ?_⟩
    have hlt : τ.card < n + 2 := by
      simpa using Finset.card_lt_card (mem_standardSuccSimplexBoundary_iff.mp hτ).2
    exact (Finset.eq_of_subset_of_card_le hστ (by omega)).symm

/-- In the full simplex `⊤` on a finite nonempty vertex type `ι`, the unique free simplex is
`Finset.univ`. -/
theorem isFreeSimplex_top_iff {ι : Type u} [Fintype ι] [Nonempty ι] {σ : Finset ι} :
    (⊤ : AbstractSimplicialComplex ι).IsFreeSimplex σ ↔ σ = Finset.univ := by
  rw [isFreeSimplex_iff]
  constructor
  · rintro ⟨_, hmax⟩
    exact (hmax Finset.univ (TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr Finset.univ_nonempty)
      (Finset.subset_univ σ)).symm
  · rintro rfl
    exact ⟨TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr Finset.univ_nonempty,
      fun τ _ hsub ↦ Finset.Subset.antisymm (Finset.subset_univ τ) hsub⟩

/-- The hollow triangle `S¹₃ = standardSuccSimplexBoundary 1` on `Fin 3` has `3` free `1`-simplices.
-/
@[simp, grind =]
theorem freeSimplexCount_standardSuccSimplexBoundary_one :
    (standardSuccSimplexBoundary 1).freeSimplexCount 1 = 3 := by
  have heq :
      {σ : Finset (Fin 3) | (standardSuccSimplexBoundary 1).IsFreeSimplex σ ∧ σ.card = 2} =
        ((Finset.univ : Finset (Fin 3)).powersetCard 2 : Set (Finset (Fin 3))) := by
    ext σ
    simp only [Set.mem_ofPred_eq, isFreeSimplex_standardSuccSimplexBoundary_iff, and_self,
      Finset.mem_coe, Finset.mem_powersetCard, Finset.subset_univ, true_and]
  rw [freeSimplexCount_def, heq, Set.ncard_coe_finset, Finset.card_powersetCard, Finset.card_fin]
  decide

/-- The filled triangle `Δ²₃ = ⊤` on `Fin 3` has `0` free `1`-simplices. -/
@[simp, grind =]
theorem freeSimplexCount_top_fin_three_one :
    (⊤ : AbstractSimplicialComplex (Fin 3)).freeSimplexCount 1 = 0 := by
  have heq :
      {σ : Finset (Fin 3) |
        (⊤ : AbstractSimplicialComplex (Fin 3)).IsFreeSimplex σ ∧ σ.card = 2} = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun σ ⟨hfree, hcard⟩ ↦ ?_
    rw [isFreeSimplex_top_iff] at hfree; rw [hfree, Finset.card_fin] at hcard; omega
  rw [freeSimplexCount_def, heq, Set.ncard_empty]

/-- The filled triangle `Δ²₃ = ⊤` on `Fin 3` has `1` free `2`-simplex (namely `Finset.univ`). -/
@[simp, grind =]
theorem freeSimplexCount_top_fin_three_two :
    (⊤ : AbstractSimplicialComplex (Fin 3)).freeSimplexCount 2 = 1 := by
  have heq :
      {σ : Finset (Fin 3) |
        (⊤ : AbstractSimplicialComplex (Fin 3)).IsFreeSimplex σ ∧ σ.card = 3} =
        {(Finset.univ : Finset (Fin 3))} := by
    ext σ; simp only [Set.mem_ofPred_eq, isFreeSimplex_top_iff, Set.mem_singleton_iff]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by rw [h, Finset.card_fin]⟩⟩
  rw [freeSimplexCount_def, heq, Set.ncard_singleton]

private theorem faceCount_standardSuccSimplexBoundary_one_one :
    (standardSuccSimplexBoundary 1).faceCount 1 = 3 := by
  rw [faceCount_def, PreAbstractSimplicialComplex.faceCount_def]
  have heq :
      {σ : Finset (Fin 3) |
          σ ∈ (standardSuccSimplexBoundary 1).toPreAbstractSimplicialComplex ∧ σ.card = 1 + 1} =
        {σ : Finset (Fin 3) | (standardSuccSimplexBoundary 1).IsFreeSimplex σ ∧ σ.card = 2} := by
    ext σ
    simp only [Set.mem_ofPred_eq, mem_toPreAbstractSimplicialComplex,
      isFreeSimplex_standardSuccSimplexBoundary_iff]
    exact ⟨fun h ↦ ⟨h.2, h.2⟩, fun h ↦ ⟨(isFreeSimplex_iff.mp
      (isFreeSimplex_standardSuccSimplexBoundary_iff.mpr h.1)).1, h.2⟩⟩
  rw [heq, ← freeSimplexCount_def, freeSimplexCount_standardSuccSimplexBoundary_one]

private theorem faceCount_standardSuccSimplexBoundary_one_two :
    (standardSuccSimplexBoundary 1).faceCount 2 = 0 := by
  refine faceCount_eq_zero_of_bound (d := 2) (fun σ hσ ↦ ?_) (le_refl 2)
  have hlt := Finset.card_lt_card (mem_standardSuccSimplexBoundary_iff.mp hσ).2
  rw [Finset.card_fin] at hlt; omega

/-- Sharpness witness for `freeSimplexCount_le_cocycleRank`: on `S¹₃`, the `1`-st cocycle rank
equals `3 = f_1^{\mathrm{free}}(S¹₃)` over every division ring `𝔽`. -/
theorem cocycleRank_standardSuccSimplexBoundary_one_one (𝔽 : Type v) [DivisionRing 𝔽] :
    (standardSuccSimplexBoundary 1).cocycleRank 𝔽 1 = 3 := by
  have hle := finrank_range_boundary_le_faceCount_succ (K := standardSuccSimplexBoundary 1) 𝔽 1
  rw [faceCount_standardSuccSimplexBoundary_one_two] at hle
  rw [cocycleRank_def, faceCount_standardSuccSimplexBoundary_one_one, Nat.eq_zero_of_le_zero hle,
    Nat.sub_zero]

private theorem faceCount_top_fin_three (k : ℕ) :
    (⊤ : AbstractSimplicialComplex (Fin 3)).faceCount k = (3 : ℕ).choose (k + 1) := by
  have htop : (⊤ : AbstractSimplicialComplex (Fin 3)).toPreAbstractSimplicialComplex =
      PreAbstractSimplicialComplex.simplex (Finset.univ : Finset (Fin 3)) := by
    refine SetLike.ext fun σ ↦ ?_
    rw [mem_toPreAbstractSimplicialComplex, TauCeti.AbstractSimplicialComplex.mem_top_iff,
      PreAbstractSimplicialComplex.mem_simplex]
    exact ⟨fun h ↦ ⟨h, Finset.subset_univ σ⟩, fun h ↦ h.1⟩
  rw [faceCount_def, htop, PreAbstractSimplicialComplex.faceCount_simplex, Finset.card_fin]

/-- Strictness witness for `freeSimplexCount_le_cocycleRank`: on `Δ²₃ = ⊤` on `Fin 3`, the `1`-st
cocycle rank equals `2 > 0 = f_1^{\mathrm{free}}(Δ²₃)` over every division ring `𝔽`. -/
theorem cocycleRank_top_fin_three_one (𝔽 : Type v) [DivisionRing 𝔽] :
    (⊤ : AbstractSimplicialComplex (Fin 3)).cocycleRank 𝔽 1 = 2 := by
  let K : AbstractSimplicialComplex (Fin 3) := ⊤
  have h0 := K.faceCount_eq_bettiNumber_add_boundaryRanks 𝔽 0
  have hout0 := finrank_range_orderedOutBoundary_zero (K := K) 𝔽
  have hf0 : K.faceCount 0 = 3 := by rw [faceCount_top_fin_three]; decide
  have hb0 : K.bettiNumber 𝔽 0 = 1 := bettiNumber_top_fin_three_zero 𝔽
  have h1 := K.cocycleRank_eq_bettiNumber_add_outBoundaryRank 𝔽 1
  have hb1 : K.bettiNumber 𝔽 1 = 0 := bettiNumber_top_fin_three_one 𝔽
  have hout1 : Module.finrank 𝔽 (LinearMap.range (K.orderedOutBoundary 𝔽 1)) =
      Module.finrank 𝔽 (LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) 𝔽 0)) :=
    rfl
  change K.cocycleRank 𝔽 1 = 2; omega

/-- Sharpness witness in degree `2`: on `Δ²₃ = ⊤` on `Fin 3`, the `2`-nd cocycle rank equals
`1 = f_2^{\mathrm{free}}(Δ²₃)` over every division ring `𝔽`. -/
theorem cocycleRank_top_fin_three_two (𝔽 : Type v) [DivisionRing 𝔽] :
    (⊤ : AbstractSimplicialComplex (Fin 3)).cocycleRank 𝔽 2 = 1 := by
  let K : AbstractSimplicialComplex (Fin 3) := ⊤
  have hf2 : K.faceCount 2 = 1 := by rw [faceCount_top_fin_three]; decide
  have hf3 : K.faceCount 3 = 0 := by rw [faceCount_top_fin_three]; decide
  have hle := finrank_range_boundary_le_faceCount_succ (K := K) 𝔽 2
  rw [hf3] at hle
  change K.cocycleRank 𝔽 2 = 1
  rw [cocycleRank_def, hf2, Nat.eq_zero_of_le_zero hle, Nat.sub_zero]

/-- Non-vacuity witness on `Fin 3`: there exists an abstract simplicial complex on `Fin 3` with
positively many free `1`-simplices (namely `S¹₃`). -/
theorem exists_freeSimplexCount_one_pos_fin_three :
    ∃ K : AbstractSimplicialComplex (Fin 3), 0 < K.freeSimplexCount 1 :=
  ⟨standardSuccSimplexBoundary 1, by simp⟩

/-- Non-tautology witness on `Fin 3`: there exists an abstract simplicial complex on `Fin 3` with
no free `1`-simplices (namely `Δ²₃ = ⊤`). -/
theorem exists_freeSimplexCount_one_eq_zero_fin_three :
    ∃ K : AbstractSimplicialComplex (Fin 3), K.freeSimplexCount 1 = 0 :=
  ⟨⊤, freeSimplexCount_top_fin_three_one⟩

end Witnesses

end AbstractSimplicialComplex
