module

public import PaperLib.Analysis.PotentialTheory.BalayageSpace.Basic
public import PaperLib.Combinatorics.DenseGraphLimits.ChatterjeeVaradhan
public import PaperLib.Combinatorics.DenseGraphLimits.ColorBuckets
public import PaperLib.Combinatorics.DenseGraphLimits.StochasticBlockModel
public import TauCeti.Combinatorics.DenseGraphLimits.StepGraphon.Regularity

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import TauCeti.Combinatorics.DenseGraphLimits.CutMetric.Pullback.Basic
import TauCeti.Combinatorics.DenseGraphLimits.CutMetric.Triangle
import TauCeti.Combinatorics.DenseGraphLimits.StepGraphon.Average
import TauCeti.Combinatorics.DenseGraphLimits.StepGraphon.FiniteGraph.Basic
import TauCeti.Combinatorics.SimpleGraph.Finite
import TauCeti.Combinatorics.SimpleGraph.Measurable
import TauCeti.MeasureTheory.Constructions.UnitInterval

/-!
# Large Deviation Upper Bound for Stochastic Block Models

This module proves the closed-set large deviation upper bound for stochastic block models
`sbmQuotLaw (fun i ↦ n * α i) p` on `GraphonSpaceI` at inverse speed
`1 / (n * ∑ i, α i) ^ 2` with rate functional
`PaperLib.MeasureTheory.lscRegularization (stepMatrixRate αNN hαNN p)`:

1. **Diagonal-filled SBM graphon** (`sbmDiagFill`): modifying `finiteGraphGraphonOnFin G` on the
   diagonal `u = v` to match `1` wherever `p (sbmBlockOf a u) (sbmBlockOf a u) = 1` (and `0`
   otherwise) changes the cut norm by at most `1 / ∑ i, a i` while aligning zero-variance
   diagonal blocks (`p = 0` or `p = 1`) on the support of `sbmGraphLaw a p`.
2. **Block-refining weak regularity coloring** (`sbm_weak_regularity_coloring`) and
   **step-matrix rate evaluation** (`stepMatrixRate_stepGraphonAvg_sbmDiagFill_le`): iterating
   Frieze--Kannan weak regularity from `Finpartition.ofFibers (sbmBlockOf (fun i ↦ n * α i))`
   yields a coloring `c : Fin N → Fin Kmax` refining `sbmBlockOf` via `β : Fin Kmax → Fin k`
   (`Kmax = k * 4 ^ ⌈1 / (δ / 2) ^ 2⌉`), whose pulled-back block average lies within cut distance
   `1 / N + δ / 2` of `finiteGraphGraphon G` and satisfies the `(0, 1)`-filtered `bernoulliRate`
   bound.
3. **Color-bucket SBM probability bound** (`measureReal_sbmGraphLaw_colorBucketGraphs_le`):
   decomposing `sbmGraphLaw a p` over `upperColorPairs Kmax`, with factor `1` on `{0, 1}` buckets
   and `binomial_le_exp_neg_two_mul_bernoulliRate` on `(0, 1)` buckets.
4. **Closed-set LDP upper bound** (`hasLDP_upperBound_sbmQuotLaw`): combining compactness in
   `GraphonSpaceI`, uniform diagonal regularization, and the union bound over `(c, β, m₀)` on the
   support of `sbmGraphLaw`.

## Main declarations

- `DenseGraphLimits.sbmDiagFill`, `DenseGraphLimits.sbmDiagFill_apply`,
  `DenseGraphLimits.cutNorm_sbmDiagFill_sub_finiteGraphGraphonOnFin_le`
- `DenseGraphLimits.sbm_weak_regularity_coloring`,
  `DenseGraphLimits.stepMatrixRate_stepGraphonAvg_sbmDiagFill_le`
- `DenseGraphLimits.measureReal_sbmGraphLaw_colorBucketGraphs_le`
- `DenseGraphLimits.hasLDP_upperBound_sbmQuotLaw`
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set
open TauCeti.DenseGraphLimits TauCeti.Probability TauCeti.unitInterval
open scoped ENNReal NNReal Topology unitInterval

namespace DenseGraphLimits

/-! ### 1. Diagonal-filled graphon for stochastic block models -/

/-- Diagonal-filled graphon `sbmDiagFill a p G` on `(Fin (∑ i, a i), uniformOn Set.univ)`: agrees
with `finiteGraphGraphonOnFin G` off the diagonal, and equals `1` on `(u, u)` iff
`p (sbmBlockOf a u) (sbmBlockOf a u) = 1`. -/
def sbmDiagFill {k : ℕ} (a : Fin k → ℕ) (p : Fin k → Fin k → I)
    (G : SimpleGraph (Fin (∑ i : Fin k, a i))) [DecidableRel G.Adj]
    [NeZero (∑ i : Fin k, a i)] :
    Graphon (Fin (∑ i : Fin k, a i)) (uniformOn Set.univ) where
  toFun u v :=
    if u = v then (if p (sbmBlockOf a u) (sbmBlockOf a u) = 1 then 1 else 0)
    else if G.Adj u v then 1 else 0
  symm' u v := by
    by_cases huv : u = v
    · subst huv; simp
    · simp [huv, Ne.symm huv, G.adj_comm]
  meas' := measurable_of_finite _
  bdd' := ⟨1, fun u v ↦ by split_ifs <;> norm_num⟩
  mem01' u v := by split_ifs <;> simp

/-- Pointwise evaluation of `sbmDiagFill`. -/
@[simp] theorem sbmDiagFill_apply {k : ℕ} (a : Fin k → ℕ) (p : Fin k → Fin k → I)
    (G : SimpleGraph (Fin (∑ i : Fin k, a i))) [DecidableRel G.Adj]
    [NeZero (∑ i : Fin k, a i)] (u v : Fin (∑ i : Fin k, a i)) :
    sbmDiagFill a p G u v =
      if u = v then (if p (sbmBlockOf a u) (sbmBlockOf a u) = 1 then 1 else 0)
      else if G.Adj u v then 1 else 0 := by
  rw [sbmDiagFill]; rfl

/-- `sbmDiagFill a p G` differs from `finiteGraphGraphonOnFin G` in cut norm by at most
`1 / ∑ i, a i`. -/
theorem cutNorm_sbmDiagFill_sub_finiteGraphGraphonOnFin_le {k : ℕ} (a : Fin k → ℕ)
    (p : Fin k → Fin k → I) (G : SimpleGraph (Fin (∑ i : Fin k, a i)))
    [DecidableRel G.Adj] [NeZero (∑ i : Fin k, a i)] :
    cutNorm (uniformOn (Set.univ : Set (Fin (∑ i : Fin k, a i))))
        ((sbmDiagFill a p G).toSymmKernel - (finiteGraphGraphonOnFin G).toSymmKernel) ≤
      1 / ((∑ i : Fin k, a i : ℕ) : ℝ) := by
  let N : ℕ := ∑ i : Fin k, a i
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  refine cutNorm_le (uniformOn (Set.univ : Set (Fin N))) fun S _ T _ ↦ ?_
  let A : Finset (Fin N) := S.toFinite.toFinset
  let B : Finset (Fin N) := T.toFinite.toFinset
  rw [show S = (A : Set (Fin N)) from S.toFinite.coe_toFinset.symm,
    show T = (B : Set (Fin N)) from T.toFinite.coe_toFinset.symm,
    SymmKernel.rectIntegral_uniformOn_univ, Fintype.card_fin]
  let diff (u v : Fin N) : ℝ :=
    ((sbmDiagFill a p G).toSymmKernel - (finiteGraphGraphonOnFin G).toSymmKernel) u v
  have hdiff_ne : ∀ u v : Fin N, u ≠ v → diff u v = 0 := fun u v huv ↦ by
    simp only [diff, SymmKernel.coe_sub, Pi.sub_apply, Graphon.coe_toSymmKernel,
      finiteGraphGraphonOnFin_apply]
    rw [sbmDiagFill_apply, ite_eq_right_iff.mpr fun h ↦ absurd h huv]
    split_ifs <;> simp
  have hdiff_diag : ∀ u : Fin N, |diff u u| ≤ 1 := fun u ↦ by
    have hna : ¬ G.Adj u u := G.loopless.irrefl u
    simp only [diff, SymmKernel.coe_sub, Pi.sub_apply, Graphon.coe_toSymmKernel,
      finiteGraphGraphonOnFin_apply, ↓reduceIte, hna, sub_zero]
    rw [sbmDiagFill_apply]; simp only [↓reduceIte]
    split_ifs <;> norm_num
  have hsum_eq : (∑ u ∈ A, ∑ v ∈ B, diff u v) = ∑ u ∈ A ∩ B, diff u u := by
    calc (∑ u ∈ A, ∑ v ∈ B, diff u v)
        = ∑ u ∈ A, if u ∈ B then diff u u else 0 := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          by_cases huB : u ∈ B
          · rw [ite_eq_left_iff.mpr (fun h ↦ absurd huB h),
              Finset.sum_eq_single u (fun v _ hvu ↦ hdiff_ne u v hvu.symm)
                (fun h ↦ absurd huB h)]
          · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h huB)]
            exact Finset.sum_eq_zero fun v hv ↦ hdiff_ne u v (fun h ↦ huB (h ▸ hv))
      _ = ∑ u ∈ A ∩ B, diff u u := by
          rw [← Finset.sum_filter]
          refine Finset.sum_congr (by ext u; simp [Finset.mem_inter, Finset.mem_filter])
            fun _ _ ↦ rfl
  have habs_sum : |∑ u ∈ A, ∑ v ∈ B, diff u v| ≤ N := by
    rw [hsum_eq]
    calc |∑ u ∈ A ∩ B, diff u u| ≤ ∑ u ∈ A ∩ B, |diff u u| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _u ∈ A ∩ B, (1 : ℝ) := Finset.sum_le_sum fun u _ ↦ hdiff_diag u
      _ = ((A ∩ B).card : ℝ) := by simp
      _ ≤ (N : ℝ) := by exact_mod_cast (A ∩ B).card_le_univ.trans_eq (Fintype.card_fin N)
  rw [abs_div, abs_of_nonneg (sq_nonneg (N : ℝ)), div_le_div_iff₀ (sq_pos_of_pos hN_pos) hN_pos]
  nlinarith

/-! ### 2. Block-refining weak regularity coloring and rate evaluation -/

private lemma ofFibers_coloring_eq_finpartition {n Kmax : ℕ}
    (P : Finpartition (Set.univ : Set (Fin n))) (hP : P.parts.card ≤ Kmax) :
    let c : Fin n → Fin Kmax :=
      fun v ↦ Fin.castLE hP (P.parts.equivFin (P.indexedPartition.index v))
    Finpartition.ofFibers c = P := by
  intro c; ext s
  have hc_inj : Function.Injective (fun p : P.parts ↦ Fin.castLE hP (P.parts.equivFin p)) :=
    (Fin.castLE_injective hP).comp P.parts.equivFin.injective
  rw [Finpartition.mem_ofFibers_parts]
  constructor
  · rintro ⟨x, rfl⟩
    have hpre : c ⁻¹' {c x} = (P.indexedPartition.index x : Set (Fin n)) := by
      ext y; simp only [Set.mem_preimage, Set.mem_singleton_iff, c, hc_inj.eq_iff]
      exact P.indexedPartition.mem_iff_index_eq.symm
    exact hpre ▸ (P.indexedPartition.index x).2
  · intro hs
    obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.2 (P.ne_bot hs)
    have hidx : P.indexedPartition.index x = ⟨s, hs⟩ := P.indexedPartition.mem_iff_index_eq.1 hx
    refine ⟨x, ?_⟩
    ext y; simp only [Set.mem_preimage, Set.mem_singleton_iff, c, hc_inj.eq_iff, hidx]
    exact P.indexedPartition.mem_iff_index_eq.symm

private lemma card_parts_ofFibers_le {N k : ℕ} (f : Fin N → Fin k) :
    (Finpartition.ofFibers f).parts.card ≤ k := by
  classical
  have hsub : (Finpartition.ofFibers f).parts ⊆
      (Finset.univ : Finset (Fin k)).image (fun i ↦ f ⁻¹' {i}) := by
    intro s hs; obtain ⟨x, rfl⟩ := Finpartition.mem_ofFibers_parts.1 hs
    exact Finset.mem_image.2 ⟨f x, Finset.mem_univ _, rfl⟩
  exact (Finset.card_le_card hsub).trans ((Finset.card_image_le).trans (by simp))

/-- **Block-refining weak regularity coloring**: starting from
`Finpartition.ofFibers (sbmBlockOf (fun i ↦ n * α i))`, Frieze--Kannan weak regularity gives
`c : Fin N → Fin Kmax` (`Kmax = k * 4 ^ ⌈1 / (δ / 2) ^ 2⌉`) and `β : Fin Kmax → Fin k` with
`sbmBlockOf a v = β (c v)` whose pulled-back block-average graphon of `sbmDiagFill` approximates
`finiteGraphGraphon G` within `1 / N + δ / 2` in cut distance. -/
theorem sbm_weak_regularity_coloring {k n : ℕ} (_hn : 0 < n) (α : Fin k → ℕ) (hα : α ≠ 0)
    [NeZero (∑ i : Fin k, n * α i)] (p : Fin k → Fin k → I) {δ : ℝ} (hδ : 0 < δ)
    (G : SimpleGraph (Fin (∑ i : Fin k, n * α i))) [DecidableRel G.Adj] :
    let a : Fin k → ℕ := fun i ↦ n * α i
    let N : ℕ := ∑ i : Fin k, a i
    let Kmax : ℕ := k * 4 ^ Nat.ceil (1 / (δ / 2) ^ 2)
    ∃ (c : Fin N → Fin Kmax) (β : Fin Kmax → Fin k),
      (∀ v : Fin N, sbmBlockOf a v = β (c v)) ∧
      cutDist (finiteGraphGraphon G)
        ((stepGraphonAvg (Finpartition.ofFibers c)
          (fun s _ ↦ s.to_countable.measurableSet) (sbmDiagFill a p G)).comap
          (cellFin N) measurable_cellFin volume) ≤
        1 / (N : ℝ) + δ / 2 := by
  classical
  intro a N Kmax
  let M : ℕ := Nat.ceil (1 / (δ / 2) ^ 2)
  have hδ2 : 0 < δ / 2 := half_pos hδ
  have hM_ceil : 1 / (δ / 2) ^ 2 ≤ (M : ℝ) := Nat.le_ceil _
  have hM1 : 1 ≤ M := by
    have hone : (0 : ℝ) < 1 / (δ / 2) ^ 2 := by positivity
    have hMpos : 0 < M := by exact_mod_cast lt_of_lt_of_le hone hM_ceil
    omega
  have hMsub : M - 1 + 1 = M := Nat.sub_add_cancel hM1
  let μ : Measure (Fin N) := uniformOn Set.univ
  let P₀ : Finpartition (Set.univ : Set (Fin N)) := Finpartition.ofFibers (sbmBlockOf a)
  have hP₀ : ∀ s ∈ P₀.parts, MeasurableSet s := fun s _ ↦ s.to_countable.measurableSet
  have hP₀_card : P₀.parts.card ≤ k := card_parts_ofFibers_le (sbmBlockOf a)
  obtain ⟨Q, hQ, hQP, hQcard, hgood | henergy⟩ :=
    exists_partition_cutNorm_le_or_energy_add_mul_sq_lt μ (sbmDiagFill a p G) hδ2.le (M - 1) P₀ hP₀
  · have hQ_le_Kmax : Q.parts.card ≤ Kmax := by
      calc Q.parts.card ≤ 4 ^ (M - 1 + 1) * P₀.parts.card := hQcard
        _ = 4 ^ M * P₀.parts.card := by rw [hMsub]
        _ ≤ 4 ^ M * k := Nat.mul_le_mul_left _ hP₀_card
        _ = Kmax := by dsimp [Kmax, M]; ring
    let c : Fin N → Fin Kmax :=
      fun v ↦ Fin.castLE hQ_le_Kmax (Q.parts.equivFin (Q.indexedPartition.index v))
    have hfib : Finpartition.ofFibers c = Q := ofFibers_coloring_eq_finpartition Q hQ_le_Kmax
    have hconst_blk : ∀ u v : Fin N, c u = c v → sbmBlockOf a u = sbmBlockOf a v := by
      intro u v huv
      have hc_inj : Function.Injective
          (fun q : Q.parts ↦ Fin.castLE hQ_le_Kmax (Q.parts.equivFin q)) :=
        (Fin.castLE_injective hQ_le_Kmax).comp Q.parts.equivFin.injective
      have hidx : Q.indexedPartition.index u = Q.indexedPartition.index v := hc_inj huv
      have huQ : u ∈ (Q.indexedPartition.index u : Set (Fin N)) := Q.indexedPartition.mem_index u
      have hvQ : v ∈ (Q.indexedPartition.index u : Set (Fin N)) :=
        hidx ▸ Q.indexedPartition.mem_index v
      obtain ⟨p₀, hp₀, hsub⟩ := hQP (Q.indexedPartition.index u).2
      obtain ⟨w, hw⟩ := Finpartition.mem_ofFibers_parts.1 hp₀
      have huP : u ∈ (sbmBlockOf a) ⁻¹' {sbmBlockOf a w} := hw ▸ hsub huQ
      have hvP : v ∈ (sbmBlockOf a) ⁻¹' {sbmBlockOf a w} := hw ▸ hsub hvQ
      exact (Set.mem_singleton_iff.1 huP).trans (Set.mem_singleton_iff.1 hvP).symm
    obtain ⟨i₀, _⟩ := Function.ne_iff.1 hα
    let β : Fin Kmax → Fin k :=
      fun b ↦ if hb : ∃ v : Fin N, c v = b then sbmBlockOf a hb.choose else i₀
    have hcompat : ∀ v : Fin N, sbmBlockOf a v = β (c v) := fun v ↦ by
      have hex : ∃ w : Fin N, c w = c v := ⟨v, rfl⟩
      dsimp only [β]; rw [dite_eq_left_of_eq_true (eq_true hex)]
      exact (hconst_blk hex.choose v hex.choose_spec).symm
    have hstep_eq :
        stepGraphonAvg (Finpartition.ofFibers c)
          (fun s _ ↦ s.to_countable.measurableSet) (sbmDiagFill a p G) =
        stepGraphonAvg Q hQ (sbmDiagFill a p G) := by
      have hgen : ∀ {P₁ P₂ : Finpartition (Set.univ : Set (Fin N))}
          (h₁ : ∀ s ∈ P₁.parts, MeasurableSet s) (h₂ : ∀ s ∈ P₂.parts, MeasurableSet s),
          P₁ = P₂ → stepGraphonAvg P₁ h₁ (sbmDiagFill a p G) =
            stepGraphonAvg P₂ h₂ (sbmDiagFill a p G) := fun _ _ h ↦ by subst h; rfl
      exact hgen _ _ hfib
    refine ⟨c, β, hcompat, ?_⟩
    rw [finiteGraphGraphon_eq_comap G,
      cutDist_comap_right _ _ measurePreserving_cellFin, cutDist_comm,
      cutDist_comap_right _ _ measurePreserving_cellFin, cutDist_comm]
    calc cutDist (finiteGraphGraphonOnFin G)
          (stepGraphonAvg (Finpartition.ofFibers c)
            (fun s _ ↦ s.to_countable.measurableSet) (sbmDiagFill a p G))
        ≤ cutDist (finiteGraphGraphonOnFin G) (sbmDiagFill a p G) +
            cutDist (sbmDiagFill a p G)
              (stepGraphonAvg (Finpartition.ofFibers c)
                (fun s _ ↦ s.to_countable.measurableSet) (sbmDiagFill a p G)) :=
            cutDist_triangle _ _ _
      _ ≤ cutNorm μ ((sbmDiagFill a p G).toSymmKernel - (finiteGraphGraphonOnFin G).toSymmKernel) +
            cutNorm μ ((sbmDiagFill a p G).toSymmKernel -
              (stepGraphonAvg Q hQ (sbmDiagFill a p G)).toSymmKernel) := by
            refine add_le_add ?_ ?_
            · rw [cutDist_comm]; exact cutDist_le_cutNorm_sub _ _
            · rw [hstep_eq]; exact cutDist_le_cutNorm_sub _ _
      _ ≤ 1 / (N : ℝ) + δ / 2 :=
            add_le_add (cutNorm_sbmDiagFill_sub_finiteGraphGraphonOnFin_le a p G) hgood
  · have hQenergy := graphonPartitionEnergy_le_one μ Q hQ (sbmDiagFill a p G)
    have hP₀energy := graphonPartitionEnergy_nonneg μ P₀ hP₀ (sbmDiagFill a p G)
    have hM_mul : 1 ≤ ((M - 1 + 1 : ℕ) : ℝ) * (δ / 2) ^ 2 := by
      calc (1 : ℝ) = (1 / (δ / 2) ^ 2) * (δ / 2) ^ 2 := by field_simp
        _ ≤ ((M - 1 + 1 : ℕ) : ℝ) * (δ / 2) ^ 2 := by
            rw [hMsub]; exact mul_le_mul_of_nonneg_right hM_ceil (sq_nonneg _)
    linarith

private lemma edgeWeight_sbmWeightedGraph_of_compat {k Kmax : ℕ} {a : Fin k → ℕ}
    {p : Fin k → Fin k → I} (hp : ∀ i j : Fin k, p i j = p j i)
    {c : Fin (∑ i : Fin k, a i) → Fin Kmax} {β : Fin Kmax → Fin k}
    (hcompat : ∀ v, sbmBlockOf a v = β (c v))
    {q : Fin Kmax × Fin Kmax} {e : Sym2 (Fin (∑ i : Fin k, a i))}
    (he : e ∈ colorBucketEdges c q) :
    edgeWeight (sbmWeightedGraph a p) e = (p (β q.1) (β q.2) : ℝ) := by
  have he_top : e ∈ (⊤ : SimpleGraph _).edgeFinset := (mem_colorBucketEdges.1 he).1
  have hcol : edgeColorPair c e = q := (mem_colorBucketEdges.1 he).2
  have hnd : ¬ e.IsDiag :=
    SimpleGraph.not_isDiag_of_mem_edgeSet _ (SimpleGraph.mem_edgeFinset.1 he_top)
  induction e using Sym2.ind with | _ u v =>
    have huv : u ≠ v := by simpa [Sym2.IsDiag] using hnd
    rw [edgeWeight_mk, sbmWeightedGraph_weight_of_ne_symm a hp huv, hcompat u, hcompat v]
    rw [edgeColorPair_mk, Prod.mk.injEq] at hcol
    rcases le_total (c u) (c v) with hle | hle
    · rw [min_eq_left hle, max_eq_right hle] at hcol; rw [hcol.1, hcol.2]
    · rw [min_eq_right hle, max_eq_left hle] at hcol; rw [← hcol.1, ← hcol.2, hp]

private lemma card_inter_colorBucketEdges_eq_zero_of_sbm_ne_zero {k Kmax : ℕ} (a : Fin k → ℕ)
    {p : Fin k → Fin k → I} (hp : ∀ i j : Fin k, p i j = p j i)
    (c : Fin (∑ i : Fin k, a i) → Fin Kmax) (β : Fin Kmax → Fin k)
    (hcompat : ∀ v, sbmBlockOf a v = β (c v))
    (G : SimpleGraph (Fin (∑ i : Fin k, a i))) [DecidableRel G.Adj]
    (hG : sbmGraphLaw a p {G} ≠ 0) {q : Fin Kmax × Fin Kmax}
    (hp0 : (p (β q.1) (β q.2) : ℝ) = 0) :
    (G.edgeFinset ∩ colorBucketEdges c q).card = 0 := by
  classical
  rw [sbmGraphLaw_singleton, ne_eq, ENNReal.ofReal_eq_zero, not_le, roundingWeight_def] at hG
  have hpos := pos_of_mul_pos_left hG (Finset.prod_nonneg fun e _ ↦
    sub_nonneg.2 (edgeWeight_le_one (sbmWeightedGraph a p) e))
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro e he
  have hfac : edgeWeight (sbmWeightedGraph a p) e = 0 :=
    (edgeWeight_sbmWeightedGraph_of_compat hp hcompat (Finset.mem_inter.1 he).2).trans hp0
  linarith [Finset.prod_eq_zero (Finset.mem_inter.1 he).1 hfac]

private lemma card_inter_colorBucketEdges_eq_of_sbm_ne_zero {k Kmax : ℕ} (a : Fin k → ℕ)
    {p : Fin k → Fin k → I} (hp : ∀ i j : Fin k, p i j = p j i)
    (c : Fin (∑ i : Fin k, a i) → Fin Kmax) (β : Fin Kmax → Fin k)
    (hcompat : ∀ v, sbmBlockOf a v = β (c v))
    (G : SimpleGraph (Fin (∑ i : Fin k, a i))) [DecidableRel G.Adj]
    (hG : sbmGraphLaw a p {G} ≠ 0) {q : Fin Kmax × Fin Kmax}
    (hp1 : (p (β q.1) (β q.2) : ℝ) = 1) :
    (G.edgeFinset ∩ colorBucketEdges c q).card = (colorBucketEdges c q).card := by
  rw [sbmGraphLaw_singleton, ne_eq, ENNReal.ofReal_eq_zero, not_le, roundingWeight_def] at hG
  have hpos := pos_of_mul_pos_right hG (Finset.prod_nonneg fun e _ ↦
    edgeWeight_nonneg (sbmWeightedGraph a p) e)
  have hsub : colorBucketEdges c q ⊆ G.edgeFinset := by
    intro e he; by_contra heG
    have he_sdiff : e ∈ (⊤ : SimpleGraph _).edgeFinset \ G.edgeFinset :=
      Finset.mem_sdiff.2 ⟨colorBucketEdges_subset_top c q he, heG⟩
    have hfac : 1 - edgeWeight (sbmWeightedGraph a p) e = 0 := by
      rw [edgeWeight_sbmWeightedGraph_of_compat hp hcompat he, hp1, sub_self]
    have hprod0 : ∏ x ∈ (⊤ : SimpleGraph _).edgeFinset \ G.edgeFinset,
        (1 - edgeWeight (sbmWeightedGraph a p) x) = 0 :=
      Finset.prod_eq_zero (f := fun x ↦ 1 - edgeWeight (sbmWeightedGraph a p) x) he_sdiff hfac
    linarith
  rw [Finset.inter_eq_right.2 hsub]

private lemma adj_iff_of_sbm_ne_zero {k : ℕ} (a : Fin k → ℕ)
    {p : Fin k → Fin k → I} (hp : ∀ i j : Fin k, p i j = p j i)
    (G : SimpleGraph (Fin (∑ i : Fin k, a i)))
    (hG : sbmGraphLaw a p {G} ≠ 0) {u v : Fin (∑ i : Fin k, a i)} :
    (G.Adj u v → (p (sbmBlockOf a u) (sbmBlockOf a v) : ℝ) ≠ 0) ∧
    (u ≠ v → ¬ G.Adj u v → (p (sbmBlockOf a u) (sbmBlockOf a v) : ℝ) ≠ 1) := by
  classical
  rw [sbmGraphLaw_singleton, ne_eq, ENNReal.ofReal_eq_zero, not_le, roundingWeight_def] at hG
  have hpos1 := pos_of_mul_pos_left hG (Finset.prod_nonneg fun e _ ↦
    sub_nonneg.2 (edgeWeight_le_one (sbmWeightedGraph a p) e))
  have hpos2 := pos_of_mul_pos_right hG (Finset.prod_nonneg fun e _ ↦
    edgeWeight_nonneg (sbmWeightedGraph a p) e)
  constructor
  · intro hadj hp0
    have hfac : edgeWeight (sbmWeightedGraph a p) s(u, v) = 0 := by
      rw [edgeWeight_mk, sbmWeightedGraph_weight_of_ne_symm a hp (G.ne_of_adj hadj), hp0]
    linarith [Finset.prod_eq_zero (SimpleGraph.mem_edgeFinset.2 hadj) hfac]
  · intro huv hnad hp1
    have hes : s(u, v) ∈ (⊤ : SimpleGraph _).edgeFinset \ G.edgeFinset :=
      Finset.mem_sdiff.2 ⟨SimpleGraph.mem_edgeFinset.2 huv,
        fun h ↦ hnad (SimpleGraph.mem_edgeFinset.1 h)⟩
    have hfac : 1 - edgeWeight (sbmWeightedGraph a p) s(u, v) = 0 := by
      rw [edgeWeight_mk, sbmWeightedGraph_weight_of_ne_symm a hp huv, hp1, sub_self]
    have hprod0 : ∏ x ∈ (⊤ : SimpleGraph _).edgeFinset \ G.edgeFinset,
        (1 - edgeWeight (sbmWeightedGraph a p) x) = 0 := by
      convert Finset.prod_eq_zero (f := fun x ↦ 1 - edgeWeight (sbmWeightedGraph a p) x) hes hfac
    linarith

private lemma stepGraphonAvg_sbmDiagFill_block_eq {k n Kmax : ℕ} (_hn : 0 < n)
    (α : Fin k → ℕ) (_hα : α ≠ 0) [NeZero (∑ i : Fin k, n * α i)]
    {p : Fin k → Fin k → I} (hp : ∀ i j : Fin k, p i j = p j i)
    (c : Fin (∑ i : Fin k, n * α i) → Fin Kmax) (β : Fin Kmax → Fin k)
    (hcompat : ∀ v, sbmBlockOf (fun i ↦ n * α i) v = β (c v))
    (G : SimpleGraph (Fin (∑ i : Fin k, n * α i))) [DecidableRel G.Adj]
    (hG : sbmGraphLaw (fun i ↦ n * α i) p {G} ≠ 0)
    {a' b' : Fin Kmax} {u v : Fin (∑ i : Fin k, n * α i)}
    (hu : u ∈ colorPart c a') (hv : v ∈ colorPart c b') :
    let a := fun i ↦ n * α i
    let hfib : ∀ s ∈ (Finpartition.ofFibers c).parts, MeasurableSet s :=
      fun s _ ↦ s.to_countable.measurableSet
    ((p (β a') (β b') : ℝ) = 0 →
      stepGraphonAvg (Finpartition.ofFibers c) hfib (sbmDiagFill a p G) u v = 0) ∧
    ((p (β a') (β b') : ℝ) = 1 →
      stepGraphonAvg (Finpartition.ofFibers c) hfib (sbmDiagFill a p G) u v = 1) ∧
    ((p (β a') (β b') : ℝ) ∈ Set.Ioo 0 1 →
      stepGraphonAvg (Finpartition.ofFibers c) hfib (sbmDiagFill a p G) u v =
        (orderedPairEdges G (colorPart c a') (colorPart c b') : ℝ) /
          ((colorPart c a').card * (colorPart c b').card : ℝ)) := by
  let a := fun i ↦ n * α i
  let N := ∑ i : Fin k, a i
  let A := colorPart c a'
  let B := colorPart c b'
  have hAp : (A : Set (Fin N)) ∈ (Finpartition.ofFibers c).parts :=
    Finpartition.mem_ofFibers_parts.2 ⟨u, by ext w; simp [A, mem_colorPart.1 hu]⟩
  have hBp : (B : Set (Fin N)) ∈ (Finpartition.ofFibers c).parts :=
    Finpartition.mem_ofFibers_parts.2 ⟨v, by ext w; simp [B, mem_colorPart.1 hv]⟩
  let hfib : ∀ s ∈ (Finpartition.ofFibers c).parts, MeasurableSet s :=
    fun s _ ↦ s.to_countable.measurableSet
  have havg : stepGraphonAvg (Finpartition.ofFibers c) hfib (sbmDiagFill a p G) u v =
      ⨍ z in (A : Set (Fin N)) ×ˢ (B : Set (Fin N)),
        sbmDiagFill a p G z.1 z.2 ∂((uniformOn Set.univ).prod (uniformOn Set.univ)) :=
    stepGraphonAvg_apply (Finpartition.ofFibers c) hfib (sbmDiagFill a p G)
      (p := ⟨A, hAp⟩) (q := ⟨B, hBp⟩) hu hv
  have hmeas_AB : MeasurableSet ((A : Set (Fin N)) ×ˢ (B : Set (Fin N))) :=
    (A : Set (Fin N)).to_countable.measurableSet.prod (B : Set (Fin N)).to_countable.measurableSet
  refine ⟨fun hp0 ↦ ?_, fun hp1 ↦ ?_, fun hpIoo ↦ ?_⟩
  · rw [havg]
    have hfun : ∀ z ∈ (A : Set (Fin N)) ×ˢ (B : Set (Fin N)), sbmDiagFill a p G z.1 z.2 = 0 := by
      rintro ⟨x, y⟩ ⟨hx, hy⟩
      have hbx : sbmBlockOf a x = β a' := (hcompat x).trans (congrArg β (mem_colorPart.1 hx))
      have hby : sbmBlockOf a y = β b' := (hcompat y).trans (congrArg β (mem_colorPart.1 hy))
      rw [sbmDiagFill_apply]
      by_cases hxy : x = y
      · subst hxy
        have h1 : p (sbmBlockOf a x) (sbmBlockOf a x) ≠ 1 := fun h ↦ by
          have : (p (β a') (β b') : ℝ) = 1 := by
            rw [← hbx, ← hby]; exact congrArg Subtype.val h
          linarith
        simp [h1]
      · have hnad : ¬ G.Adj x y := fun hadj ↦
          (adj_iff_of_sbm_ne_zero a hp G hG).1 hadj (by rw [hbx, hby]; exact hp0)
        simp [hxy, hnad]
    rw [setAverage_congr_fun hmeas_AB (ae_of_all _ hfun)]; simp
  · rw [havg]
    have hfun : ∀ z ∈ (A : Set (Fin N)) ×ˢ (B : Set (Fin N)), sbmDiagFill a p G z.1 z.2 = 1 := by
      rintro ⟨x, y⟩ ⟨hx, hy⟩
      have hbx : sbmBlockOf a x = β a' := (hcompat x).trans (congrArg β (mem_colorPart.1 hx))
      have hby : sbmBlockOf a y = β b' := (hcompat y).trans (congrArg β (mem_colorPart.1 hy))
      rw [sbmDiagFill_apply]
      by_cases hxy : x = y
      · subst hxy
        have h1 : p (sbmBlockOf a x) (sbmBlockOf a x) = 1 := Subtype.ext <| by
          have hab : β a' = β b' := hbx.symm.trans hby
          rw [hbx]; nth_rw 2 [hab]; exact hp1
        simp [h1]
      · have hadj : G.Adj x y := by
          by_contra hnad
          exact (adj_iff_of_sbm_ne_zero a hp G hG).2 hxy hnad (by rw [hbx, hby]; exact hp1)
        simp [hxy, hadj]
    rw [setAverage_congr_fun hmeas_AB (ae_of_all _ hfun)]
    have hmuA : (uniformOn (Set.univ : Set (Fin N))) (A : Set (Fin N)) ≠ 0 := fun h ↦ by
      have h0 := measure_mono_null (Set.singleton_subset_iff.2 hu) h
      simp [uniformOn_univ] at h0
    have hmuB : (uniformOn (Set.univ : Set (Fin N))) (B : Set (Fin N)) ≠ 0 := fun h ↦ by
      have h0 := measure_mono_null (Set.singleton_subset_iff.2 hv) h
      simp [uniformOn_univ] at h0
    exact setAverage_const (by rw [Measure.prod_prod]; exact mul_ne_zero hmuA hmuB)
      (measure_ne_top _ _) 1
  · rw [havg]
    have hfun : ∀ z ∈ (A : Set (Fin N)) ×ˢ (B : Set (Fin N)),
        sbmDiagFill a p G z.1 z.2 = finiteGraphGraphonOnFin G z.1 z.2 := by
      rintro ⟨x, y⟩ ⟨hx, hy⟩
      have hbx : sbmBlockOf a x = β a' := (hcompat x).trans (congrArg β (mem_colorPart.1 hx))
      have hby : sbmBlockOf a y = β b' := (hcompat y).trans (congrArg β (mem_colorPart.1 hy))
      rw [sbmDiagFill_apply, finiteGraphGraphonOnFin_apply]
      by_cases hxy : x = y
      · subst hxy
        have hne1 : p (sbmBlockOf a x) (sbmBlockOf a x) ≠ 1 := fun h ↦ by
          have hval : (p (β a') (β b') : ℝ) = 1 := by
            rw [← hbx, ← hby]; exact congrArg Subtype.val h
          linarith [hpIoo.2]
        simp [hne1]
      · simp [hxy]
    rw [setAverage_congr_fun hmeas_AB (ae_of_all _ hfun),
      ← stepGraphonAvg_apply (Finpartition.ofFibers c) hfib (finiteGraphGraphonOnFin G)
        (p := ⟨A, hAp⟩) (q := ⟨B, hBp⟩) hu hv,
      ← colorStepGraphon_def N Kmax c G, colorStepGraphon_apply,
      mem_colorPart.1 hu, mem_colorPart.1 hv]

private def colorBlockRateTerm {k Kmax N : ℕ} (p : Fin k → Fin k → I)
    (c : Fin N → Fin Kmax) (β : Fin Kmax → Fin k) (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (a' b' : Fin Kmax) : ℝ :=
  if (p (β a') (β b') : ℝ) ∈ Set.Ioo 0 1 then
    ((colorPart c a').card * (colorPart c b').card : ℝ) *
      bernoulliRate (p (β a') (β b') : ℝ)
        ((orderedPairEdges G (colorPart c a') (colorPart c b') : ℝ) /
          ((colorPart c a').card * (colorPart c b').card : ℝ))
  else 0

/-- **Step-matrix rate evaluation on `stepGraphonAvg (Finpartition.ofFibers c) (sbmDiagFill ...)`**:
when `sbmGraphLaw (n * α) p {G} ≠ 0` and `β (c v) = sbmBlockOf (n * α) v`, every `{0, 1}` block has
zero KL divergence and `stepMatrixRate` is bounded by the `(0, 1)`-filtered `bernoulliRate` sum. -/
theorem stepMatrixRate_stepGraphonAvg_sbmDiagFill_le {k n : ℕ} (hn : 0 < n)
    (α : Fin k → ℕ) (hα : α ≠ 0) [NeZero (∑ i : Fin k, n * α i)]
    (p : Fin k → Fin k → I) (hp : ∀ i j : Fin k, p i j = p j i)
    {Kmax : ℕ} (c : Fin (∑ i : Fin k, n * α i) → Fin Kmax) (β : Fin Kmax → Fin k)
    (hcompat : ∀ v, sbmBlockOf (fun i ↦ n * α i) v = β (c v))
    (G : SimpleGraph (Fin (∑ i : Fin k, n * α i))) [DecidableRel G.Adj]
    (hG : sbmGraphLaw (fun i ↦ n * α i) p {G} ≠ 0) :
    let a : Fin k → ℕ := fun i ↦ n * α i
    let N : ℕ := ∑ i : Fin k, a i
    let αNN : Fin k → ℝ≥0 := fun i ↦ (α i : ℝ≥0)
    let hαNN : αNN ≠ 0 := fun h ↦ hα (funext fun i ↦ Nat.cast_eq_zero.1 (congrFun h i))
    let Wavg : Graphon (Fin N) (uniformOn Set.univ) :=
      stepGraphonAvg (Finpartition.ofFibers c)
        (fun s _ ↦ s.to_countable.measurableSet) (sbmDiagFill a p G)
    stepMatrixRate αNN hαNN p
        (SeparationQuotient.mk (Wavg.comap (cellFin N) measurable_cellFin volume)) ≤
      ENNReal.ofReal ((1 / (N : ℝ) ^ 2) * ∑ a' : Fin Kmax, ∑ b' : Fin Kmax,
        if (p (β a') (β b') : ℝ) ∈ Set.Ioo 0 1 then
          ((colorPart c a').card * (colorPart c b').card : ℝ) *
            bernoulliRate (p (β a') (β b') : ℝ)
              ((orderedPairEdges G (colorPart c a') (colorPart c b') : ℝ) /
                ((colorPart c a').card * (colorPart c b').card : ℝ))
        else 0) := by
  classical
  intro a N αNN hαNN Wavg
  refine (stepMatrixRate_le_of_mk_eq αNN hαNN p rfl).trans ?_
  let P := intervalPartition αNN hαNN
  have hpart_eq : ∀ (i j : Fin k),
      ∫⁻ z in P.parts i ×ˢ P.parts j,
        bernoulliKL (p i j : ℝ) ((Wavg.comap (cellFin N) measurable_cellFin volume) z.1 z.2)
          ∂(volume.prod volume) =
      ∫⁻ z in P.parts i ×ˢ P.parts j,
        bernoulliKL (p (β (c (cellFin N z.1))) (β (c (cellFin N z.2))) : ℝ)
          (Wavg (cellFin N z.1) (cellFin N z.2)) ∂(volume.prod volume) := fun i j ↦ by
    refine setLIntegral_congr_fun ((P.measurable i).prod (P.measurable j)) fun z hz ↦ ?_
    have hi : sbmBlockOf a (cellFin N z.1) = i := (sbmBlockOf_cellFin_eq_iff hn α hα z.1 i).2 hz.1
    have hj : sbmBlockOf a (cellFin N z.2) = j := (sbmBlockOf_cellFin_eq_iff hn α hα z.2 j).2 hz.2
    rw [← hcompat, ← hcompat, hi, hj, Graphon.comap_apply]
  have hsum_part : (∑ i : Fin k, ∑ j : Fin k, ∫⁻ z in P.parts i ×ˢ P.parts j,
      bernoulliKL (p i j : ℝ) ((Wavg.comap (cellFin N) measurable_cellFin volume) z.1 z.2)
        ∂(volume.prod volume)) =
      ∑ i : Fin k, ∑ j : Fin k, ∫⁻ z in P.parts i ×ˢ P.parts j,
        bernoulliKL (p (β (c (cellFin N z.1))) (β (c (cellFin N z.2))) : ℝ)
          (Wavg (cellFin N z.1) (cellFin N z.2)) ∂(volume.prod volume) :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hpart_eq i j
  refine le_of_eq_of_le (congrArg ((1 / 2 : ℝ≥0∞) * ·) hsum_part) ?_
  have hcover : (∑ i : Fin k, ∑ j : Fin k, ∫⁻ z in P.parts i ×ˢ P.parts j,
      bernoulliKL (p (β (c (cellFin N z.1))) (β (c (cellFin N z.2))) : ℝ)
        (Wavg (cellFin N z.1) (cellFin N z.2)) ∂(volume.prod volume)) =
      ((N : ℝ≥0∞) ^ 2)⁻¹ * ∑ u : Fin N, ∑ v : Fin N,
        bernoulliKL (p (β (c u)) (β (c v)) : ℝ) (Wavg u v) := by
    rw [← Finset.sum_product', Finset.univ_product_univ]
    have hdisj : ((Finset.univ : Finset (Fin k × Fin k)) : Set (Fin k × Fin k)).PairwiseDisjoint
        fun q ↦ P.parts q.1 ×ˢ P.parts q.2 := fun q₁ _ q₂ _ hne ↦ by
      rw [Function.onFun, Set.disjoint_left]
      rintro ⟨x, y⟩ ⟨hx1, hy1⟩ ⟨hx2, hy2⟩
      by_cases h1 : q₁.1 = q₂.1
      · exact Set.disjoint_left.1 (P.pairwiseDisjoint (i := q₁.2) (j := q₂.2)
          fun h2 ↦ hne (Prod.ext h1 h2)) hy1 hy2
      · exact Set.disjoint_left.1 (P.pairwiseDisjoint (i := q₁.1) (j := q₂.1) h1) hx1 hx2
    have hunion : (⋃ q ∈ (Finset.univ : Finset (Fin k × Fin k)), P.parts q.1 ×ˢ P.parts q.2) =
        Set.univ :=
      Set.eq_univ_of_forall fun ⟨x, y⟩ ↦ Set.mem_iUnion₂.2
        ⟨((P.exists_mem x).choose, (P.exists_mem y).choose), Finset.mem_univ _,
          (P.exists_mem x).choose_spec, (P.exists_mem y).choose_spec⟩
    have hcomp :
        (∫⁻ x : I × I, bernoulliKL (p (β (c (cellFin N x.1))) (β (c (cellFin N x.2))) : ℝ)
            (Wavg (cellFin N x.1) (cellFin N x.2)) ∂(volume.prod volume)) =
          ∫⁻ z : Fin N × Fin N, bernoulliKL (p (β (c z.1)) (β (c z.2)) : ℝ) (Wavg z.1 z.2)
            ∂((uniformOn Set.univ).prod (uniformOn Set.univ)) :=
      ((measurePreserving_cellFin (m := N)).prod
        (measurePreserving_cellFin (m := N))).lintegral_comp
        (f := fun z : Fin N × Fin N ↦
          bernoulliKL (p (β (c z.1)) (β (c z.2)) : ℝ) (Wavg z.1 z.2))
        (measurable_of_finite _)
    rw [← lintegral_biUnion_finset hdisj (fun q _ ↦ (P.measurable q.1).prod (P.measurable q.2)),
      hunion, setLIntegral_univ, hcomp, lintegral_fintype, ← Finset.sum_product',
      Finset.univ_product_univ]
    have hmeas_pt : ∀ z : Fin N × Fin N,
        ((uniformOn (Set.univ : Set (Fin N))).prod (uniformOn Set.univ)) {z} =
          ((N : ℝ≥0∞) ^ 2)⁻¹ := fun z ↦ by
      rw [← Set.singleton_prod_singleton, Measure.prod_prod]
      simp [uniformOn_univ, ENNReal.mul_inv, sq]
    simp_rw [hmeas_pt, mul_comm _ (((N : ℝ≥0∞) ^ 2)⁻¹), ← Finset.mul_sum]
  rw [hcover]
  have hsum_group : (∑ u : Fin N, ∑ v : Fin N,
      bernoulliKL (p (β (c u)) (β (c v)) : ℝ) (Wavg u v)) =
      ∑ a' : Fin Kmax, ∑ b' : Fin Kmax, ∑ u ∈ colorPart c a', ∑ v ∈ colorPart c b',
        bernoulliKL (p (β a') (β b') : ℝ) (Wavg u v) := by
    have hfib_eq : ∀ b' : Fin Kmax,
        Finset.univ.filter (fun i : Fin N ↦ c i = b') = colorPart c b' := fun b' ↦ by
      ext i; simp [mem_colorPart]
    rw [← Finset.sum_fiberwise (Finset.univ : Finset (Fin N)) c]
    refine Finset.sum_congr rfl fun a' _ ↦ ?_
    rw [hfib_eq a', Finset.sum_comm]
    refine (Finset.sum_fiberwise Finset.univ c _).symm.trans (Finset.sum_congr rfl fun b' _ ↦ ?_)
    rw [hfib_eq b', Finset.sum_comm]
    exact Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl fun v hv ↦ by
      rw [mem_colorPart.1 hu, mem_colorPart.1 hv]
  rw [hsum_group]
  have hterm : ∀ a' b' : Fin Kmax,
      (∑ u ∈ colorPart c a', ∑ v ∈ colorPart c b',
        bernoulliKL (p (β a') (β b') : ℝ) (Wavg u v)) =
      ENNReal.ofReal (2 * (if (p (β a') (β b') : ℝ) ∈ Set.Ioo 0 1 then
        ((colorPart c a').card * (colorPart c b').card : ℝ) *
          bernoulliRate (p (β a') (β b') : ℝ)
            ((orderedPairEdges G (colorPart c a') (colorPart c b') : ℝ) /
              ((colorPart c a').card * (colorPart c b').card : ℝ))
      else 0)) := fun a' b' ↦ by
    by_cases hA : (colorPart c a').Nonempty
    · by_cases hB : (colorPart c b').Nonempty
      · by_cases hpIoo : (p (β a') (β b') : ℝ) ∈ Set.Ioo 0 1
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hpIoo h)]
          have hconst : ∀ u ∈ colorPart c a', ∀ v ∈ colorPart c b',
              bernoulliKL (p (β a') (β b') : ℝ) (Wavg u v) =
              ENNReal.ofReal (2 * bernoulliRate (p (β a') (β b') : ℝ)
                ((orderedPairEdges G (colorPart c a') (colorPart c b') : ℝ) /
                  ((colorPart c a').card * (colorPart c b').card : ℝ))) := fun u hu v hv ↦ by
            rw [(stepGraphonAvg_sbmDiagFill_block_eq hn α hα hp c β hcompat G hG hu hv).2.2 hpIoo,
              bernoulliKL_of_mem_Ioo hpIoo]
          rw [Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl fun v hv ↦ hconst u hu v hv]
          simp only [Finset.sum_const, nsmul_eq_mul, mul_assoc, ← ENNReal.ofReal_natCast]
          rw [← mul_assoc, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hpIoo)]
          have hp01 : (p (β a') (β b') : ℝ) = 0 ∨ (p (β a') (β b') : ℝ) = 1 := by
            rcases (p (β a') (β b')).2.1.eq_or_lt with h0 | h0
            · exact Or.inl h0.symm
            · exact Or.inr ((p (β a') (β b')).2.2.eq_or_lt.resolve_right fun h1 ↦ hpIoo ⟨h0, h1⟩)
          have hzero : ∀ u ∈ colorPart c a', ∀ v ∈ colorPart c b',
              bernoulliKL (p (β a') (β b') : ℝ) (Wavg u v) = 0 := fun u hu v hv ↦ by
            rcases hp01 with hp0 | hp1
            · rw [(stepGraphonAvg_sbmDiagFill_block_eq hn α hα hp c β hcompat G hG hu hv).1 hp0,
                hp0, bernoulliKL_self]
            · rw [(stepGraphonAvg_sbmDiagFill_block_eq hn α hα hp c β hcompat G hG hu hv).2.1 hp1,
                hp1, bernoulliKL_self]
          rw [Finset.sum_eq_zero fun u hu ↦ Finset.sum_eq_zero fun v hv ↦ hzero u hu v hv]; simp
      · rw [Finset.not_nonempty_iff_eq_empty.1 hB]; simp
    · rw [Finset.not_nonempty_iff_eq_empty.1 hA]; simp
  simp_rw [hterm]
  have hnonneg : ∀ a' b' : Fin Kmax, 0 ≤ 2 * (if (p (β a') (β b') : ℝ) ∈ Set.Ioo 0 1 then
      ((colorPart c a').card * (colorPart c b').card : ℝ) *
        bernoulliRate (p (β a') (β b') : ℝ)
          ((orderedPairEdges G (colorPart c a') (colorPart c b') : ℝ) /
            ((colorPart c a').card * (colorPart c b').card : ℝ))
      else 0) := fun a' b' ↦ by
    split_ifs with hpIoo
    · have hmem : ((orderedPairEdges G (colorPart c a') (colorPart c b') : ℝ) /
          ((colorPart c a').card * (colorPart c b').card : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := by
        refine ⟨by positivity, ?_⟩
        by_cases h0 : ((colorPart c a').card * (colorPart c b').card : ℝ) = 0
        · simp [h0]
        · rw [div_le_one (lt_of_le_of_ne (by positivity) (Ne.symm h0))]
          exact_mod_cast orderedPairEdges_le G (colorPart c a') (colorPart c b')
      exact mul_nonneg two_pos.le (mul_nonneg (by positivity) (bernoulliRate_nonneg hpIoo hmem))
    · norm_num
  simp_rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ hnonneg _ _]
  rw [← ENNReal.ofReal_sum_of_nonneg fun a' _ ↦ Finset.sum_nonneg fun b' _ ↦ hnonneg a' b',
    show (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) by
      rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_one, ENNReal.ofReal_ofNat],
    show ((N : ℝ≥0∞) ^ 2)⁻¹ = ENNReal.ofReal (1 / (N : ℝ) ^ 2) by
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
      rw [one_div, ENNReal.ofReal_inv_of_pos (pow_pos hN_pos 2), ENNReal.ofReal_pow hN_pos.le,
        ENNReal.ofReal_natCast],
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by norm_num)]
  refine le_of_eq (congrArg ENNReal.ofReal ?_)
  simp_rw [← Finset.mul_sum]; ring

/-! ### 3. Color-bucket SBM probability bound -/

private lemma edgeFinset_fromEdgeSet_of_subset_top {n : ℕ} (T : Finset (Sym2 (Fin n)))
    (hT : T ⊆ (⊤ : SimpleGraph (Fin n)).edgeFinset)
    {inst : Fintype ↑(SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin n)))).edgeSet} :
    @SimpleGraph.edgeFinset (Fin n)
        (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin n)))) inst = T := by
  ext e
  rw [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff, Finset.mem_coe,
    Sym2.mem_diagSet]
  exact ⟨fun h ↦ h.1, fun he ↦ ⟨he, (⊤ : SimpleGraph (Fin n)).not_isDiag_of_mem_edgeSet
    (SimpleGraph.mem_edgeFinset.1 (hT he))⟩⟩

private lemma biUnion_powersetCard_inter_eq {N Kmax : ℕ} (c : Fin N → Fin Kmax)
    (S : upperColorPairs Kmax → Finset (Sym2 (Fin N)))
    (hS : ∀ q, S q ⊆ colorBucketEdges c q.1) (q : upperColorPairs Kmax) :
    (Finset.univ.biUnion S) ∩ colorBucketEdges c q.1 = S q := by
  ext e; simp only [Finset.mem_inter, Finset.mem_biUnion, Finset.mem_univ, true_and]
  refine ⟨?_, fun he ↦ ⟨⟨q, he⟩, hS q he⟩⟩
  rintro ⟨⟨q', heS⟩, heB⟩
  by_cases hqq : q' = q
  · exact hqq ▸ heS
  · exact False.elim ((Finset.disjoint_left.1
      (colorBucketEdges_pairwiseDisjoint c q'.2 q.2 (fun h ↦ hqq (Subtype.ext h))))
      (hS q' heS) heB)

/-- **Color-bucket SBM probability bound**: for any coloring `c : Fin N → Fin Kmax`, block label map
`β : Fin Kmax → Fin k`, and edge-count profile `m` matching `0` on `p = 0` buckets and full
bucket size on `p = 1` buckets, the `sbmGraphLaw a p` probability of graphs in
`colorBucketGraphs c m` (when `sbmBlockOf a v = β (c v)` holds) is bounded above by the product of
exponential `bernoulliRate` bounds over `(0, 1)` buckets. -/
theorem measureReal_sbmGraphLaw_colorBucketGraphs_le {k Kmax : ℕ} (a : Fin k → ℕ)
    (p : Fin k → Fin k → I) (hp : ∀ i j : Fin k, p i j = p j i)
    (c : Fin (∑ i : Fin k, a i) → Fin Kmax) (β : Fin Kmax → Fin k)
    (m : Fin Kmax × Fin Kmax → ℕ)
    (hm : ∀ q ∈ upperColorPairs Kmax, m q ≤ (colorBucketEdges c q).card)
    (hm0 : ∀ q ∈ upperColorPairs Kmax, (p (β q.1) (β q.2) : ℝ) = 0 → m q = 0)
    (hm1 : ∀ q ∈ upperColorPairs Kmax, (p (β q.1) (β q.2) : ℝ) = 1 →
      m q = (colorBucketEdges c q).card) :
    (sbmGraphLaw a p).real
        {G | G ∈ colorBucketGraphs c m ∧ ∀ v, sbmBlockOf a v = β (c v)} ≤
      Real.exp (- ∑ q ∈ upperColorPairs Kmax,
        if (p (β q.1) (β q.2) : ℝ) ∈ Set.Ioo 0 1 then
          2 * ((colorBucketEdges c q).card : ℝ) *
            bernoulliRate (p (β q.1) (β q.2) : ℝ)
              ((m q : ℝ) / ((colorBucketEdges c q).card : ℝ))
        else 0) := by
  classical
  let N : ℕ := ∑ i : Fin k, a i
  by_cases hcompat : ∀ v : Fin N, sbmBlockOf a v = β (c v)
  · have hset : {G : SimpleGraph (Fin N) | G ∈ colorBucketGraphs c m ∧
        ∀ v, sbmBlockOf a v = β (c v)} = (colorBucketGraphs c m : Set (SimpleGraph (Fin N))) := by
      ext G; simp [hcompat]
    rw [hset]
    let P_pi := Fintype.piFinset fun q : upperColorPairs Kmax ↦
      (colorBucketEdges c q.1).powersetCard (m q.1)
    have hbij_card : (colorBucketGraphs c m).card =
        ∏ q ∈ upperColorPairs Kmax, (colorBucketEdges c q).card.choose (m q) := by
      have heq_card : (colorBucketGraphs c m).card = P_pi.card := by
        refine Finset.card_nbij' (fun G (q : upperColorPairs Kmax) ↦
            G.edgeFinset ∩ colorBucketEdges c q.1)
          (fun S ↦ SimpleGraph.fromEdgeSet (Finset.univ.biUnion S : Set (Sym2 (Fin N))))
          ?_ ?_ ?_ ?_
        · intro G hG
          rw [Finset.mem_coe, mem_colorBucketGraphs] at hG
          rw [Finset.mem_coe, Fintype.mem_piFinset]
          exact fun q ↦ Finset.mem_powersetCard.2 ⟨Finset.inter_subset_right, hG q.1 q.2⟩
        · intro S hS
          rw [Finset.mem_coe, Fintype.mem_piFinset] at hS
          have hS_sub : ∀ q, S q ⊆ colorBucketEdges c q.1 :=
            fun q ↦ (Finset.mem_powersetCard.1 (hS q)).1
          have hsub : Finset.univ.biUnion S ⊆ (⊤ : SimpleGraph (Fin N)).edgeFinset :=
            Finset.biUnion_subset.2 fun q _ ↦ (hS_sub q).trans (colorBucketEdges_subset_top c q.1)
          rw [Finset.mem_coe, mem_colorBucketGraphs]; intro q hq; dsimp only
          rw [edgeFinset_fromEdgeSet_of_subset_top _ hsub,
            biUnion_powersetCard_inter_eq c S hS_sub ⟨q, hq⟩]
          exact (Finset.mem_powersetCard.1 (hS ⟨q, hq⟩)).2
        · intro G _
          apply SimpleGraph.edgeSet_injective
          have hsub : (Finset.univ.biUnion fun q : upperColorPairs Kmax ↦
              G.edgeFinset ∩ colorBucketEdges c q.1) = G.edgeFinset := by
            ext e
            simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter,
              Subtype.exists, mem_colorBucketEdges]
            exact ⟨fun ⟨_, _, he, _, _⟩ ↦ he, fun he ↦
              ⟨edgeColorPair c e, edgeColorPair_mem_upperColorPairs c e, he,
                SimpleGraph.edgeFinset_mono le_top he, rfl⟩⟩
          rw [SimpleGraph.edgeSet_fromEdgeSet, hsub, SimpleGraph.coe_edgeFinset,
            sdiff_eq_left.2 (Set.disjoint_iff.2 fun e ⟨he1, he2⟩ ↦
              G.not_isDiag_of_mem_edgeSet he1 (Sym2.mem_diagSet.1 he2))]
        · intro S hS
          rw [Finset.mem_coe, Fintype.mem_piFinset] at hS; funext q
          have hS_sub : ∀ q', S q' ⊆ colorBucketEdges c q'.1 :=
            fun q' ↦ (Finset.mem_powersetCard.1 (hS q')).1
          have hsub : Finset.univ.biUnion S ⊆ (⊤ : SimpleGraph (Fin N)).edgeFinset :=
            Finset.biUnion_subset.2 fun q' _ ↦
              (hS_sub q').trans (colorBucketEdges_subset_top c q'.1)
          dsimp only
          rw [edgeFinset_fromEdgeSet_of_subset_top _ hsub,
            biUnion_powersetCard_inter_eq c S hS_sub q]
      rw [heq_card, Fintype.card_piFinset]; simp only [Finset.card_powersetCard]
      exact Finset.prod_coe_sort (upperColorPairs Kmax)
        fun q ↦ (colorBucketEdges c q).card.choose (m q)
    have hsingle : ∀ G ∈ colorBucketGraphs c m,
        (sbmGraphLaw a p).real {G} =
          ∏ q ∈ upperColorPairs Kmax,
            (p (β q.1) (β q.2) : ℝ) ^ (m q) *
              (1 - (p (β q.1) (β q.2) : ℝ)) ^ ((colorBucketEdges c q).card - m q) := by
      intro G hG; rw [mem_colorBucketGraphs] at hG
      rw [Measure.real, sbmGraphLaw_singleton, ENNReal.toReal_ofReal (roundingWeight_nonneg _ _),
        roundingWeight_def]
      have hdisj_in : (upperColorPairs Kmax : Set (Fin Kmax × Fin Kmax)).PairwiseDisjoint
          fun q ↦ G.edgeFinset ∩ colorBucketEdges c q := fun q₁ h1 q₂ h2 hne ↦
        (colorBucketEdges_pairwiseDisjoint c h1 h2 hne).mono Finset.inter_subset_right
          Finset.inter_subset_right
      have hunion_in :
          (upperColorPairs Kmax).biUnion (fun q ↦ G.edgeFinset ∩ colorBucketEdges c q) =
          G.edgeFinset := by
        rw [← Finset.inter_biUnion, biUnion_colorBucketEdges,
          Finset.inter_eq_left.2 (SimpleGraph.edgeFinset_mono le_top)]
      have hdisj_out : (upperColorPairs Kmax : Set (Fin Kmax × Fin Kmax)).PairwiseDisjoint
          fun q ↦ colorBucketEdges c q \ G.edgeFinset := fun q₁ h1 q₂ h2 hne ↦
        (colorBucketEdges_pairwiseDisjoint c h1 h2 hne).mono Finset.sdiff_subset Finset.sdiff_subset
      have hunion_out :
          (upperColorPairs Kmax).biUnion (fun q ↦ colorBucketEdges c q \ G.edgeFinset) =
          (⊤ : SimpleGraph (Fin N)).edgeFinset \ G.edgeFinset := by
        ext e; simp only [Finset.mem_biUnion, Finset.mem_sdiff, mem_colorBucketEdges]
        exact ⟨fun ⟨_, _, ⟨h1, _⟩, h3⟩ ↦ ⟨h1, h3⟩,
          fun ⟨h1, h2⟩ ↦ ⟨edgeColorPair c e, edgeColorPair_mem_upperColorPairs c e, ⟨h1, rfl⟩, h2⟩⟩
      have hprod_in : (∏ e ∈ G.edgeFinset, edgeWeight (sbmWeightedGraph a p) e) =
          ∏ q ∈ upperColorPairs Kmax, (p (β q.1) (β q.2) : ℝ) ^ (m q) := by
        conv_lhs => rw [← hunion_in]
        rw [Finset.prod_biUnion hdisj_in]
        refine Finset.prod_congr rfl fun q hq ↦ ?_
        have hfac : ∀ e ∈ G.edgeFinset ∩ colorBucketEdges c q,
            edgeWeight (sbmWeightedGraph a p) e = (p (β q.1) (β q.2) : ℝ) := fun e he ↦
          edgeWeight_sbmWeightedGraph_of_compat hp hcompat (Finset.mem_inter.1 he).2
        rw [Finset.prod_congr rfl hfac, Finset.prod_const, hG q hq]
      have hprod_out : (∏ e ∈ (⊤ : SimpleGraph (Fin N)).edgeFinset \ G.edgeFinset,
          (1 - edgeWeight (sbmWeightedGraph a p) e)) =
          ∏ q ∈ upperColorPairs Kmax,
            (1 - (p (β q.1) (β q.2) : ℝ)) ^ ((colorBucketEdges c q).card - m q) := by
        conv_lhs => rw [← hunion_out]
        rw [Finset.prod_biUnion hdisj_out]
        refine Finset.prod_congr rfl fun q hq ↦ ?_
        rw [Finset.prod_congr rfl fun e he ↦ by
            rw [edgeWeight_sbmWeightedGraph_of_compat hp hcompat (Finset.mem_sdiff.1 he).1],
          Finset.prod_const, Finset.card_sdiff, hG q hq]
      rw [hprod_in, hprod_out, ← Finset.prod_mul_distrib]
    rw [← MeasureTheory.sum_measureReal_singleton, Finset.sum_congr rfl hsingle,
      Finset.sum_const, nsmul_eq_mul, hbij_card, Nat.cast_prod, ← Finset.prod_mul_distrib]
    calc ∏ q ∈ upperColorPairs Kmax,
          (((colorBucketEdges c q).card.choose (m q) : ℝ) *
            ((p (β q.1) (β q.2) : ℝ) ^ (m q) *
              (1 - (p (β q.1) (β q.2) : ℝ)) ^ ((colorBucketEdges c q).card - m q)))
        ≤ ∏ q ∈ upperColorPairs Kmax, Real.exp (-
            if (p (β q.1) (β q.2) : ℝ) ∈ Set.Ioo 0 1 then
              2 * ((colorBucketEdges c q).card : ℝ) *
                bernoulliRate (p (β q.1) (β q.2) : ℝ)
                  ((m q : ℝ) / ((colorBucketEdges c q).card : ℝ))
            else 0) := by
            refine Finset.prod_le_prod₀ (fun q _ ↦ ?_) fun q hq ↦ ?_
            · have h1 : 0 ≤ (p (β q.1) (β q.2) : ℝ) := (p (β q.1) (β q.2)).2.1
              have h2 : 0 ≤ 1 - (p (β q.1) (β q.2) : ℝ) := sub_nonneg.2 (p (β q.1) (β q.2)).2.2
              positivity
            · by_cases hpIoo : (p (β q.1) (β q.2) : ℝ) ∈ Set.Ioo 0 1
              · rw [ite_eq_left_iff.mpr fun h ↦ absurd hpIoo h, ← mul_assoc]
                exact (binomial_le_exp_neg_two_mul_bernoulliRate hpIoo (hm q hq)).trans_eq
                  (by ring_nf)
              · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hpIoo, neg_zero, Real.exp_zero]
                rcases (p (β q.1) (β q.2)).2.1.eq_or_lt with h0 | h0
                · rw [hm0 q hq h0.symm, ← h0]; simp
                · rcases (p (β q.1) (β q.2)).2.2.eq_or_lt with h1 | h1
                  · rw [hm1 q hq h1, h1]; simp
                  · exact absurd ⟨h0, h1⟩ hpIoo
      _ = _ := by rw [← Real.exp_sum, ← Finset.sum_neg_distrib]
  · have hemp : {G : SimpleGraph (Fin N) |
        G ∈ colorBucketGraphs c m ∧ ∀ v, sbmBlockOf a v = β (c v)} = ∅ := by
      ext G; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      exact fun _ ↦ hcompat
    rw [hemp, measureReal_empty]; exact (Real.exp_pos _).le

/-! ### 4. Uniform diagonal regularization and closed-set LDP upper bound -/

private lemma sum_prod_symm_eq_upperColorPairs {Kmax : ℕ} (f : Fin Kmax → Fin Kmax → ℝ)
    (hfsym : ∀ a b, f a b = f b a) :
    (∑ a : Fin Kmax, ∑ b : Fin Kmax, f a b) =
      ∑ q ∈ upperColorPairs Kmax, if q.1 = q.2 then f q.1 q.1 else 2 * f q.1 q.2 := by
  have h1 : (∑ a : Fin Kmax, ∑ b : Fin Kmax, f a b) =
      (∑ q ∈ upperColorPairs Kmax with q.1 ≤ q.2 ∧ q.1 = q.2, f q.1 q.2) +
        ((∑ q ∈ upperColorPairs Kmax with q.1 < q.2, f q.1 q.2) +
          ∑ q ∈ upperColorPairs Kmax with q.1 < q.2, f q.1 q.2) := by
    rw [← Finset.sum_product', Finset.univ_product_univ,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun q : Fin Kmax × Fin Kmax ↦ q.1 ≤ q.2)]
    have hle_part :
        (∑ q : Fin Kmax × Fin Kmax with q.1 ≤ q.2, f q.1 q.2) =
          (∑ q ∈ upperColorPairs Kmax with q.1 ≤ q.2 ∧ q.1 = q.2, f q.1 q.2) +
            ∑ q ∈ upperColorPairs Kmax with q.1 < q.2, f q.1 q.2 := by
      have hupper : (Finset.univ.filter fun q : Fin Kmax × Fin Kmax ↦ q.1 ≤ q.2) =
          upperColorPairs Kmax := by ext q; simp
      rw [hupper, ← Finset.sum_filter_add_sum_filter_not (upperColorPairs Kmax) (fun q ↦ q.1 = q.2)]
      congr 1
      · refine Finset.sum_congr (by ext q; simp) fun _ _ ↦ rfl
      · refine Finset.sum_congr (by
          ext q; simp only [Finset.mem_filter, mem_upperColorPairs]; exact
          ⟨fun ⟨hle, hne⟩ ↦ ⟨hle, lt_of_le_of_ne hle hne⟩, fun ⟨_, hlt⟩ ↦ ⟨hlt.le, hlt.ne⟩⟩)
          fun _ _ ↦ rfl
    have hgt_swap :
        (∑ q : Fin Kmax × Fin Kmax with ¬ q.1 ≤ q.2, f q.1 q.2) =
          ∑ q ∈ upperColorPairs Kmax with q.1 < q.2, f q.1 q.2 := by
      refine Finset.sum_nbij' Prod.swap Prod.swap ?_ ?_ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
        (fun q _ ↦ hfsym q.1 q.2)
      · intro q hq; rw [Finset.mem_filter] at hq ⊢
        have hlt : q.2 < q.1 := lt_of_not_ge hq.2; exact ⟨mem_upperColorPairs.2 hlt.le, hlt⟩
      · intro q hq; rw [Finset.mem_filter] at hq ⊢; exact ⟨Finset.mem_univ _, not_le.2 hq.2⟩
    rw [hle_part, hgt_swap, add_assoc]
  have h2 : (∑ q ∈ upperColorPairs Kmax, if q.1 = q.2 then f q.1 q.1 else 2 * f q.1 q.2) =
      (∑ q ∈ upperColorPairs Kmax with q.1 ≤ q.2 ∧ q.1 = q.2, f q.1 q.2) +
        ((∑ q ∈ upperColorPairs Kmax with q.1 < q.2, f q.1 q.2) +
          ∑ q ∈ upperColorPairs Kmax with q.1 < q.2, f q.1 q.2) := by
    rw [← Finset.sum_filter_add_sum_filter_not (upperColorPairs Kmax) (fun q ↦ q.1 = q.2)]
    congr 1
    · refine Finset.sum_nbij' id id ?_ ?_ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) ?_
      · intro q hq; simp only [Finset.mem_filter, mem_upperColorPairs] at hq ⊢; exact ⟨hq.1, hq.1,
        hq.2⟩
      · intro q hq; simp only [Finset.mem_filter, mem_upperColorPairs] at hq ⊢; exact ⟨hq.2.1,
        hq.2.2⟩
      · intro q hq; simp only [Finset.mem_filter] at hq; dsimp only [id]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hq.2 h, hq.2]
    · rw [← Finset.sum_add_distrib]
      refine Finset.sum_nbij' id id ?_ ?_ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) ?_
      · intro q hq; simp only [Finset.mem_filter, mem_upperColorPairs] at hq ⊢
        exact ⟨hq.1, lt_of_le_of_ne hq.1 hq.2⟩
      · intro q hq; simp only [Finset.mem_filter, mem_upperColorPairs] at hq ⊢
        exact ⟨hq.2.le, hq.2.ne⟩
      · intro q hq; simp only [Finset.mem_filter] at hq; dsimp only [id]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hq.2, two_mul]
  rw [h1, h2]

private lemma diag_bucket_rate_diff_le {p : I} (hp : (p : ℝ) ∈ Set.Ioo 0 1)
    {ε₀ δ Mp : ℝ} (hε₀ : 0 < ε₀) (hδ_pos : 0 < δ) (hMp_nonneg : 0 ≤ Mp)
    (hMp : ∀ u ∈ Set.Icc (0 : ℝ) 1, bernoulliRate (p : ℝ) u ≤ Mp)
    (huc : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      dist x y < δ → dist (bernoulliRate (p : ℝ) x) (bernoulliRate (p : ℝ) y) < ε₀ / 2)
    (M₀ : ℕ) (hM₀_pos : 1 ≤ M₀) (hM₀ : 1 / δ + 1 ≤ (M₀ : ℝ))
    {n Kmax : ℕ} (c : Fin n → Fin Kmax) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (a : Fin Kmax) :
    ((colorPart c a).card : ℝ) ^ 2 *
        bernoulliRate (p : ℝ) ((orderedPairEdges G (colorPart c a) (colorPart c a) : ℝ) /
          ((colorPart c a).card : ℝ) ^ 2) -
      2 * ((colorBucketEdges c (a, a)).card : ℝ) *
        bernoulliRate (p : ℝ)
          (((G.edgeFinset ∩ colorBucketEdges c (a, a)).card : ℝ) /
            ((colorBucketEdges c (a, a)).card : ℝ)) ≤
    (ε₀ / 2) * ((colorPart c a).card : ℝ) ^ 2 + Mp * ((colorPart c a).card : ℝ) +
      (M₀ : ℝ) ^ 2 * Mp := by
  let m_aa : ℕ := (G.edgeFinset ∩ colorBucketEdges c (a, a)).card
  set k : ℕ := (colorPart c a).card
  set t : ℕ := orderedPairEdges G (colorPart c a) (colorPart c a)
  have ht_eq : 2 * m_aa = t := two_mul_card_inter_colorBucketEdges_diag c G a
  have hB_eq : 2 * (colorBucketEdges c (a, a)).card = k * k - k :=
    two_mul_card_top_colorBucketEdges_diag c a
  have hm_le : m_aa ≤ (colorBucketEdges c (a, a)).card :=
    Finset.card_le_card Finset.inter_subset_right
  rcases lt_or_ge k 2 with hk2 | hk2
  · have hB0 : (colorBucketEdges c (a, a)).card = 0 := by
      have hk0 : k * k - k = 0 := by interval_cases k <;> simp
      omega
    have ht_le : t ≤ k * k := orderedPairEdges_le G _ _
    have hu1_mem : (t : ℝ) / ((k : ℝ) ^ 2) ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨by positivity, ?_⟩
      rcases eq_or_ne k 0 with hk0 | hk0
      · simp [hk0]
      · rw [div_le_one (by positivity)]; exact_mod_cast ht_le.trans_eq (sq k).symm
    have hterm1 : (k : ℝ) ^ 2 * bernoulliRate (p : ℝ) ((t : ℝ) / ((k : ℝ) ^ 2)) ≤ Mp := by
      have hk_le1 : (k : ℝ) ^ 2 ≤ 1 := by interval_cases k <;> norm_num
      calc (k : ℝ) ^ 2 * bernoulliRate (p : ℝ) ((t : ℝ) / ((k : ℝ) ^ 2))
          ≤ (k : ℝ) ^ 2 * Mp := mul_le_mul_of_nonneg_left (hMp _ hu1_mem) (sq_nonneg _)
        _ ≤ 1 * Mp := mul_le_mul_of_nonneg_right hk_le1 hMp_nonneg
        _ = Mp := one_mul _
    have hM0_ge1 : (1 : ℝ) ≤ (M₀ : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ M₀ := by exact_mod_cast hM₀_pos
      nlinarith
    change (k : ℝ) ^ 2 * bernoulliRate (p : ℝ) ((t : ℝ) / ((k : ℝ) ^ 2)) -
        2 * ((colorBucketEdges c (a, a)).card : ℝ) *
          bernoulliRate (p : ℝ) ((m_aa : ℝ) / ((colorBucketEdges c (a, a)).card : ℝ)) ≤ _
    rw [hB0, Nat.cast_zero, mul_zero, zero_mul, sub_zero]
    have hadd1 : 0 ≤ (ε₀ / 2) * (k : ℝ) ^ 2 + Mp * (k : ℝ) := by positivity
    linarith [show (k : ℝ) ^ 2 * bernoulliRate (p : ℝ) ((t : ℝ) / ((k : ℝ) ^ 2)) ≤
      (M₀ : ℝ) ^ 2 * Mp by nlinarith]
  · have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
    have hkm1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
      have : (2 : ℝ) ≤ k := by exact_mod_cast hk2
      linarith
    have hB_real : 2 * ((colorBucketEdges c (a, a)).card : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
      have hcast : (2 * (colorBucketEdges c (a, a)).card : ℝ) = ((k * k - k : ℕ) : ℝ) := by
        exact_mod_cast hB_eq
      rw [Nat.cast_sub (Nat.le_mul_self k), Nat.cast_mul] at hcast; linarith
    have ht_real : 2 * (m_aa : ℝ) = (t : ℝ) := by exact_mod_cast ht_eq
    set u₁ : ℝ := (t : ℝ) / ((k : ℝ) ^ 2)
    set u₂ : ℝ := (m_aa : ℝ) / ((colorBucketEdges c (a, a)).card : ℝ)
    have hu₂_eq : u₂ = (t : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) := by
      dsimp only [u₂]
      rw [← mul_div_mul_left (m_aa : ℝ) ((colorBucketEdges c (a, a)).card : ℝ)
        (by norm_num : (2 : ℝ) ≠ 0), ht_real, hB_real]
    have hm_le_real : (t : ℝ) ≤ (k : ℝ) * ((k : ℝ) - 1) := by rw [← ht_real, ← hB_real]; gcongr
    have hu₁_mem : u₁ ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one (sq_pos_of_pos hk_pos)).2 (by nlinarith [hm_le_real])⟩
    have hu₂_mem : u₂ ∈ Set.Icc (0 : ℝ) 1 := by
      rw [hu₂_eq]; exact ⟨by positivity, (div_le_one (mul_pos hk_pos hkm1_pos)).2 hm_le_real⟩
    have hrate₂ : bernoulliRate (p : ℝ) u₂ ≤ Mp := hMp _ hu₂_mem
    have hdiff_id : (k : ℝ) ^ 2 * bernoulliRate (p : ℝ) u₁ -
        2 * ((colorBucketEdges c (a, a)).card : ℝ) * bernoulliRate (p : ℝ) u₂ =
        (k : ℝ) ^ 2 * (bernoulliRate (p : ℝ) u₁ - bernoulliRate (p : ℝ) u₂) +
          (k : ℝ) * bernoulliRate (p : ℝ) u₂ := by rw [hB_real]; ring
    change (k : ℝ) ^ 2 * bernoulliRate (p : ℝ) u₁ -
        2 * ((colorBucketEdges c (a, a)).card : ℝ) * bernoulliRate (p : ℝ) u₂ ≤ _
    rw [hdiff_id]
    by_cases hkM : k < M₀
    · have hrate₁ : bernoulliRate (p : ℝ) u₁ ≤ Mp := hMp _ hu₁_mem
      have hrate₂_nonneg : 0 ≤ bernoulliRate (p : ℝ) u₂ := bernoulliRate_nonneg hp hu₂_mem
      have hkM_real : (k : ℝ) ^ 2 ≤ (M₀ : ℝ) ^ 2 := by
        have : (k : ℝ) ≤ M₀ := by exact_mod_cast hkM.le
        nlinarith
      have hbnd1 : (k : ℝ) ^ 2 * (bernoulliRate (p : ℝ) u₁ - bernoulliRate (p : ℝ) u₂) ≤
          (M₀ : ℝ) ^ 2 * Mp := by
        calc (k : ℝ) ^ 2 * (bernoulliRate (p : ℝ) u₁ - bernoulliRate (p : ℝ) u₂)
            ≤ (k : ℝ) ^ 2 * bernoulliRate (p : ℝ) u₁ := by gcongr; linarith
          _ ≤ (k : ℝ) ^ 2 * Mp := by gcongr
          _ ≤ (M₀ : ℝ) ^ 2 * Mp := by gcongr
      have hbnd2 : (k : ℝ) * bernoulliRate (p : ℝ) u₂ ≤ Mp * (k : ℝ) := by nlinarith
      linarith [show 0 ≤ (ε₀ / 2) * (k : ℝ) ^ 2 by positivity]
    · push Not at hkM
      have hk_ge_M0 : (M₀ : ℝ) ≤ k := by exact_mod_cast hkM
      have hdist_u : dist u₁ u₂ < δ := by
        rw [Real.dist_eq, hu₂_eq]
        have hsub : (t : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) - (t : ℝ) / ((k : ℝ) ^ 2) =
            (t : ℝ) / ((k : ℝ) ^ 2 * ((k : ℝ) - 1)) := by
          field_simp [hk_pos.ne', hkm1_pos.ne']; ring
        rw [abs_sub_comm, hsub, abs_of_nonneg (by positivity)]
        have hle_inv : (t : ℝ) / ((k : ℝ) ^ 2 * ((k : ℝ) - 1)) ≤ 1 / (k : ℝ) := by
          rw [div_le_div_iff₀ (mul_pos (sq_pos_of_pos hk_pos) hkm1_pos) hk_pos]
          nlinarith [hm_le_real]
        have hk_gt : 1 / δ < (k : ℝ) := by linarith
        have h1k_lt : 1 / (k : ℝ) < δ := by
          rw [div_lt_iff₀ hk_pos]; rw [div_lt_iff₀ hδ_pos] at hk_gt; linarith
        exact hle_inv.trans_lt h1k_lt
      have hud := huc u₁ hu₁_mem u₂ hu₂_mem hdist_u
      rw [Real.dist_eq] at hud
      have hrate_diff : bernoulliRate (p : ℝ) u₁ - bernoulliRate (p : ℝ) u₂ ≤ ε₀ / 2 :=
        (le_abs_self _).trans hud.le
      have h1 : (k : ℝ) ^ 2 * (bernoulliRate (p : ℝ) u₁ - bernoulliRate (p : ℝ) u₂) ≤
          (ε₀ / 2) * (k : ℝ) ^ 2 := by nlinarith
      have h2 : (k : ℝ) * bernoulliRate (p : ℝ) u₂ ≤ Mp * (k : ℝ) := by nlinarith
      have h3 : 0 ≤ (M₀ : ℝ) ^ 2 * Mp := by positivity
      linarith

private lemma sum_upperColorPairs_sbm_bernoulliRate_ge {k : ℕ} (p : Fin k → Fin k → I)
    (hp : ∀ i j : Fin k, p i j = p j i) {ε₀ : ℝ} (hε₀ : 0 < ε₀) (Kmax : ℕ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ [NeZero N] (c : Fin N → Fin Kmax) (β : Fin Kmax → Fin k)
      (G : SimpleGraph (Fin N)) [DecidableRel G.Adj],
      (∑ a' : Fin Kmax, ∑ b' : Fin Kmax, colorBlockRateTerm p c β G a' b') - ε₀ * (N : ℝ) ^ 2 ≤
        ∑ q ∈ upperColorPairs Kmax,
          if (p (β q.1) (β q.2) : ℝ) ∈ Set.Ioo 0 1 then
            2 * ((colorBucketEdges c q).card : ℝ) *
              bernoulliRate (p (β q.1) (β q.2) : ℝ)
                (((G.edgeFinset ∩ colorBucketEdges c q).card : ℝ) /
                  ((colorBucketEdges c q).card : ℝ))
          else 0 := by
  classical
  let MpEntry (i j : Fin k) : ℝ :=
    if (p i j : ℝ) ∈ Set.Ioo 0 1 then
      (1 / 2 : ℝ) * max (-Real.log (p i j : ℝ)) (-Real.log (1 - (p i j : ℝ)))
    else 0
  have hMpE_nonneg : ∀ i j : Fin k, 0 ≤ MpEntry i j := fun i j ↦ by
    dsimp [MpEntry]; split_ifs with h
    · exact (bernoulliRate_nonneg h ⟨le_rfl, zero_le_one⟩).trans (bernoulliRate_le_max h ⟨le_rfl,
      zero_le_one⟩)
    · rfl
  obtain ⟨Mp, hMp_nonneg, hMp_le⟩ : ∃ Mp ≥ 0, ∀ (i j : Fin k), (p i j : ℝ) ∈ Set.Ioo 0 1 →
      ∀ u ∈ Set.Icc (0 : ℝ) 1, bernoulliRate (p i j : ℝ) u ≤ Mp := by
    let Mp₀ : ℝ := ∑ i : Fin k, ∑ j : Fin k, MpEntry i j
    refine ⟨Mp₀, Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hMpE_nonneg i j,
      fun i j hpIoo u hu ↦ ?_⟩
    have h1 : bernoulliRate (p i j : ℝ) u ≤ MpEntry i j := by
      dsimp [MpEntry]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hpIoo h]
      exact bernoulliRate_le_max hpIoo hu
    have h2 : MpEntry i j ≤ ∑ j' : Fin k, MpEntry i j' :=
      Finset.single_le_sum (fun j' _ ↦ hMpE_nonneg i j') (Finset.mem_univ j)
    have h3 : (∑ j' : Fin k, MpEntry i j') ≤ Mp₀ :=
      Finset.single_le_sum (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ hMpE_nonneg i' j')
        (Finset.mem_univ i)
    exact h1.trans (h2.trans h3)
  have huc_ex : ∀ q : Fin k × Fin k, ∃ δ > 0,
      ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
        dist x y < δ → dist (bernoulliRate (p q.1 q.2 : ℝ) x)
          (bernoulliRate (p q.1 q.2 : ℝ) y) < ε₀ / 2 := fun q ↦
    Metric.uniformContinuousOn_iff.1
      (isCompact_Icc.uniformContinuousOn_of_continuous (continuousOn_bernoulliRate (p q.1 q.2 : ℝ)))
      (ε₀ / 2) (half_pos hε₀)
  choose δq hδq_pos hδq_uc using huc_ex
  obtain ⟨δ, hδ_pos, huc⟩ : ∃ δ > 0, ∀ (i j : Fin k) (x : ℝ), x ∈ Set.Icc 0 1 →
      ∀ y ∈ Set.Icc 0 1, dist x y < δ →
      dist (bernoulliRate (p i j : ℝ) x) (bernoulliRate (p i j : ℝ) y) < ε₀ / 2 := by
    by_cases hk : (Finset.univ : Finset (Fin k × Fin k)).Nonempty
    · refine ⟨(Finset.univ : Finset (Fin k × Fin k)).inf' hk δq,
        (Finset.lt_inf'_iff hk).2 fun q _ ↦ hδq_pos q, fun i j x hx y hy hxy ↦ ?_⟩
      exact hδq_uc (i, j) x hx y hy (hxy.trans_le (Finset.inf'_le δq (Finset.mem_univ (i, j))))
    · exact ⟨1, one_pos, fun i j _ _ _ _ _ ↦ by
        have hne : (Finset.univ : Finset (Fin k × Fin k)).Nonempty := ⟨(i, j), Finset.mem_univ _⟩
        exact absurd hne hk⟩
  let M₀ : ℕ := Nat.ceil (1 / δ) + 2
  have hM₀_pos : 1 ≤ M₀ := by dsimp [M₀]; omega
  have hM₀ : 1 / δ + 1 ≤ (M₀ : ℝ) := by dsimp [M₀]; push_cast; linarith [Nat.le_ceil (1 / δ)]
  let C_err : ℝ := (Kmax : ℝ) * (M₀ : ℝ) ^ 2 * Mp
  have hC_err_nonneg : 0 ≤ C_err := by positivity
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((Mp + C_err + 1) / (ε₀ / 2))
  refine ⟨max 1 N₀, fun N hN _ c β G _ ↦ ?_⟩
  let termL := colorBlockRateTerm p c β G
  let termR (q : Fin Kmax × Fin Kmax) : ℝ :=
    if (p (β q.1) (β q.2) : ℝ) ∈ Set.Ioo 0 1 then
      2 * ((colorBucketEdges c q).card : ℝ) *
        bernoulliRate (p (β q.1) (β q.2) : ℝ)
          (((G.edgeFinset ∩ colorBucketEdges c q).card : ℝ) / ((colorBucketEdges c q).card : ℝ))
    else 0
  have hsym_term : ∀ a' b' : Fin Kmax, termL a' b' = termL b' a' := fun a' b' ↦ by
    dsimp only [termL, colorBlockRateTerm]
    rw [hp (β a') (β b'), orderedPairEdges_comm G (colorPart c a') (colorPart c b'),
      mul_comm ((colorPart c a').card : ℝ) ((colorPart c b').card : ℝ)]
  have hoff_eq : ∀ {a' b' : Fin Kmax}, a' < b' → 2 * termL a' b' = termR (a', b') := fun hab ↦ by
    dsimp only [termL, colorBlockRateTerm, termR]; split_ifs
    · rw [card_top_colorBucketEdges_lt c hab, card_inter_colorBucketEdges_lt c G hab, Nat.cast_mul]
      ring
    · ring
  have hsum_diff : (∑ a' : Fin Kmax, ∑ b' : Fin Kmax, termL a' b') -
      ∑ q ∈ upperColorPairs Kmax, termR q = ∑ a' : Fin Kmax, (termL a' a' - termR (a', a')) := by
    rw [sum_prod_symm_eq_upperColorPairs termL hsym_term, ← Finset.sum_sub_distrib,
      ← Finset.sum_filter_add_sum_filter_not (upperColorPairs Kmax) (fun q ↦ q.1 = q.2)]
    have hzero : (∑ q ∈ (upperColorPairs Kmax).filter (fun q ↦ ¬ q.1 = q.2),
        ((if q.1 = q.2 then termL q.1 q.1 else 2 * termL q.1 q.2) - termR q)) = 0 := by
      refine Finset.sum_eq_zero fun q hq ↦ ?_
      rw [Finset.mem_filter] at hq
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hq.2]
      have h0 := hoff_eq (lt_of_le_of_ne (mem_upperColorPairs.1 hq.1) hq.2)
      rw [show (q.1, q.2) = q from Prod.ext rfl rfl] at h0; linarith
    rw [hzero, add_zero]
    refine Finset.sum_nbij' (fun q ↦ q.1) (fun a' ↦ (a', a'))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a' _ ↦ Finset.mem_filter.2 ⟨mem_upperColorPairs.2 le_rfl, rfl⟩)
      (fun q hq ↦ Prod.ext rfl (Finset.mem_filter.1 hq).2) (fun _ _ ↦ rfl) fun q hq ↦ ?_
    have heq := (Finset.mem_filter.1 hq).2
    rw [ite_eq_left_iff.mpr fun h ↦ absurd heq h, show (q.1, q.1) = q from Prod.ext rfl heq]
  have hdiag_le : ∀ a' : Fin Kmax, termL a' a' - termR (a', a') ≤
      (ε₀ / 2) * ((colorPart c a').card : ℝ) ^ 2 + Mp * ((colorPart c a').card : ℝ) +
        (M₀ : ℝ) ^ 2 * Mp := fun a' ↦ by
    dsimp only [termL, colorBlockRateTerm, termR]; split_ifs with hpIoo
    · have h := diag_bucket_rate_diff_le hpIoo hε₀ hδ_pos hMp_nonneg (hMp_le (β a') (β a') hpIoo)
        (huc (β a') (β a')) M₀ hM₀_pos hM₀ c G a'
      conv_lhs => simp only [← sq]
      exact h
    · rw [sub_zero]; positivity
  have hsum_err : (∑ a' : Fin Kmax, ∑ b' : Fin Kmax, termL a' b') -
      ∑ q ∈ upperColorPairs Kmax, termR q ≤ (ε₀ / 2) * (N : ℝ) ^ 2 + Mp * (N : ℝ) + C_err := by
    rw [hsum_diff]
    refine (Finset.sum_le_sum fun a' _ ↦ hdiag_le a').trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hsum_N : ∑ a' : Fin Kmax, ((colorPart c a').card : ℝ) = (N : ℝ) := by
      exact_mod_cast sum_card_colorPart c
    have hsum_sq : ∑ a' : Fin Kmax, ((colorPart c a').card : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 := by
      rw [← hsum_N]; exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ Nat.cast_nonneg _
    rw [hsum_N, show (Kmax : ℝ) * ((M₀ : ℝ) ^ 2 * Mp) = C_err by dsimp [C_err]; ring]
    gcongr
  have hN₀_lt : (Mp + C_err + 1) / (ε₀ / 2) < N :=
    hN₀.trans_le (by exact_mod_cast (le_max_right 1 N₀).trans hN)
  have hquad : Mp * (N : ℝ) + C_err ≤ (ε₀ / 2) * (N : ℝ) ^ 2 := by
    have hmul := (div_lt_iff₀ (half_pos hε₀)).1 hN₀_lt
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (le_max_left 1 N₀).trans hN
    nlinarith
  linarith [hsum_err]

private lemma exists_pos_forall_mem_closed_lt_lscRegularization {J : GraphonSpaceI → ℝ≥0∞}
    {F : Set GraphonSpaceI} (hF : IsClosed F) (hne : F.Nonempty) {y : ℝ}
    (hy : ∀ z ∈ F, ENNReal.ofReal y < PaperLib.MeasureTheory.lscRegularization J z) :
    ∃ δ > 0, ∀ z ∈ F, ∀ u : GraphonSpaceI, dist u z ≤ δ → ENNReal.ofReal y < J u := by
  have hρ_ex : ∀ z : F, ∃ ρ > 0,
      ∀ u ∈ Metric.ball (z : GraphonSpaceI) (2 * ρ), ENNReal.ofReal y < J u := fun z ↦ by
    have hlim : ENNReal.ofReal y < Filter.liminf J (𝓝 (z : GraphonSpaceI)) := by
      simpa only [PaperLib.MeasureTheory.lscRegularization_apply] using hy z.1 z.2
    obtain ⟨R, hR, hball⟩ := Metric.eventually_nhds_iff.1 (eventually_lt_of_lt_liminf hlim)
    exact ⟨R / 2, half_pos hR, fun u hu ↦ hball (by simpa [two_mul] using hu)⟩
  choose ρ hρ_pos hρ_ball using hρ_ex
  obtain ⟨t, ht⟩ := hF.isCompact.elim_finite_subcover
    (fun z : F ↦ Metric.ball (z : GraphonSpaceI) (ρ z)) (fun _ ↦ Metric.isOpen_ball)
    fun z hz ↦ Set.mem_iUnion.2 ⟨⟨z, hz⟩, Metric.mem_ball_self (hρ_pos ⟨z, hz⟩)⟩
  obtain ⟨x₀, hx₀⟩ := hne
  have htne : t.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hx := ht hx₀; simp [hemp] at hx
  refine ⟨t.inf' htne ρ, (Finset.lt_inf'_iff htne).2 fun z _ ↦ hρ_pos z, fun z hz u huz ↦ ?_⟩
  obtain ⟨z₀, hz₀t, hz₀ball⟩ := by simpa only [Set.mem_iUnion, exists_prop] using ht hz
  have hdist_lt : dist u (z₀ : GraphonSpaceI) < 2 * ρ z₀ := by
    have hinf : t.inf' htne ρ ≤ ρ z₀ := Finset.inf'_le ρ hz₀t
    linarith [dist_triangle u z (z₀ : GraphonSpaceI), Metric.mem_ball.1 hz₀ball]
  exact hρ_ball z₀ u (Metric.mem_ball.2 hdist_lt)

/-- **Closed-set LDP upper bound for stochastic block models**: for every closed set
`F ⊆ GraphonSpaceI`, the upper logarithmic limit of `sbmQuotLaw (fun i ↦ n * α i) p F` at
inverse speed `1 / (n * ∑ i, α i) ^ 2` is bounded above by the negative infimum of
`PaperLib.MeasureTheory.lscRegularization (stepMatrixRate αNN hαNN p)` over `F`. -/
theorem hasLDP_upperBound_sbmQuotLaw {k : ℕ} (α : Fin k → ℕ) (hα : α ≠ 0)
    (p : Fin k → Fin k → I) (hp : ∀ i j : Fin k, p i j = p j i)
    {F : Set GraphonSpaceI} (hF : IsClosed F) :
    limsup (fun n : ℕ ↦
        ((invSpeed (fun n : ℕ ↦ ((n : ℝ) * ∑ i : Fin k, (α i : ℝ)) ^ 2) n : ℝ) : EReal) *
          ENNReal.log (sbmQuotLaw (fun i ↦ n * α i) p F))
        Filter.atTop ≤
      -((⨅ x ∈ F, PaperLib.MeasureTheory.lscRegularization
        (stepMatrixRate (fun i ↦ (α i : ℝ≥0))
          (fun h ↦ hα (funext fun i ↦ Nat.cast_eq_zero.1 (congrFun h i))) p) x :
        ℝ≥0∞) : EReal) := by
  classical
  let αNN : Fin k → ℝ≥0 := fun i ↦ (α i : ℝ≥0)
  have hαNN : αNN ≠ 0 := fun h ↦ hα (funext fun i ↦ Nat.cast_eq_zero.1 (congrFun h i))
  let A : ℝ := ∑ i : Fin k, (α i : ℝ)
  have hA_pos : 0 < A := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hα
    exact lt_of_lt_of_le (Nat.cast_pos.2 (Nat.pos_of_ne_zero hi₀))
      (Finset.single_le_sum (fun i _ ↦ Nat.cast_nonneg (α i)) (Finset.mem_univ i₀))
  have hk_pos : 0 < k := by obtain ⟨i₀, _⟩ := Function.ne_iff.1 hα; exact i₀.pos
  have hev_speed : ∀ᶠ n : ℕ in atTop, 0 < ((n : ℝ) * A) ^ 2 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have : (0 : ℝ) < n := Nat.cast_pos.2 hn; positivity
  have hlimsup_nonpos :
      limsup (fun n : ℕ ↦
          ((invSpeed (fun n : ℕ ↦ ((n : ℝ) * A) ^ 2) n : ℝ) : EReal) *
            ENNReal.log (sbmQuotLaw (fun i ↦ n * α i) p F)) atTop ≤ 0 :=
    limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun n ↦
      mul_nonpos_of_nonneg_of_nonpos (by exact_mod_cast NNReal.coe_nonneg _)
        (ENNReal.log_le_zero_iff.2 prob_le_one))
  by_cases hne : F.Nonempty
  · set rENN : ℝ≥0∞ :=
      ⨅ x ∈ F, PaperLib.MeasureTheory.lscRegularization (stepMatrixRate αNN hαNN p) x
    by_cases hr0 : rENN = 0
    · simpa [hr0] using hlimsup_nonpos
    · suffices hfor : ∀ y : ℝ, ENNReal.ofReal y < rENN →
          limsup (fun n : ℕ ↦
            ((invSpeed (fun n : ℕ ↦ ((n : ℝ) * A) ^ 2) n : ℝ) : EReal) *
              ENNReal.log (sbmQuotLaw (fun i ↦ n * α i) p F)) atTop ≤ ((-y : ℝ) : EReal) by
        by_contra hcontra; push Not at hcontra
        obtain ⟨a, ha_gt, haL⟩ := EReal.exists_between_coe_real hcontra
        have hlt_ereal : ((-a : ℝ) : EReal) < (rENN : EReal) := by
          rw [EReal.coe_neg a, ← EReal.neg_lt_neg_iff, neg_neg]; exact ha_gt
        have hlt_enn : ENNReal.ofReal (-a) < rENN := by
          have ha_neg : a < 0 := EReal.coe_lt_coe_iff.1 (haL.trans_le hlimsup_nonpos)
          rw [← EReal.coe_ennreal_lt_coe_ennreal_iff, EReal.coe_ennreal_ofReal,
            max_eq_left (by linarith)]
          exact hlt_ereal
        have hbad := hfor (-a) hlt_enn; rw [neg_neg] at hbad
        exact (haL.trans_le hbad).false
      intro y hy_lt
      by_cases hy0 : y < 0
      · exact hlimsup_nonpos.trans (EReal.coe_le_coe_iff.2 (by linarith))
      · have hy_nonneg : 0 ≤ y := not_lt.1 hy0
        obtain ⟨ε₀, hε₀, hy1_lt⟩ : ∃ ε₀ > 0, ENNReal.ofReal (y + 2 * ε₀) < rENN := by
          by_cases hr_top : rENN = ⊤
          · exact ⟨1, one_pos, by rw [hr_top]; exact ENNReal.ofReal_lt_top⟩
          · have hy_real : y < rENN.toReal :=
              (ENNReal.ofReal_lt_iff_lt_toReal hy_nonneg hr_top).1 hy_lt
            refine ⟨(rENN.toReal - y) / 4, by linarith, ?_⟩
            exact (ENNReal.ofReal_lt_iff_lt_toReal (by linarith) hr_top).2 (by linarith)
        set y₁ : ℝ := y + 2 * ε₀
        have hgt : ∀ z ∈ F, ENNReal.ofReal y₁ <
            PaperLib.MeasureTheory.lscRegularization (stepMatrixRate αNN hαNN p) z := fun z hz ↦
          hy1_lt.trans_le (iInf₂_le z hz)
        obtain ⟨δ, hδ, hclose⟩ := exists_pos_forall_mem_closed_lt_lscRegularization hF hne hgt
        set Kmax : ℕ := k * 4 ^ Nat.ceil (1 / (δ / 2) ^ 2)
        obtain ⟨N₀, hN₀⟩ := sum_upperColorPairs_sbm_bernoulliRate_ge p hp hε₀ Kmax
        set C : ℕ := (upperColorPairs Kmax).card
        have hC_nonneg : 0 ≤ (C : ℝ) := Nat.cast_nonneg C
        have hKmax_pos : (0 : ℝ) < Kmax := by dsimp [Kmax]; positivity
        have h_extra_nonneg : 0 ≤ (Kmax : ℝ) * Real.log (k : ℝ) :=
          mul_nonneg hKmax_pos.le (Real.log_nonneg (by exact_mod_cast hk_pos))
        obtain ⟨N₁, hN₁⟩ := exists_nat_gt
          ((Real.log (Kmax : ℝ) + (Kmax : ℝ) * Real.log (k : ℝ) + 2 * (C : ℝ)) / ε₀)
        obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 / δ)
        let Nreq : ℕ := max 1 (max N₀ (max N₁ N₂))
        have hev_le : ∀ᶠ n : ℕ in atTop,
            ((invSpeed (fun n : ℕ ↦ ((n : ℝ) * A) ^ 2) n : ℝ) : EReal) *
              ENNReal.log (sbmQuotLaw (fun i ↦ n * α i) p F) ≤ ((-y : ℝ) : EReal) := by
          filter_upwards [eventually_ge_atTop Nreq] with n hn
          have hn1 : 1 ≤ n := (le_max_left 1 _).trans hn
          let a : Fin k → ℕ := fun i ↦ n * α i
          let N : ℕ := ∑ i : Fin k, a i
          have hN_eq : (N : ℝ) = (n : ℝ) * A := by
            simp only [N, a, A, Nat.cast_sum, Nat.cast_mul, Finset.mul_sum]
          have hn_le_N : n ≤ N := by
            obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hα
            calc n = n * 1 := (mul_one n).symm
              _ ≤ n * α i₀ := Nat.mul_le_mul_left n (Nat.pos_of_ne_zero hi₀)
              _ ≤ ∑ i : Fin k, n * α i :=
                  Finset.single_le_sum (f := fun i ↦ n * α i) (fun _ _ ↦ Nat.zero_le _)
                    (Finset.mem_univ i₀)
          have hN1 : 1 ≤ N := hn1.trans hn_le_N
          have hNN₀ : N₀ ≤ N := (by dsimp [Nreq] at hn; omega : N₀ ≤ n).trans hn_le_N
          have hNN₁ : N₁ ≤ N := (by dsimp [Nreq] at hn; omega : N₁ ≤ n).trans hn_le_N
          have hNN₂ : N₂ ≤ N := (by dsimp [Nreq] at hn; omega : N₂ ≤ n).trans hn_le_N
          have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 hN1
          let _ : NeZero N := ⟨Nat.ne_of_gt hN1⟩
          let _ : MeasurableSingletonClass (SimpleGraph (Fin N)) :=
            SimpleGraph.instMeasurableSingletonClass
          let allM := Fintype.piFinset fun _ : upperColorPairs Kmax ↦ Finset.range (N ^ 2 + 1)
          let extM (m₀ : ∀ _ : upperColorPairs Kmax, ℕ) : Fin Kmax × Fin Kmax → ℕ :=
            fun q ↦ if hq : q ∈ upperColorPairs Kmax then m₀ ⟨q, hq⟩ else 0
          let P_pred (t : (Fin N → Fin Kmax) × (Fin Kmax → Fin k) ×
              (∀ _ : upperColorPairs Kmax, ℕ)) : Prop :=
            (∀ q ∈ upperColorPairs Kmax, extM t.2.2 q ≤ (colorBucketEdges t.1 q).card) ∧
            (∀ q ∈ upperColorPairs Kmax, (p (t.2.1 q.1) (t.2.1 q.2) : ℝ) = 0 → extM t.2.2 q = 0) ∧
            (∀ q ∈ upperColorPairs Kmax, (p (t.2.1 q.1) (t.2.1 q.2) : ℝ) = 1 →
              extM t.2.2 q = (colorBucketEdges t.1 q).card) ∧
            (y + ε₀) * (N : ℝ) ^ 2 ≤ ∑ q ∈ upperColorPairs Kmax,
              if (p (t.2.1 q.1) (t.2.1 q.2) : ℝ) ∈ Set.Ioo 0 1 then
                2 * ((colorBucketEdges t.1 q).card : ℝ) *
                  bernoulliRate (p (t.2.1 q.1) (t.2.1 q.2) : ℝ)
                    ((extM t.2.2 q : ℝ) / ((colorBucketEdges t.1 q).card : ℝ))
              else 0
          let B := ((Finset.univ : Finset (Fin N → Fin Kmax)) ×ˢ
              ((Finset.univ : Finset (Fin Kmax → Fin k)) ×ˢ allM)).filter P_pred
          let bucketFinset
              (t : (Fin N → Fin Kmax) × (Fin Kmax → Fin k) × (∀ _ : upperColorPairs Kmax, ℕ)) :
              Finset (SimpleGraph (Fin N)) :=
            (colorBucketGraphs t.1 (extM t.2.2)).filter fun G ↦ ∀ v, sbmBlockOf a v = t.2.1 (t.1 v)
          have hF_cover :
              {G : SimpleGraph (Fin N) |
                SeparationQuotient.mk (finiteGraphGraphon G) ∈ F ∧ sbmGraphLaw a p {G} ≠ 0} ⊆
                ((B.biUnion bucketFinset : Finset _) : Set (SimpleGraph (Fin N))) := by
            rintro G ⟨hGF, hGpos⟩
            obtain ⟨c, β, hcompat, hcut⟩ := sbm_weak_regularity_coloring hn1 α hα p hδ G
            let u : GraphonSpaceI := SeparationQuotient.mk
              ((stepGraphonAvg (Finpartition.ofFibers c)
                (fun s _ ↦ s.to_countable.measurableSet) (sbmDiagFill a p G)).comap
                (cellFin N) measurable_cellFin volume)
            have hdist_u : dist u (SeparationQuotient.mk (finiteGraphGraphon G)) ≤ δ := by
              have hinv_le : 1 / (N : ℝ) ≤ δ / 2 := by
                have hN2_lt : 2 / δ < (N : ℝ) := hN₂.trans_le (by exact_mod_cast hNN₂)
                rw [div_le_div_iff₀ hN_pos two_pos]; linarith [(div_lt_iff₀ hδ).1 hN2_lt]
              rw [dist_graphonSpace_mk_mk, cutDist_comm]; exact hcut.trans (by linarith)
            have hrate_gt := hclose (SeparationQuotient.mk (finiteGraphGraphon G)) hGF u hdist_u
            have hrate_le : stepMatrixRate αNN hαNN p u ≤
                ENNReal.ofReal ((1 / (N : ℝ) ^ 2) *
                  ∑ a' : Fin Kmax, ∑ b' : Fin Kmax, colorBlockRateTerm p c β G a' b') :=
              stepMatrixRate_stepGraphonAvg_sbmDiagFill_le hn1 α hα p hp c β hcompat G hGpos
            have hlt_real : y₁ < (1 / (N : ℝ) ^ 2) *
                ∑ a' : Fin Kmax, ∑ b' : Fin Kmax, colorBlockRateTerm p c β G a' b' := by
              by_contra hnot; push Not at hnot
              exact not_lt_of_ge (ENNReal.ofReal_le_ofReal hnot) (hrate_gt.trans_le hrate_le)
            have hsum_gt : y₁ * (N : ℝ) ^ 2 <
                ∑ a' : Fin Kmax, ∑ b' : Fin Kmax, colorBlockRateTerm p c β G a' b' := by
              have hN2_pos : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
              calc y₁ * (N : ℝ) ^ 2
                  < ((1 / (N : ℝ) ^ 2) * ∑ a' : Fin Kmax, ∑ b' : Fin Kmax,
                      colorBlockRateTerm p c β G a' b') * (N : ℝ) ^ 2 :=
                      mul_lt_mul_of_pos_right hlt_real hN2_pos
                _ = ∑ a' : Fin Kmax, ∑ b' : Fin Kmax, colorBlockRateTerm p c β G a' b' := by
                      field_simp [hN2_pos.ne']
            have hexp_ge := hN₀ N hNN₀ c β G
            have hexp_ge' : (y + ε₀) * (N : ℝ) ^ 2 ≤ ∑ q ∈ upperColorPairs Kmax,
                if (p (β q.1) (β q.2) : ℝ) ∈ Set.Ioo 0 1 then
                  2 * ((colorBucketEdges c q).card : ℝ) *
                    bernoulliRate (p (β q.1) (β q.2) : ℝ)
                      (((G.edgeFinset ∩ colorBucketEdges c q).card : ℝ) /
                        ((colorBucketEdges c q).card : ℝ))
                else 0 := by
              have hy1_eq : y₁ * (N : ℝ) ^ 2 - ε₀ * (N : ℝ) ^ 2 = (y + ε₀) * (N : ℝ) ^ 2 := by
                dsimp only [y₁]; ring
              linarith
            let m₀ : ∀ _ : upperColorPairs Kmax, ℕ :=
              fun q ↦ (G.edgeFinset ∩ colorBucketEdges c q.1).card
            have hm₀_all : m₀ ∈ allM := by
              rw [Fintype.mem_piFinset]; intro q; rw [Finset.mem_range, Nat.lt_succ_iff]
              calc (G.edgeFinset ∩ colorBucketEdges c q.1).card
                  ≤ (⊤ : SimpleGraph (Fin N)).edgeFinset.card := Finset.card_le_card
                    (Finset.inter_subset_right.trans (colorBucketEdges_subset_top _ _))
                _ = N.choose 2 := by
                    rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
                _ ≤ N ^ 2 := by
                    rw [Nat.choose_two_right]
                    exact (Nat.div_le_self _ _).trans
                      ((Nat.mul_le_mul_left N (Nat.sub_le N 1)).trans_eq (sq N).symm)
            have hmemB : (c, (β, m₀)) ∈ B := by
              simp only [B, P_pred, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
                hm₀_all, true_and, extM]
              refine ⟨fun q hq ↦ ?_, fun q hq hp0 ↦ ?_, fun q hq hp1 ↦ ?_, ?_⟩
              · simp only [hq, ↓reduceDIte, m₀]
                exact Finset.card_le_card Finset.inter_subset_right
              · simp only [hq, ↓reduceDIte, m₀]
                exact card_inter_colorBucketEdges_eq_zero_of_sbm_ne_zero a hp c β hcompat G hGpos
                  hp0
              · simp only [hq, ↓reduceDIte, m₀]
                exact card_inter_colorBucketEdges_eq_of_sbm_ne_zero a hp c β hcompat G hGpos hp1
              · refine hexp_ge'.trans_eq (Finset.sum_congr rfl fun q hq ↦ ?_)
                simp only [hq, ↓reduceDIte, m₀]
            rw [Finset.mem_coe, Finset.mem_biUnion]
            refine ⟨(c, (β, m₀)), hmemB, Finset.mem_filter.2 ⟨?_, hcompat⟩⟩
            rw [mem_colorBucketGraphs]; intro q hq; simp only [extM, hq, ↓reduceDIte, m₀]
          have hprob_eq : (sbmQuotLaw a p).real F =
              (sbmGraphLaw a p).real
                {G : SimpleGraph (Fin N) |
                  SeparationQuotient.mk (finiteGraphGraphon G) ∈ F ∧ sbmGraphLaw a p {G} ≠ 0} := by
            rw [Measure.real, Measure.real, sbmQuotLaw_apply a p hF.measurableSet]
            congr 1
            let S₁ : Set (SimpleGraph (Fin N)) :=
              {G | SeparationQuotient.mk (finiteGraphGraphon G) ∈ F}
            let S₂ : Set (SimpleGraph (Fin N)) :=
              {G | SeparationQuotient.mk (finiteGraphGraphon G) ∈ F ∧ sbmGraphLaw a p {G} ≠ 0}
            have hsub_fin : S₂.toFinite.toFinset ⊆ S₁.toFinite.toFinset := fun G hG ↦ by
              simp only [Set.Finite.mem_toFinset] at hG ⊢; exact hG.1
            have hreal_eq : (sbmGraphLaw a p).real S₁ = (sbmGraphLaw a p).real S₂ := by
              rw [← S₁.toFinite.coe_toFinset, ← S₂.toFinite.coe_toFinset,
                ← MeasureTheory.sum_measureReal_singleton,
                ← MeasureTheory.sum_measureReal_singleton, ← Finset.sum_sdiff hsub_fin]
              have hzero : ∑ G ∈ S₁.toFinite.toFinset \ S₂.toFinite.toFinset,
                  (sbmGraphLaw a p).real {G} = 0 := Finset.sum_eq_zero fun G hG ↦ by
                rw [Finset.mem_sdiff, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset] at hG
                have hG0 : sbmGraphLaw a p {G} = 0 := by by_contra hne0; exact hG.2 ⟨hG.1, hne0⟩
                simp [Measure.real, hG0]
              rw [hzero, zero_add]
            exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
              (measure_ne_top _ _)).1 hreal_eq
          have hprob_le : (sbmQuotLaw a p).real F ≤
              ∑ t ∈ B, (sbmGraphLaw a p).real
                {G : SimpleGraph (Fin N) |
                  G ∈ colorBucketGraphs t.1 (extM t.2.2) ∧
                    ∀ v, sbmBlockOf a v = t.2.1 (t.1 v)} := by
            rw [hprob_eq]
            calc (sbmGraphLaw a p).real
                  {G | SeparationQuotient.mk (finiteGraphGraphon G) ∈ F ∧ sbmGraphLaw a p {G} ≠ 0}
                ≤ (sbmGraphLaw a p).real
                    ((B.biUnion bucketFinset : Finset _) : Set (SimpleGraph (Fin N))) :=
                    measureReal_mono hF_cover
              _ ≤ ∑ t ∈ B, (sbmGraphLaw a p).real (bucketFinset t : Set (SimpleGraph (Fin N))) := by
                    simpa only [Finset.coe_biUnion, Finset.mem_coe] using
                      measureReal_biUnion_finset_le B fun t ↦
                        (bucketFinset t : Set (SimpleGraph (Fin N)))
              _ = ∑ t ∈ B, (sbmGraphLaw a p).real
                    {G | G ∈ colorBucketGraphs t.1 (extM t.2.2) ∧
                      ∀ v, sbmBlockOf a v = t.2.1 (t.1 v)} :=
                    Finset.sum_congr rfl fun t _ ↦ by
                      congr 1; ext G; simp only [bucketFinset, Finset.mem_coe,
                        Finset.mem_filter]; rfl
          have hterm_le : ∀ t ∈ B, (sbmGraphLaw a p).real
              {G | G ∈ colorBucketGraphs t.1 (extM t.2.2) ∧ ∀ v, sbmBlockOf a v = t.2.1 (t.1 v)} ≤
              Real.exp (- ((y + ε₀) * (N : ℝ) ^ 2)) := fun t ht ↦ by
            simp only [B, P_pred, Finset.mem_filter] at ht
            exact (measureReal_sbmGraphLaw_colorBucketGraphs_le a p hp t.1 t.2.1 (extM t.2.2)
              ht.2.1 ht.2.2.1 ht.2.2.2.1).trans (Real.exp_le_exp.2 (neg_le_neg ht.2.2.2.2))
          have hB_card : (B.card : ℝ) ≤
              (Kmax : ℝ) ^ N * (k : ℝ) ^ Kmax * ((N : ℝ) ^ 2 + 1) ^ C := by
            have hsub := Finset.card_filter_le ((Finset.univ : Finset (Fin N → Fin Kmax)) ×ˢ
                ((Finset.univ : Finset (Fin Kmax → Fin k)) ×ˢ allM)) P_pred
            have hall : ((Finset.univ : Finset (Fin N → Fin Kmax)) ×ˢ
                ((Finset.univ : Finset (Fin Kmax → Fin k)) ×ˢ allM)).card =
                Kmax ^ N * k ^ Kmax * (N ^ 2 + 1) ^ C := by
              dsimp only [allM, C]
              simp only [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
                Fintype.card_piFinset, Finset.card_range, Finset.prod_const, Fintype.card_coe]
              ring
            exact_mod_cast hsub.trans_eq hall
          have hreal_bound : (sbmQuotLaw a p).real F ≤ Real.exp (- (y * (N : ℝ) ^ 2)) := by
            calc (sbmQuotLaw a p).real F
                ≤ (B.card : ℝ) * Real.exp (- ((y + ε₀) * (N : ℝ) ^ 2)) := by
                    simpa [Finset.sum_const, nsmul_eq_mul] using
                      hprob_le.trans (Finset.sum_le_sum hterm_le)
              _ ≤ (Kmax : ℝ) ^ N * (k : ℝ) ^ Kmax * ((N : ℝ) ^ 2 + 1) ^ C *
                    Real.exp (- ((y + ε₀) * (N : ℝ) ^ 2)) :=
                    mul_le_mul_of_nonneg_right hB_card (Real.exp_pos _).le
              _ ≤ Real.exp (- (y * (N : ℝ) ^ 2)) := by
                    rw [← Real.exp_log (pow_pos hKmax_pos N),
                      ← Real.exp_log (pow_pos (by exact_mod_cast hk_pos) Kmax),
                      ← Real.exp_log (by positivity : (0 : ℝ) < ((N : ℝ) ^ 2 + 1) ^ C),
                      ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp,
                      Real.log_pow, Real.log_pow, Real.log_pow]
                    have hlog_sq : Real.log ((N : ℝ) ^ 2 + 1) ≤ 2 * (N : ℝ) := by
                      have h1 := Real.log_le_log (by positivity : (0 : ℝ) < (N : ℝ) ^ 2 + 1)
                        (by nlinarith : (N : ℝ) ^ 2 + 1 ≤ ((N : ℝ) + 1) ^ 2)
                      have h2 : Real.log (((N : ℝ) + 1) ^ 2) = 2 * Real.log ((N : ℝ) + 1) := by
                        rw [Real.log_pow]; norm_num
                      linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (N : ℝ) + 1)]
                    have hlin := (div_lt_iff₀ hε₀).1 (hN₁.trans_le (Nat.cast_le.2 hNN₁))
                    have hmul_C := mul_le_mul_of_nonneg_left hlog_sq hC_nonneg
                    have hextra : (Kmax : ℝ) * Real.log (k : ℝ) ≤
                        (N : ℝ) * ((Kmax : ℝ) * Real.log (k : ℝ)) :=
                      le_mul_of_one_le_left h_extra_nonneg (by exact_mod_cast hN1)
                    nlinarith
          have hspeed_pos : 0 < ((n : ℝ) * A) ^ 2 := by
            have : (0 : ℝ) < n := Nat.cast_pos.2 hn1; positivity
          rw [invSpeed_mul_log_eq_of_pos (a := fun n : ℕ ↦ ((n : ℝ) * A) ^ 2) hspeed_pos]
          by_cases hm0 : sbmQuotLaw a p F = 0
          · rw [hm0, ENNReal.log_zero,
              EReal.mul_bot_of_pos (by exact_mod_cast inv_pos.2 hspeed_pos)]
            exact bot_le
          · have hmeas_pos : 0 < (sbmQuotLaw a p).real F :=
              ENNReal.toReal_pos hm0 (measure_ne_top _ _)
            rw [ENNReal.log_pos_real hm0 (measure_ne_top _ _), ← EReal.coe_mul,
              EReal.coe_le_coe_iff]
            have hlog_le := (Real.log_le_log hmeas_pos hreal_bound).trans_eq (Real.log_exp _)
            have hN2_pos : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
            rw [← hN_eq]
            calc (((N : ℝ) ^ 2)⁻¹) * Real.log ((sbmQuotLaw a p).real F)
                ≤ (((N : ℝ) ^ 2)⁻¹) * (-(y * (N : ℝ) ^ 2)) :=
                  mul_le_mul_of_nonneg_left hlog_le (inv_nonneg.2 hN2_pos.le)
              _ = -y := by field_simp [hN2_pos.ne']
        exact limsup_le_of_le (by isBoundedDefault) hev_le
  · have hemp : F = ∅ := Set.not_nonempty_iff_eq_empty.1 hne
    have hev : ∀ᶠ n : ℕ in atTop,
        ((invSpeed (fun n : ℕ ↦ ((n : ℝ) * A) ^ 2) n : ℝ) : EReal) *
          ENNReal.log (sbmQuotLaw (fun i ↦ n * α i) p F) = ⊥ := by
      filter_upwards [hev_speed] with n hspeed
      rw [hemp, measure_empty,
        invSpeed_mul_log_eq_of_pos (a := fun n : ℕ ↦ ((n : ℝ) * A) ^ 2) hspeed,
        ENNReal.log_zero, EReal.mul_bot_of_pos (by exact_mod_cast inv_pos.2 hspeed)]
    rw [limsup_congr hev, limsup_const_bot, hemp]; simp

end DenseGraphLimits
end
end
