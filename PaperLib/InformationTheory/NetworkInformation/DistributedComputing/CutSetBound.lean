module

public import PaperLib.InformationTheory.NetworkInformation.DistributedComputing.Basic
public import PaperLib.InformationTheory.Entropy.Conditional
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Data.Finset.Sort

/-!
# Information-Theoretic Cut-Set Lower Bound and Super-Node Reduction for MapReduce

This module develops the information-theoretic converse bound and heterogeneous super-node
reduction for MapReduce coded distributed computing over finite fields $\mathbb{F}_{2^V}$:

1. **Availability and demand node sets, counts, and cut-set functional**: defines the
   local-availability node set `PaperLib.InformationTheory.MapReduceScheme.availNodes`
   ($\mathcal{A}(n)$), the remote-demand node set
   `PaperLib.InformationTheory.MapReduceScheme.demandNodes` ($\mathcal{D}(q, n)$), the
   availability--demand pair counts
   `PaperLib.InformationTheory.MapReduceScheme.availDemandCount` ($a_{j, d}$), and the cut-set
   lower-bound functional `PaperLib.InformationTheory.MapReduceScheme.cutSetBound`, establishing
   disjointness, coverage bounds, and the exact partition identity `sum_availDemandCount`.
2. **Uniform intermediate-value entropy and the Li--Maddah-Ali--Yu--Avestimehr cut-set bound**:
   defines coordinate restriction `PaperLib.InformationTheory.MapReduceScheme.restrictPairs` under
   the uniform probability measure on $\mathbb{F}_{2^V}^{Q \times N}$, proves exact unconditional
   and conditional entropy formulas (`shannonEntropyRVReal_restrictPairs`,
   `condEntropyRVReal_restrictPairs`), establishes the inductive leave-one-out subset conditional
   entropy inequality (`subset_condEntropy_cutSet_bound`), and deduces both the bit-level bound
   (`mul_cutSetBound_sum_le_totalCommBits`) and the normalized communication load bound
   `PaperLib.InformationTheory.MapReduceScheme.cutSetBound_le_commLoad`.
3. **Super-node reduction for non-reducing helpers and concrete tightness**: proves solver
   nonemptiness (`one_le_card_compl_of_reduceFuncs_empty`), constructs the merged super-node
   scheme `PaperLib.InformationTheory.MapReduceScheme.mergeHelpers` preserving exact decoding,
   total communication bits, normalized communication load, and maximum Reduce load, defines
   two-subsystem helper--solver counts (`solverAvailHelperCount`), proves the helper--solver
   cut-set lower bound (`helperSolver_cutSetBound_le_commLoad`), and verifies exact tightness
   `cutSetBound_codedTriad` on `codedTriad`.

## Main definitions

- `PaperLib.InformationTheory.MapReduceScheme.availNodes`,
  `PaperLib.InformationTheory.MapReduceScheme.demandNodes`,
  `PaperLib.InformationTheory.MapReduceScheme.availDemandCount`,
  `PaperLib.InformationTheory.MapReduceScheme.cutSetBound`
- `PaperLib.InformationTheory.MapReduceScheme.restrictPairs`
- `PaperLib.InformationTheory.MapReduceScheme.mergeHelpers`,
  `PaperLib.InformationTheory.MapReduceScheme.solverAvailHelperCount`

## Main results

- `PaperLib.InformationTheory.MapReduceScheme.one_le_card_availNodes`,
  `PaperLib.InformationTheory.MapReduceScheme.disjoint_availNodes_demandNodes`,
  `PaperLib.InformationTheory.MapReduceScheme.sum_availDemandCount`,
  `PaperLib.InformationTheory.MapReduceScheme.cutSetBound_nonneg`
- `PaperLib.InformationTheory.MapReduceScheme.shannonEntropyRVReal_restrictPairs`,
  `PaperLib.InformationTheory.MapReduceScheme.condEntropyRVReal_restrictPairs`,
  `PaperLib.InformationTheory.MapReduceScheme.subset_condEntropy_cutSet_bound`,
  `PaperLib.InformationTheory.MapReduceScheme.mul_cutSetBound_sum_le_totalCommBits`,
  `PaperLib.InformationTheory.MapReduceScheme.cutSetBound_le_commLoad`
- `PaperLib.InformationTheory.MapReduceScheme.one_le_card_compl_of_reduceFuncs_empty`,
  `PaperLib.InformationTheory.MapReduceScheme.totalCommBits_mergeHelpers`,
  `PaperLib.InformationTheory.MapReduceScheme.commLoad_mergeHelpers`,
  `PaperLib.InformationTheory.MapReduceScheme.maxReduceLoad_mergeHelpers`,
  `PaperLib.InformationTheory.MapReduceScheme.helperSolver_cutSetBound_le_commLoad`,
  `PaperLib.InformationTheory.MapReduceScheme.cutSetBound_codedTriad`

## References

- S. Li, M. A. Maddah-Ali, Q. Yu, and A. S. Avestimehr, *A fundamental tradeoff between
  computation and communication in distributed computing*, IEEE Trans. Inform. Theory 64 (2018),
  no. 1, 109–128. DOI: `10.1109/tit.2017.2756959`.
- T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley-Interscience,
  2006. DOI: `10.1002/047174882x`.
- I. Csiszár and J. Körner, *Information Theory: Coding Theorems for Discrete Memoryless Systems*,
  2nd ed., Cambridge University Press, 2011. ISBN: `978-0-521-19681-9`.
-/

public section

namespace PaperLib.InformationTheory

open _root_.InformationTheory

/-- Noncomputable `Fintype` instance on `GaloisField p n`. -/
noncomputable scoped instance instFintypeGaloisField (p n : ℕ) [Fact (Nat.Prime p)] :
    Fintype (GaloisField p n) :=
  Fintype.ofFinite (GaloisField p n)

/-- Discrete measurable space structure on `GaloisField p n`. -/
scoped instance instMeasurableSpaceGaloisField (p n : ℕ) [Fact (Nat.Prime p)] :
    MeasurableSpace (GaloisField p n) := ⊤

/-- Singleton sets are measurable in `GaloisField p n`. -/
scoped instance instMeasurableSingletonClassGaloisField (p n : ℕ) [Fact (Nat.Prime p)] :
    MeasurableSingletonClass (GaloisField p n) := ⟨fun _ ↦ trivial⟩

/-- Discrete measurable space structure on `BitWord ℓ`. -/
scoped instance instMeasurableSpaceBitWord (ℓ : ℕ) : MeasurableSpace (BitWord ℓ) := ⊤

/-- Singleton sets are measurable in `BitWord ℓ`. -/
scoped instance instMeasurableSingletonClassBitWord (ℓ : ℕ) :
    MeasurableSingletonClass (BitWord ℓ) :=
  ⟨fun _ ↦ trivial⟩

namespace MapReduceScheme

/-! ### 1. Availability and demand node sets, counts, and cut-set functional -/

section AvailabilityAndDemand

variable {Q N V K : ℕ}

/-- Local-availability node set `A(n)` consisting of computing nodes that store file `n`. -/
@[expose] def availNodes (S : MapReduceScheme Q N V K) (n : Fin N) : Finset (Fin K) :=
  Finset.univ.filter fun k ↦ n ∈ S.mapFiles k

/-- Definitional unfolding of `MapReduceScheme.availNodes`. -/
lemma availNodes_def (S : MapReduceScheme Q N V K) (n : Fin N) :
    S.availNodes n = Finset.univ.filter fun k ↦ n ∈ S.mapFiles k := rfl

/-- Membership characterization for `MapReduceScheme.availNodes`. -/
@[simp, grind =]
theorem mem_availNodes (S : MapReduceScheme Q N V K) (n : Fin N) (k : Fin K) :
    k ∈ S.availNodes n ↔ n ∈ S.mapFiles k := by simp [availNodes_def]

/-- Every input file `n` is stored at least at one computing node (`1 ≤ |A(n)|`). -/
theorem one_le_card_availNodes (S : MapReduceScheme Q N V K) (n : Fin N) :
    1 ≤ (S.availNodes n).card := by
  have hn : n ∈ Finset.univ.biUnion S.mapFiles := by rw [S.mapFiles_cover]; exact Finset.mem_univ n
  obtain ⟨k, _, hnk⟩ := Finset.mem_biUnion.mp hn
  exact Finset.card_pos.mpr ⟨k, (S.mem_availNodes n k).mpr hnk⟩

/-- The number of nodes storing input file `n` is at most `K`. -/
theorem card_availNodes_le (S : MapReduceScheme Q N V K) (n : Fin N) :
    (S.availNodes n).card ≤ K := by simpa using Finset.card_le_univ (S.availNodes n)

/-- Remote-demand node set `D(q, n)` consisting of computing nodes assigned Reduce function `q`
that do not locally store file `n`. -/
@[expose] def demandNodes (S : MapReduceScheme Q N V K) (q : Fin Q) (n : Fin N) : Finset (Fin K) :=
  Finset.univ.filter fun k ↦ q ∈ S.reduceFuncs k ∧ n ∉ S.mapFiles k

/-- Definitional unfolding of `MapReduceScheme.demandNodes`. -/
lemma demandNodes_def (S : MapReduceScheme Q N V K) (q : Fin Q) (n : Fin N) :
    S.demandNodes q n = Finset.univ.filter fun k ↦ q ∈ S.reduceFuncs k ∧ n ∉ S.mapFiles k := rfl

/-- Membership characterization for `MapReduceScheme.demandNodes`. -/
@[simp, grind =]
theorem mem_demandNodes (S : MapReduceScheme Q N V K) (q : Fin Q) (n : Fin N) (k : Fin K) :
    k ∈ S.demandNodes q n ↔ q ∈ S.reduceFuncs k ∧ n ∉ S.mapFiles k := by simp [demandNodes_def]

/-- Local-availability and remote-demand node sets are disjoint (`A(n) ∩ D(q, n) = ∅`). -/
theorem disjoint_availNodes_demandNodes (S : MapReduceScheme Q N V K) (q : Fin Q) (n : Fin N) :
    Disjoint (S.availNodes n) (S.demandNodes q n) := by
  rw [Finset.disjoint_left]
  intro k hka hkd
  exact ((S.mem_demandNodes q n k).mp hkd).2 ((S.mem_availNodes n k).mp hka)

/-- Total number of nodes storing `n` or remotely demanding `(q, n)` is at most `K`. -/
theorem card_availNodes_add_card_demandNodes_le (S : MapReduceScheme Q N V K)
    (q : Fin Q) (n : Fin N) :
    (S.availNodes n).card + (S.demandNodes q n).card ≤ K := by
  rw [← Finset.card_union_of_disjoint (S.disjoint_availNodes_demandNodes q n)]
  simpa using Finset.card_le_univ (S.availNodes n ∪ S.demandNodes q n)

/-- Number `a_{j, d}` of intermediate-value pairs `(q, n)` stored at `j` nodes and remotely
demanded at `d` nodes. -/
@[expose] def availDemandCount (S : MapReduceScheme Q N V K) (j d : ℕ) : ℕ :=
  (Finset.univ.filter fun p : Fin Q × Fin N ↦
    (S.availNodes p.2).card = j ∧ (S.demandNodes p.1 p.2).card = d).card

/-- Definitional unfolding of `MapReduceScheme.availDemandCount`. -/
lemma availDemandCount_def (S : MapReduceScheme Q N V K) (j d : ℕ) :
    S.availDemandCount j d =
      (Finset.univ.filter fun p : Fin Q × Fin N ↦
        (S.availNodes p.2).card = j ∧ (S.demandNodes p.1 p.2).card = d).card := rfl

/-- `a_{0, d} = 0` for all `d`, since every file is stored at least at one node. -/
@[simp, grind =]
theorem availDemandCount_zero_left (S : MapReduceScheme Q N V K) (d : ℕ) :
    S.availDemandCount 0 d = 0 := by
  rw [availDemandCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p _ hp
  have h1 := S.one_le_card_availNodes p.2
  omega

/-- `a_{j, d} = 0` whenever `K < j + d`. -/
theorem availDemandCount_eq_zero_of_lt (S : MapReduceScheme Q N V K) {j d : ℕ}
    (h : K < j + d) :
    S.availDemandCount j d = 0 := by
  rw [availDemandCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p _ hp
  have hle := S.card_availNodes_add_card_demandNodes_le p.1 p.2
  omega

private lemma sum_Icc_pair_biUnion {α : Type*} [AddCommMonoid α] (a b : ℕ) (lo hi : ℕ → ℕ)
    (f : ℕ × ℕ → α) :
    ∑ jd ∈ (Finset.Icc a b).biUnion (fun j ↦ (Finset.Icc (lo j) (hi j)).image (Prod.mk j)),
      f jd = ∑ j ∈ Finset.Icc a b, ∑ d ∈ Finset.Icc (lo j) (hi j), f (j, d) := by
  have hdisj :
      ((Finset.Icc a b : Finset ℕ) : Set ℕ).PairwiseDisjoint
        (fun j ↦ (Finset.Icc (lo j) (hi j)).image (Prod.mk j)) := by
    intro j₁ _ j₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rcases Finset.mem_image.mp hx₁ with ⟨d₁, _, rfl⟩
    rcases Finset.mem_image.mp hx₂ with ⟨d₂, _, h⟩
    exact hne (Prod.mk.inj h).1.symm
  rw [Finset.sum_biUnion hdisj]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_image fun _ _ _ _ h ↦ (Prod.mk.inj h).2

/-- Partition identity: summing `a_{j, d}` over `1 ≤ j ≤ K` and `0 ≤ d ≤ K - j` equals `Q * N`. -/
theorem sum_availDemandCount (S : MapReduceScheme Q N V K) :
    ∑ j ∈ Finset.Icc 1 K, ∑ d ∈ Finset.Icc 0 (K - j), S.availDemandCount j d = Q * N := by
  let t : Finset (ℕ × ℕ) :=
    (Finset.Icc 1 K).biUnion (fun j ↦ (Finset.Icc 0 (K - j)).image (Prod.mk j))
  let f : Fin Q × Fin N → ℕ × ℕ :=
    fun p ↦ ((S.availNodes p.2).card, (S.demandNodes p.1 p.2).card)
  have hmaps : ((Finset.univ : Finset (Fin Q × Fin N)) : Set (Fin Q × Fin N)).MapsTo f t := by
    intro p _
    have hj1 := S.one_le_card_availNodes p.2
    have hjd := S.card_availNodes_add_card_demandNodes_le p.1 p.2
    refine Finset.mem_biUnion.mpr ⟨(S.availNodes p.2).card,
      Finset.mem_Icc.mpr ⟨hj1, by omega⟩, Finset.mem_image.mpr ⟨(S.demandNodes p.1 p.2).card,
        Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩, rfl⟩⟩
  have hcard := Finset.card_eq_sum_card_fiberwise hmaps
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    sum_Icc_pair_biUnion] at hcard
  refine (Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_).trans hcard.symm
  rw [availDemandCount_def]
  refine congrArg Finset.card (Finset.ext fun p ↦ ?_)
  simp [f, Prod.mk.injEq]

/-- Information-theoretic cut-set lower-bound functional
`(1 / (Q * N)) * ∑_{j=1}^K ∑_{d=1}^{K-j} a_{j, d} * d / (j + d - 1)`. -/
@[expose] noncomputable def cutSetBound (S : MapReduceScheme Q N V K) : ℝ :=
  (∑ j ∈ Finset.Icc 1 K, ∑ d ∈ Finset.Icc 1 (K - j),
    (S.availDemandCount j d : ℝ) * ((d : ℝ) / ((j : ℝ) + (d : ℝ) - 1))) /
    ((Q : ℝ) * (N : ℝ))

/-- Definitional unfolding of `MapReduceScheme.cutSetBound`. -/
lemma cutSetBound_def (S : MapReduceScheme Q N V K) :
    S.cutSetBound =
      (∑ j ∈ Finset.Icc 1 K, ∑ d ∈ Finset.Icc 1 (K - j),
        (S.availDemandCount j d : ℝ) * ((d : ℝ) / ((j : ℝ) + (d : ℝ) - 1))) /
        ((Q : ℝ) * (N : ℝ)) := rfl

/-- The cut-set lower-bound functional is nonnegative. -/
theorem cutSetBound_nonneg (S : MapReduceScheme Q N V K) : 0 ≤ S.cutSetBound := by
  rw [cutSetBound_def]
  refine div_nonneg (Finset.sum_nonneg fun j hj ↦ Finset.sum_nonneg fun d hd ↦ ?_) (by positivity)
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast (Finset.mem_Icc.mp hj).1
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (Finset.mem_Icc.mp hd).1
  exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg (Nat.cast_nonneg _) (by linarith))

private lemma sum_availDemandCount_mul_eq_sum_pairs (S : MapReduceScheme Q N V K) :
    ∑ j ∈ Finset.Icc 1 K, ∑ d ∈ Finset.Icc 1 (K - j),
      (S.availDemandCount j d : ℝ) * ((d : ℝ) / ((j : ℝ) + (d : ℝ) - 1)) =
      ∑ p ∈ Finset.univ.filter (fun p : Fin Q × Fin N ↦ 1 ≤ (S.demandNodes p.1 p.2).card),
        ((S.demandNodes p.1 p.2).card : ℝ) /
          (((S.availNodes p.2).card : ℝ) + ((S.demandNodes p.1 p.2).card : ℝ) - 1) := by
  let s : Finset (Fin Q × Fin N) :=
    Finset.univ.filter (fun p : Fin Q × Fin N ↦ 1 ≤ (S.demandNodes p.1 p.2).card)
  let t : Finset (ℕ × ℕ) :=
    (Finset.Icc 1 K).biUnion (fun j ↦ (Finset.Icc 1 (K - j)).image (Prod.mk j))
  let f : Fin Q × Fin N → ℕ × ℕ :=
    fun p ↦ ((S.availNodes p.2).card, (S.demandNodes p.1 p.2).card)
  let g : Fin Q × Fin N → ℝ :=
    fun p ↦ ((S.demandNodes p.1 p.2).card : ℝ) /
      (((S.availNodes p.2).card : ℝ) + ((S.demandNodes p.1 p.2).card : ℝ) - 1)
  have hmaps : (s : Set (Fin Q × Fin N)).MapsTo f t := by
    intro p hp
    have hd1 : 1 ≤ (S.demandNodes p.1 p.2).card := (Finset.mem_filter.mp hp).2
    have hj1 := S.one_le_card_availNodes p.2
    have hjd := S.card_availNodes_add_card_demandNodes_le p.1 p.2
    refine Finset.mem_biUnion.mpr ⟨(S.availNodes p.2).card,
      Finset.mem_Icc.mpr ⟨hj1, by omega⟩, Finset.mem_image.mpr ⟨(S.demandNodes p.1 p.2).card,
        Finset.mem_Icc.mpr ⟨hd1, by omega⟩, rfl⟩⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps g, sum_Icc_pair_biUnion]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun d hd ↦ ?_
  have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
  have hcongr :
      ∑ p ∈ s.filter (fun p ↦ f p = (j, d)), g p =
        ∑ _p ∈ s.filter (fun p ↦ f p = (j, d)), ((d : ℝ) / ((j : ℝ) + (d : ℝ) - 1)) := by
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hfp : f p = (j, d) := (Finset.mem_filter.mp hp).2
    simp [g, (Prod.mk.inj hfp).1, (Prod.mk.inj hfp).2]
  rw [hcongr, Finset.sum_const, nsmul_eq_mul, availDemandCount_def]
  refine congrArg (fun n : ℕ ↦ (n : ℝ) * _) (congrArg Finset.card (Finset.ext fun p ↦ ?_))
  simp only [s, f, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
  exact ⟨fun h ↦ ⟨by omega, h⟩, fun h ↦ h.2⟩

end AvailabilityAndDemand

/-! ### 2. Uniform intermediate-value entropy and the cut-set lower bound -/

section CutSetProof

open MeasureTheory ProbabilityTheory ENNReal

variable {Q N V K : ℕ}

/-- Restriction of an intermediate-value array `v : Fin Q × Fin N → GaloisField 2 V` to a
subset `E : Finset (Fin Q × Fin N)` of `(reduce-task, file)` index pairs. -/
@[expose] def restrictPairs (E : Finset (Fin Q × Fin N))
    (v : Fin Q × Fin N → GaloisField 2 V) : E → GaloisField 2 V :=
  fun p ↦ v p.1

/-- Definitional unfolding of `MapReduceScheme.restrictPairs`. -/
lemma restrictPairs_def (E : Finset (Fin Q × Fin N))
    (v : Fin Q × Fin N → GaloisField 2 V) :
    restrictPairs E v = fun p ↦ v p.1 := rfl

/-- Coordinate evaluation of `MapReduceScheme.restrictPairs`. -/
@[simp, grind =]
theorem restrictPairs_apply (E : Finset (Fin Q × Fin N))
    (v : Fin Q × Fin N → GaloisField 2 V) (p : E) :
    restrictPairs E v p = v p.1 := rfl

private def fiberRestrictEquiv (E : Finset (Fin Q × Fin N)) (y : E → GaloisField 2 V) :
    {v : Fin Q × Fin N → GaloisField 2 V // restrictPairs E v = y} ≃
      (↑(Eᶜ) → GaloisField 2 V) where
  toFun v p := v.1 p.1
  invFun w :=
    ⟨fun p ↦ if hp : p ∈ E then y ⟨p, hp⟩ else w ⟨p, Finset.mem_compl.mpr hp⟩,
      funext fun ⟨p, hp⟩ ↦ dite_eq_left hp⟩
  left_inv v := Subtype.ext (funext fun p ↦ by
    dsimp only
    split_ifs with hp
    · exact (congr_fun v.2 ⟨p, hp⟩).symm
    · rfl)
  right_inv w := funext fun ⟨p, hp⟩ ↦ by dsimp only; rw [dite_eq_right (Finset.mem_compl.mp hp)]

private lemma map_restrictPairs_uniform (Q N V : ℕ) (E : Finset (Fin Q × Fin N)) :
    (PMF.uniformFintype (Fin Q × Fin N → GaloisField 2 V)).toMeasure.map (restrictPairs E) =
      (PMF.uniformFintype (E → GaloisField 2 V)).toMeasure := by
  classical
  let P := (PMF.uniformFintype (Fin Q × Fin N → GaloisField 2 V)).toMeasure
  refine Measure.ext_of_singleton fun y ↦ ?_
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton y)]
  have hpre :
      restrictPairs E ⁻¹' {y} =
        ((Finset.univ.filter (fun v ↦ restrictPairs E v = y) :
          Finset (Fin Q × Fin N → GaloisField 2 V)) :
          Set (Fin Q × Fin N → GaloisField 2 V)) := by ext v; simp
  rw [hpre, ← sum_measure_singleton]
  have hsing :
      ∀ v : Fin Q × Fin N → GaloisField 2 V,
        P {v} = (Fintype.card (Fin Q × Fin N → GaloisField 2 V) : ℝ≥0∞)⁻¹ := fun v ↦ by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton v), PMF.uniformFintype_apply]
  rw [Finset.sum_congr rfl fun v _ ↦ hsing v, Finset.sum_const, nsmul_eq_mul,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y), PMF.uniformFintype_apply]
  have hfib_card :
      (Finset.univ.filter (fun v ↦ restrictPairs E v = y)).card =
        Fintype.card (GaloisField 2 V) ^ (Eᶜ).card := by
    rw [← Fintype.card_subtype, Fintype.card_congr (fiberRestrictEquiv E y),
      Fintype.card_fun, Fintype.card_coe]
  have htot_card :
      Fintype.card (Fin Q × Fin N → GaloisField 2 V) =
        Fintype.card (GaloisField 2 V) ^ E.card * Fintype.card (GaloisField 2 V) ^ (Eᶜ).card := by
    rw [Fintype.card_fun, ← pow_add, Finset.card_add_card_compl E]
  have hE_card : Fintype.card (E → GaloisField 2 V) = Fintype.card (GaloisField 2 V) ^ E.card := by
    rw [Fintype.card_fun, Fintype.card_coe]
  rw [hfib_card, htot_card, hE_card]
  set a : ℕ := Fintype.card (GaloisField 2 V) ^ E.card
  set b : ℕ := Fintype.card (GaloisField 2 V) ^ (Eᶜ).card
  have ha0 : (a : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero _ Fintype.card_ne_zero)
  have hb0 : (b : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero _ Fintype.card_ne_zero)
  rw [Nat.cast_mul, ENNReal.mul_inv (Or.inl ha0) (Or.inl (ENNReal.natCast_ne_top a)),
    mul_left_comm, ENNReal.mul_inv_cancel hb0 (ENNReal.natCast_ne_top b), mul_one]

/-- Exact Shannon entropy (in nats) of restricting a uniform random intermediate-value array to
a subset `E` of `(reduce-task, file)` index pairs. -/
theorem shannonEntropyRVReal_restrictPairs (Q N V : ℕ) (E : Finset (Fin Q × Fin N)) :
    shannonEntropyRVReal (restrictPairs E)
      (PMF.uniformFintype (Fin Q × Fin N → GaloisField 2 V)).toMeasure =
      (E.card : ℝ) * Real.log (Fintype.card (GaloisField 2 V)) := by
  rw [shannonEntropyRVReal_def, map_restrictPairs_uniform]
  have hunif :
      shannonEntropyReal (PMF.uniformFintype (E → GaloisField 2 V)).toMeasure =
        Real.log (Fintype.card (E → GaloisField 2 V)) :=
    (shannonEntropyReal_eq_log_card_iff _).2 fun y ↦ by
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y), PMF.uniformFintype_apply]
  rw [hunif, Fintype.card_fun, Fintype.card_coe, Nat.cast_pow, Real.log_pow]

private lemma shannonEntropyRVReal_prod_restrictPairs (Q N V : ℕ)
    (E₁ E₂ : Finset (Fin Q × Fin N)) :
    shannonEntropyRVReal (fun v ↦ (restrictPairs E₁ v, restrictPairs E₂ v))
      (PMF.uniformFintype (Fin Q × Fin N → GaloisField 2 V)).toMeasure =
      shannonEntropyRVReal (restrictPairs (E₁ ∪ E₂))
        (PMF.uniformFintype (Fin Q × Fin N → GaloisField 2 V)).toMeasure := by
  let f : (E₁ → GaloisField 2 V) × (E₂ → GaloisField 2 V) →
      (↑(E₁ ∪ E₂) → GaloisField 2 V) :=
    fun y p ↦ if hp : p.1 ∈ E₁ then y.1 ⟨p.1, hp⟩
      else y.2 ⟨p.1, (Finset.mem_union.mp p.2).resolve_left hp⟩
  let g : (↑(E₁ ∪ E₂) → GaloisField 2 V) →
      (E₁ → GaloisField 2 V) × (E₂ → GaloisField 2 V) :=
    fun y ↦ (fun p ↦ y ⟨p.1, Finset.mem_union_left E₂ p.2⟩,
      fun p ↦ y ⟨p.1, Finset.mem_union_right E₁ p.2⟩)
  have hf_eq :
      f ∘ (fun v ↦ (restrictPairs E₁ v, restrictPairs E₂ v)) = restrictPairs (E₁ ∪ E₂) := by
    funext v p; dsimp [f]; split_ifs <;> rfl
  have hg_eq : g ∘ restrictPairs (E₁ ∪ E₂) = fun v ↦ (restrictPairs E₁ v, restrictPairs E₂ v) := by
    funext v; rfl
  refine le_antisymm ?_ ?_
  · rw [← hg_eq]; exact shannonEntropyRVReal_comp_le AEMeasurable.of_discrete Measurable.of_discrete
  · rw [← hf_eq]; exact shannonEntropyRVReal_comp_le AEMeasurable.of_discrete Measurable.of_discrete

/-- Exact conditional Shannon entropy (in nats) of `restrictPairs E₁` given `restrictPairs E₂`
under the uniform distribution on intermediate-value arrays. -/
theorem condEntropyRVReal_restrictPairs (Q N V : ℕ) (E₁ E₂ : Finset (Fin Q × Fin N)) :
    condEntropyRVReal (restrictPairs E₁) (restrictPairs E₂)
      (PMF.uniformFintype (Fin Q × Fin N → GaloisField 2 V)).toMeasure =
      ((E₁ \ E₂).card : ℝ) * Real.log (Fintype.card (GaloisField 2 V)) := by
  have hchain := shannonEntropyRVReal_prod_eq_right
    (U := restrictPairs E₁) (V := restrictPairs E₂)
    (P := (PMF.uniformFintype (Fin Q × Fin N → GaloisField 2 V)).toMeasure)
    AEMeasurable.of_discrete AEMeasurable.of_discrete
  rw [shannonEntropyRVReal_prod_restrictPairs, shannonEntropyRVReal_restrictPairs,
    shannonEntropyRVReal_restrictPairs] at hchain
  have hcard : ((E₁ ∪ E₂).card : ℝ) = ((E₁ \ E₂).card : ℝ) + (E₂.card : ℝ) := by
    exact_mod_cast (Finset.card_sdiff_add_card E₁ E₂).symm
  rw [hcard, add_mul] at hchain; linarith

private lemma condEntropyRVReal_congr_right {Ω α β γ : Type*} [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] [Fintype α] [Fintype β] [Fintype γ]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    [MeasurableSpace γ] [MeasurableSingletonClass γ]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (U : Ω → α) (W₁ : Ω → β) (W₂ : Ω → γ) (f : β → γ) (g : γ → β)
    (hfg : f ∘ W₁ = W₂) (hgf : g ∘ W₂ = W₁) :
    condEntropyRVReal U W₁ P = condEntropyRVReal U W₂ P := by
  refine le_antisymm ?_ ?_
  · rw [← hfg]; exact condEntropyRVReal_le_comp_right AEMeasurable.of_discrete
      AEMeasurable.of_discrete Measurable.of_discrete
  · rw [← hgf]; exact condEntropyRVReal_le_comp_right AEMeasurable.of_discrete
      AEMeasurable.of_discrete Measurable.of_discrete

private def insertSubtypePiEquiv {ι : Type*} [Finite ι] [DecidableEq ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)]
    {a : ι} {s : Finset ι} (ha : a ∉ s) :
    (∀ i : ↥(insert a s), α i.1) ≃ᵐ (∀ i : s, α i.1) × α a where
  toFun x := (fun i ↦ x ⟨i.1, Finset.mem_insert_of_mem i.2⟩, x ⟨a, Finset.mem_insert_self a s⟩)
  invFun p i :=
    if hi : i.1 = a then cast (congrArg α hi.symm) p.2
    else p.1 ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left hi⟩
  left_inv x := funext fun ⟨i, hi⟩ ↦ by
    dsimp only
    split_ifs with hia
    · subst hia; simp
    · rfl
  right_inv p := Prod.ext
    (funext fun ⟨i, hi⟩ ↦ by
      dsimp only
      have hne : i ≠ a := fun h ↦ ha (h ▸ hi)
      rw [dite_eq_right hne])
    (by dsimp only; rw [dite_eq_left rfl]; simp)
  measurable_toFun := Measurable.of_discrete
  measurable_invFun := Measurable.of_discrete

private lemma condEntropyRVReal_pi_le_sum {Ω ι γ : Type*} [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] [Finite ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    [∀ i, MeasurableSingletonClass (α i)]
    [Fintype γ] [MeasurableSpace γ] [MeasurableSingletonClass γ]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (U : ∀ i : ι, Ω → α i) (W : Ω → γ) (s : Finset ι) :
    condEntropyRVReal (fun ω (i : s) ↦ U i.1 ω) W P ≤ ∑ i ∈ s, condEntropyRVReal (U i) W P := by
  induction s using Finset.induction_on with
  | empty =>
    have huniq : Unique (∀ i : (∅ : Finset ι), α i.1) := inferInstance
    have hconst : (fun ω (i : (∅ : Finset ι)) ↦ U i.1 ω) = fun _ ↦ default :=
      funext fun ω ↦ Subsingleton.elim _ _
    rw [hconst, condEntropyRVReal_const_left default AEMeasurable.of_discrete, Finset.sum_empty]
  | @insert a s ha ih =>
    have hcomp :
        (insertSubtypePiEquiv ha (α := α)) ∘ (fun ω (i : ↥(insert a s)) ↦ U i.1 ω) =
          fun ω ↦ (fun i : s ↦ U i.1 ω, U a ω) := by funext ω; rfl
    rw [← condEntropyRVReal_comp_equiv_left (insertSubtypePiEquiv ha (α := α))
        AEMeasurable.of_discrete AEMeasurable.of_discrete, hcomp,
      condEntropyRVReal_prod_left AEMeasurable.of_discrete AEMeasurable.of_discrete
        AEMeasurable.of_discrete, Finset.sum_insert ha]
    exact add_le_add_right ((condEntropyRVReal_prod_right_le AEMeasurable.of_discrete
      AEMeasurable.of_discrete AEMeasurable.of_discrete).trans ih) _

private def splitSubEquiv (S : MapReduceScheme Q N V K) {S_nodes : Finset (Fin K)}
    {k : Fin K} (hk : k ∈ S_nodes) :
    (∀ i : S_nodes, BitWord (S.msgLen i.1)) ≃ᵐ
      (∀ i : S_nodes.erase k, BitWord (S.msgLen i.1)) × BitWord (S.msgLen k) where
  toFun x := (fun i ↦ x ⟨i.1, Finset.mem_of_mem_erase i.2⟩, x ⟨k, hk⟩)
  invFun p i :=
    if hi : i.1 = k then hi ▸ p.2
    else p.1 ⟨i.1, Finset.mem_erase.mpr ⟨hi, i.2⟩⟩
  left_inv x := funext fun ⟨i, hi⟩ ↦ by
    dsimp only
    split_ifs with hik
    · subst hik; rfl
    · rfl
  right_inv p := Prod.ext
    (funext fun ⟨i, hi⟩ ↦ by dsimp only; rw [dite_eq_right (Finset.ne_of_mem_erase hi)])
    (by dsimp only; rw [dite_eq_left rfl])
  measurable_toFun := Measurable.of_discrete
  measurable_invFun := Measurable.of_discrete

private def mapPairsOfNodes (S : MapReduceScheme Q N V K) (A : Finset (Fin K)) :
    Finset (Fin Q × Fin N) :=
  Finset.univ ×ˢ (A.biUnion S.mapFiles)

private def reducePairsOfNodes (S : MapReduceScheme Q N V K) (A : Finset (Fin K)) :
    Finset (Fin Q × Fin N) :=
  (A.biUnion S.reduceFuncs) ×ˢ Finset.univ

private lemma sdiff_reducePairs_eq (S : MapReduceScheme Q N V K)
    (S_nodes : Finset (Fin K)) (k : Fin K) (p : Fin Q × Fin N) :
    p ∈ reducePairsOfNodes S {k} \
        (mapPairsOfNodes S (S_nodes.erase k)ᶜ ∪ reducePairsOfNodes S S_nodesᶜ) ↔
      k ∈ S.demandNodes p.1 p.2 ∧ S.availNodes p.2 ∪ S.demandNodes p.1 p.2 ⊆ S_nodes := by
  simp only [Finset.mem_sdiff, Finset.mem_union, not_or, mapPairsOfNodes, reducePairsOfNodes,
    Finset.mem_product, Finset.mem_univ, true_and, and_true, Finset.mem_biUnion,
    Finset.mem_singleton, exists_eq_left, Finset.mem_compl, not_exists, not_and]
  constructor
  · rintro ⟨hqk, hn_avail, hq_red⟩
    refine ⟨(S.mem_demandNodes p.1 p.2 k).mpr ⟨hqk, hn_avail k (Finset.notMem_erase k S_nodes)⟩,
      Finset.union_subset ?_ ?_⟩
    · intro i hi; by_contra hiS
      exact hn_avail i (fun h ↦ hiS (Finset.mem_of_mem_erase h)) ((S.mem_availNodes p.2 i).mp hi)
    · intro i hi; by_contra hiS
      exact hq_red i hiS ((S.mem_demandNodes p.1 p.2 i).mp hi).1
  · rintro ⟨hkd, hsub⟩
    obtain ⟨hqk, hnk⟩ := (S.mem_demandNodes p.1 p.2 k).mp hkd
    refine ⟨hqk, fun i hi hni ↦ ?_, fun i hiS hqi ↦ ?_⟩
    · exact hi (Finset.mem_erase.mpr ⟨fun h ↦ hnk (h ▸ hni),
        hsub (Finset.mem_union_left _ ((S.mem_availNodes p.2 i).mpr hni))⟩)
    · have hni : p.2 ∉ S.mapFiles i := fun h ↦
        hiS (hsub (Finset.mem_union_left _ ((S.mem_availNodes p.2 i).mpr h)))
      exact hiS (hsub (Finset.mem_union_right _ ((S.mem_demandNodes p.1 p.2 i).mpr ⟨hqi, hni⟩)))

private lemma subset_step_ineq (S : MapReduceScheme Q N V K)
    {S_nodes : Finset (Fin K)} {k : Fin K} (hk : k ∈ S_nodes) :
    let P := (PMF.uniformFintype (Fin Q × Fin N → GaloisField 2 V)).toMeasure
    let condS := mapPairsOfNodes S S_nodesᶜ ∪ reducePairsOfNodes S S_nodesᶜ
    let condEr := mapPairsOfNodes S (S_nodes.erase k)ᶜ ∪ reducePairsOfNodes S (S_nodes.erase k)ᶜ
    let midSet := mapPairsOfNodes S (S_nodes.erase k)ᶜ ∪ reducePairsOfNodes S S_nodesᶜ
    condEntropyRVReal (fun v (i : S_nodes) ↦ S.encode i.1 (fun p ↦ v (p.1, p.2.1)))
        (restrictPairs condS) P ≥
      condEntropyRVReal (fun v ↦ S.encode k (fun p ↦ v (p.1, p.2.1)))
        (restrictPairs condS) P +
      condEntropyRVReal (restrictPairs (reducePairsOfNodes S {k}))
        (restrictPairs midSet) P +
      condEntropyRVReal (fun v (i : S_nodes.erase k) ↦ S.encode i.1 (fun p ↦ v (p.1, p.2.1)))
        (restrictPairs condEr) P := by
  intro P condS condEr midSet
  let X_all : (Fin Q × Fin N → GaloisField 2 V) → (∀ i : S_nodes, BitWord (S.msgLen i.1)) :=
    fun v i ↦ S.encode i.1 (fun p ↦ v (p.1, p.2.1))
  let X_rem : (Fin Q × Fin N → GaloisField 2 V) →
      (∀ i : S_nodes.erase k, BitWord (S.msgLen i.1)) :=
    fun v i ↦ S.encode i.1 (fun p ↦ v (p.1, p.2.1))
  let X_k : (Fin Q × Fin N → GaloisField 2 V) → BitWord (S.msgLen k) :=
    fun v ↦ S.encode k (fun p ↦ v (p.1, p.2.1))
  let Z_k := restrictPairs (Q := Q) (N := N) (V := V) (reducePairsOfNodes S {k})
  have hcompl_er : (S_nodes.erase k)ᶜ = insert k S_nodesᶜ := by ext j; simp [eq_comm]
  have hmid_eq : mapPairsOfNodes S {k} ∪ condS = midSet := by
    ext ⟨q, n⟩; simp [mapPairsOfNodes, reducePairsOfNodes, condS, midSet, hcompl_er]
  have her_eq : reducePairsOfNodes S {k} ∪ midSet = condEr := by
    ext ⟨q, n⟩
    simp only [mapPairsOfNodes, reducePairsOfNodes, condEr, midSet, hcompl_er,
      Finset.mem_union, Finset.mem_product, Finset.mem_univ, true_and, and_true,
      Finset.mem_biUnion, Finset.mem_singleton, Finset.mem_insert,
      or_and_right, exists_or, exists_eq_left]
    exact ⟨fun h ↦ h.elim (fun h1 ↦ Or.inr (Or.inl h1))
        (fun h2 ↦ h2.elim Or.inl (fun h3 ↦ Or.inr (Or.inr h3))),
      fun h ↦ h.elim (fun h1 ↦ Or.inr (Or.inl h1))
        (fun h2 ↦ h2.elim Or.inl (fun h3 ↦ Or.inr (Or.inr h3)))⟩
  have hsplit :
      condEntropyRVReal X_all (restrictPairs condS) P =
        condEntropyRVReal X_k (restrictPairs condS) P +
          condEntropyRVReal X_rem (fun v ↦ (X_k v, restrictPairs condS v)) P := by
    have hcomp : splitSubEquiv S hk ∘ X_all = fun v ↦ (X_rem v, X_k v) := rfl
    rw [← condEntropyRVReal_comp_equiv_left (splitSubEquiv S hk)
        AEMeasurable.of_discrete AEMeasurable.of_discrete, hcomp,
      condEntropyRVReal_prod_left AEMeasurable.of_discrete AEMeasurable.of_discrete
        AEMeasurable.of_discrete]
  have hdrop :
      condEntropyRVReal X_rem (restrictPairs midSet) P ≤
        condEntropyRVReal X_rem (fun v ↦ (X_k v, restrictPairs condS v)) P := by
    let f : (midSet → GaloisField 2 V) → BitWord (S.msgLen k) × (condS → GaloisField 2 V) :=
      fun y ↦
        (S.encode k (fun p ↦ y ⟨(p.1, p.2.1), hmid_eq ▸ Finset.mem_union_left _
            (Finset.mem_product.mpr ⟨Finset.mem_univ _,
              Finset.mem_biUnion.mpr ⟨k, Finset.mem_singleton_self k, p.2.2⟩⟩)⟩),
          fun p ↦ y ⟨p.1, hmid_eq ▸ Finset.mem_union_right _ p.2⟩)
    have hf_comp : f ∘ restrictPairs midSet = fun v ↦ (X_k v, restrictPairs condS v) := rfl
    rw [← hf_comp]
    exact condEntropyRVReal_le_comp_right AEMeasurable.of_discrete AEMeasurable.of_discrete
      Measurable.of_discrete
  have hchain1 :
      condEntropyRVReal (fun v ↦ (Z_k v, X_rem v)) (restrictPairs midSet) P =
        condEntropyRVReal X_rem (restrictPairs midSet) P +
          condEntropyRVReal Z_k (fun v ↦ (X_rem v, restrictPairs midSet v)) P :=
    condEntropyRVReal_prod_left AEMeasurable.of_discrete AEMeasurable.of_discrete
      AEMeasurable.of_discrete
  have hdet : condEntropyRVReal Z_k (fun v ↦ (X_rem v, restrictPairs midSet v)) P = 0 := by
    let decMap : (∀ i : S_nodes.erase k, BitWord (S.msgLen i.1)) ×
        (midSet → GaloisField 2 V) → (reducePairsOfNodes S {k} → GaloisField 2 V) :=
      fun pair p ↦
        let qk : S.reduceFuncs k :=
          ⟨p.1.1, by simpa [reducePairsOfNodes] using (Finset.mem_product.mp p.2).1⟩
        let locVals : Fin Q × S.mapFiles k → GaloisField 2 V :=
          fun a ↦ pair.2 ⟨(a.1, a.2.1), Finset.mem_union_left _ (Finset.mem_product.mpr
            ⟨Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨k, Finset.mem_compl.mpr
              (Finset.notMem_erase k S_nodes), a.2.2⟩⟩)⟩
        let allMsgs : (j : Fin K) → BitWord (S.msgLen j) := fun j ↦
          if hj : j ∈ S_nodes.erase k then pair.1 ⟨j, hj⟩
          else S.encode j (fun a ↦ pair.2 ⟨(a.1, a.2.1), Finset.mem_union_left _
            (Finset.mem_product.mpr ⟨Finset.mem_univ _,
              Finset.mem_biUnion.mpr ⟨j, Finset.mem_compl.mpr hj, a.2.2⟩⟩)⟩)
        S.decode k locVals allMsgs (qk, p.1.2)
    have hdec_comp : decMap ∘ (fun v ↦ (X_rem v, restrictPairs midSet v)) = Z_k := by
      funext v p; dsimp only [Function.comp_apply, decMap, Z_k, restrictPairs]
      have hmsgs :
          (fun j : Fin K ↦
            if hj : j ∈ S_nodes.erase k then X_rem v ⟨j, hj⟩
            else S.encode j (fun a ↦ v (a.1, a.2.1))) =
            fun j ↦ S.encode j (fun a ↦ v (a.1, a.2.1)) := by funext j; split_ifs <;> rfl
      rw [hmsgs]; exact S.decode_spec (fun q n ↦ v (q, n)) k _ p.1.2
    rw [← hdec_comp]
    exact condEntropyRVReal_comp_self Measurable.of_discrete AEMeasurable.of_discrete
  have hchain2 :
      condEntropyRVReal (fun v ↦ (Z_k v, X_rem v)) (restrictPairs midSet) P =
        condEntropyRVReal Z_k (restrictPairs midSet) P +
          condEntropyRVReal X_rem (fun v ↦ (Z_k v, restrictPairs midSet v)) P := by
    rw [← condEntropyRVReal_comp_equiv_left MeasurableEquiv.prodComm
        AEMeasurable.of_discrete AEMeasurable.of_discrete]
    exact condEntropyRVReal_prod_left AEMeasurable.of_discrete AEMeasurable.of_discrete
      AEMeasurable.of_discrete
  have hcongr :
      condEntropyRVReal X_rem (fun v ↦ (Z_k v, restrictPairs midSet v)) P =
        condEntropyRVReal X_rem (restrictPairs condEr) P := by
    let f : (reducePairsOfNodes S {k} → GaloisField 2 V) × (midSet → GaloisField 2 V) →
        (condEr → GaloisField 2 V) :=
      fun y p ↦ if hp : p.1 ∈ reducePairsOfNodes S {k} then y.1 ⟨p.1, hp⟩
        else y.2 ⟨p.1, (Finset.mem_union.mp (her_eq.symm ▸ p.2)).resolve_left hp⟩
    let g : (condEr → GaloisField 2 V) →
        (reducePairsOfNodes S {k} → GaloisField 2 V) × (midSet → GaloisField 2 V) :=
      fun y ↦ (fun p ↦ y ⟨p.1, her_eq ▸ Finset.mem_union_left _ p.2⟩,
        fun p ↦ y ⟨p.1, her_eq ▸ Finset.mem_union_right _ p.2⟩)
    refine condEntropyRVReal_congr_right X_rem
      (fun v ↦ (Z_k v, restrictPairs midSet v)) (restrictPairs condEr) f g ?_ rfl
    funext v p; dsimp [f, Z_k]; split_ifs <;> rfl
  linarith

private lemma ite_true_of {α : Type*} {P : Prop} [Decidable P] (x y : α) (h : P) :
    (if P then x else y) = x := by split_ifs; rfl

private lemma ite_false_of {α : Type*} {P : Prop} [Decidable P] (x y : α) (h : ¬ P) :
    (if P then x else y) = y := by split_ifs; rfl

/-- Subset conditional-entropy cut-set inequality: for any node subset `S_nodes ⊆ Fin K`, the
conditional Shannon entropy (in nats) of the Shuffle messages `X_{S_nodes}` given all locally
mapped and Reduce-required intermediate values of the complementary nodes `S_nodesᶜ` under the
uniform distribution on `Fin Q × Fin N → GaloisField 2 V` is at least `log |𝔽_{2^V}|` times the
cut-set sum over pairs `(q, n)` with `1 ≤ |D(q, n)|` and `A(n) ∪ D(q, n) ⊆ S_nodes`. -/
theorem subset_condEntropy_cutSet_bound (S : MapReduceScheme Q N V K)
    (S_nodes : Finset (Fin K)) :
    Real.log (Fintype.card (GaloisField 2 V)) *
        ∑ p ∈ Finset.univ.filter (fun p : Fin Q × Fin N ↦
          1 ≤ (S.demandNodes p.1 p.2).card ∧
            S.availNodes p.2 ∪ S.demandNodes p.1 p.2 ⊆ S_nodes),
          ((S.demandNodes p.1 p.2).card : ℝ) /
            (((S.availNodes p.2).card : ℝ) + ((S.demandNodes p.1 p.2).card : ℝ) - 1) ≤
      condEntropyRVReal (fun v (k : S_nodes) ↦ S.encode k (fun p ↦ v (p.1, p.2.1)))
        (restrictPairs
          ((Finset.univ ×ˢ (S_nodesᶜ.biUnion S.mapFiles)) ∪
            ((S_nodesᶜ.biUnion S.reduceFuncs) ×ˢ Finset.univ)))
        (PMF.uniformFintype (Fin Q × Fin N → GaloisField 2 V)).toMeasure := by
  let P := (PMF.uniformFintype (Fin Q × Fin N → GaloisField 2 V)).toMeasure
  let good : Finset (Fin K) → Finset (Fin Q × Fin N) := fun A ↦
    Finset.univ.filter (fun p : Fin Q × Fin N ↦
      1 ≤ (S.demandNodes p.1 p.2).card ∧ S.availNodes p.2 ∪ S.demandNodes p.1 p.2 ⊆ A)
  let term : Fin Q × Fin N → ℝ := fun p ↦
    ((S.demandNodes p.1 p.2).card : ℝ) /
      (((S.availNodes p.2).card : ℝ) + ((S.demandNodes p.1 p.2).card : ℝ) - 1)
  let condSet : Finset (Fin K) → Finset (Fin Q × Fin N) := fun A ↦
    mapPairsOfNodes S Aᶜ ∪ reducePairsOfNodes S Aᶜ
  change Real.log (Fintype.card (GaloisField 2 V)) * ∑ p ∈ good S_nodes, term p ≤
    condEntropyRVReal (fun v (k : S_nodes) ↦ S.encode k.1 (fun p ↦ v (p.1, p.2.1)))
      (restrictPairs (condSet S_nodes)) P
  have hbase : ∀ A : Finset (Fin K), A.card ≤ 1 →
      Real.log (Fintype.card (GaloisField 2 V)) * ∑ p ∈ good A, term p ≤
        condEntropyRVReal (fun v (k : A) ↦ S.encode k.1 (fun p ↦ v (p.1, p.2.1)))
          (restrictPairs (condSet A)) P := fun A hs ↦ by
    have hempty : good A = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro p _ hp
      have hsub := Finset.card_le_card hp.2
      rw [Finset.card_union_of_disjoint (S.disjoint_availNodes_demandNodes p.1 p.2)] at hsub
      have h1 := S.one_le_card_availNodes p.2; omega
    rw [hempty, Finset.sum_empty, mul_zero]; exact condEntropyRVReal_nonneg _ _ P
  induction hsize : S_nodes.card generalizing S_nodes with
  | zero => exact hbase S_nodes (by omega)
  | succ m ih =>
    rcases m with _ | m'
    · exact hbase S_nodes (by omega)
    · set H_S := condEntropyRVReal
        (fun v (k : S_nodes) ↦ S.encode k.1 (fun p ↦ v (p.1, p.2.1)))
        (restrictPairs (condSet S_nodes)) P
      have hstep :
          ∀ k ∈ S_nodes,
            H_S ≥
              condEntropyRVReal (fun v ↦ S.encode k (fun p ↦ v (p.1, p.2.1)))
                (restrictPairs (condSet S_nodes)) P +
              (((reducePairsOfNodes S {k} \
                  (mapPairsOfNodes S (S_nodes.erase k)ᶜ ∪ reducePairsOfNodes S S_nodesᶜ)).card :
                  ℝ) * Real.log (Fintype.card (GaloisField 2 V))) +
              Real.log (Fintype.card (GaloisField 2 V)) * ∑ p ∈ good (S_nodes.erase k), term p := by
        intro k hk
        have hraw := subset_step_ineq S hk
        have hent_mid := condEntropyRVReal_restrictPairs Q N V (reducePairsOfNodes S {k})
          (mapPairsOfNodes S (S_nodes.erase k)ᶜ ∪ reducePairsOfNodes S S_nodesᶜ)
        have hih := ih (S_nodes.erase k) (by rw [Finset.card_erase_of_mem hk, hsize]; rfl)
        dsimp only [H_S, condSet]; linarith
      have hsum_step :
          ∑ _k ∈ S_nodes, H_S ≥
            (∑ k ∈ S_nodes, condEntropyRVReal (fun v ↦ S.encode k (fun p ↦ v (p.1, p.2.1)))
              (restrictPairs (condSet S_nodes)) P) +
            (∑ k ∈ S_nodes, ((reducePairsOfNodes S {k} \
              (mapPairsOfNodes S (S_nodes.erase k)ᶜ ∪ reducePairsOfNodes S S_nodesᶜ)).card : ℝ) *
              Real.log (Fintype.card (GaloisField 2 V))) +
            (∑ k ∈ S_nodes, Real.log (Fintype.card (GaloisField 2 V)) *
              ∑ p ∈ good (S_nodes.erase k), term p) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]; exact Finset.sum_le_sum hstep
      have hsubadd :
          H_S ≤ ∑ k ∈ S_nodes, condEntropyRVReal (fun v ↦ S.encode k (fun p ↦ v (p.1, p.2.1)))
            (restrictPairs (condSet S_nodes)) P :=
        condEntropyRVReal_pi_le_sum (P := P)
          (fun (k : Fin K) v ↦ S.encode k (fun p ↦ v (p.1, p.2.1)))
          (restrictPairs (condSet S_nodes)) S_nodes
      have hsum1 :
          (∑ k ∈ S_nodes, ((reducePairsOfNodes S {k} \
              (mapPairsOfNodes S (S_nodes.erase k)ᶜ ∪ reducePairsOfNodes S S_nodesᶜ)).card : ℝ) *
              Real.log (Fintype.card (GaloisField 2 V))) =
            Real.log (Fintype.card (GaloisField 2 V)) *
              ∑ p ∈ good S_nodes, ((S.demandNodes p.1 p.2).card : ℝ) := by
        rw [← Finset.sum_mul, mul_comm]; congr 1
        have hnat :
            (∑ k ∈ S_nodes, (reducePairsOfNodes S {k} \
              (mapPairsOfNodes S (S_nodes.erase k)ᶜ ∪ reducePairsOfNodes S S_nodesᶜ)).card) =
              ∑ p ∈ good S_nodes, (S.demandNodes p.1 p.2).card := by
          dsimp only [good]
          have hcard_b : ∀ E : Finset (Fin Q × Fin N),
              E.card = ∑ p : Fin Q × Fin N, if p ∈ E then 1 else 0 := fun E ↦ by
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
              Finset.card_eq_sum_ones]
          simp_rw [hcard_b, Finset.sum_filter]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          by_cases hpg :
              1 ≤ (S.demandNodes p.1 p.2).card ∧ S.availNodes p.2 ∪ S.demandNodes p.1 p.2 ⊆ S_nodes
          · rw [ite_true_of _ _ hpg]
            have hcongr :
                ∀ k ∈ S_nodes,
                  (if p ∈ reducePairsOfNodes S {k} \
                      (mapPairsOfNodes S (S_nodes.erase k)ᶜ ∪ reducePairsOfNodes S S_nodesᶜ)
                    then (1 : ℕ) else 0) = if k ∈ S.demandNodes p.1 p.2 then 1 else 0 := by
              intro k _
              have hiff := sdiff_reducePairs_eq S S_nodes k p
              by_cases hkd : k ∈ S.demandNodes p.1 p.2
              · rw [ite_true_of _ _ (hiff.mpr ⟨hkd, hpg.2⟩), ite_true_of _ _ hkd]
              · rw [ite_false_of _ _ (fun h ↦ hkd (hiff.mp h).1), ite_false_of _ _ hkd]
            rw [Finset.sum_congr rfl hcongr, ← Finset.sum_filter,
              Finset.filter_mem_eq_inter,
              Finset.inter_eq_right.mpr (Finset.union_subset_right hpg.2),
              Finset.card_eq_sum_ones]
          · rw [ite_false_of _ _ hpg]
            refine Finset.sum_eq_zero fun k _ ↦ ite_false_of _ _ fun h ↦ hpg ?_
            obtain ⟨hkd, hsub_p⟩ := (sdiff_reducePairs_eq S S_nodes k p).mp h
            exact ⟨Finset.card_pos.mpr ⟨k, hkd⟩, hsub_p⟩
        exact_mod_cast hnat
      have hsum2 :
          (∑ k ∈ S_nodes,
            Real.log (Fintype.card (GaloisField 2 V)) * ∑ p ∈ good (S_nodes.erase k), term p) =
            Real.log (Fintype.card (GaloisField 2 V)) *
              ∑ p ∈ good S_nodes,
                (((S_nodes.card : ℝ) - ((S.availNodes p.2).card : ℝ) -
                  ((S.demandNodes p.1 p.2).card : ℝ)) * term p) := by
        rw [← Finset.mul_sum]; congr 1
        dsimp only [good]
        simp_rw [Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        by_cases hpg :
            1 ≤ (S.demandNodes p.1 p.2).card ∧ S.availNodes p.2 ∪ S.demandNodes p.1 p.2 ⊆ S_nodes
        · rw [ite_true_of _ _ hpg]
          have hcongr :
              ∀ k ∈ S_nodes,
                (if 1 ≤ (S.demandNodes p.1 p.2).card ∧
                    S.availNodes p.2 ∪ S.demandNodes p.1 p.2 ⊆ S_nodes.erase k
                  then term p else 0) =
                  if k ∈ S_nodes \ (S.availNodes p.2 ∪ S.demandNodes p.1 p.2)
                    then term p else 0 := by
            intro k hk
            by_cases hkn : k ∈ S.availNodes p.2 ∪ S.demandNodes p.1 p.2
            · rw [ite_false_of _ _ (fun h ↦ Finset.notMem_erase k S_nodes (h.2 hkn)),
                ite_false_of _ _ (fun h ↦ (Finset.mem_sdiff.mp h).2 hkn)]
            · have hsub_er : S.availNodes p.2 ∪ S.demandNodes p.1 p.2 ⊆ S_nodes.erase k :=
                fun x hx ↦ Finset.mem_erase.mpr ⟨fun hxk ↦ hkn (hxk ▸ hx), hpg.2 hx⟩
              rw [ite_true_of _ _ ⟨hpg.1, hsub_er⟩,
                ite_true_of _ _ (Finset.mem_sdiff.mpr ⟨hk, hkn⟩)]
          rw [Finset.sum_congr rfl hcongr, ← Finset.sum_filter,
            Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr Finset.sdiff_subset,
            Finset.sum_const, nsmul_eq_mul]
          congr 1
          have hdisj := S.disjoint_availNodes_demandNodes p.1 p.2
          have hle_u : (S.availNodes p.2).card + (S.demandNodes p.1 p.2).card ≤ S_nodes.card := by
            rw [← Finset.card_union_of_disjoint hdisj]; exact Finset.card_le_card hpg.2
          rw [Finset.card_sdiff_of_subset hpg.2, Finset.card_union_of_disjoint hdisj,
            Nat.cast_sub hle_u, Nat.cast_add]; ring
        · rw [ite_false_of _ _ hpg]
          exact Finset.sum_eq_zero fun k _ ↦ ite_false_of _ _ fun h ↦
            hpg ⟨h.1, h.2.trans (Finset.erase_subset k S_nodes)⟩
      have halg :
          (∑ p ∈ good S_nodes, ((S.demandNodes p.1 p.2).card : ℝ)) +
            (∑ p ∈ good S_nodes, (((S_nodes.card : ℝ) - ((S.availNodes p.2).card : ℝ) -
              ((S.demandNodes p.1 p.2).card : ℝ)) * term p)) =
            ((S_nodes.card : ℝ) - 1) * ∑ p ∈ good S_nodes, term p := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        have hd1 : (1 : ℝ) ≤ (S.demandNodes p.1 p.2).card := by
          exact_mod_cast (Finset.mem_filter.mp hp).2.1
        have hj1 : (1 : ℝ) ≤ (S.availNodes p.2).card := by
          exact_mod_cast S.one_le_card_availNodes p.2
        have hden : ((S.availNodes p.2).card : ℝ) + ((S.demandNodes p.1 p.2).card : ℝ) - 1 ≠ 0 := by
          linarith
        dsimp only [term]; field_simp [hden]; ring
      have hs_pos : (0 : ℝ) < (S_nodes.card : ℝ) - 1 := by
        have hs_cast : (S_nodes.card : ℝ) = (m' : ℝ) + 2 := by rw [hsize]; push_cast; ring
        linarith [Nat.cast_nonneg (α := ℝ) m']
      have hmul_ineq :
          ((S_nodes.card : ℝ) - 1) *
              (Real.log (Fintype.card (GaloisField 2 V)) * ∑ p ∈ good S_nodes, term p) ≤
            ((S_nodes.card : ℝ) - 1) * H_S := by
        have hconst_sum : ∑ _k ∈ S_nodes, H_S = (S_nodes.card : ℝ) * H_S := by
          rw [Finset.sum_const, nsmul_eq_mul]
        rw [hsum1, hsum2, add_assoc (∑ k ∈ S_nodes, _), ← mul_add, halg] at hsum_step
        linarith
      exact le_of_mul_le_mul_left hmul_ineq hs_pos

/-- Bit-level Li--Maddah-Ali--Yu--Avestimehr cut-set lower bound: for `1 ≤ V`, the total
communicated bit count `S.totalCommBits` is at least `V` times the cut-set sum. -/
theorem mul_cutSetBound_sum_le_totalCommBits (S : MapReduceScheme Q N V K) (hV : 1 ≤ V) :
    (V : ℝ) * ∑ j ∈ Finset.Icc 1 K, ∑ d ∈ Finset.Icc 1 (K - j),
      (S.availDemandCount j d : ℝ) * ((d : ℝ) / ((j : ℝ) + (d : ℝ) - 1)) ≤
      (S.totalCommBits : ℝ) := by
  let P := (PMF.uniformFintype (Fin Q × Fin N → GaloisField 2 V)).toMeasure
  have hsub := S.subset_condEntropy_cutSet_bound Finset.univ
  have hcond_empty :
      ((Finset.univ ×ˢ ((Finset.univ : Finset (Fin K))ᶜ.biUnion S.mapFiles)) ∪
        (((Finset.univ : Finset (Fin K))ᶜ.biUnion S.reduceFuncs) ×ˢ Finset.univ)) = ∅ := by simp
  have huniq : Unique (↑(∅ : Finset (Fin Q × Fin N)) → GaloisField 2 V) := inferInstance
  have hconst_cond :
      (restrictPairs (∅ : Finset (Fin Q × Fin N)) :
        (Fin Q × Fin N → GaloisField 2 V) →
          (↑(∅ : Finset (Fin Q × Fin N)) → GaloisField 2 V)) = fun _ ↦ default :=
    funext fun _ ↦ Subsingleton.elim _ _
  have hent_eq :
      condEntropyRVReal
          (fun v (k : (Finset.univ : Finset (Fin K))) ↦ S.encode k (fun p ↦ v (p.1, p.2.1)))
          (restrictPairs
            ((Finset.univ ×ˢ ((Finset.univ : Finset (Fin K))ᶜ.biUnion S.mapFiles)) ∪
              (((Finset.univ : Finset (Fin K))ᶜ.biUnion S.reduceFuncs) ×ˢ Finset.univ))) P =
        shannonEntropyRVReal (fun v (k : Fin K) ↦ S.encode k (fun p ↦ v (p.1, p.2.1))) P := by
    rw [hcond_empty, hconst_cond, condEntropyRVReal_const_right default AEMeasurable.of_discrete]
    let e : (∀ k : (Finset.univ : Finset (Fin K)), BitWord (S.msgLen k.1)) ≃ᵐ
        (∀ k : Fin K, BitWord (S.msgLen k)) :=
      { toFun := fun x k ↦ x ⟨k, Finset.mem_univ k⟩
        invFun := fun x k ↦ x k.1
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        measurable_toFun := Measurable.of_discrete
        measurable_invFun := Measurable.of_discrete }
    have hcomp :
        e ∘ (fun (v : Fin Q × Fin N → GaloisField 2 V) (k : (Finset.univ : Finset (Fin K))) ↦
            S.encode k (fun p ↦ v (p.1, p.2.1))) =
          fun v (k : Fin K) ↦ S.encode k (fun p ↦ v (p.1, p.2.1)) := rfl
    rw [← hcomp]
    exact (shannonEntropyRVReal_comp_equiv e
      (AEMeasurable.of_discrete (α := Fin Q × Fin N → GaloisField 2 V))).symm
  have hupper :
      shannonEntropyRVReal (fun v (k : Fin K) ↦ S.encode k (fun p ↦ v (p.1, p.2.1))) P ≤
        (S.totalCommBits : ℝ) * Real.log 2 := by
    rw [shannonEntropyRVReal_def]
    refine (shannonEntropyReal_le_log_card _).trans_eq ?_
    rw [card_pi_bitWord, ← totalCommBits_def, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have hfilter_univ :
      (Finset.univ.filter (fun p : Fin Q × Fin N ↦
        1 ≤ (S.demandNodes p.1 p.2).card ∧
          S.availNodes p.2 ∪ S.demandNodes p.1 p.2 ⊆ Finset.univ)) =
        Finset.univ.filter (fun p : Fin Q × Fin N ↦ 1 ≤ (S.demandNodes p.1 p.2).card) := by
    ext p; simp
  have hcard_gf : Fintype.card (GaloisField 2 V) = 2 ^ V := by
    rw [← Fintype.card_congr (bitWordEquivGaloisField hV).toEquiv, card_bitWord]
  have hlog_gf : Real.log (Fintype.card (GaloisField 2 V)) = (V : ℝ) * Real.log 2 := by
    rw [hcard_gf, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  rw [hent_eq, hfilter_univ, ← sum_availDemandCount_mul_eq_sum_pairs, hlog_gf] at hsub
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hmul :
      ((V : ℝ) * ∑ j ∈ Finset.Icc 1 K, ∑ d ∈ Finset.Icc 1 (K - j),
        (S.availDemandCount j d : ℝ) * ((d : ℝ) / ((j : ℝ) + (d : ℝ) - 1))) * Real.log 2 ≤
        (S.totalCommBits : ℝ) * Real.log 2 := by
    calc
      ((V : ℝ) * ∑ j ∈ Finset.Icc 1 K, ∑ d ∈ Finset.Icc 1 (K - j),
          (S.availDemandCount j d : ℝ) * ((d : ℝ) / ((j : ℝ) + (d : ℝ) - 1))) * Real.log 2 =
        (V : ℝ) * Real.log 2 * ∑ j ∈ Finset.Icc 1 K, ∑ d ∈ Finset.Icc 1 (K - j),
          (S.availDemandCount j d : ℝ) * ((d : ℝ) / ((j : ℝ) + (d : ℝ) - 1)) := by ring
      _ ≤ (S.totalCommBits : ℝ) * Real.log 2 := hsub.trans hupper
  exact le_of_mul_le_mul_right hmul hlog2

/-- **Li--Maddah-Ali--Yu--Avestimehr Cut-Set Lower Bound**: for any MapReduce scheme `S` with
`1 ≤ Q`, `1 ≤ N`, and `1 ≤ V`, `S.cutSetBound ≤ S.commLoad`. -/
theorem cutSetBound_le_commLoad (S : MapReduceScheme Q N V K)
    (hQ : 1 ≤ Q) (hN : 1 ≤ N) (hV : 1 ≤ V) :
    S.cutSetBound ≤ S.commLoad := by
  rw [cutSetBound_def, commLoad_def]
  have hQ_pos : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hV_pos : (0 : ℝ) < V := Nat.cast_pos.mpr hV
  have hbit := S.mul_cutSetBound_sum_le_totalCommBits hV
  rw [div_le_div_iff₀ (mul_pos hQ_pos hN_pos) (mul_pos (mul_pos hN_pos hQ_pos) hV_pos)]
  calc
    (∑ j ∈ Finset.Icc 1 K, ∑ d ∈ Finset.Icc 1 (K - j),
        (S.availDemandCount j d : ℝ) * ((d : ℝ) / ((j : ℝ) + (d : ℝ) - 1))) *
      ((N : ℝ) * (Q : ℝ) * (V : ℝ)) =
      ((V : ℝ) * ∑ j ∈ Finset.Icc 1 K, ∑ d ∈ Finset.Icc 1 (K - j),
        (S.availDemandCount j d : ℝ) * ((d : ℝ) / ((j : ℝ) + (d : ℝ) - 1))) *
        ((Q : ℝ) * (N : ℝ)) := by ring
    _ ≤ (S.totalCommBits : ℝ) * ((Q : ℝ) * (N : ℝ)) :=
      mul_le_mul_of_nonneg_right hbit (by positivity)

end CutSetProof

/-! ### 3. Super-node reduction for non-reducing helpers and concrete witnesses -/

section SuperNode

variable {Q N V K : ℕ}

/-- When `1 ≤ Q`, any subset `H` of non-reducing helper nodes (`∀ k ∈ H, S.reduceFuncs k = ∅`)
leaves at least one complementary solver node (`1 ≤ (Finset.univ \ H).card`). -/
theorem one_le_card_compl_of_reduceFuncs_empty (S : MapReduceScheme Q N V K)
    (H : Finset (Fin K)) (hH : ∀ k ∈ H, S.reduceFuncs k = ∅) (hQ : 1 ≤ Q) :
    1 ≤ (Finset.univ \ H).card := by
  have hq0 : (⟨0, hQ⟩ : Fin Q) ∈ Finset.univ.biUnion S.reduceFuncs := by
    rw [S.reduceFuncs_cover]; exact Finset.mem_univ _
  obtain ⟨k, _, hkq⟩ := Finset.mem_biUnion.mp hq0
  have hk_not_H : k ∉ H := fun hkH ↦ by rw [hH k hkH] at hkq; exact Finset.notMem_empty _ hkq
  exact Finset.card_pos.mpr ⟨k, Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, hk_not_H⟩⟩

private def solverNode (H : Finset (Fin K)) (i : Fin (Finset.univ \ H).card) : Fin K :=
  ((Finset.univ \ H).orderIsoOfFin rfl i).1

private lemma solverNode_notMem (H : Finset (Fin K)) (i : Fin (Finset.univ \ H).card) :
    solverNode H i ∉ H :=
  (Finset.mem_sdiff.mp ((Finset.univ \ H).orderIsoOfFin rfl i).2).2

private lemma solverNode_injective (H : Finset (Fin K)) :
    Function.Injective (solverNode H) := fun _ _ h ↦
  ((Finset.univ \ H).orderIsoOfFin rfl).injective (Subtype.ext h)

private lemma exists_solverNode_of_notMem {H : Finset (Fin K)} {k : Fin K} (hk : k ∉ H) :
    ∃ i : Fin (Finset.univ \ H).card, solverNode H i = k := by
  let hk' : k ∈ Finset.univ \ H := Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, hk⟩
  refine ⟨((Finset.univ \ H).orderIsoOfFin rfl).symm ⟨k, hk'⟩, ?_⟩
  exact congrArg Subtype.val (((Finset.univ \ H).orderIsoOfFin rfl).apply_symm_apply ⟨k, hk'⟩)

private def mhMapFiles (S : MapReduceScheme Q N V K) (H : Finset (Fin K)) :
    Fin ((Finset.univ \ H).card + 1) → Finset (Fin N) :=
  Fin.lastCases (H.biUnion S.mapFiles) (fun i ↦ S.mapFiles (solverNode H i))

private def mhReduceFuncs (S : MapReduceScheme Q N V K) (H : Finset (Fin K)) :
    Fin ((Finset.univ \ H).card + 1) → Finset (Fin Q) :=
  Fin.lastCases ∅ (fun i ↦ S.reduceFuncs (solverNode H i))

private def mhMsgLen (S : MapReduceScheme Q N V K) (H : Finset (Fin K)) :
    Fin ((Finset.univ \ H).card + 1) → ℕ :=
  Fin.lastCases (∑ j ∈ H, S.msgLen j) (fun i ↦ S.msgLen (solverNode H i))

private lemma mhMapFiles_last (S : MapReduceScheme Q N V K) (H : Finset (Fin K)) :
    mhMapFiles S H (Fin.last _) = H.biUnion S.mapFiles := Fin.lastCases_last

private lemma mhMapFiles_castSucc (S : MapReduceScheme Q N V K) (H : Finset (Fin K))
    (i : Fin (Finset.univ \ H).card) :
    mhMapFiles S H i.castSucc = S.mapFiles (solverNode H i) := Fin.lastCases_castSucc i

private lemma mhReduceFuncs_last (S : MapReduceScheme Q N V K) (H : Finset (Fin K)) :
    mhReduceFuncs S H (Fin.last _) = ∅ := Fin.lastCases_last

private lemma mhReduceFuncs_castSucc (S : MapReduceScheme Q N V K) (H : Finset (Fin K))
    (i : Fin (Finset.univ \ H).card) :
    mhReduceFuncs S H i.castSucc = S.reduceFuncs (solverNode H i) := Fin.lastCases_castSucc i

private lemma mhMsgLen_last (S : MapReduceScheme Q N V K) (H : Finset (Fin K)) :
    mhMsgLen S H (Fin.last _) = ∑ j ∈ H, S.msgLen j := Fin.lastCases_last

private lemma mhMsgLen_castSucc (S : MapReduceScheme Q N V K) (H : Finset (Fin K))
    (i : Fin (Finset.univ \ H).card) :
    mhMsgLen S H i.castSucc = S.msgLen (solverNode H i) := Fin.lastCases_castSucc i

private noncomputable def mhEncode (S : MapReduceScheme Q N V K) (H : Finset (Fin K)) :
    (k : Fin ((Finset.univ \ H).card + 1)) →
      (Fin Q × ↥(mhMapFiles S H k) → GaloisField 2 V) → BitWord (mhMsgLen S H k) :=
  Fin.lastCases
    (motive := fun k ↦
      (Fin Q × ↥(mhMapFiles S H k) → GaloisField 2 V) → BitWord (mhMsgLen S H k))
    (fun localVals ↦
      have hlen : (∑ j : ↥H, S.msgLen j.1) = mhMsgLen S H (Fin.last _) :=
        (Finset.sum_coe_sort H S.msgLen).trans (mhMsgLen_last S H).symm
      Equiv.cast (congrArg BitWord hlen)
        (bitWordSigmaEquiv (fun j : ↥H ↦ S.msgLen j.1)
          (fun j : ↥H ↦ S.encode j.1 (fun p ↦
            localVals (p.1, ⟨p.2.1, (mhMapFiles_last S H).symm ▸
              Finset.mem_biUnion.mpr ⟨j.1, j.2, p.2.2⟩⟩)))))
    (fun i localVals ↦
      Equiv.cast (congrArg BitWord (mhMsgLen_castSucc S H i).symm)
        (S.encode (solverNode H i)
          (fun p ↦ localVals (p.1, ⟨p.2.1, (mhMapFiles_castSucc S H i).symm ▸ p.2.2⟩))))

private noncomputable def mhOrigMsgs (S : MapReduceScheme Q N V K) (H : Finset (Fin K))
    (msgs : (j : Fin ((Finset.univ \ H).card + 1)) → BitWord (mhMsgLen S H j)) (k : Fin K) :
    BitWord (S.msgLen k) :=
  if hk : k ∈ H then
    have hlen_last : mhMsgLen S H (Fin.last _) = ∑ j : ↥H, S.msgLen j.1 :=
      (mhMsgLen_last S H).trans (Finset.sum_coe_sort H S.msgLen).symm
    (bitWordSigmaEquiv (fun j : ↥H ↦ S.msgLen j.1)).symm
      (Equiv.cast (congrArg BitWord hlen_last) (msgs (Fin.last _))) ⟨k, hk⟩
  else
    let hk' : k ∈ Finset.univ \ H := Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, hk⟩
    let r : Fin (Finset.univ \ H).card := ((Finset.univ \ H).orderIsoOfFin rfl).symm ⟨k, hk'⟩
    have hr_eq : solverNode H r = k :=
      congrArg Subtype.val (((Finset.univ \ H).orderIsoOfFin rfl).apply_symm_apply ⟨k, hk'⟩)
    have hlen_r : mhMsgLen S H r.castSucc = S.msgLen k :=
      (mhMsgLen_castSucc S H r).trans (congrArg S.msgLen hr_eq)
    Equiv.cast (congrArg BitWord hlen_r) (msgs r.castSucc)

private noncomputable def mhDecode (S : MapReduceScheme Q N V K) (H : Finset (Fin K)) :
    (k : Fin ((Finset.univ \ H).card + 1)) →
      (Fin Q × ↥(mhMapFiles S H k) → GaloisField 2 V) →
      ((j : Fin ((Finset.univ \ H).card + 1)) → BitWord (mhMsgLen S H j)) →
      (↥(mhReduceFuncs S H k) × Fin N → GaloisField 2 V) :=
  Fin.lastCases
    (motive := fun k ↦
      (Fin Q × ↥(mhMapFiles S H k) → GaloisField 2 V) →
      ((j : Fin ((Finset.univ \ H).card + 1)) → BitWord (mhMsgLen S H j)) →
      (↥(mhReduceFuncs S H k) × Fin N → GaloisField 2 V))
    (fun _ _ p ↦ False.elim (Finset.notMem_empty p.1.1 (mhReduceFuncs_last S H ▸ p.1.2)))
    (fun i localVals msgs p ↦
      S.decode (solverNode H i)
        (fun a ↦ localVals (a.1, ⟨a.2.1, (mhMapFiles_castSucc S H i).symm ▸ a.2.2⟩))
        (mhOrigMsgs S H msgs) (⟨p.1.1, mhReduceFuncs_castSucc S H i ▸ p.1.2⟩, p.2))

/-- Super-node reduction merging a subset `H` of non-reducing helper nodes (`S.reduceFuncs k = ∅`)
into a single virtual helper super-node `Fin.last _`. -/
noncomputable def mergeHelpers (S : MapReduceScheme Q N V K) (H : Finset (Fin K))
    (hH : ∀ k ∈ H, S.reduceFuncs k = ∅) (hQ : 1 ≤ Q) :
    MapReduceScheme Q N V ((Finset.univ \ H).card + 1) where
  mapFiles := mhMapFiles S H
  reduceFuncs := mhReduceFuncs S H
  msgLen := mhMsgLen S H
  encode := mhEncode S H
  decode := mhDecode S H
  mapFiles_cover := by
    ext n; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    obtain ⟨k, _, hnk⟩ := Finset.mem_biUnion.mp (S.mapFiles_cover ▸ Finset.mem_univ n)
    by_cases hk : k ∈ H
    · exact ⟨Fin.last _, (mhMapFiles_last S H).symm ▸ Finset.mem_biUnion.mpr ⟨k, hk, hnk⟩⟩
    · obtain ⟨i, hi⟩ := exists_solverNode_of_notMem hk
      exact ⟨i.castSucc, (mhMapFiles_castSucc S H i).symm ▸ hi ▸ hnk⟩
  reduceFuncs_cover := by
    ext q
    rw [← (Fin.ext (Nat.mod_eq_of_lt q.2) : (⟨q.1 % Q, Nat.mod_lt q.1 hQ⟩ : Fin Q) = q)]
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    obtain ⟨k, _, hqk⟩ := Finset.mem_biUnion.mp (S.reduceFuncs_cover ▸ Finset.mem_univ _)
    have hk : k ∉ H := fun hkH ↦ by rw [hH k hkH] at hqk; exact Finset.notMem_empty _ hqk
    obtain ⟨i, hi⟩ := exists_solverNode_of_notMem hk
    exact ⟨i.castSucc, (mhReduceFuncs_castSucc S H i).symm ▸ hi ▸ hqk⟩
  decode_spec v k q n := by
    induction k using Fin.lastCases with
    | last => exact False.elim (Finset.notMem_empty q.1 (mhReduceFuncs_last S H ▸ q.2))
    | cast i =>
      dsimp only [mhDecode]; rw [Fin.lastCases_castSucc]
      have hmsgs :
          mhOrigMsgs S H (fun j a ↦ mhEncode S H j (fun p ↦ v p.1 p.2.1) a) =
            fun k ↦ S.encode k (fun a ↦ v a.1 a.2.1) := by
        funext k
        by_cases hk : k ∈ H
        · have horig : mhOrigMsgs S H (fun j a ↦ mhEncode S H j (fun p ↦ v p.1 p.2.1) a) k =
              (bitWordSigmaEquiv (fun j : ↥H ↦ S.msgLen j.1)).symm
                (Equiv.cast (congrArg BitWord ((mhMsgLen_last S H).trans
                  (Finset.sum_coe_sort H S.msgLen).symm))
                  (mhEncode S H (Fin.last _) (fun p ↦ v p.1 p.2.1))) ⟨k, hk⟩ := by
            unfold mhOrigMsgs; exact dite_eq_left hk
          have henc : mhEncode S H (Fin.last _) (fun p ↦ v p.1 p.2.1) =
              Equiv.cast (congrArg BitWord ((Finset.sum_coe_sort H S.msgLen).trans
                (mhMsgLen_last S H).symm))
                (bitWordSigmaEquiv (fun j : ↥H ↦ S.msgLen j.1)
                  (fun j : ↥H ↦ S.encode j.1 (fun p ↦ v p.1 p.2.1))) := by
            unfold mhEncode; rw [Fin.lastCases_last]
          have hcast_id :
              ∀ {α β : Type} (h₁ : α = β) (h₂ : β = α) (x : α),
                Equiv.cast h₂ (Equiv.cast h₁ x) = x := fun h₁ h₂ _ ↦ by subst h₁; cases h₂; rfl
          rw [horig, henc, hcast_id, Equiv.symm_apply_apply]
        · let hk' : k ∈ Finset.univ \ H := Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, hk⟩
          let r : Fin (Finset.univ \ H).card :=
            ((Finset.univ \ H).orderIsoOfFin rfl).symm ⟨k, hk'⟩
          have hr_eq : solverNode H r = k :=
            congrArg Subtype.val
              (((Finset.univ \ H).orderIsoOfFin rfl).apply_symm_apply ⟨k, hk'⟩)
          have horig : mhOrigMsgs S H (fun j a ↦ mhEncode S H j (fun p ↦ v p.1 p.2.1) a) k =
              Equiv.cast (congrArg BitWord ((mhMsgLen_castSucc S H r).trans
                (congrArg S.msgLen hr_eq)))
                (mhEncode S H r.castSucc (fun p ↦ v p.1 p.2.1)) := by
            unfold mhOrigMsgs; exact dite_eq_right hk
          have henc : mhEncode S H r.castSucc (fun p ↦ v p.1 p.2.1) =
              Equiv.cast (congrArg BitWord (mhMsgLen_castSucc S H r).symm)
                (S.encode (solverNode H r) (fun p ↦ v p.1 p.2.1)) := by
            unfold mhEncode; rw [Fin.lastCases_castSucc]
          have hcast_eq :
              ∀ {α β : Type} (h : α = β) (x : α), Equiv.cast h x = cast h x :=
            fun h _ ↦ by subst h; rfl
          rw [horig, henc, hcast_eq, hcast_eq]
          clear horig henc
          refine eq_of_heq ((cast_heq _ _).trans ((cast_heq _ _).trans ?_))
          revert hr_eq; generalize solverNode H r = k₀; rintro rfl; rfl
      rw [hmsgs]; exact S.decode_spec v (solverNode H i) _ n

/-- Solver node file placement in `MapReduceScheme.mergeHelpers`. -/
@[simp, grind =]
theorem mapFiles_mergeHelpers_castSucc (S : MapReduceScheme Q N V K) (H : Finset (Fin K))
    (hH : ∀ k ∈ H, S.reduceFuncs k = ∅) (hQ : 1 ≤ Q) (i : Fin (Finset.univ \ H).card) :
    (S.mergeHelpers H hH hQ).mapFiles i.castSucc =
      S.mapFiles ((Finset.univ \ H).orderIsoOfFin rfl i).1 := by
  dsimp only [mergeHelpers]; exact mhMapFiles_castSucc S H i

/-- Super-node file placement in `MapReduceScheme.mergeHelpers`. -/
@[simp, grind =]
theorem mapFiles_mergeHelpers_last (S : MapReduceScheme Q N V K) (H : Finset (Fin K))
    (hH : ∀ k ∈ H, S.reduceFuncs k = ∅) (hQ : 1 ≤ Q) :
    (S.mergeHelpers H hH hQ).mapFiles (Fin.last _) = H.biUnion S.mapFiles := by
  dsimp only [mergeHelpers]; exact mhMapFiles_last S H

/-- Solver node Reduce assignment in `MapReduceScheme.mergeHelpers`. -/
@[simp, grind =]
theorem reduceFuncs_mergeHelpers_castSucc (S : MapReduceScheme Q N V K) (H : Finset (Fin K))
    (hH : ∀ k ∈ H, S.reduceFuncs k = ∅) (hQ : 1 ≤ Q) (i : Fin (Finset.univ \ H).card) :
    (S.mergeHelpers H hH hQ).reduceFuncs i.castSucc =
      S.reduceFuncs ((Finset.univ \ H).orderIsoOfFin rfl i).1 := by
  dsimp only [mergeHelpers]; exact mhReduceFuncs_castSucc S H i

/-- Super-node Reduce assignment in `MapReduceScheme.mergeHelpers` is empty. -/
@[simp, grind =]
theorem reduceFuncs_mergeHelpers_last (S : MapReduceScheme Q N V K) (H : Finset (Fin K))
    (hH : ∀ k ∈ H, S.reduceFuncs k = ∅) (hQ : 1 ≤ Q) :
    (S.mergeHelpers H hH hQ).reduceFuncs (Fin.last _) = ∅ := by
  dsimp only [mergeHelpers]; exact mhReduceFuncs_last S H

/-- Total Shuffle communication bit-length is preserved by `MapReduceScheme.mergeHelpers`. -/
@[simp, grind =]
theorem totalCommBits_mergeHelpers (S : MapReduceScheme Q N V K) (H : Finset (Fin K))
    (hH : ∀ k ∈ H, S.reduceFuncs k = ∅) (hQ : 1 ≤ Q) :
    (S.mergeHelpers H hH hQ).totalCommBits = S.totalCommBits := by
  rw [totalCommBits_def, totalCommBits_def]; dsimp only [mergeHelpers]; rw [Fin.sum_univ_castSucc]
  simp_rw [mhMsgLen_castSucc S H, mhMsgLen_last S H]
  have hsol :
      (∑ i : Fin (Finset.univ \ H).card, S.msgLen (solverNode H i)) =
        ∑ k ∈ Finset.univ \ H, S.msgLen k := by
    rw [← Finset.sum_coe_sort (Finset.univ \ H) S.msgLen]
    exact Fintype.sum_equiv ((Finset.univ \ H).orderIsoOfFin rfl).toEquiv _ _ (fun _ ↦ rfl)
  rw [hsol, Finset.sum_sdiff (Finset.subset_univ H)]

/-- Normalized communication load is preserved by `MapReduceScheme.mergeHelpers`. -/
@[simp, grind =]
theorem commLoad_mergeHelpers (S : MapReduceScheme Q N V K) (H : Finset (Fin K))
    (hH : ∀ k ∈ H, S.reduceFuncs k = ∅) (hQ : 1 ≤ Q) :
    (S.mergeHelpers H hH hQ).commLoad = S.commLoad := by
  rw [commLoad_def, commLoad_def, totalCommBits_mergeHelpers]

/-- Maximum Reduce load is preserved by `MapReduceScheme.mergeHelpers`. -/
@[simp, grind =]
theorem maxReduceLoad_mergeHelpers (S : MapReduceScheme Q N V K) (H : Finset (Fin K))
    (hH : ∀ k ∈ H, S.reduceFuncs k = ∅) (hQ : 1 ≤ Q) :
    (S.mergeHelpers H hH hQ).maxReduceLoad = S.maxReduceLoad := by
  refine le_antisymm ?_ ?_
  · rw [maxReduceLoad_def]; refine Finset.sup_le fun k _ ↦ ?_
    induction k using Fin.lastCases with
    | last => rw [reduceFuncs_mergeHelpers_last]; simp
    | cast i => rw [reduceFuncs_mergeHelpers_castSucc]; exact S.card_reduceFuncs_le_maxReduceLoad _
  · rw [maxReduceLoad_def]; refine Finset.sup_le fun k _ ↦ ?_
    by_cases hk : k ∈ H
    · rw [hH k hk]; simp
    · obtain ⟨i, hi⟩ := exists_solverNode_of_notMem hk
      have hcard :
          (S.reduceFuncs k).card = ((S.mergeHelpers H hH hQ).reduceFuncs i.castSucc).card := by
        rw [reduceFuncs_mergeHelpers_castSucc]
        exact congrArg (fun j ↦ (S.reduceFuncs j).card) hi.symm
      rw [hcard]; exact (S.mergeHelpers H hH hQ).card_reduceFuncs_le_maxReduceLoad i.castSucc

/-- Two-subsystem availability--demand count `a^{(1)}_{j, d}` (`inHelper = false`) and
`a^{(2)}_{j, d}` (`inHelper = true`) relative to a subset `H` of helper nodes. -/
@[expose] def solverAvailHelperCount (S : MapReduceScheme Q N V K) (H : Finset (Fin K))
    (inHelper : Bool) (j d : ℕ) : ℕ :=
  (Finset.univ.filter fun p : Fin Q × Fin N ↦
    decide (p.2 ∈ H.biUnion S.mapFiles) = inHelper ∧
      (S.availNodes p.2 \ H).card = j ∧
      (S.demandNodes p.1 p.2 \ H).card = d).card

/-- Definitional unfolding of `MapReduceScheme.solverAvailHelperCount`. -/
lemma solverAvailHelperCount_def (S : MapReduceScheme Q N V K) (H : Finset (Fin K))
    (inHelper : Bool) (j d : ℕ) :
    S.solverAvailHelperCount H inHelper j d =
      (Finset.univ.filter fun p : Fin Q × Fin N ↦
        decide (p.2 ∈ H.biUnion S.mapFiles) = inHelper ∧
          (S.availNodes p.2 \ H).card = j ∧
          (S.demandNodes p.1 p.2 \ H).card = d).card := rfl

private lemma solverAvailHelperCount_false_zero_left (S : MapReduceScheme Q N V K)
    (H : Finset (Fin K)) (d : ℕ) :
    S.solverAvailHelperCount H false 0 d = 0 := by
  rw [solverAvailHelperCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p _ hp
  have hnot_in : p.2 ∉ H.biUnion S.mapFiles := by simpa using hp.1
  have hsdiff : S.availNodes p.2 \ H = S.availNodes p.2 := by
    rw [Finset.sdiff_eq_self_iff_disjoint, Finset.disjoint_left]
    intro k hka hkH
    exact hnot_in (Finset.mem_biUnion.mpr ⟨k, hkH, (S.mem_availNodes p.2 k).mp hka⟩)
  have h1 := S.one_le_card_availNodes p.2; rw [hsdiff] at hp; omega

private lemma solverAvailHelperCount_eq_zero_of_lt (S : MapReduceScheme Q N V K)
    (H : Finset (Fin K)) (inHelper : Bool) {j d : ℕ} (h : (Finset.univ \ H).card < j + d) :
    S.solverAvailHelperCount H inHelper j d = 0 := by
  rw [solverAvailHelperCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p _ hp
  have hdisj : Disjoint (S.availNodes p.2 \ H) (S.demandNodes p.1 p.2 \ H) :=
    (S.disjoint_availNodes_demandNodes p.1 p.2).mono Finset.sdiff_subset Finset.sdiff_subset
  have hsub : (S.availNodes p.2 \ H) ∪ (S.demandNodes p.1 p.2 \ H) ⊆ Finset.univ \ H := by
    intro k hk; rcases Finset.mem_union.mp hk with hk | hk <;>
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, (Finset.mem_sdiff.mp hk).2⟩
  have hle := Finset.card_le_card hsub; rw [Finset.card_union_of_disjoint hdisj] at hle; omega

private lemma card_sdiff_eq_card_solver_filter (H : Finset (Fin K)) (A : Finset (Fin K)) :
    (A \ H).card =
      (Finset.univ.filter fun i : Fin (Finset.univ \ H).card ↦ solverNode H i ∈ A).card := by
  have heq :
      A \ H =
        (Finset.univ.filter fun i : Fin (Finset.univ \ H).card ↦ solverNode H i ∈ A).image
          (solverNode H) := by
    ext k
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_filter]
    exact ⟨fun ⟨hkA, hkH⟩ ↦ let ⟨i, hi⟩ := exists_solverNode_of_notMem hkH; ⟨i, hi ▸ hkA, hi⟩,
      fun ⟨i, hiA, h⟩ ↦ ⟨h ▸ hiA, h ▸ solverNode_notMem H i⟩⟩
  rw [heq, Finset.card_image_of_injective _ (solverNode_injective H)]

private lemma card_availNodes_mergeHelpers (S : MapReduceScheme Q N V K)
    (H : Finset (Fin K)) (hH : ∀ k ∈ H, S.reduceFuncs k = ∅) (hQ : 1 ≤ Q) (n : Fin N) :
    ((S.mergeHelpers H hH hQ).availNodes n).card =
      (S.availNodes n \ H).card + if n ∈ H.biUnion S.mapFiles then 1 else 0 := by
  have h1 :
      ((S.mergeHelpers H hH hQ).availNodes n).card =
        (∑ i : Fin (Finset.univ \ H).card, if n ∈ S.mapFiles (solverNode H i) then 1 else 0) +
          if n ∈ H.biUnion S.mapFiles then 1 else 0 := by
    rw [availNodes_def, Finset.card_filter, Fin.sum_univ_castSucc]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ ?_) ?_
    · exact ite_congr (congrArg (n ∈ ·) (mapFiles_mergeHelpers_castSucc S H hH hQ i))
        (fun _ ↦ rfl) (fun _ ↦ rfl)
    · exact ite_congr (congrArg (n ∈ ·) (mapFiles_mergeHelpers_last S H hH hQ))
        (fun _ ↦ rfl) (fun _ ↦ rfl)
  rw [h1, card_sdiff_eq_card_solver_filter H (S.availNodes n), Finset.card_filter]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ ?_) rfl
  exact ite_congr (propext (S.mem_availNodes n (solverNode H i)).symm) (fun _ ↦ rfl) (fun _ ↦ rfl)

private lemma card_demandNodes_mergeHelpers (S : MapReduceScheme Q N V K)
    (H : Finset (Fin K)) (hH : ∀ k ∈ H, S.reduceFuncs k = ∅) (hQ : 1 ≤ Q)
    (q : Fin Q) (n : Fin N) :
    ((S.mergeHelpers H hH hQ).demandNodes q n).card = (S.demandNodes q n \ H).card := by
  have h1 :
      ((S.mergeHelpers H hH hQ).demandNodes q n).card =
        ∑ i : Fin (Finset.univ \ H).card,
          if q ∈ S.reduceFuncs (solverNode H i) ∧ n ∉ S.mapFiles (solverNode H i)
            then 1 else 0 := by
    rw [demandNodes_def, Finset.card_filter, Fin.sum_univ_castSucc]
    have hzero :
        (if q ∈ (S.mergeHelpers H hH hQ).reduceFuncs (Fin.last _) ∧
            n ∉ (S.mergeHelpers H hH hQ).mapFiles (Fin.last _) then 1 else 0) = 0 :=
      ite_false_of _ _ fun h ↦
        Finset.notMem_empty q ((reduceFuncs_mergeHelpers_last S H hH hQ) ▸ h.1)
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hr := Iff.of_eq (congrArg (q ∈ ·) (reduceFuncs_mergeHelpers_castSucc S H hH hQ i))
    have hm := not_congr
      (Iff.of_eq (congrArg (n ∈ ·) (mapFiles_mergeHelpers_castSucc S H hH hQ i)))
    exact ite_congr (propext (and_congr hr hm)) (fun _ ↦ rfl) (fun _ ↦ rfl)
  rw [h1, card_sdiff_eq_card_solver_filter H (S.demandNodes q n), Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact ite_congr (propext (S.mem_demandNodes q n (solverNode H i)).symm)
    (fun _ ↦ rfl) (fun _ ↦ rfl)

private lemma availDemandCount_mergeHelpers_succ (S : MapReduceScheme Q N V K)
    (H : Finset (Fin K)) (hH : ∀ k ∈ H, S.reduceFuncs k = ∅) (hQ : 1 ≤ Q) (j d : ℕ) :
    (S.mergeHelpers H hH hQ).availDemandCount (j + 1) d =
      S.solverAvailHelperCount H false (j + 1) d + S.solverAvailHelperCount H true j d := by
  rw [availDemandCount_def, solverAvailHelperCount_def, solverAvailHelperCount_def]
  have hpart :
      (Finset.univ.filter fun p : Fin Q × Fin N ↦
        ((S.mergeHelpers H hH hQ).availNodes p.2).card = j + 1 ∧
          ((S.mergeHelpers H hH hQ).demandNodes p.1 p.2).card = d) =
        (Finset.univ.filter fun p : Fin Q × Fin N ↦
          decide (p.2 ∈ H.biUnion S.mapFiles) = false ∧
            (S.availNodes p.2 \ H).card = j + 1 ∧ (S.demandNodes p.1 p.2 \ H).card = d) ∪
        (Finset.univ.filter fun p : Fin Q × Fin N ↦
          decide (p.2 ∈ H.biUnion S.mapFiles) = true ∧
            (S.availNodes p.2 \ H).card = j ∧ (S.demandNodes p.1 p.2 \ H).card = d) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      card_availNodes_mergeHelpers S H hH hQ p.2, card_demandNodes_mergeHelpers S H hH hQ p.1 p.2]
    by_cases hn : p.2 ∈ H.biUnion S.mapFiles
    · simp only [hn, ↓reduceIte, decide_true, Bool.true_eq_false, false_and, false_or, true_and]
      omega
    · simp only [hn, ↓reduceIte, add_zero, decide_false, Bool.false_eq_true, false_and, or_false,
        true_and]
  have hdisj :
      Disjoint
        (Finset.univ.filter fun p : Fin Q × Fin N ↦
          decide (p.2 ∈ H.biUnion S.mapFiles) = false ∧
            (S.availNodes p.2 \ H).card = j + 1 ∧ (S.demandNodes p.1 p.2 \ H).card = d)
        (Finset.univ.filter fun p : Fin Q × Fin N ↦
          decide (p.2 ∈ H.biUnion S.mapFiles) = true ∧
            (S.availNodes p.2 \ H).card = j ∧ (S.demandNodes p.1 p.2 \ H).card = d) := by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    have h1 := (Finset.mem_filter.mp hp1).2.1
    have h2 := (Finset.mem_filter.mp hp2).2.1
    rw [h1] at h2; exact Bool.false_ne_true h2
  rw [hpart, Finset.card_union_of_disjoint hdisj]

private lemma sum_Icc_succ {α : Type*} [AddCommMonoid α] (a b : ℕ) (f : ℕ → α) :
    ∑ c ∈ Finset.Icc (a + 1) (b + 1), f c = ∑ j ∈ Finset.Icc a b, f (j + 1) := by
  have hIcc : Finset.Icc (a + 1) (b + 1) = (Finset.Icc a b).image (· + 1) := by
    ext c; simp only [Finset.mem_Icc, Finset.mem_image]
    exact ⟨fun ⟨_h1, _h2⟩ ↦ ⟨c - 1, ⟨by omega, by omega⟩, by omega⟩,
      fun ⟨j, ⟨_h1, _h2⟩, _h3⟩ ↦ ⟨by omega, by omega⟩⟩
  rw [hIcc, Finset.sum_image (fun _ _ _ _ h ↦ by omega)]

/-- **Two-Subsystem Helper--Solver Cut-Set Lower Bound**: partitioning the worker nodes into
non-reducing helpers `H` and complementary solvers `Finset.univ \ H`, the weighted helper--solver
cut-set functional is at most `S.commLoad`. -/
theorem helperSolver_cutSetBound_le_commLoad (S : MapReduceScheme Q N V K)
    (H : Finset (Fin K)) (hH : ∀ k ∈ H, S.reduceFuncs k = ∅)
    (hQ : 1 ≤ Q) (hN : 1 ≤ N) (hV : 1 ≤ V) :
    (∑ j ∈ Finset.Icc 0 (Finset.univ \ H).card,
      ∑ d ∈ Finset.Icc 1 ((Finset.univ \ H).card - j),
        ((S.solverAvailHelperCount H false j d : ℝ) *
            ((d : ℝ) / ((j : ℝ) + (d : ℝ) - 1)) +
          (S.solverAvailHelperCount H true j d : ℝ) *
            ((d : ℝ) / ((j : ℝ) + (d : ℝ))))) /
      ((Q : ℝ) * (N : ℝ)) ≤ S.commLoad := by
  let S' := S.mergeHelpers H hH hQ
  let K_s := (Finset.univ \ H).card
  have hKs1 : 1 ≤ K_s := S.one_le_card_compl_of_reduceFuncs_empty H hH hQ
  have hcut := S'.cutSetBound_le_commLoad hQ hN hV
  rw [cutSetBound_def, commLoad_mergeHelpers] at hcut
  refine le_trans (div_le_div_of_nonneg_right ?_ (by positivity)) hcut
  have hshift_c :
      (∑ c ∈ Finset.Icc 1 (K_s + 1), ∑ d ∈ Finset.Icc 1 (K_s + 1 - c),
          (S'.availDemandCount c d : ℝ) * ((d : ℝ) / ((c : ℝ) + (d : ℝ) - 1))) =
        ∑ j ∈ Finset.Icc 0 K_s, ∑ d ∈ Finset.Icc 1 (K_s - j),
          (S'.availDemandCount (j + 1) d : ℝ) * ((d : ℝ) / ((j : ℝ) + (d : ℝ))) := by
    rw [sum_Icc_succ 0 K_s]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show K_s + 1 - (j + 1) = K_s - j by omega]
    exact Finset.sum_congr rfl fun d _ ↦ by congr 2; push_cast; ring
  have hfalse_eq :
      (∑ j ∈ Finset.Icc 0 K_s, ∑ d ∈ Finset.Icc 1 (K_s - j),
          (S.solverAvailHelperCount H false j d : ℝ) * ((d : ℝ) / ((j : ℝ) + (d : ℝ) - 1))) =
        ∑ j ∈ Finset.Icc 0 K_s, ∑ d ∈ Finset.Icc 1 (K_s - j),
          (S.solverAvailHelperCount H false (j + 1) d : ℝ) * ((d : ℝ) / ((j : ℝ) + (d : ℝ))) := by
    conv_lhs =>
      rw [show Finset.Icc 0 K_s = insert 0 (Finset.Icc 1 K_s) by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp : (0 : ℕ) ∉ Finset.Icc 1 K_s)]
    rw [Finset.sum_eq_zero fun d _ ↦ by simp [solverAvailHelperCount_false_zero_left], zero_add]
    conv_rhs =>
      rw [show Finset.Icc 0 K_s = insert K_s (Finset.Icc 0 (K_s - 1)) by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    rw [show Finset.Icc 1 (K_s - K_s) = ∅ by simp, Finset.sum_empty, zero_add,
      show Finset.Icc 1 K_s = Finset.Icc (0 + 1) ((K_s - 1) + 1) by congr 1; omega,
      sum_Icc_succ 0 (K_s - 1)]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hr_le : r ≤ K_s - 1 := (Finset.mem_Icc.mp hr).2
    conv_rhs =>
      rw [show Finset.Icc 1 (K_s - r) = insert (K_s - r) (Finset.Icc 1 (K_s - (r + 1))) by
        ext d; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    rw [show (S.solverAvailHelperCount H false (r + 1) (K_s - r) : ℝ) *
      (((K_s - r : ℕ) : ℝ) / ((r : ℝ) + ((K_s - r : ℕ) : ℝ))) = 0 by
        rw [solverAvailHelperCount_eq_zero_of_lt S H false (by omega)]; simp, zero_add]
    exact Finset.sum_congr rfl fun d _ ↦ by congr 2; push_cast; ring
  change ∑ j ∈ Finset.Icc 0 K_s, ∑ d ∈ Finset.Icc 1 (K_s - j),
      ((S.solverAvailHelperCount H false j d : ℝ) * ((d : ℝ) / ((j : ℝ) + (d : ℝ) - 1)) +
        (S.solverAvailHelperCount H true j d : ℝ) * ((d : ℝ) / ((j : ℝ) + (d : ℝ)))) ≤ _
  rw [hshift_c]; refine le_of_eq ?_
  simp_rw [Finset.sum_add_distrib]
  rw [hfalse_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun d _ ↦ by
    rw [availDemandCount_mergeHelpers_succ S H hH hQ j d, Nat.cast_add, add_mul]

/-- Exact tightness witness: the 3-node coded MapReduce scheme `codedTriad` achieves the
cut-set lower bound `codedTriad.cutSetBound = 1 / 6 = codedTriad.commLoad`. -/
@[simp, grind =]
theorem cutSetBound_codedTriad : codedTriad.cutSetBound = 1 / 6 := by
  rw [cutSetBound_def, sum_availDemandCount_mul_eq_sum_pairs, Finset.sum_filter,
    Fintype.sum_prod_type]
  have hmap : ∀ k : Fin 3, codedTriad.mapFiles k = Finset.univ.erase k := fun _ ↦ by
    rw [codedTriad_def]
  have hred : ∀ k : Fin 3, codedTriad.reduceFuncs k = {k} := fun _ ↦ by
    rw [codedTriad_def]
  have havail : ∀ n : Fin 3, (codedTriad.availNodes n).card = 2 := fun n ↦ by
    rw [show codedTriad.availNodes n =
        Finset.univ.filter (fun k : Fin 3 ↦ n ∈ Finset.univ.erase k) by
      rw [availNodes_def]; simp_rw [hmap]]; fin_cases n <;> decide
  have hdemand : ∀ q n : Fin 3, (codedTriad.demandNodes q n).card = if q = n then 1 else 0 :=
    fun q n ↦ by
      rw [show codedTriad.demandNodes q n =
          Finset.univ.filter
            (fun k : Fin 3 ↦ q ∈ ({k} : Finset (Fin 3)) ∧ n ∉ Finset.univ.erase k) by
        rw [demandNodes_def]; simp_rw [hred, hmap]]; fin_cases q <;> fin_cases n <;> decide
  simp only [havail, hdemand, Fin.sum_univ_three]; norm_num

end SuperNode

end MapReduceScheme

end PaperLib.InformationTheory
