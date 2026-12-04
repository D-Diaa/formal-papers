module

public import PaperLib.Probability.Percolation.Invariant.Basic
public import Mathlib.GroupTheory.FreeGroup.Basic
public import TauCeti.GroupTheory.Amenable.Basic

import PaperLib.MeasureTheory.Group.FolnerExistence
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Measure.Haar.Basic
import TauCeti.GroupTheory.Amenable.FreeGroup
import TauCeti.GroupTheory.Amenable.Int
import TauCeti.GroupTheory.Amenable.WeakStar

/-!
# Right-Stabilizer-Invariant Følner Sets and Finite-Orbit Bernoulli Carving

Auxiliary construction for the Benjamini–Lyons–Peres–Schramm (1999) amenability criterion:
extracting right-`U`-invariant Følner pairs from compact left Følner sequences and building
`G`-invariant finite-cluster site percolations on `G`-invariant finite-orbit subgraphs via
countable-layer Bernoulli boundary carving.

## Main declarations

- `SimpleGraph.finsetStabilizer`, `SimpleGraph.finiteOrbitTile`,
  `SimpleGraph.finiteOrbitTileBdry`: common stabilizer of a finite set of vertices, coset-template
  tile, and outer vertex boundary inside a `G`-invariant subgraph `W ⊆ V`.
- `SimpleGraph.exists_invariantSitePercolation_on_finiteOrbits`: for any closed amenable subgroup
  `G ≤ X.Aut` and any `G`-invariant subgraph `W` covered by finitely many `G`-orbits, produces a
  `G`-invariant site percolation with no infinite clusters and open-site density `> 1 - δ` on `W`.
-/

@[expose] public section

namespace SimpleGraph

open MeasureTheory ProbabilityTheory Topology Filter Set
open scoped ENNReal Pointwise SimpleGraph.AutTopology

private lemma coset_eq_smul {G : Type*} [Group G] (U : Subgroup G) (g : G) :
    (QuotientGroup.mk : G → G ⧸ U) ⁻¹' {(g : G ⧸ U)} = g • (U : Set G) := by
  ext x; simp only [mem_preimage, mem_singleton_iff, QuotientGroup.eq,
    Set.mem_smul_set_iff_inv_smul_mem, SetLike.mem_coe, smul_eq_mul]
  exact ⟨fun h ↦ by simpa [mul_inv_rev] using U.inv_mem h,
    fun h ↦ by simpa [mul_inv_rev] using U.inv_mem h⟩

private lemma exists_rightInvariant_compact_leftFolner {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [SigmaCompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] [TauCeti.Amenable G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    (U : Subgroup G) (hUopen : IsOpen (U : Set G)) (hUcomp : IsCompact (U : Set G))
    {K : Set G} (hKcomp : IsCompact K) (h1K : (1 : G) ∈ K) {ε : ℝ} (hε : 0 < ε) :
    ∃ A B : Finset (G ⧸ U), A.Nonempty ∧
      (∀ g : G, g ∈ K * {x : G | (x : G ⧸ U) ∈ A} → (g : G ⧸ U) ∉ A → (g : G ⧸ U) ∈ B) ∧
      (B.card : ℝ) < ε * (A.card : ℝ) := by
  classical
  obtain ⟨Fseq, hFseq⟩ := MeasureTheory.exists_isCompactLeftFolnerSeq_of_amenable μ
  obtain ⟨n₀, hn₀⟩ := ((tendsto_order.mp (hFseq.tendsto_diff_div hKcomp)).2 ε hε).exists
  let E₀ : Set G := Fseq n₀
  have hE₀c : IsCompact E₀ := hFseq.isCompact n₀
  have hE₀lt : (μ ((K * E₀) \ E₀)).toReal < ε * (μ E₀).toReal :=
    (div_lt_iff₀ (hFseq.measure_toReal_pos n₀)).mp hn₀
  have hKE₀c : IsCompact (K * E₀) := hKcomp.mul hE₀c
  let coset : G ⧸ U → Set G := fun c ↦ (QuotientGroup.mk : G → G ⧸ U) ⁻¹' {c}
  have hco : ∀ c : G ⧸ U, IsOpen (coset c) := fun c ↦ by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective c
    rw [show coset (g : G ⧸ U) = g • (U : Set G) from coset_eq_smul U g]
    exact (Homeomorph.mulLeft g).isOpenMap _ hUopen
  have hcμ : ∀ c : G ⧸ U, μ (coset c) = μ (U : Set G) := fun c ↦ by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective c
    rw [show coset (g : G ⧸ U) = g • (U : Set G) from coset_eq_smul U g,
      show g • (U : Set G) = (fun x : G ↦ g⁻¹ * x) ⁻¹' (U : Set G) by
        ext x; exact Set.mem_smul_set_iff_inv_smul_mem, measure_preimage_mul]
  have hUpos : 0 < (μ (U : Set G)).toReal :=
    ENNReal.toReal_pos (hUopen.measure_pos μ ⟨1, U.one_mem⟩).ne' hUcomp.measure_lt_top.ne
  obtain ⟨S, hScov⟩ := hKE₀c.elim_finite_subcover coset hco
    fun x _ ↦ mem_iUnion.mpr ⟨(x : G ⧸ U), rfl⟩
  have hE₀sub : E₀ ⊆ K * E₀ := fun x hx ↦ Set.mem_mul.mpr ⟨1, h1K, x, hx, one_mul x⟩
  let w : G ⧸ U → ℝ := fun c ↦ (μ (E₀ ∩ coset c)).toReal / (μ (U : Set G)).toReal
  let W : G ⧸ U → ℝ := fun c ↦ (μ ((K * E₀) ∩ coset c)).toReal / (μ (U : Set G)).toReal
  have hw0 : ∀ c, 0 ≤ w c := fun _ ↦ div_nonneg ENNReal.toReal_nonneg hUpos.le
  have hwW : ∀ c, w c ≤ W c := fun c ↦ div_le_div_of_nonneg_right
    (ENNReal.toReal_mono (ne_top_of_le_ne_top hKE₀c.measure_lt_top.ne
      (measure_mono inter_subset_left)) (measure_mono (inter_subset_inter_left _ hE₀sub))) hUpos.le
  have hW1 : ∀ c, W c ≤ 1 := fun c ↦ by
    rw [div_le_one hUpos, ← hcμ c]
    exact ENNReal.toReal_mono (hcμ c ▸ hUcomp.measure_lt_top.ne) (measure_mono inter_subset_right)
  have hcov : ∀ {T : Set G}, MeasurableSet T → T ⊆ K * E₀ →
      ∑ c ∈ S, (μ (T ∩ coset c)).toReal = (μ T).toReal := fun {T} hTm hTsub ↦ by
    have hTfin : μ T ≠ ⊤ := ne_top_of_le_ne_top hKE₀c.measure_lt_top.ne (measure_mono hTsub)
    conv_rhs => rw [show T = ⋃ c ∈ S, T ∩ coset c by
      ext x; simp only [mem_iUnion, mem_inter_iff, exists_prop]
      exact ⟨fun hx ↦ let ⟨c, hc, hxc⟩ := mem_iUnion₂.mp (hScov (hTsub hx)); ⟨c, hc, hx, hxc⟩,
        fun ⟨_, _, hx, _⟩ ↦ hx⟩]
    have hdj : (S : Set (G ⧸ U)).PairwiseDisjoint fun c ↦ T ∩ coset c :=
      fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.2.symm.trans h2.2)
    rw [measure_biUnion_finset hdj (fun c _ ↦ hTm.inter (hco c).measurableSet),
      ENNReal.toReal_sum fun _ _ ↦ ne_top_of_le_ne_top hTfin (measure_mono inter_subset_left)]
  have hsum_lt : ∑ c ∈ S, (W c - w c) < ε * ∑ c ∈ S, w c := by
    have hsw : ∑ c ∈ S, w c = (μ E₀).toReal / (μ (U : Set G)).toReal := by
      rw [← Finset.sum_div, hcov hE₀c.isClosed.measurableSet hE₀sub]
    have hsd : ∑ c ∈ S, (W c - w c) = (μ ((K * E₀) \ E₀)).toReal / (μ (U : Set G)).toReal := by
      have hterm : ∀ c, W c - w c =
          (μ (((K * E₀) \ E₀) ∩ coset c)).toReal / (μ (U : Set G)).toReal := fun c ↦ by
        rw [← sub_div]; congr 1
        have hdj : Disjoint (E₀ ∩ coset c) (((K * E₀) \ E₀) ∩ coset c) :=
          Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.1.2 h1.1
        rw [show (K * E₀) ∩ coset c = (E₀ ∩ coset c) ∪ (((K * E₀) \ E₀) ∩ coset c) by
            ext x; by_cases hx : x ∈ E₀
            · simp [hx, hE₀sub hx]
            · simp [hx],
          measure_union hdj ((hKE₀c.isClosed.measurableSet.diff hE₀c.isClosed.measurableSet).inter
            (hco c).measurableSet),
          ENNReal.toReal_add (ne_top_of_le_ne_top hE₀c.measure_lt_top.ne (measure_mono
            inter_subset_left)) (ne_top_of_le_ne_top hKE₀c.measure_lt_top.ne
              (measure_mono (inter_subset_left.trans sdiff_subset)))]
        ring
      simp_rw [hterm, ← Finset.sum_div]
      exact congrArg (· / _)
        (hcov (hKE₀c.isClosed.measurableSet.diff hE₀c.isClosed.measurableSet) sdiff_subset)
    rw [hsd, hsw, ← mul_div_assoc]; exact div_lt_div_of_pos_right hE₀lt hUpos
  have hIoc_int : ∀ a b : ℝ,
      IntegrableOn (fun t ↦ (Ioc a b).indicator (fun _ ↦ (1 : ℝ)) t) (Ioc (0 : ℝ) 1) volume :=
    fun a b ↦ (integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const (by
      rw [Measure.restrict_apply measurableSet_Ioc]
      exact ((measure_mono inter_subset_right).trans_lt (by simp [Real.volume_Ioc])).ne))
  have hint_Ioc : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ 1 →
      ∫ t in Ioc (0 : ℝ) 1, (Ioc a b).indicator (fun _ ↦ (1 : ℝ)) t = b - a := fun ha hab hb ↦ by
    rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr (Ioc_subset_Ioc ha hb),
      setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioc_of_le hab]
  obtain ⟨t, ht_Ioc, ht_lt⟩ : ∃ t ∈ Ioc (0 : ℝ) 1,
      (∑ c ∈ S, (Ioc (w c) (W c)).indicator (fun _ ↦ (1 : ℝ)) t) <
        ε * ∑ c ∈ S, (Ioc 0 (w c)).indicator (fun _ ↦ (1 : ℝ)) t := by
    by_contra hnot; push Not at hnot
    have hmono := setIntegral_mono_on
      ((integrable_finsetSum S fun c _ ↦ hIoc_int 0 (w c)).const_mul ε)
      (integrable_finsetSum S fun c _ ↦ hIoc_int (w c) (W c)) measurableSet_Ioc hnot
    rw [integral_const_mul, integral_finsetSum S fun c _ ↦ hIoc_int 0 (w c),
      integral_finsetSum S fun c _ ↦ hIoc_int (w c) (W c)] at hmono
    have hR : ∑ c ∈ S, ∫ t in Ioc (0 : ℝ) 1, (Ioc 0 (w c)).indicator (fun _ ↦ (1 : ℝ)) t =
        ∑ c ∈ S, w c := Finset.sum_congr rfl fun c _ ↦ by
      simpa using hint_Ioc le_rfl (hw0 c) ((hwW c).trans (hW1 c))
    have hL : ∑ c ∈ S, ∫ t in Ioc (0 : ℝ) 1, (Ioc (w c) (W c)).indicator (fun _ ↦ (1 : ℝ)) t =
        ∑ c ∈ S, (W c - w c) :=
      Finset.sum_congr rfl fun c _ ↦ hint_Ioc (hw0 c) (hwW c) (hW1 c)
    rw [hR, hL] at hmono; exact hsum_lt.not_ge hmono
  let A : Finset (G ⧸ U) := S.filter fun c ↦ t ≤ w c
  let B : Finset (G ⧸ U) := S.filter fun c ↦ w c < t ∧ t ≤ W c
  rw [show (∑ c ∈ S, (Ioc (w c) (W c)).indicator (fun _ ↦ (1 : ℝ)) t) = (B.card : ℝ) by
      rw [Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun c _ ↦ by
        by_cases hc : w c < t ∧ t ≤ W c <;> simp [hc, mem_Ioc],
    show (∑ c ∈ S, (Ioc 0 (w c)).indicator (fun _ ↦ (1 : ℝ)) t) = (A.card : ℝ) by
      rw [Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun c _ ↦ by
        by_cases hc : t ≤ w c <;> simp [hc, ht_Ioc.1, mem_Ioc]] at ht_lt
  have hAne : A.Nonempty := by
    by_contra hne; have h0 := Finset.not_nonempty_iff_eq_empty.mp hne
    rw [h0, Finset.card_empty, Nat.cast_zero, mul_zero] at ht_lt
    exact ht_lt.not_ge (Nat.cast_nonneg _)
  refine ⟨A, B, hAne, fun g hgK hgnotA ↦ ?_, ht_lt⟩
  obtain ⟨k, hkK, y, hyA, rfl⟩ := Set.mem_mul.mp hgK
  have hmu_le : μ (E₀ ∩ coset (y : G ⧸ U)) ≤ μ ((K * E₀) ∩ coset ((k * y : G) : G ⧸ U)) := by
    have hsub : k • (E₀ ∩ coset (y : G ⧸ U)) ⊆ (K * E₀) ∩ coset ((k * y : G) : G ⧸ U) := by
      rintro _ ⟨z, ⟨hzE, hzc⟩, rfl⟩
      refine ⟨Set.mem_mul.mpr ⟨k, hkK, z, hzE, rfl⟩, ?_⟩
      rw [show coset (y : G ⧸ U) = y • (U : Set G) from coset_eq_smul U y] at hzc
      rw [show coset ((k * y : G) : G ⧸ U) = (k * y) • (U : Set G) from coset_eq_smul U (k * y)]
      obtain ⟨u, hu, rfl⟩ := Set.mem_smul_set.mp hzc
      exact Set.mem_smul_set.mpr ⟨u, hu, by simp [mul_assoc]⟩
    exact (by rw [show k • (E₀ ∩ coset (y : G ⧸ U)) =
      (fun x : G ↦ k⁻¹ * x) ⁻¹' (E₀ ∩ coset (y : G ⧸ U)) by
      ext x; exact Set.mem_smul_set_iff_inv_smul_mem, measure_preimage_mul] :
      μ (k • (E₀ ∩ coset (y : G ⧸ U))) = μ (E₀ ∩ coset (y : G ⧸ U))) ▸ measure_mono hsub
  have hwy_pos : 0 < μ (E₀ ∩ coset (y : G ⧸ U)) := by
    by_contra h0; have : w (y : G ⧸ U) = 0 := by simp [w, le_antisymm (not_lt.mp h0) bot_le]
    linarith [ht_Ioc.1, (Finset.mem_filter.mp hyA).2]
  obtain ⟨z, hzKE, hzc⟩ : ((K * E₀) ∩ coset ((k * y : G) : G ⧸ U)).Nonempty := by
    by_contra hem; have hpos := hwy_pos.trans_le hmu_le
    rw [Set.not_nonempty_iff_eq_empty.mp hem, measure_empty] at hpos; exact lt_irrefl 0 hpos
  obtain ⟨c', hc'S, hzc'⟩ := mem_iUnion₂.mp (hScov hzKE)
  have hkyS : ((k * y : G) : G ⧸ U) ∈ S := (hzc.symm.trans hzc') ▸ hc'S
  exact Finset.mem_filter.mpr ⟨hkyS,
    by by_contra hge; exact hgnotA (Finset.mem_filter.mpr ⟨hkyS, not_lt.mp hge⟩),
    (Finset.mem_filter.mp hyA).2.trans (div_le_div_of_nonneg_right (ENNReal.toReal_mono
      (ne_top_of_le_ne_top hKE₀c.measure_lt_top.ne (measure_mono inter_subset_left)) hmu_le)
      hUpos.le)⟩

section FiniteOrbitCarving

variable {V : Type*} (X : SimpleGraph V)

/-- The common stabilizer `⋂ w ∈ R, (X.pointStabilizer w).subgroupOf G` of a finite set of
vertices `R : Finset V` inside `G ≤ X.Aut`. -/
def finsetStabilizer (G : Subgroup X.Aut) (R : Finset V) : Subgroup G :=
  ⨅ w ∈ R, (X.pointStabilizer w).subgroupOf G

/-- Definitional expansion of `SimpleGraph.finsetStabilizer`. -/
theorem finsetStabilizer_def (G : Subgroup X.Aut) (R : Finset V) :
    X.finsetStabilizer G R = ⨅ w ∈ R, (X.pointStabilizer w).subgroupOf G := rfl

/-- Membership characterization of `SimpleGraph.finsetStabilizer`. -/
@[simp, grind =]
theorem mem_finsetStabilizer (G : Subgroup X.Aut) (R : Finset V) (g : G) :
    g ∈ X.finsetStabilizer G R ↔ ∀ w ∈ R, g.1 w = w := by
  simp [finsetStabilizer, Subgroup.mem_iInf, Subgroup.mem_subgroupOf]

/-- The finite-orbit tile attached to a coset `c : G ⧸ X.finsetStabilizer G R` and a finite coset
template `A : Finset (G ⧸ X.finsetStabilizer G R)`. -/
def finiteOrbitTile (G : Subgroup X.Aut) (R : Finset V)
    (A : Finset (G ⧸ X.finsetStabilizer G R)) (c : G ⧸ X.finsetStabilizer G R) : Set V :=
  {v : V | ∃ g : G, (g : G ⧸ X.finsetStabilizer G R) = c ∧
    ∃ x : G, (x : G ⧸ X.finsetStabilizer G R) ∈ A ∧ ∃ w ∈ R, (g * x⁻¹).1 w = v}

/-- Definitional expansion of `SimpleGraph.finiteOrbitTile`. -/
theorem finiteOrbitTile_def (G : Subgroup X.Aut) (R : Finset V)
    (A : Finset (G ⧸ X.finsetStabilizer G R)) (c : G ⧸ X.finsetStabilizer G R) :
    X.finiteOrbitTile G R A c =
      {v : V | ∃ g : G, (g : G ⧸ X.finsetStabilizer G R) = c ∧
        ∃ x : G, (x : G ⧸ X.finsetStabilizer G R) ∈ A ∧ ∃ w ∈ R, (g * x⁻¹).1 w = v} := rfl

/-- Membership characterization of `SimpleGraph.finiteOrbitTile` at a coset representative `g`. -/
theorem mem_finiteOrbitTile_mk (G : Subgroup X.Aut) (R : Finset V)
    (A : Finset (G ⧸ X.finsetStabilizer G R)) (g : G) (v : V) :
    v ∈ X.finiteOrbitTile G R A (g : G ⧸ X.finsetStabilizer G R) ↔
      ∃ x : G, (x : G ⧸ X.finsetStabilizer G R) ∈ A ∧ ∃ w ∈ R, (g * x⁻¹).1 w = v := by
  refine ⟨?_, fun ⟨x, hxA, w, hwR, h⟩ ↦ ⟨g, rfl, x, hxA, w, hwR, h⟩⟩
  rintro ⟨g', hg', x, hxA, w, hwR, rfl⟩
  have hu : g⁻¹ * g' ∈ X.finsetStabilizer G R := QuotientGroup.eq.mp hg'.symm
  let u : G := g⁻¹ * g'
  refine ⟨x * u⁻¹, ?_, w, hwR, by
    rw [show g * (x * u⁻¹)⁻¹ = g' * x⁻¹ by simp [u, mul_inv_rev, mul_assoc]]⟩
  rwa [show ((x * u⁻¹ : G) : G ⧸ X.finsetStabilizer G R) = (x : G ⧸ X.finsetStabilizer G R) from
    QuotientGroup.eq.mpr (by
      rw [show (x * u⁻¹)⁻¹ * x = u by simp [mul_inv_rev, mul_assoc]]; exact hu)]

/-- The outer vertex boundary of `X.finiteOrbitTile G R A c` inside a subset `W ⊆ V`. -/
def finiteOrbitTileBdry (G : Subgroup X.Aut) (W : Set V) (R : Finset V)
    (A : Finset (G ⧸ X.finsetStabilizer G R)) (c : G ⧸ X.finsetStabilizer G R) : Set V :=
  {v ∈ W | v ∉ X.finiteOrbitTile G R A c ∧ ∃ y ∈ X.finiteOrbitTile G R A c, X.Adj y v}

/-- Definitional expansion of `SimpleGraph.finiteOrbitTileBdry`. -/
theorem finiteOrbitTileBdry_def (G : Subgroup X.Aut) (W : Set V) (R : Finset V)
    (A : Finset (G ⧸ X.finsetStabilizer G R)) (c : G ⧸ X.finsetStabilizer G R) :
    X.finiteOrbitTileBdry G W R A c =
      {v ∈ W | v ∉ X.finiteOrbitTile G R A c ∧
        ∃ y ∈ X.finiteOrbitTile G R A c, X.Adj y v} := rfl

/-- Membership characterization of `SimpleGraph.finiteOrbitTileBdry`. -/
@[simp, grind =]
theorem mem_finiteOrbitTileBdry (G : Subgroup X.Aut) (W : Set V) (R : Finset V)
    (A : Finset (G ⧸ X.finsetStabilizer G R)) (c : G ⧸ X.finsetStabilizer G R) (v : V) :
    v ∈ X.finiteOrbitTileBdry G W R A c ↔
      v ∈ W ∧ v ∉ X.finiteOrbitTile G R A c ∧
        ∃ y ∈ X.finiteOrbitTile G R A c, X.Adj y v := Iff.rfl

private lemma finiteOrbitTile_props (hconn : X.Connected)
    (hlf : ∀ v : V, (X.neighborSet v).Finite) {G : Subgroup X.Aut}
    (hG : IsClosed (G : Set X.Aut)) {W : Set V} (hWinv : ∀ g : G, ∀ v ∈ W, g.1 v ∈ W)
    {R : Finset V} (hR : R.Nonempty) :
    IsOpen ((X.finsetStabilizer G R : Subgroup G) : Set G) ∧
      IsCompact ((X.finsetStabilizer G R : Subgroup G) : Set G) ∧
      (∀ (A : Finset (G ⧸ X.finsetStabilizer G R)) c, (X.finiteOrbitTile G R A c).Finite) ∧
      (∀ (A : Finset (G ⧸ X.finsetStabilizer G R)) (h : G) c,
        X.finiteOrbitTileBdry G W R A (h • c) = h.1 '' X.finiteOrbitTileBdry G W R A c) := by
  have hUeq : ((X.finsetStabilizer G R : Subgroup G) : Set G) =
      ⋂ w ∈ R, (((X.pointStabilizer w).subgroupOf G : Subgroup G) : Set G) := by
    ext g; simp [Subgroup.mem_subgroupOf]
  have hUopen : IsOpen ((X.finsetStabilizer G R : Subgroup G) : Set G) :=
    hUeq ▸ R.finite_toSet.isOpen_biInter fun w _ ↦ X.isOpen_pointStabilizer_subgroupOf G w
  have hUcomp : IsCompact ((X.finsetStabilizer G R : Subgroup G) : Set G) := by
    obtain ⟨w₀, hw₀⟩ := hR
    exact (X.isCompact_pointStabilizer_subgroupOf hconn hlf hG w₀).of_isClosed_subset
      (hUeq ▸ isClosed_biInter fun w _ ↦ X.isClosed_pointStabilizer_subgroupOf G w)
      fun g hg ↦ (X.mem_finsetStabilizer G R g).mp hg w₀ hw₀
  have hTile_smul : ∀ (A : Finset (G ⧸ X.finsetStabilizer G R)) (h : G) c,
      X.finiteOrbitTile G R A (h • c) = h.1 '' X.finiteOrbitTile G R A c := fun A h c ↦ by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective c
    ext v; change v ∈ X.finiteOrbitTile G R A ((h * g : G) : G ⧸ X.finsetStabilizer G R) ↔ _
    rw [X.mem_finiteOrbitTile_mk]
    refine ⟨fun ⟨x, hxA, w, hwR, hv⟩ ↦ ⟨(g * x⁻¹).1 w,
        (X.mem_finiteOrbitTile_mk G R A g _).mpr ⟨x, hxA, w, hwR, rfl⟩,
        by simpa [mul_assoc] using hv⟩, fun ⟨u, hu, hv⟩ ↦ ?_⟩
    obtain ⟨x, hxA, w, hwR, rfl⟩ := (X.mem_finiteOrbitTile_mk G R A g u).mp hu
    exact ⟨x, hxA, w, hwR, by simpa [mul_assoc] using hv⟩
  refine ⟨hUopen, hUcomp, fun A c ↦ ?_, fun A h c ↦ ?_⟩
  · let _ : TopologicalSpace V := ⊥; have _ : DiscreteTopology V := ⟨rfl⟩
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective c
    let E : Set G := {x : G | (x : G ⧸ X.finsetStabilizer G R) ∈ A}
    have hEcomp : IsCompact E := by
      rw [show E = ⋃ a ∈ A, (QuotientGroup.mk : G → G ⧸ X.finsetStabilizer G R) ⁻¹' {a} by
        ext x; simp [E]]
      refine A.finite_toSet.isCompact_biUnion fun a _ ↦ ?_
      obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective a; rw [coset_eq_smul]; exact hUcomp.smul y
    exact (R.finite_toSet.biUnion fun w _ ↦ (hEcomp.image ((X.continuous_aut_apply w).comp
      (continuous_subtype_val.comp (continuous_const.mul continuous_inv)))).finite_of_discrete)
      |>.subset fun v hv ↦ by
        obtain ⟨x, hxA, w, hwR, rfl⟩ := (X.mem_finiteOrbitTile_mk G R A g v).mp hv
        exact mem_iUnion₂.mpr ⟨w, hwR, x, hxA, rfl⟩
  · ext v; simp only [mem_finiteOrbitTileBdry, hTile_smul A h c, mem_image]
    constructor
    · rintro ⟨hvW, hvnot, _, ⟨y₀, hy₀, rfl⟩, hadj⟩
      exact ⟨h⁻¹.1 v, ⟨hWinv h⁻¹ v hvW, fun hmem ↦ hvnot ⟨h⁻¹.1 v, hmem, h.1.apply_inv_self v⟩,
        y₀, hy₀, h.1.map_adj_iff.mp (by simpa [RelIso.apply_inv_self] using hadj)⟩,
        h.1.apply_inv_self v⟩
    · rintro ⟨u, ⟨huW, hunot, y₀, hy₀, hadj⟩, rfl⟩
      exact ⟨hWinv h u huW, fun ⟨_, hu', heq⟩ ↦ hunot ((h.1.injective heq) ▸ hu'),
        h.1 y₀, ⟨y₀, hy₀, rfl⟩, h.1.map_adj_iff.mpr hadj⟩

/-- Finite-orbit Bernoulli boundary carving: on any `G`-invariant subgraph `W ⊆ V` covered by
finitely many `G`-orbits (`R : Finset V`), every closed amenable subgroup `G ≤ X.Aut` admits a
`G`-invariant site percolation with no infinite clusters and open-site probability `> 1 - δ` on `W`.
-/
theorem exists_invariantSitePercolation_on_finiteOrbits (hconn : X.Connected)
    (hlf : ∀ v : V, (X.neighborSet v).Finite) {G : Subgroup X.Aut}
    (hG : IsClosed (G : Set X.Aut)) [TauCeti.Amenable G]
    {W : Set V} (hWinv : ∀ g : G, ∀ v ∈ W, g.1 v ∈ W)
    {R : Finset V} (hRcov : ∀ v ∈ W, ∃ w ∈ R, ∃ g : G, g.1 w = v)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ P : Measure (V → Bool),
      X.IsInvariantSitePercolation G P ∧ X.HasNoInfiniteClusters P ∧
        ∀ v ∈ W, 1 - δ < P.real {ω | ω v = true} := by
  classical
  have _ : Countable V := X.countable_of_connected_of_locallyFinite hconn hlf
  by_cases hRempty : R = ∅
  · refine ⟨Measure.dirac (fun _ : V ↦ false), isInvariantSitePercolation_dirac_const G false,
      ?_, fun v hvW ↦ ?_⟩
    · rw [hasNoInfiniteClusters_iff, Measure.dirac_apply' _ X.measurableSet_siteGlobalInfEvent]
      have hnot : (fun _ : V ↦ false) ∉ X.siteGlobalInfEvent := by rintro ⟨v, hv⟩; simp at hv
      simp [hnot]
    · obtain ⟨w, hwR, _⟩ := hRcov v hvW; simp [hRempty] at hwR
  have hRne : R.Nonempty := Finset.nonempty_iff_ne_empty.mpr hRempty
  obtain ⟨hUopen, hUcomp, hTileFin, hBdrySmul⟩ := X.finiteOrbitTile_props hconn hlf hG hWinv hRne
  have _ : LocallyCompactSpace G := X.locallyCompactSpace_of_isClosed_subgroup hconn hlf hG
  have _ : SigmaCompactSpace G := X.sigmaCompactSpace_of_isClosed_subgroup hconn hlf hG
  let _ : MeasurableSpace G := borel G; have _ : BorelSpace G := ⟨rfl⟩
  let μ : Measure G := Measure.haar; let U : Subgroup G := X.finsetStabilizer G R
  let piece : V → V → Set G := fun z w' ↦ if h : ∃ t : G, t.1 w' = z then
    h.choose • (((X.pointStabilizer w').subgroupOf G : Subgroup G) : Set G) else ∅
  let K : Set G := insert (1 : G) (⋃ w ∈ R, ⋃ z ∈ (hlf w).toFinset, ⋃ w' ∈ R, piece z w')
  have hKcomp : IsCompact K := (R.finite_toSet.isCompact_biUnion fun w _ ↦
    ((hlf w).toFinset.finite_toSet.isCompact_biUnion fun z _ ↦
      R.finite_toSet.isCompact_biUnion fun w' _ ↦ by
        dsimp only [piece]; split_ifs with h
        · exact (X.isCompact_pointStabilizer_subgroupOf hconn hlf hG w').smul h.choose
        · exact isCompact_empty)).insert 1
  have hK_mem : ∀ {w z w' : V} {k : G}, w ∈ R → X.Adj z w → w' ∈ R → k.1 w' = z → k ∈ K := by
    intro w z w' k hwR hadj hw'R hk
    refine Set.mem_insert_of_mem 1 (mem_iUnion₂.mpr ⟨w, hwR, mem_iUnion₂.mpr
      ⟨z, (hlf w).mem_toFinset.mpr hadj.symm, mem_iUnion₂.mpr ⟨w', hw'R, ?_⟩⟩⟩)
    have hex : ∃ t : G, t.1 w' = z := ⟨k, hk⟩
    simp only [piece, hex, ↓reduceDIte]; refine Set.mem_smul_set_iff_inv_smul_mem.mpr ?_
    change (hex.choose⁻¹ * k).1 w' = w'
    rw [Subgroup.coe_mul, Subgroup.coe_inv, RelIso.mul_apply, hk]
    exact (hex.choose.1.symm_apply_eq).mpr hex.choose_spec.symm
  let eps : ℕ → ℝ := fun r ↦ δ / (2 : ℝ) ^ (r + 2)
  have heps_pos : ∀ r, 0 < eps r := fun r ↦ by dsimp only [eps]; positivity
  choose A B hAne hAB_cov hAB_card using fun r : ℕ ↦
    exists_rightInvariant_compact_leftFolner μ U hUopen hUcomp hKcomp (mem_insert 1 _) (heps_pos r)
  have hBdry_sub : ∀ (r : ℕ) (w : V) (_ : w ∈ R) (h : G) (c : G ⧸ U),
      h.1 w ∈ X.finiteOrbitTileBdry G W R (A r) c → c ∈ (B r).image (h • ·) := by
    intro r w hwR h c hmem; obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective c
    rcases hmem with ⟨_, hvnot, y, hy, hadj⟩
    have hnotA : ((h⁻¹ * g : G) : G ⧸ U) ∉ A r := fun hinA ↦
      hvnot ((X.mem_finiteOrbitTile_mk G R (A r) g (h.1 w)).mpr ⟨h⁻¹ * g, hinA, w, hwR, by simp⟩)
    obtain ⟨x₀, hx₀A, w', hw'R, hx₀eq⟩ := (X.mem_finiteOrbitTile_mk G R (A r) g y).mp hy
    have hadj_z : X.Adj (h⁻¹.1 y) w :=
      h.1.map_adj_iff.mp (by simpa [RelIso.apply_inv_self] using hadj)
    have hmul : h⁻¹ * g ∈ K * {x : G | (x : G ⧸ U) ∈ A r} := Set.mem_mul.mpr
      ⟨h⁻¹ * g * x₀⁻¹, hK_mem hwR hadj_z hw'R
        (by rw [mul_assoc, Subgroup.coe_mul, RelIso.mul_apply, hx₀eq]), x₀, hx₀A, by simp⟩
    refine Finset.mem_image.mpr ⟨((h⁻¹ * g : G) : G ⧸ U), hAB_cov r (h⁻¹ * g) hmul hnotA, ?_⟩
    change ((h * (h⁻¹ * g) : G) : G ⧸ U) = (g : G ⧸ U); simp
  let p : ℕ → unitInterval := fun r ↦ ⟨1 / ((A r).card : ℝ), by positivity,
    (div_le_one (by positivity)).mpr (Nat.one_le_cast.mpr (hAne r).card_pos)⟩
  let ν : Measure ((ℕ × (G ⧸ U)) → Bool) := bernoulliProdMeasure (fun i ↦ p i.1)
  let carve : ((ℕ × (G ⧸ U)) → Bool) → (V → Bool) := fun Z v ↦
    decide (v ∈ W ∧ ∀ r c, Z (r, c) = true → v ∉ X.finiteOrbitTileBdry G W R (A r) c)
  have hcarve_meas : Measurable carve := Measurable.of_eval fun v ↦ by
    by_cases hvW : v ∈ W
    · obtain ⟨w, hwR, h, rfl⟩ := hRcov v hvW
      let good : Set ((ℕ × (G ⧸ U)) → Bool) := ⋂ r : ℕ, ⋂ c ∈ (B r).image (h • ·),
        if h.1 w ∈ X.finiteOrbitTileBdry G W R (A r) c then {Z | Z (r, c) = false} else Set.univ
      have hgm : MeasurableSet good := MeasurableSet.iInter fun r ↦ Finset.measurableSet_biInter _
        fun c _ ↦ by
          split_ifs
          · exact (measurableSet_singleton false).preimage (measurable_pi_apply (r, c))
          · exact MeasurableSet.univ
      rw [show (fun Z ↦ carve Z (h.1 w)) = fun Z ↦ decide (Z ∈ good) by
        ext Z; simp only [carve, decide_eq_decide, hvW, true_and, good, mem_iInter]
        refine ⟨fun hall r c _ ↦ ?_, fun hall r c hZ hbd ↦ ?_⟩
        · split_ifs with hbd
          · cases hZ : Z (r, c)
            · exact hZ
            · exact (hall r c hZ hbd).elim
          · trivial
        · have hfalse := hall r c (hBdry_sub r w hwR h c hbd)
          simp only [hbd, ↓reduceIte, mem_ofPred_eq] at hfalse
          exact Bool.noConfusion (hZ.symm.trans hfalse)]
      refine measurable_to_countable' fun b ↦ ?_; cases b
      · rw [show (fun Z ↦ decide (Z ∈ good)) ⁻¹' {false} = goodᶜ by ext Z; simp]; exact hgm.compl
      · rw [show (fun Z ↦ decide (Z ∈ good)) ⁻¹' {true} = good by ext Z; simp]; exact hgm
    · rw [show (fun Z ↦ carve Z v) = fun _ ↦ false by ext Z; simp [carve, hvW]]
      exact measurable_const
  let P : Measure (V → Bool) := ν.map carve
  have hPinv : X.IsInvariantSitePercolation G P := ⟨inferInstance, fun g ↦ by
    let eg : (ℕ × (G ⧸ U)) ≃ (ℕ × (G ⧸ U)) :=
      { toFun := fun i ↦ (i.1, g • i.2), invFun := fun i ↦ (i.1, g⁻¹ • i.2),
        left_inv := fun ⟨_, _⟩ ↦ by simp, right_inv := fun ⟨_, _⟩ ↦ by simp }
    have hcomp : siteAct g.1 ∘ carve =
        carve ∘ MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) eg := by
      ext Z v; simp only [Function.comp_apply, siteAct_apply, carve, decide_eq_decide]
      refine and_congr
        ⟨fun hv ↦ by simpa [RelIso.apply_inv_self] using hWinv g (g⁻¹.1 v) hv, hWinv g⁻¹ v⟩
        (forall_congr' fun r ↦ ?_)
      have hpi : ∀ c : G ⧸ U,
          MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) eg Z (r, c) = Z (r, g⁻¹ • c) := fun c ↦ by
        change Equiv.piCongrLeft (fun _ ↦ Bool) eg Z (r, c) = Z (r, g⁻¹ • c)
        rw [Equiv.piCongrLeft_apply]; simp [eg]
      refine ⟨fun hall c hZ hbd ↦ hall (g⁻¹ • c) (hpi c ▸ hZ)
          (by rw [hBdrySmul (A r) g⁻¹ c]; exact ⟨v, hbd, rfl⟩),
        fun hall c hZ hbd ↦ hall (g • c) (by rw [hpi, inv_smul_smul]; exact hZ)
          (by rw [hBdrySmul (A r) g c]; exact ⟨g⁻¹.1 v, hbd, by simp⟩)⟩
    have hν_inv : ν.map (MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) eg) = ν :=
      map_piCongrLeft_bernoulliProdMeasure (fun i : ℕ × (G ⧸ U) ↦ p i.1) eg
    calc Measure.map (siteAct g.1) P
        = (ν.map (MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) eg)).map carve := by
          rw [Measure.map_map (measurable_siteAct g.1) hcarve_meas, hcomp,
            Measure.map_map hcarve_meas (MeasurableEquiv.piCongrLeft _ eg).measurable]
      _ = P := by rw [hν_inv]⟩
  have hPno : X.HasNoInfiniteClusters P := by
    rw [X.hasNoInfiniteClusters_iff_forall_siteInfClusterEvent_eq_zero]
    intro v; rw [Measure.map_apply hcarve_meas (X.measurableSet_siteInfClusterEvent v)]
    by_cases hvW : v ∈ W
    · obtain ⟨w, hwR, h, rfl⟩ := hRcov v hvW
      have htrap : ∀ (Z : (ℕ × (G ⧸ U)) → Bool) (r : ℕ) (c : G ⧸ U), Z (r, c) = true →
          h.1 w ∈ X.finiteOrbitTile G R (A r) c →
          X.siteCluster (carve Z) (h.1 w) ⊆ X.finiteOrbitTile G R (A r) c := by
        intro Z r c hZc hvTile u hu
        obtain ⟨walk, hwalk⟩ := (X.mem_siteCluster_iff_exists_walk (carve Z) (h.1 w) u).mp hu
        have hstay : ∀ {a b : V} (q : X.Walk a b), a ∈ X.finiteOrbitTile G R (A r) c →
            (∀ x ∈ q.support, carve Z x = true) → b ∈ X.finiteOrbitTile G R (A r) c := by
          intro a b q; induction q with
          | nil => exact fun ha _ ↦ ha
          | @cons a b d hadj q ih =>
            intro ha hq
            have hbp : b ∈ W ∧ ∀ r' c', Z (r', c') = true →
                b ∉ X.finiteOrbitTileBdry G W R (A r') c' := by
              simpa [carve] using hq b (by simp [Walk.support_cons])
            refine ih (by_contra fun hb ↦ hbp.2 r c hZc ⟨hbp.1, hb, a, ha, hadj⟩)
              fun x hx ↦ hq x (by simp [Walk.support_cons, hx])
        exact hstay walk hvTile hwalk
      have hle_exp : ∀ M : ℕ,
          ν.real (carve ⁻¹' X.siteInfClusterEvent (h.1 w)) ≤ (Real.exp (-1)) ^ M := fun M ↦ by
        let IM : Finset (ℕ × (G ⧸ U)) :=
          (Finset.range M).biUnion fun r ↦ ((A r).image (h • ·)).image (r, ·)
        let S : Set (ℕ × (G ⧸ U)) := (IM : Set (ℕ × (G ⧸ U)))
        let _ : Fintype S := IM.fintypeCoeSort
        have hsubM : carve ⁻¹' X.siteInfClusterEvent (h.1 w) ⊆ {Z | ∀ i ∈ IM, Z i = false} :=
          fun Z hZ i hi ↦ by
            obtain ⟨r, _, hi'⟩ := Finset.mem_biUnion.mp hi
            obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hi'
            cases hval : Z (r, c)
            · rfl
            · obtain ⟨a, haA, rfl⟩ := Finset.mem_image.mp hc
              obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective a
              exact (hZ ((hTileFin (A r) _).subset (htrap Z r _ hval
                ((X.mem_finiteOrbitTile_mk G R (A r) (h * y) (h.1 w)).mpr
                  ⟨y, haA, w, hwR, by simp [mul_assoc]⟩)))).elim
        have hff : ν.real {Z | ∀ i ∈ IM, Z i = false} = ∏ i ∈ IM, (1 - (p i.1 : ℝ)) := by
          have hpre : {Z : (ℕ × (G ⧸ U)) → Bool | ∀ i ∈ IM, Z i = false} =
              S.domRestrict ⁻¹' ({fun _ : S ↦ false} : Set (S → Bool)) := by
            ext Z; simp [S, funext_iff]
          have hms : MeasurableSet ({fun _ : S ↦ false} : Set (S → Bool)) := by
            rw [measurableSpace_pi_bool_eq_top]; trivial
          have hmd : Measurable (S.domRestrict : ((ℕ × (G ⧸ U)) → Bool) → (S → Bool)) :=
            Measurable.of_eval fun i ↦ measurable_pi_apply i.1
          rw [hpre, Measure.real_def, ← Measure.map_apply hmd hms,
            map_domRestrict_bernoulliProdMeasure, ← Measure.real_def,
            bernoulliProdMeasure_real_singleton]
          simpa [S] using Finset.prod_attach IM (fun i ↦ 1 - (p i.1 : ℝ))
        have hcard_eq : ∀ r : ℕ, ((A r).image (h • ·)).card = (A r).card := fun r ↦
          Finset.card_image_of_injective _ fun _ _ heq ↦ by simpa using congrArg (h⁻¹ • ·) heq
        have hdisj_bi : ((Finset.range M : Finset ℕ) : Set ℕ).PairwiseDisjoint
            fun r ↦ ((A r).image (h • ·)).image (r, ·) := fun r₁ _ r₂ _ hne ↦
          Finset.disjoint_left.mpr fun i h1 h2 ↦ by
            obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
            obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h2
            exact hne (congrArg Prod.fst heq).symm
        have hbase_nn : ∀ r : ℕ, 0 ≤ 1 - 1 / ((A r).card : ℝ) := fun r ↦ by
          have h1 : (1 : ℝ) ≤ ((A r).card : ℝ) := Nat.one_le_cast.mpr (hAne r).card_pos
          linarith [(div_le_one (by positivity : (0 : ℝ) < ((A r).card : ℝ))).mpr h1]
        calc ν.real (carve ⁻¹' X.siteInfClusterEvent (h.1 w))
            ≤ ν.real {Z | ∀ i ∈ IM, Z i = false} := measureReal_mono hsubM
          _ = ∏ r ∈ Finset.range M, ∏ i ∈ ((A r).image (h • ·)).image (r, ·), (1 - (p i.1 : ℝ)) :=
              hff.trans (Finset.prod_biUnion hdisj_bi)
          _ = ∏ r ∈ Finset.range M, (1 - 1 / ((A r).card : ℝ)) ^ (A r).card :=
              Finset.prod_congr rfl fun r _ ↦ by
                rw [Finset.prod_image (fun _ _ _ _ heq ↦ congrArg Prod.snd heq)]
                simp [p, hcard_eq r]
          _ ≤ ∏ _ ∈ Finset.range M, Real.exp (-1) :=
              Finset.prod_le_prod₀ (fun r _ ↦ pow_nonneg (hbase_nn r) _) fun r _ ↦ by
                have hNpos : (0 : ℝ) < ((A r).card : ℝ) := Nat.cast_pos.mpr (hAne r).card_pos
                calc (1 - 1 / ((A r).card : ℝ)) ^ (A r).card
                    ≤ (Real.exp (-(1 / ((A r).card : ℝ)))) ^ (A r).card := pow_le_pow_left₀
                      (hbase_nn r) (by linarith [Real.add_one_le_exp (-(1 / ((A r).card : ℝ)))]) _
                  _ = Real.exp (-1) := by
                      rw [← Real.exp_nat_mul]; congr 1; field_simp
          _ = (Real.exp (-1)) ^ M := by simp
      exact (ENNReal.toReal_eq_zero_iff _).mp (le_antisymm (ge_of_tendsto'
        (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le
          (by rw [Real.exp_lt_one_iff]; norm_num)) hle_exp) ENNReal.toReal_nonneg)
        |>.resolve_right (measure_ne_top _ _)
    · rw [show carve ⁻¹' X.siteInfClusterEvent v = ∅ by
        ext Z; simp only [mem_preimage, mem_siteInfClusterEvent, mem_empty_iff_false, iff_false,
          Set.not_infinite]
        have hf : carve Z v = false := by simp [carve, hvW]
        simp [X.siteCluster_of_false hf], measure_empty]
  refine ⟨P, hPinv, hPno, fun v hvW ↦ ?_⟩
  obtain ⟨w, hwR, h, rfl⟩ := hRcov v hvW
  have hmf : MeasurableSet {ω : V → Bool | ω (h.1 w) = false} :=
    (measurableSet_singleton false).preimage (measurable_pi_apply (h.1 w))
  rw [show {ω : V → Bool | ω (h.1 w) = true} = {ω : V → Bool | ω (h.1 w) = false}ᶜ by
    ext ω; cases ω (h.1 w) <;> simp, probReal_compl_eq_one_sub hmf]
  suffices hclosed_lt : P.real {ω : V → Bool | ω (h.1 w) = false} < δ by linarith
  rw [Measure.real_def, Measure.map_apply hcarve_meas hmf]
  have hsub_bad : carve ⁻¹' {ω : V → Bool | ω (h.1 w) = false} ⊆
      ⋃ r : ℕ, ⋃ c ∈ (B r).image (h • ·), {Z | Z (r, c) = true} := fun Z hZ ↦ by
    simp only [mem_preimage, mem_ofPred_eq, carve, decide_eq_false_iff_not, hvW, true_and,
      not_forall, not_not] at hZ
    obtain ⟨r, c, hZc, hbd⟩ := hZ
    exact mem_iUnion.mpr ⟨r, mem_iUnion₂.mpr ⟨c, hBdry_sub r w hwR h c hbd, hZc⟩⟩
  have htsum_bound : ν (carve ⁻¹' {ω : V → Bool | ω (h.1 w) = false}) ≤
      ENNReal.ofReal (δ / 2) := by
    have hstep : ∀ r : ℕ,
        ν (⋃ c ∈ (B r).image (h • ·), {Z | Z (r, c) = true}) ≤ ENNReal.ofReal (eps r) := fun r ↦ by
      have hNpos : (0 : ℝ) < ((A r).card : ℝ) := Nat.cast_pos.mpr (hAne r).card_pos
      calc ν (⋃ c ∈ (B r).image (h • ·), {Z | Z (r, c) = true})
          ≤ ∑ c ∈ (B r).image (h • ·), ν {Z | Z (r, c) = true} := measure_biUnion_finset_le _ _
        _ = ENNReal.ofReal ((((B r).image (h • ·)).card : ℝ) * (1 / ((A r).card : ℝ))) := by
            have h1 : ∀ c, ν {Z | Z (r, c) = true} = ENNReal.ofReal (1 / ((A r).card : ℝ)) :=
              fun c ↦ by rw [bernoulliProdMeasure_eval_true, ← ENNReal.ofReal_coe_nnreal]; congr 1
            simp [h1, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
        _ ≤ ENNReal.ofReal (eps r) := ENNReal.ofReal_le_ofReal <|
            calc (((B r).image (h • ·)).card : ℝ) * (1 / ((A r).card : ℝ))
                ≤ ((B r).card : ℝ) * (1 / ((A r).card : ℝ)) :=
                  mul_le_mul_of_nonneg_right (Nat.cast_le.mpr Finset.card_image_le) (by positivity)
              _ ≤ (eps r * ((A r).card : ℝ)) * (1 / ((A r).card : ℝ)) :=
                  mul_le_mul_of_nonneg_right (hAB_card r).le (by positivity)
              _ = eps r := by field_simp
    have hgeom : ∑' r : ℕ, ENNReal.ofReal (eps r) = ENNReal.ofReal (δ / 2) := by
      have hterm : ∀ r : ℕ, eps r = (δ / 4) * ((1 / 2 : ℝ) ^ r) := fun r ↦ by
        dsimp only [eps]; rw [pow_add, one_div, inv_pow]; ring
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun r ↦ (heps_pos r).le)
        (((summable_geometric_two).mul_left (δ / 4)).congr fun r ↦ (hterm r).symm)]
      congr 1; simp_rw [hterm, tsum_mul_left, tsum_geometric_two]; ring
    exact ((measure_mono hsub_bad).trans (measure_iUnion_le _)).trans
      ((tsum_le_tsum hstep).trans_eq hgeom)
  linarith [show (ν (carve ⁻¹' {ω : V → Bool | ω (h.1 w) = false})).toReal ≤ δ / 2 by
    simpa [ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ δ / 2)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top htsum_bound]

end FiniteOrbitCarving

end SimpleGraph
