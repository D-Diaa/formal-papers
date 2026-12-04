module

public import PaperLib.Combinatorics.EdgeColoring.ColorSubgraph
public import PaperLib.Combinatorics.StructuralDecomposition.StraightLineDrawing

import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Geometric $k$-Colored Crossing Numbers and Asymptotic Crossing Constants

Defines the monochromatic straight-line crossing count
`SimpleGraph.monochromaticStraightLineCrossings`, the geometric $k$-colored crossing number
`SimpleGraph.geometricColoredCrossingNumber` ($\overline{\overline{\mathrm{cr}}}_k(G)$), and
the geometric $k$-colored crossing constant `SimpleGraph.geometricColoredCrossingConstant`
($\overline{\overline{\mathrm{cr}}}_k$) on complete graphs, and proves order-type-preserving
perturbation into simple straight-line drawings and monotone convergence of
$\overline{\overline{\mathrm{cr}}}_k(K_n) / \binom{n}{4}$ as $n \to \infty$ under standard Lean
axioms.

## Main declarations

- `SimpleGraph.monochromaticStraightLineCrossings`,
  `SimpleGraph.monochromaticStraightLineCrossings_def`,
  `SimpleGraph.monochromaticStraightLineCrossings_bot`,
  `SimpleGraph.monochromaticStraightLineCrossings_eq_ncard`,
  `SimpleGraph.monochromaticStraightLineCrossings_comap_le`,
  `SimpleGraph.monochromaticStraightLineCrossings_completeGraph_le_choose_four`.
- `SimpleGraph.geometricColoredCrossingNumber`,
  `SimpleGraph.geometricColoredCrossingNumber_def`,
  `SimpleGraph.geometricColoredCrossingNumber_bot`,
  `SimpleGraph.IsSimpleStraightLineDrawing.geometricColoredCrossingNumber_le`,
  `SimpleGraph.IsStraightLineDrawing.exists_isSimpleStraightLineDrawing_completeGraph_eq`,
  `SimpleGraph.IsStraightLineDrawing.geometricColoredCrossingNumber_completeGraph_le`,
  `SimpleGraph.exists_isSimpleStraightLineDrawing_geometricColoredCrossingNumber_eq`,
  `SimpleGraph.pairCrossingNumber_le_geometricColoredCrossingNumber_one`,
  `SimpleGraph.geometricColoredCrossingNumber_le_one`,
  `SimpleGraph.geometricColoredCrossingNumber_antitone`,
  `SimpleGraph.geometricColoredCrossingNumber_completeGraph_le_choose_four`,
  `SimpleGraph.geometricColoredCrossingNumber_completeGraph_mono`.
- `SimpleGraph.geometricColoredCrossingConstant`,
  `SimpleGraph.geometricColoredCrossingConstant_def`,
  `SimpleGraph.tendsto_geometricColoredCrossingNumber_completeGraph`,
  `SimpleGraph.geometricColoredCrossingConstant_nonneg`,
  `SimpleGraph.geometricColoredCrossingConstant_le_one`,
  `SimpleGraph.geometricColoredCrossingConstant_antitone`.
-/

public section

namespace SimpleGraph

open Complex Function Set Filter Topology
open PaperLib.SimpleGraph (euclidToComplex)
open scoped unitInterval

section GeometricColoredCrossing

variable {V W : Type*}

private lemma mem_path_segment_image_Ioo_iff' (a b z : ℂ) :
    z ∈ _root_.Path.segment a b '' Ioo (0 : I) 1 ↔ z ∈ openSegment ℝ a b := by
  rw [openSegment_eq_image]
  refine ⟨fun ⟨t, ht, h⟩ ↦ ⟨(t : ℝ), ⟨ht.1, ht.2⟩, ?_⟩,
    fun ⟨t, ht, h⟩ ↦ ⟨⟨t, ⟨ht.1.le, ht.2.le⟩⟩, ⟨ht.1, ht.2⟩, ?_⟩⟩
  · simpa [_root_.Path.segment_apply, AffineMap.lineMap_apply_module] using h
  · simpa [_root_.Path.segment_apply, AffineMap.lineMap_apply_module] using h

private lemma euclidToComplex_mem_openSegment_iff' (a b x : EuclideanSpace ℝ (Fin 2)) :
    euclidToComplex x ∈ openSegment ℝ (euclidToComplex a) (euclidToComplex b) ↔
      x ∈ openSegment ℝ a b := by
  simp only [openSegment_eq_image, mem_image, mem_Ioo]
  refine ⟨fun ⟨t, ht, h⟩ ↦ ⟨t, ht, euclidToComplex.injective ?_⟩,
    fun ⟨t, ht, h⟩ ↦ ⟨t, ht, ?_⟩⟩
  · have hadd : ∀ u v : EuclideanSpace ℝ (Fin 2),
        euclidToComplex (u + v) = euclidToComplex u + euclidToComplex v := fun _ _ ↦ by
      apply Complex.ext <;> rfl
    have hsmul : ∀ (r : ℝ) (u : EuclideanSpace ℝ (Fin 2)),
        euclidToComplex (r • u) = r • euclidToComplex u := fun _ _ ↦ by
      apply Complex.ext <;> simp [Complex.real_smul]
    simpa [hadd, hsmul] using h
  · have hadd : ∀ u v : EuclideanSpace ℝ (Fin 2),
        euclidToComplex (u + v) = euclidToComplex u + euclidToComplex v := fun _ _ ↦ by
      apply Complex.ext <;> rfl
    have hsmul : ∀ (r : ℝ) (u : EuclideanSpace ℝ (Fin 2)),
        euclidToComplex (r • u) = r • euclidToComplex u := fun _ _ ↦ by
      apply Complex.ext <;> simp [Complex.real_smul]
    rw [← h, hadd, hsmul, hsmul]

private lemma orientationDet_three_eq' (p q r : EuclideanSpace ℝ (Fin 2)) :
    PaperLib.EuclideanSpace.orientationDet ![p, q, r] =
      (q 0 - p 0) * (r 1 - p 1) - (q 1 - p 1) * (r 0 - p 0) := by
  rw [PaperLib.EuclideanSpace.orientationDet_eq_det_sub, Matrix.det_fin_two]
  simp [Matrix.of_apply]

private lemma not_affineIndependent_fin3_of_collinear {x y z : EuclideanSpace ℝ (Fin 2)}
    (hcol : Collinear ℝ ({x, y, z} : Set (EuclideanSpace ℝ (Fin 2)))) :
    ¬ AffineIndependent ℝ ![x, y, z] := by
  intro haff
  have hxy : x ≠ y := fun h ↦
    absurd (haff.injective (a₁ := (0 : Fin 3)) (a₂ := (1 : Fin 3)) (by simp [h])) (by decide)
  rw [collinear_iff_of_mem (mem_insert x _)] at hcol
  rcases hcol with ⟨v, hv⟩
  obtain ⟨r₁, hr₁⟩ := hv y (by simp)
  obtain ⟨r₂, hr₂⟩ := hv z (by simp)
  have hr₁_ne : r₁ ≠ 0 := fun h0 ↦ hxy (by simpa [h0] using hr₁.symm)
  have h0 := affineIndependent_iff.mp haff Finset.univ ![r₁ - r₂, r₂, -r₁]
    (by simp [Fin.sum_univ_three])
    (by
      have hy : y - x = r₁ • v := by rw [hr₁, vadd_eq_add, add_sub_cancel_right]
      have hz : z - x = r₂ • v := by rw [hr₂, vadd_eq_add, add_sub_cancel_right]
      have hlin : (r₁ - r₂) • x + r₂ • y + (-r₁) • z = r₂ • (y - x) - r₁ • (z - x) := by module
      rw [Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]
      rw [hlin, hy, hz]; module)
    2 (Finset.mem_univ _)
  simp [hr₁_ne] at h0

/-- Number of monochromatic straight-line edge-pair crossings of a `k`-edge-coloring
`χ : G.EdgeLabeling (Fin k)` under a vertex placement `ν : V → EuclideanSpace ℝ (Fin 2)`,
defined as the sum over colors `c : Fin k` of `pairCrossingCount` on the `c`-monochromatic
subgraph `χ.labelGraph c`. -/
noncomputable def monochromaticStraightLineCrossings (G : SimpleGraph V)
    (ν : V → EuclideanSpace ℝ (Fin 2)) {k : ℕ} (χ : G.EdgeLabeling (Fin k)) : ℕ :=
  ∑ c : Fin k, (χ.labelGraph c).pairCrossingCount (euclidToComplex ∘ ν)
    (fun u v _ ↦ _root_.Path.segment (euclidToComplex (ν u)) (euclidToComplex (ν v)))

/-- Definitional expansion of `SimpleGraph.monochromaticStraightLineCrossings`. -/
theorem monochromaticStraightLineCrossings_def (G : SimpleGraph V)
    (ν : V → EuclideanSpace ℝ (Fin 2)) {k : ℕ} (χ : G.EdgeLabeling (Fin k)) :
    G.monochromaticStraightLineCrossings ν χ =
      ∑ c : Fin k, (χ.labelGraph c).pairCrossingCount (euclidToComplex ∘ ν)
        (fun u v _ ↦ _root_.Path.segment (euclidToComplex (ν u)) (euclidToComplex (ν v))) := by
  rfl

/-- An edgeless graph has zero monochromatic straight-line crossings. -/
@[simp]
theorem monochromaticStraightLineCrossings_bot (ν : V → EuclideanSpace ℝ (Fin 2)) {k : ℕ}
    (χ : (⊥ : SimpleGraph V).EdgeLabeling (Fin k)) :
    (⊥ : SimpleGraph V).monochromaticStraightLineCrossings ν χ = 0 := by
  rw [monochromaticStraightLineCrossings_def]
  refine Finset.sum_eq_zero fun c _ ↦ ?_
  have hbot : χ.labelGraph c = ⊥ := by
    ext u v
    simp [EdgeLabeling.labelGraph_adj]
  rw [hbot, pairCrossingCount_bot]

/-- Characterization of `SimpleGraph.monochromaticStraightLineCrossings` as the cardinality of the
set of unordered pairs of distinct edges of `G` with the same color whose open straight-line
segments intersect. -/
theorem monochromaticStraightLineCrossings_eq_ncard [Finite V] (G : SimpleGraph V)
    (ν : V → EuclideanSpace ℝ (Fin 2)) {k : ℕ} (χ : G.EdgeLabeling (Fin k)) :
    G.monochromaticStraightLineCrossings ν χ =
      {p : Sym2 (Sym2 V) | ∃ (u v u' v' : V) (h : G.Adj u v) (h' : G.Adj u' v'),
        p = s(s(u, v), s(u', v')) ∧ s(u, v) ≠ s(u', v') ∧
          χ ⟨s(u, v), h⟩ = χ ⟨s(u', v'), h'⟩ ∧
          (openSegment ℝ (ν u) (ν v) ∩ openSegment ℝ (ν u') (ν v')).Nonempty}.ncard := by
  classical
  let S : Fin k → Set (Sym2 (Sym2 V)) := fun c ↦
    {p : Sym2 (Sym2 V) | (χ.labelGraph c).EdgePairCrosses (euclidToComplex ∘ ν)
      (fun u v _ ↦ _root_.Path.segment (euclidToComplex (ν u)) (euclidToComplex (ν v))) p}
  have hdisj : Pairwise (Disjoint on S) := by
    intro c₁ c₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro p hp₁ hp₂
    rw [Set.mem_ofPred_eq, edgePairCrosses_iff] at hp₁ hp₂
    obtain ⟨u, v, u', v', h, _, rfl, -, -⟩ := hp₁
    obtain ⟨a, b, a', b', ha, hb, hp, -, -⟩ := hp₂
    rw [EdgeLabeling.labelGraph_adj] at h ha hb
    obtain ⟨h, hc1⟩ := h
    obtain ⟨ha, hc2⟩ := ha
    obtain ⟨hb, hc2'⟩ := hb
    rcases Sym2.eq_iff.mp hp with ⟨r1, _⟩ | ⟨r1, _⟩
    · have he : (⟨s(u, v), h⟩ : G.edgeSet) = ⟨s(a, b), ha⟩ := Subtype.ext r1
      exact hne (hc1.symm.trans (he ▸ hc2))
    · have he : (⟨s(u, v), h⟩ : G.edgeSet) = ⟨s(a', b'), hb⟩ := Subtype.ext r1
      exact hne (hc1.symm.trans (he ▸ hc2'))
  have hunion : (⋃ c : Fin k, S c) =
      {p : Sym2 (Sym2 V) | ∃ (u v u' v' : V) (h : G.Adj u v) (h' : G.Adj u' v'),
        p = s(s(u, v), s(u', v')) ∧ s(u, v) ≠ s(u', v') ∧
          χ ⟨s(u, v), h⟩ = χ ⟨s(u', v'), h'⟩ ∧
          (openSegment ℝ (ν u) (ν v) ∩ openSegment ℝ (ν u') (ν v')).Nonempty} := by
    ext p
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, S, edgePairCrosses_iff,
      EdgeLabeling.labelGraph_adj]
    refine ⟨?_, ?_⟩
    · rintro ⟨c, u, v, u', v', ⟨h, hc⟩, ⟨h', hc'⟩, hp, hne, z, hz₁, hz₂⟩
      rw [mem_path_segment_image_Ioo_iff', ← Homeomorph.apply_symm_apply euclidToComplex z,
        euclidToComplex_mem_openSegment_iff'] at hz₁ hz₂
      exact ⟨u, v, u', v', h, h', hp, hne, hc.trans hc'.symm,
        ⟨euclidToComplex.symm z, hz₁, hz₂⟩⟩
    · rintro ⟨u, v, u', v', h, h', hp, hne, hcol, x, hx₁, hx₂⟩
      refine ⟨χ ⟨s(u, v), h⟩, u, v, u', v', ⟨h, rfl⟩, ⟨h', hcol.symm⟩, hp, hne,
        euclidToComplex x, ?_, ?_⟩
      · rw [mem_path_segment_image_Ioo_iff', euclidToComplex_mem_openSegment_iff']; exact hx₁
      · rw [mem_path_segment_image_Ioo_iff', euclidToComplex_mem_openSegment_iff']; exact hx₂
  rw [monochromaticStraightLineCrossings, ← hunion,
    Set.ncard_iUnion_of_finite (fun c ↦ Set.toFinite _) hdisj, finsum_eq_sum_of_fintype]
  rfl

/-- Pullback of a `k`-edge-coloring along an injective graph homomorphism preserves or decreases
monochromatic straight-line crossings. -/
theorem monochromaticStraightLineCrossings_comap_le [Finite V] [Finite W] (G : SimpleGraph V)
    (ν : V → EuclideanSpace ℝ (Fin 2)) {k : ℕ} (χ : G.EdgeLabeling (Fin k))
    {f : W → V} (hf : Injective f) :
    (G.comap f).monochromaticStraightLineCrossings (ν ∘ f)
        (χ.pullback (Hom.comap f G)) ≤
      G.monochromaticStraightLineCrossings ν χ := by
  classical
  rw [monochromaticStraightLineCrossings_eq_ncard, monochromaticStraightLineCrossings_eq_ncard]
  let φ : Sym2 (Sym2 W) → Sym2 (Sym2 V) := Sym2.map (Sym2.map f)
  have hφ : Injective φ := Sym2.map.injective (Sym2.map.injective hf)
  rw [← Set.ncard_image_of_injective _ hφ]
  refine Set.ncard_le_ncard ?_ (Set.toFinite _)
  rintro _ ⟨p, ⟨u, v, u', v', h, h', rfl, hne, hcol, hint⟩, rfl⟩
  have hne' : s(f u, f v) ≠ s(f u', f v') := fun heq ↦ hne (by
    rcases Sym2.eq_iff.mp heq with ⟨r1, r2⟩ | ⟨r1, r2⟩
    · rw [hf r1, hf r2]
    · rw [hf r1, hf r2, Sym2.eq_swap])
  exact ⟨f u, f v, f u', f v', h, h', rfl, hne', hcol, hint⟩

/-- **Geometric $k$-colored crossing number**
$\overline{\overline{\mathrm{cr}}}_k(G) \in \mathbb{N}$ of a simple graph `G`, defined as the
infimum of `G.monochromaticStraightLineCrossings ν χ` over all simple straight-line drawings
`ν : V → EuclideanSpace ℝ (Fin 2)` and `k`-edge-colorings `χ : G.EdgeLabeling (Fin k)`. -/
noncomputable def geometricColoredCrossingNumber (k : ℕ) (G : SimpleGraph V) : ℕ :=
  sInf {m : ℕ | ∃ (ν : V → EuclideanSpace ℝ (Fin 2)) (χ : G.EdgeLabeling (Fin k)),
    G.IsSimpleStraightLineDrawing ν ∧ G.monochromaticStraightLineCrossings ν χ = m}

/-- Definitional expansion of `SimpleGraph.geometricColoredCrossingNumber`. -/
theorem geometricColoredCrossingNumber_def (k : ℕ) (G : SimpleGraph V) :
    G.geometricColoredCrossingNumber k =
      sInf {m : ℕ | ∃ (ν : V → EuclideanSpace ℝ (Fin 2)) (χ : G.EdgeLabeling (Fin k)),
        G.IsSimpleStraightLineDrawing ν ∧ G.monochromaticStraightLineCrossings ν χ = m} := by
  rfl

/-- `G.geometricColoredCrossingNumber k` is at most `G.monochromaticStraightLineCrossings ν χ` for
any simple straight-line drawing `ν` and `k`-edge-coloring `χ`. -/
theorem IsSimpleStraightLineDrawing.geometricColoredCrossingNumber_le {G : SimpleGraph V}
    {ν : V → EuclideanSpace ℝ (Fin 2)} (hD : G.IsSimpleStraightLineDrawing ν)
    {k : ℕ} (χ : G.EdgeLabeling (Fin k)) :
    G.geometricColoredCrossingNumber k ≤ G.monochromaticStraightLineCrossings ν χ :=
  Nat.sInf_le ⟨ν, χ, hD, rfl⟩

/-- The geometric `k`-colored crossing number of an edgeless finite graph is `0`. -/
@[simp]
theorem geometricColoredCrossingNumber_bot [Finite V] (k : ℕ) :
    (⊥ : SimpleGraph V).geometricColoredCrossingNumber k = 0 := by
  obtain ⟨ν, hD⟩ := (⊥ : SimpleGraph V).exists_isSimpleStraightLineDrawing
  let χ : (⊥ : SimpleGraph V).EdgeLabeling (Fin k) :=
    EdgeLabeling.mk (fun _ _ h ↦ h.elim) (fun _ _ h ↦ h.elim)
  exact Nat.eq_zero_of_le_zero
    ((hD.geometricColoredCrossingNumber_le χ).trans (by simp))

/-- Every finite simple graph `G` with `0 < k` admits a simple straight-line drawing and
`k`-edge-coloring attaining `G.geometricColoredCrossingNumber k`. -/
theorem exists_isSimpleStraightLineDrawing_geometricColoredCrossingNumber_eq [Finite V]
    (G : SimpleGraph V) {k : ℕ} (hk : 0 < k) :
    ∃ (ν : V → EuclideanSpace ℝ (Fin 2)) (χ : G.EdgeLabeling (Fin k)),
      G.IsSimpleStraightLineDrawing ν ∧
        G.monochromaticStraightLineCrossings ν χ = G.geometricColoredCrossingNumber k := by
  obtain ⟨ν₀, hD₀⟩ := G.exists_isSimpleStraightLineDrawing
  let χ₀ : G.EdgeLabeling (Fin k) := EdgeLabeling.mk (fun _ _ _ ↦ ⟨0, hk⟩) (fun _ _ _ ↦ rfl)
  have hne : {m : ℕ | ∃ (ν : V → EuclideanSpace ℝ (Fin 2)) (χ : G.EdgeLabeling (Fin k)),
      G.IsSimpleStraightLineDrawing ν ∧ G.monochromaticStraightLineCrossings ν χ = m}.Nonempty :=
    ⟨_, ν₀, χ₀, hD₀, rfl⟩
  exact Nat.sInf_mem hne

/-- The topological pair-crossing number is bounded above by the `1`-colored geometric crossing
number: $\mathrm{cr}_{\mathrm{pair}}(G) \le \overline{\overline{\mathrm{cr}}}_1(G)$. -/
theorem pairCrossingNumber_le_geometricColoredCrossingNumber_one [Finite V] (G : SimpleGraph V) :
    G.pairCrossingNumber ≤ G.geometricColoredCrossingNumber 1 := by
  obtain ⟨ν, χ, hD, hcount⟩ :=
    G.exists_isSimpleStraightLineDrawing_geometricColoredCrossingNumber_eq zero_lt_one
  rw [← hcount, monochromaticStraightLineCrossings_def, Fin.sum_univ_one]
  have hsub : χ.labelGraph 0 = G := by
    ext u v
    simp only [EdgeLabeling.labelGraph_adj]
    exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, Subsingleton.elim _ _⟩⟩
  rw [hsub]
  exact hD.1.isGoodDrawing.pairCrossingNumber_le

/-- Adding colors cannot increase the geometric colored crossing number: for `0 < k`,
$\overline{\overline{\mathrm{cr}}}_k(G) \le \overline{\overline{\mathrm{cr}}}_1(G)$. -/
theorem geometricColoredCrossingNumber_le_one [Finite V] (G : SimpleGraph V) {k : ℕ}
    (hk : 0 < k) :
    G.geometricColoredCrossingNumber k ≤ G.geometricColoredCrossingNumber 1 := by
  obtain ⟨ν, χ₁, hD, hcount⟩ :=
    G.exists_isSimpleStraightLineDrawing_geometricColoredCrossingNumber_eq zero_lt_one
  let χk : G.EdgeLabeling (Fin k) := EdgeLabeling.mk (fun _ _ _ ↦ ⟨0, hk⟩) (fun _ _ _ ↦ rfl)
  refine (hD.geometricColoredCrossingNumber_le χk).trans ?_
  rw [← hcount, monochromaticStraightLineCrossings_def, monochromaticStraightLineCrossings_def,
    Fin.sum_univ_one, Finset.sum_eq_single ⟨0, hk⟩]
  · have hlab : χk.labelGraph ⟨0, hk⟩ = χ₁.labelGraph 0 := by
      ext u v
      simp only [EdgeLabeling.labelGraph_adj, χk]
      exact ⟨fun ⟨h, _⟩ ↦ ⟨h, Subsingleton.elim _ _⟩, fun ⟨h, _⟩ ↦ ⟨h, rfl⟩⟩
    rw [hlab]
  · intro c _ hc
    have hemp : χk.labelGraph c = ⊥ := by
      ext u v
      simp only [EdgeLabeling.labelGraph_adj, χk, bot_adj, iff_false]
      rintro ⟨_, h⟩
      exact hc h.symm
    rw [hemp, pairCrossingCount_bot]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

/-- Antitonicity of `geometricColoredCrossingNumber` in the number of colors `k` when `0 < k₁`. -/
theorem geometricColoredCrossingNumber_antitone [Finite V] (G : SimpleGraph V)
    {k₁ k₂ : ℕ} (hk₁ : 0 < k₁) (hle : k₁ ≤ k₂) :
    G.geometricColoredCrossingNumber k₂ ≤ G.geometricColoredCrossingNumber k₁ := by
  obtain ⟨ν, χ₁, hD, hcount⟩ :=
    G.exists_isSimpleStraightLineDrawing_geometricColoredCrossingNumber_eq hk₁
  let ι : Fin k₁ ↪ Fin k₂ := Fin.castLEEmb hle
  let χ₂ : G.EdgeLabeling (Fin k₂) := χ₁.compRight ι
  refine (hD.geometricColoredCrossingNumber_le χ₂).trans ?_
  rw [← hcount, monochromaticStraightLineCrossings_def, monochromaticStraightLineCrossings_def]
  have hmap : ∑ c : Fin k₁, (χ₂.labelGraph (ι c)).pairCrossingCount (euclidToComplex ∘ ν)
        (fun u v _ ↦ _root_.Path.segment (euclidToComplex (ν u)) (euclidToComplex (ν v))) =
      ∑ c ∈ Finset.univ.map ι, (χ₂.labelGraph c).pairCrossingCount (euclidToComplex ∘ ν)
        (fun u v _ ↦ _root_.Path.segment (euclidToComplex (ν u)) (euclidToComplex (ν v))) :=
    (Finset.sum_map Finset.univ ι (fun c ↦ (χ₂.labelGraph c).pairCrossingCount
      (euclidToComplex ∘ ν)
      (fun u v _ ↦ _root_.Path.segment (euclidToComplex (ν u)) (euclidToComplex (ν v))))).symm
  have hsum : ∑ c : Fin k₂, (χ₂.labelGraph c).pairCrossingCount (euclidToComplex ∘ ν)
        (fun u v _ ↦ _root_.Path.segment (euclidToComplex (ν u)) (euclidToComplex (ν v))) =
      ∑ c ∈ Finset.univ.map ι, (χ₂.labelGraph c).pairCrossingCount (euclidToComplex ∘ ν)
        (fun u v _ ↦ _root_.Path.segment (euclidToComplex (ν u)) (euclidToComplex (ν v))) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun c₂ _ hc₂ ↦ ?_
    have hemp : χ₂.labelGraph c₂ = ⊥ := by
      ext u v
      simp only [EdgeLabeling.labelGraph_adj, bot_adj, iff_false]
      rintro ⟨_, h⟩
      exact hc₂ (Finset.mem_map.mpr ⟨_, Finset.mem_univ _, h⟩)
    rw [hemp, pairCrossingCount_bot]
  rw [hsum, ← hmap]
  refine Finset.sum_le_sum fun c _ ↦ ?_
  have hlab : χ₂.labelGraph (ι c) = χ₁.labelGraph c := by
    ext u v
    simp [EdgeLabeling.labelGraph_adj, χ₂, ι.injective.eq_iff]
  rw [hlab]

private lemma segmentsCrossProperly_of_completeGraph_inter {V : Type*}
    {ν : V → EuclideanSpace ℝ (Fin 2)} (hD : (completeGraph V).IsStraightLineDrawing ν)
    {u v u' v' : V} (huv : u ≠ v) (huu' : u ≠ u') (hvu' : v ≠ u')
    (hint : (openSegment ℝ (ν u) (ν v) ∩ openSegment ℝ (ν u') (ν v')).Nonempty) :
    SegmentsCrossProperly (ν u) (ν v) (ν u') (ν v') := by
  classical
  refine (openSegment_inter_nonempty_iff_segmentsCrossProperly _ _ _ _).mp ⟨hint, fun hcol ↦ ?_⟩
  have hgp := isStraightLineDrawing_completeGraph_iff_inGeneralPosition.mp hD
  have haff := hgp ({u, v, u'} : Finset V)
    ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_insert_le _ _) 1))
  have hcol3 : Collinear ℝ ({ν u, ν v, ν u'} : Set _) :=
    hcol.subset fun z hz ↦ by simp only [mem_insert_iff, mem_singleton_iff] at hz ⊢; tauto
  have hnot3 : ¬ AffineIndependent ℝ ![ν u, ν v, ν u'] :=
    not_affineIndependent_fin3_of_collinear hcol3
  let f : Fin 3 → ({u, v, u'} : Finset V) :=
    ![⟨u, by simp⟩, ⟨v, by simp⟩, ⟨u', by simp⟩]
  have hf : Injective f := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [f]
  have hcomp : (![ν u, ν v, ν u'] : Fin 3 → _) =
      (fun i : ({u, v, u'} : Finset V) ↦ ν i.1) ∘ f := by
    ext i; fin_cases i <;> rfl
  rw [hcomp] at hnot3
  exact hnot3 (haff.comp_embedding ⟨f, hf⟩)

private lemma not_segmentsCrossProperly_sides {a b c d : EuclideanSpace ℝ (Fin 2)}
    (h : SegmentsCrossProperly a b c d) : ¬ SegmentsCrossProperly a c b d := by
  intro h'
  have hlin : PaperLib.EuclideanSpace.orientationDet ![a, b, c] -
      PaperLib.EuclideanSpace.orientationDet ![a, b, d] +
      PaperLib.EuclideanSpace.orientationDet ![c, d, a] -
      PaperLib.EuclideanSpace.orientationDet ![c, d, b] = 0 := by
    simp only [orientationDet_three_eq']; ring
  have hA : PaperLib.EuclideanSpace.orientationDet ![a, c, b] =
      -PaperLib.EuclideanSpace.orientationDet ![a, b, c] := by
    simp only [orientationDet_three_eq']; ring
  have hC : PaperLib.EuclideanSpace.orientationDet ![a, c, d] =
      PaperLib.EuclideanSpace.orientationDet ![c, d, a] := by
    simp only [orientationDet_three_eq']; ring
  have hB : PaperLib.EuclideanSpace.orientationDet ![b, d, a] =
      PaperLib.EuclideanSpace.orientationDet ![a, b, d] := by
    simp only [orientationDet_three_eq']; ring
  have hD : PaperLib.EuclideanSpace.orientationDet ![b, d, c] =
      -PaperLib.EuclideanSpace.orientationDet ![c, d, b] := by
    simp only [orientationDet_three_eq']; ring
  have h1 := h.1; have h2 := h.2; have hp1 := h'.1; have hp2 := h'.2
  rw [hA, hC, neg_mul] at hp1
  rw [hB, hD, mul_neg] at hp2
  have hp1' : 0 < PaperLib.EuclideanSpace.orientationDet ![a, b, c] *
      PaperLib.EuclideanSpace.orientationDet ![c, d, a] := neg_lt_zero.mp hp1
  have hp2' : 0 < PaperLib.EuclideanSpace.orientationDet ![a, b, d] *
      PaperLib.EuclideanSpace.orientationDet ![c, d, b] := neg_lt_zero.mp hp2
  rcases mul_neg_iff.mp h1 with ⟨_, _⟩ | ⟨_, _⟩ <;>
    rcases mul_neg_iff.mp h2 with ⟨_, _⟩ | ⟨_, _⟩ <;>
    rcases mul_pos_iff.mp hp1' with ⟨_, _⟩ | ⟨_, _⟩ <;>
    rcases mul_pos_iff.mp hp2' with ⟨_, _⟩ | ⟨_, _⟩ <;>
    linarith

private lemma eq_partition_of_four_distinct {α : Type*} {a b c d x y z w : α}
    (hxy : x ≠ y) (hxz : x ≠ z) (hxw : x ≠ w) (hyz : y ≠ z) (hyw : y ≠ w) (hzw : z ≠ w)
    (hx : x = a ∨ x = b ∨ x = c ∨ x = d)
    (hy : y = a ∨ y = b ∨ y = c ∨ y = d)
    (hz : z = a ∨ z = b ∨ z = c ∨ z = d)
    (hw : w = a ∨ w = b ∨ w = c ∨ w = d)
    (ha : a = x ∨ a = y ∨ a = z ∨ a = w) :
    s(s(x, y), s(z, w)) = s(s(a, b), s(c, d)) ∨
      s(s(x, y), s(z, w)) = s(s(a, c), s(b, d)) ∨
      s(s(x, y), s(z, w)) = s(s(a, d), s(b, c)) := by
  have hcase : ∀ {p q r t : α},
      p ≠ q → p ≠ r → p ≠ t → q ≠ r → q ≠ t → r ≠ t →
      (q = a ∨ q = b ∨ q = c ∨ q = d) →
      (r = a ∨ r = b ∨ r = c ∨ r = d) →
      (t = a ∨ t = b ∨ t = c ∨ t = d) →
      a = p →
      s(s(p, q), s(r, t)) = s(s(a, b), s(c, d)) ∨
        s(s(p, q), s(r, t)) = s(s(a, c), s(b, d)) ∨
        s(s(p, q), s(r, t)) = s(s(a, d), s(b, c)) := by
    intro p q r t hpq hpr hpt hqr hqt hrt hq hr ht hap
    subst hap
    rcases hq with rfl | hq | hq | hq
    · exact (hpq rfl).elim
    · subst hq
      have hrt' : (r = c ∧ t = d) ∨ (r = d ∧ t = c) := by
        rcases hr with rfl | rfl | hr | hr
        · exact (hpr rfl).elim
        · exact (hqr rfl).elim
        · rcases ht with rfl | rfl | ht | ht
          · exact (hpt rfl).elim
          · exact (hqt rfl).elim
          · exact (hrt (hr.trans ht.symm)).elim
          · exact Or.inl ⟨hr, ht⟩
        · rcases ht with rfl | rfl | ht | ht
          · exact (hpt rfl).elim
          · exact (hqt rfl).elim
          · exact Or.inr ⟨hr, ht⟩
          · exact (hrt (hr.trans ht.symm)).elim
      rcases hrt' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl rfl
      · rw [Sym2.eq_swap (a := r)]; exact Or.inl rfl
    · subst hq
      have hrt' : (r = b ∧ t = d) ∨ (r = d ∧ t = b) := by
        rcases hr with rfl | hr | rfl | hr
        · exact (hpr rfl).elim
        · rcases ht with rfl | ht | rfl | ht
          · exact (hpt rfl).elim
          · exact (hrt (hr.trans ht.symm)).elim
          · exact (hqt rfl).elim
          · exact Or.inl ⟨hr, ht⟩
        · exact (hqr rfl).elim
        · rcases ht with rfl | ht | rfl | ht
          · exact (hpt rfl).elim
          · exact Or.inr ⟨hr, ht⟩
          · exact (hqt rfl).elim
          · exact (hrt (hr.trans ht.symm)).elim
      rcases hrt' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl rfl)
      · rw [Sym2.eq_swap (a := r)]; exact Or.inr (Or.inl rfl)
    · subst hq
      have hrt' : (r = b ∧ t = c) ∨ (r = c ∧ t = b) := by
        rcases hr with rfl | hr | hr | rfl
        · exact (hpr rfl).elim
        · rcases ht with rfl | ht | ht | rfl
          · exact (hpt rfl).elim
          · exact (hrt (hr.trans ht.symm)).elim
          · exact Or.inl ⟨hr, ht⟩
          · exact (hqt rfl).elim
        · rcases ht with rfl | ht | ht | rfl
          · exact (hpt rfl).elim
          · exact Or.inr ⟨hr, ht⟩
          · exact (hrt (hr.trans ht.symm)).elim
          · exact (hqt rfl).elim
        · exact (hqr rfl).elim
      rcases hrt' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr (Or.inr rfl)
      · rw [Sym2.eq_swap (a := r)]; exact Or.inr (Or.inr rfl)
  rcases ha with ha | ha | ha | ha
  · exact hcase hxy hxz hxw hyz hyw hzw hy hz hw ha
  · rw [Sym2.eq_swap (a := x)]
    exact hcase hxy.symm hyz hyw hxz hxw hzw hx hz hw ha
  · rw [Sym2.eq_swap (a := s(x, y))]
    exact hcase hzw hxz.symm hyz.symm hxw.symm hyw.symm hxy hw hx hy ha
  · rw [Sym2.eq_swap (a := s(x, y)), Sym2.eq_swap (a := z)]
    exact hcase hzw.symm hxw.symm hyw.symm hxz.symm hyz.symm hxy hz hx hy ha

/-- In any straight-line `k`-colored drawing of `K_n`, the number of monochromatic crossings is at
most $\binom{n}{4}$. -/
theorem monochromaticStraightLineCrossings_completeGraph_le_choose_four (n k : ℕ)
    {ν : Fin n → EuclideanSpace ℝ (Fin 2)}
    (hD : (completeGraph (Fin n)).IsStraightLineDrawing ν)
    (χ : (completeGraph (Fin n)).EdgeLabeling (Fin k)) :
    (completeGraph (Fin n)).monochromaticStraightLineCrossings ν χ ≤ Nat.choose n 4 := by
  classical
  rw [monochromaticStraightLineCrossings_eq_ncard]
  let crossSet := {p : Sym2 (Sym2 (Fin n)) |
    ∃ (u v u' v' : Fin n) (h : (completeGraph (Fin n)).Adj u v)
      (h' : (completeGraph (Fin n)).Adj u' v'),
      p = s(s(u, v), s(u', v')) ∧ s(u, v) ≠ s(u', v') ∧
        χ ⟨s(u, v), h⟩ = χ ⟨s(u', v'), h'⟩ ∧
        (openSegment ℝ (ν u) (ν v) ∩ openSegment ℝ (ν u') (ν v')).Nonempty}
  let vertsOf : Sym2 (Sym2 (Fin n)) → Finset (Fin n) := fun p ↦
    p.toFinset.biUnion Sym2.toFinset
  have hverts_card : ∀ p ∈ crossSet, (vertsOf p).card = 4 := by
    intro p hp
    obtain ⟨u, v, u', v', h, h', rfl, hne, _, x, hx₁, hx₂⟩ := hp
    have hcr : (completeGraph (Fin n)).EdgePairCrosses (euclidToComplex ∘ ν)
        (fun a b _ ↦ _root_.Path.segment (euclidToComplex (ν a)) (euclidToComplex (ν b)))
        s(s(u, v), s(u', v')) := by
      refine ⟨u, v, u', v', h, h', rfl, hne, euclidToComplex x, ?_, ?_⟩
      · rw [mem_path_segment_image_Ioo_iff', euclidToComplex_mem_openSegment_iff']; exact hx₁
      · rw [mem_path_segment_image_Ioo_iff', euclidToComplex_mem_openSegment_iff']; exact hx₂
    have h4 := hD.isGoodDrawing.ncard_endpoints_of_edgePairCrosses hcr
    rw [← Set.ncard_coe_finset, ← h4]
    congr 1; ext w; simp [vertsOf]
  have hinj : Set.InjOn vertsOf crossSet := by
    intro p₁ hp₁ p₂ hp₂ heq
    obtain ⟨u₁, v₁, u₁', v₁', h₁, h₁', rfl, hne₁, _, x₁, hx₁a, hx₁b⟩ := hp₁
    obtain ⟨u₂, v₂, u₂', v₂', h₂, h₂', rfl, hne₂, _, x₂, hx₂a, hx₂b⟩ := hp₂
    have hdisj1 : ∀ w, ¬ (w ∈ s(u₁, v₁) ∧ w ∈ s(u₁', v₁')) :=
      hD.isGoodDrawing.disjoint_of_edgePairCrosses ⟨u₁, v₁, u₁', v₁', h₁, h₁', rfl, hne₁,
        euclidToComplex x₁,
        (mem_path_segment_image_Ioo_iff' _ _ _).mpr
          ((euclidToComplex_mem_openSegment_iff' _ _ _).mpr hx₁a),
        (mem_path_segment_image_Ioo_iff' _ _ _).mpr
          ((euclidToComplex_mem_openSegment_iff' _ _ _).mpr hx₁b)⟩
    have hdisj2 : ∀ w, ¬ (w ∈ s(u₂, v₂) ∧ w ∈ s(u₂', v₂')) :=
      hD.isGoodDrawing.disjoint_of_edgePairCrosses ⟨u₂, v₂, u₂', v₂', h₂, h₂', rfl, hne₂,
        euclidToComplex x₂,
        (mem_path_segment_image_Ioo_iff' _ _ _).mpr
          ((euclidToComplex_mem_openSegment_iff' _ _ _).mpr hx₂a),
        (mem_path_segment_image_Ioo_iff' _ _ _).mpr
          ((euclidToComplex_mem_openSegment_iff' _ _ _).mpr hx₂b)⟩
    have hu1_u1' : u₁ ≠ u₁' :=
      fun e ↦ hdisj1 u₁ ⟨Sym2.mem_mk_left _ _, e ▸ Sym2.mem_mk_left _ _⟩
    have hv1_u1' : v₁ ≠ u₁' :=
      fun e ↦ hdisj1 v₁ ⟨Sym2.mem_mk_right _ _, e ▸ Sym2.mem_mk_left _ _⟩
    have hu2_u2' : u₂ ≠ u₂' :=
      fun e ↦ hdisj2 u₂ ⟨Sym2.mem_mk_left _ _, e ▸ Sym2.mem_mk_left _ _⟩
    have hv2_u2' : v₂ ≠ u₂' :=
      fun e ↦ hdisj2 v₂ ⟨Sym2.mem_mk_right _ _, e ▸ Sym2.mem_mk_left _ _⟩
    have hu2_v2' : u₂ ≠ v₂' :=
      fun e ↦ hdisj2 u₂ ⟨Sym2.mem_mk_left _ _, e ▸ Sym2.mem_mk_right _ _⟩
    have hv2_v2' : v₂ ≠ v₂' :=
      fun e ↦ hdisj2 v₂ ⟨Sym2.mem_mk_right _ _, e ▸ Sym2.mem_mk_right _ _⟩
    have hprop1 : SegmentsCrossProperly (ν u₁) (ν v₁) (ν u₁') (ν v₁') :=
      segmentsCrossProperly_of_completeGraph_inter hD h₁ hu1_u1' hv1_u1' ⟨x₁, hx₁a, hx₁b⟩
    have hprop2 : SegmentsCrossProperly (ν u₂) (ν v₂) (ν u₂') (ν v₂') :=
      segmentsCrossProperly_of_completeGraph_inter hD h₂ hu2_u2' hv2_u2' ⟨x₂, hx₂a, hx₂b⟩
    have hmem12 : ∀ a : Fin n, a ∈ vertsOf s(s(u₂, v₂), s(u₂', v₂')) →
        a = u₁ ∨ a = v₁ ∨ a = u₁' ∨ a = v₁' := fun a ha ↦ by
      rw [← heq] at ha
      simp only [vertsOf, Finset.mem_biUnion, Sym2.mem_toFinset, Sym2.mem_iff, exists_eq_or_imp,
        exists_eq_left] at ha
      rcases ha with (rfl | rfl) | (rfl | rfl) <;> tauto
    have hu1_in : u₁ = u₂ ∨ u₁ = v₂ ∨ u₁ = u₂' ∨ u₁ = v₂' := by
      have hw : u₁ ∈ vertsOf s(s(u₁, v₁), s(u₁', v₁')) :=
        Finset.mem_biUnion.mpr
          ⟨s(u₁, v₁), Sym2.mem_toFinset.mpr (Sym2.mem_mk_left _ _),
            Sym2.mem_toFinset.mpr (Sym2.mem_mk_left _ _)⟩
      rw [heq] at hw
      simp only [vertsOf, Finset.mem_biUnion, Sym2.mem_toFinset, Sym2.mem_iff, exists_eq_or_imp,
        exists_eq_left] at hw
      rcases hw with (rfl | rfl) | (rfl | rfl) <;> tauto
    have hmem_l : ∀ a : Fin n, a ∈ s(u₂, v₂) → a ∈ vertsOf s(s(u₂, v₂), s(u₂', v₂')) :=
      fun a ha ↦ Finset.mem_biUnion.mpr
        ⟨s(u₂, v₂), Sym2.mem_toFinset.mpr (Sym2.mem_mk_left _ _), Sym2.mem_toFinset.mpr ha⟩
    have hmem_r : ∀ a : Fin n, a ∈ s(u₂', v₂') → a ∈ vertsOf s(s(u₂, v₂), s(u₂', v₂')) :=
      fun a ha ↦ Finset.mem_biUnion.mpr
        ⟨s(u₂', v₂'), Sym2.mem_toFinset.mpr (Sym2.mem_mk_right _ _), Sym2.mem_toFinset.mpr ha⟩
    have hpart := eq_partition_of_four_distinct h₂ hu2_u2' hu2_v2' hv2_u2' hv2_v2' h₂'
      (hmem12 u₂ (hmem_l _ (Sym2.mem_mk_left _ _)))
      (hmem12 v₂ (hmem_l _ (Sym2.mem_mk_right _ _)))
      (hmem12 u₂' (hmem_r _ (Sym2.mem_mk_left _ _)))
      (hmem12 v₂' (hmem_r _ (Sym2.mem_mk_right _ _))) hu1_in
    have hcross_of_eq : ∀ {a b c d : Fin n},
        s(s(u₂, v₂), s(u₂', v₂')) = s(s(a, b), s(c, d)) →
        SegmentsCrossProperly (ν a) (ν b) (ν c) (ν d) := by
      intro a b c d heq_p
      have hpair : ∀ {p q r t : Fin n}, s(p, q) = s(r, t) →
          (p = r ∧ q = t) ∨ (p = t ∧ q = r) := Sym2.eq_iff.mp
      rcases Sym2.eq_iff.mp heq_p with ⟨hs1, hs2⟩ | ⟨hs1, hs2⟩
      · rcases hpair hs1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases hpair hs2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hprop2
        · exact hprop2.swap_right
        · exact hprop2.swap_left
        · exact hprop2.swap_left.swap_right
      · rcases hpair hs1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases hpair hs2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hprop2.symm
        · exact hprop2.symm.swap_left
        · exact hprop2.symm.swap_right
        · exact hprop2.symm.swap_left.swap_right
    rcases hpart with heq_p | heq_p | heq_p
    · exact heq_p.symm
    · exact (not_segmentsCrossProperly_sides hprop1 (hcross_of_eq heq_p)).elim
    · exact (not_segmentsCrossProperly_sides hprop1.swap_right (hcross_of_eq heq_p)).elim
  rw [← hinj.ncard_image]
  have hsub : vertsOf '' crossSet ⊆
      ((Finset.univ : Finset (Fin n)).powersetCard 4 : Set (Finset (Fin n))) := by
    rintro _ ⟨p, hp, rfl⟩
    exact Finset.mem_coe.mpr (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hverts_card p hp⟩)
  exact (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans
    (by rw [Set.ncard_coe_finset, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin])

private lemma abs_coord_le_norm (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    |x i| ≤ ‖x‖ := by
  rw [EuclideanSpace.norm_eq]
  have hsq : |x i| ^ 2 ≤ ∑ j : Fin 2, ‖x j‖ ^ 2 := by
    rw [Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs]
    fin_cases i
    · change |x 0| ^ 2 ≤ |x 0| ^ 2 + |x 1| ^ 2
      nlinarith [sq_abs (x 1)]
    · change |x 1| ^ 2 ≤ |x 0| ^ 2 + |x 1| ^ 2
      nlinarith [sq_abs (x 0)]
  simpa [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hsq

private lemma det2_sub_lt {px py qx qy rx ry px' py' qx' qy' rx' ry' M δ : ℝ}
    (hM : 2 + |px| + |py| + |qx| + |qy| + |rx| + |ry| ≤ M)
    (hδ1 : δ ≤ 1)
    (hpx : |px' - px| < δ) (hpy : |py' - py| < δ)
    (hqx : |qx' - qx| < δ) (hqy : |qy' - qy| < δ)
    (hrx : |rx' - rx| < δ) (hry : |ry' - ry| < δ) :
    |((qx' - px') * (ry' - py') - (qy' - py') * (rx' - px')) -
        ((qx - px) * (ry - py) - (qy - py) * (rx - px))| < 8 * M * δ := by
  have hM_pos : 0 < M := by
    linarith [abs_nonneg px, abs_nonneg py, abs_nonneg qx, abs_nonneg qy,
      abs_nonneg rx, abs_nonneg ry]
  let u₁ := (qx' - px') - (qx - px)
  let v₁ := ry' - py'
  let u₂ := qx - px
  let v₂ := (ry' - py') - (ry - py)
  let u₃ := (qy' - py') - (qy - py)
  let v₃ := rx' - px'
  let u₄ := qy - py
  let v₄ := (rx' - px') - (rx - px)
  have hid : ((qx' - px') * (ry' - py') - (qy' - py') * (rx' - px')) -
        ((qx - px) * (ry - py) - (qy - py) * (rx - px)) =
      (u₁ * v₁ + u₂ * v₂) + (-(u₃ * v₃) + -(u₄ * v₄)) := by
    dsimp only [u₁, v₁, u₂, v₂, u₃, v₃, u₄, v₄]; ring
  have hu1 : |u₁| < 2 * δ := by
    have : u₁ = (qx' - qx) + -(px' - px) := by dsimp only [u₁]; ring
    rw [this]; linarith [abs_add_le (qx' - qx) (-(px' - px)), abs_neg (px' - px)]
  have hv2 : |v₂| < 2 * δ := by
    have : v₂ = (ry' - ry) + -(py' - py) := by dsimp only [v₂]; ring
    rw [this]; linarith [abs_add_le (ry' - ry) (-(py' - py)), abs_neg (py' - py)]
  have hu3 : |u₃| < 2 * δ := by
    have : u₃ = (qy' - qy) + -(py' - py) := by dsimp only [u₃]; ring
    rw [this]; linarith [abs_add_le (qy' - qy) (-(py' - py)), abs_neg (py' - py)]
  have hv4 : |v₄| < 2 * δ := by
    have : v₄ = (rx' - rx) + -(px' - px) := by dsimp only [v₄]; ring
    rw [this]; linarith [abs_add_le (rx' - rx) (-(px' - px)), abs_neg (px' - px)]
  have hv1 : |v₁| ≤ M := by
    have : v₁ = v₂ + (ry + -py) := by dsimp only [v₁, v₂]; ring
    rw [this]
    linarith [abs_add_le v₂ (ry + -py), abs_add_le ry (-py), abs_neg py,
      abs_nonneg px, abs_nonneg qx, abs_nonneg qy, abs_nonneg rx]
  have hu2 : |u₂| ≤ M := by
    have : u₂ = qx + -px := by dsimp only [u₂]; ring
    rw [this]
    linarith [abs_add_le qx (-px), abs_neg px,
      abs_nonneg py, abs_nonneg qy, abs_nonneg rx, abs_nonneg ry]
  have hv3 : |v₃| ≤ M := by
    have : v₃ = v₄ + (rx + -px) := by dsimp only [v₃, v₄]; ring
    rw [this]
    linarith [abs_add_le v₄ (rx + -px), abs_add_le rx (-px), abs_neg px,
      abs_nonneg py, abs_nonneg qx, abs_nonneg qy, abs_nonneg ry]
  have hu4 : |u₄| ≤ M := by
    have : u₄ = qy + -py := by dsimp only [u₄]; ring
    rw [this]
    linarith [abs_add_le qy (-py), abs_neg py,
      abs_nonneg px, abs_nonneg qx, abs_nonneg rx, abs_nonneg ry]
  have ht1 : |u₁ * v₁| < 2 * M * δ := by rw [abs_mul]; nlinarith [abs_nonneg u₁, abs_nonneg v₁]
  have ht2 : |u₂ * v₂| < 2 * M * δ := by rw [abs_mul]; nlinarith [abs_nonneg u₂, abs_nonneg v₂]
  have ht3 : |-(u₃ * v₃)| < 2 * M * δ := by
    rw [abs_neg, abs_mul]; nlinarith [abs_nonneg u₃, abs_nonneg v₃]
  have ht4 : |-(u₄ * v₄)| < 2 * M * δ := by
    rw [abs_neg, abs_mul]; nlinarith [abs_nonneg u₄, abs_nonneg v₄]
  rw [hid]
  linarith [abs_add_le (u₁ * v₁ + u₂ * v₂) (-(u₃ * v₃) + -(u₄ * v₄)),
    abs_add_le (u₁ * v₁) (u₂ * v₂), abs_add_le (-(u₃ * v₃)) (-(u₄ * v₄))]

private lemma orientationDet_sub_lt {p q r p' q' r' : EuclideanSpace ℝ (Fin 2)}
    {δ : ℝ} (hδ1 : δ ≤ 1)
    (hp : ‖p' - p‖ < δ) (hq : ‖q' - q‖ < δ) (hr : ‖r' - r‖ < δ) :
    |PaperLib.EuclideanSpace.orientationDet ![p', q', r'] -
        PaperLib.EuclideanSpace.orientationDet ![p, q, r]| <
      16 * (2 + ‖p‖ + ‖q‖ + ‖r‖) * δ := by
  rw [orientationDet_three_eq', orientationDet_three_eq']
  have hcoord : ∀ {u v : EuclideanSpace ℝ (Fin 2)} (i : Fin 2), ‖u - v‖ < δ → |u i - v i| < δ :=
    fun {u v} i h ↦ (abs_coord_le_norm (u - v) i).trans_lt h
  have hM : 2 + |p 0| + |p 1| + |q 0| + |q 1| + |r 0| + |r 1| ≤
      2 * (2 + ‖p‖ + ‖q‖ + ‖r‖) := by
    linarith [abs_coord_le_norm p 0, abs_coord_le_norm p 1,
      abs_coord_le_norm q 0, abs_coord_le_norm q 1,
      abs_coord_le_norm r 0, abs_coord_le_norm r 1]
  have h := det2_sub_lt hM hδ1
    (hcoord 0 hp) (hcoord 1 hp) (hcoord 0 hq) (hcoord 1 hq) (hcoord 0 hr) (hcoord 1 hr)
  linarith

/-- Any straight-line drawing of a finite complete graph (a point set in affine general position)
can be perturbed into a **simple** straight-line drawing (no three edges concurrent) with identical
triple orientation signs and hence identical monochromatic crossing count under every
`k`-edge-coloring. -/
theorem IsStraightLineDrawing.exists_isSimpleStraightLineDrawing_completeGraph_eq [Finite V]
    {ν : V → EuclideanSpace ℝ (Fin 2)} (hD : (completeGraph V).IsStraightLineDrawing ν) :
    ∃ ν' : V → EuclideanSpace ℝ (Fin 2),
      (completeGraph V).IsSimpleStraightLineDrawing ν' ∧
        ∀ {k : ℕ} (χ : (completeGraph V).EdgeLabeling (Fin k)),
          (completeGraph V).monochromaticStraightLineCrossings ν' χ =
            (completeGraph V).monochromaticStraightLineCrossings ν χ := by
  classical
  cases nonempty_fintype V
  have hgp := isStraightLineDrawing_completeGraph_iff_inGeneralPosition.mp hD
  let triples : Finset (V × V × V) :=
    (Finset.univ : Finset (V × V × V)).filter fun t ↦
      t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2
  have hdet_ne : ∀ t ∈ triples,
      PaperLib.EuclideanSpace.orientationDet ![ν t.1, ν t.2.1, ν t.2.2] ≠ 0 := by
    intro t ht
    obtain ⟨_, hab, hbc, hac⟩ := Finset.mem_filter.mp ht
    rw [PaperLib.EuclideanSpace.orientationDet_ne_zero_iff_affineIndependent]
    have haff := hgp ({t.1, t.2.1, t.2.2} : Finset V)
      ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_insert_le _ _) 1))
    let f : Fin 3 → ({t.1, t.2.1, t.2.2} : Finset V) :=
      ![⟨t.1, by simp⟩, ⟨t.2.1, by simp⟩, ⟨t.2.2, by simp⟩]
    have hf : Injective f := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all [f]
    have hcomp : (![ν t.1, ν t.2.1, ν t.2.2] : Fin 3 → _) =
        (fun i : ({t.1, t.2.1, t.2.2} : Finset V) ↦ ν i.1) ∘ f := by
      ext i; fin_cases i <;> rfl
    rw [hcomp]
    exact haff.comp_embedding ⟨f, hf⟩
  let stepBound : V × V × V → ℝ := fun t ↦
    |PaperLib.EuclideanSpace.orientationDet ![ν t.1, ν t.2.1, ν t.2.2]| /
      (16 * (2 + ‖ν t.1‖ + ‖ν t.2.1‖ + ‖ν t.2.2‖))
  let S : Finset ℝ := insert 1 (triples.image stepBound)
  let δ : ℝ := S.min' (Finset.insert_nonempty _ _)
  have hδ_pos : 0 < δ := by
    refine (Finset.lt_min'_iff _ _).mpr fun r hr ↦ ?_
    rcases Finset.mem_insert.mp hr with rfl | hr
    · exact zero_lt_one
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hr
      exact div_pos (abs_pos.mpr (hdet_ne t ht)) (by positivity)
  have hδ_le_one : δ ≤ 1 := Finset.min'_le _ _ (Finset.mem_insert_self _ _)
  obtain ⟨ν', hD', hnorm⟩ :=
    (completeGraph V).exists_isSimpleStraightLineDrawing_near ν hδ_pos
  have hsign : ∀ {a b c : V}, a ≠ b → b ≠ c → a ≠ c →
      0 < PaperLib.EuclideanSpace.orientationDet ![ν a, ν b, ν c] *
        PaperLib.EuclideanSpace.orientationDet ![ν' a, ν' b, ν' c] := by
    intro a b c hab hbc hac
    have hmem : (a, b, c) ∈ triples :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab, hbc, hac⟩
    have hle : δ ≤ stepBound (a, b, c) :=
      Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(a, b, c), hmem, rfl⟩))
    have hdiff := orientationDet_sub_lt hδ_le_one (hnorm a) (hnorm b) (hnorm c)
    have hden_pos : (0 : ℝ) < 16 * (2 + ‖ν a‖ + ‖ν b‖ + ‖ν c‖) := by positivity
    have hbound : 16 * (2 + ‖ν a‖ + ‖ν b‖ + ‖ν c‖) * δ ≤
        |PaperLib.EuclideanSpace.orientationDet ![ν a, ν b, ν c]| := by
      have := mul_le_mul_of_nonneg_left hle hden_pos.le
      dsimp only [stepBound] at this
      rwa [mul_div_cancel₀ _ hden_pos.ne'] at this
    have habs_lt : |PaperLib.EuclideanSpace.orientationDet ![ν' a, ν' b, ν' c] -
        PaperLib.EuclideanSpace.orientationDet ![ν a, ν b, ν c]| <
        |PaperLib.EuclideanSpace.orientationDet ![ν a, ν b, ν c]| := hdiff.trans_le hbound
    have hne0 := hdet_ne (a, b, c) hmem
    rcases lt_or_gt_of_ne hne0 with hneg | hpos
    · rw [abs_of_neg hneg] at habs_lt
      have hneg' : PaperLib.EuclideanSpace.orientationDet ![ν' a, ν' b, ν' c] < 0 := by
        linarith [(abs_lt.mp habs_lt).2]
      exact mul_pos_of_neg_of_neg hneg hneg'
    · rw [abs_of_pos hpos] at habs_lt
      have hpos' : 0 < PaperLib.EuclideanSpace.orientationDet ![ν' a, ν' b, ν' c] := by
        linarith [(abs_lt.mp habs_lt).1]
      exact mul_pos hpos hpos'
  have hinter_iff : ∀ {u v u' v' : V} (h : (completeGraph V).Adj u v)
      (h' : (completeGraph V).Adj u' v'), s(u, v) ≠ s(u', v') →
      ((openSegment ℝ (ν' u) (ν' v) ∩ openSegment ℝ (ν' u') (ν' v')).Nonempty ↔
        (openSegment ℝ (ν u) (ν v) ∩ openSegment ℝ (ν u') (ν v')).Nonempty) := by
    intro u v u' v' h h' hne
    have hsame_sign : ∀ {x y : ℝ}, 0 < x * y → (0 < x ↔ 0 < y) ∧ (x < 0 ↔ y < 0) := by
      intro x y hxy
      rcases mul_pos_iff.mp hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · exact ⟨⟨fun _ ↦ hy, fun _ ↦ hx⟩,
          ⟨fun h0 ↦ (lt_asymm hx h0).elim, fun h0 ↦ (lt_asymm hy h0).elim⟩⟩
      · exact ⟨⟨fun h0 ↦ (lt_asymm hx h0).elim, fun h0 ↦ (lt_asymm hy h0).elim⟩,
          ⟨fun _ ↦ hy, fun _ ↦ hx⟩⟩
    have hmul_neg_congr : ∀ {x₁ y₁ x₂ y₂ : ℝ}, 0 < x₁ * y₁ → 0 < x₂ * y₂ →
        (x₁ * x₂ < 0 ↔ y₁ * y₂ < 0) := by
      intro x₁ y₁ x₂ y₂ h1 h2
      obtain ⟨hp1, hn1⟩ := hsame_sign h1
      obtain ⟨hp2, hn2⟩ := h2 |> hsame_sign
      simp only [mul_neg_iff, hp1, hn1, hp2, hn2]
    refine ⟨fun ⟨z, hz₁, hz₂⟩ ↦ ?_, fun ⟨z, hz₁, hz₂⟩ ↦ ?_⟩
    · have hdisj : ∀ w, ¬ (w ∈ s(u, v) ∧ w ∈ s(u', v')) :=
        hD'.1.isGoodDrawing.disjoint_of_edgePairCrosses ⟨u, v, u', v', h, h', rfl, hne,
          euclidToComplex z,
          (mem_path_segment_image_Ioo_iff' _ _ _).mpr
            ((euclidToComplex_mem_openSegment_iff' _ _ _).mpr hz₁),
          (mem_path_segment_image_Ioo_iff' _ _ _).mpr
            ((euclidToComplex_mem_openSegment_iff' _ _ _).mpr hz₂)⟩
      have huu' : u ≠ u' := fun e ↦ hdisj u ⟨Sym2.mem_mk_left _ _, e ▸ Sym2.mem_mk_left _ _⟩
      have hvu' : v ≠ u' := fun e ↦ hdisj v ⟨Sym2.mem_mk_right _ _, e ▸ Sym2.mem_mk_left _ _⟩
      have huv' : u ≠ v' := fun e ↦ hdisj u ⟨Sym2.mem_mk_left _ _, e ▸ Sym2.mem_mk_right _ _⟩
      have hvv' : v ≠ v' := fun e ↦ hdisj v ⟨Sym2.mem_mk_right _ _, e ▸ Sym2.mem_mk_right _ _⟩
      have hprop' := segmentsCrossProperly_of_completeGraph_inter hD'.1 h huu' hvu' ⟨z, hz₁, hz₂⟩
      have hprop : SegmentsCrossProperly (ν u) (ν v) (ν u') (ν v') :=
        ⟨(hmul_neg_congr (hsign h hvu' huu') (hsign h hvv' huv')).mpr hprop'.1,
          (hmul_neg_congr (hsign h' huv'.symm huu'.symm)
            (hsign h' hvv'.symm hvu'.symm)).mpr hprop'.2⟩
      exact ((openSegment_inter_nonempty_iff_segmentsCrossProperly _ _ _ _).mpr hprop).1
    · have hdisj : ∀ w, ¬ (w ∈ s(u, v) ∧ w ∈ s(u', v')) :=
        hD.isGoodDrawing.disjoint_of_edgePairCrosses ⟨u, v, u', v', h, h', rfl, hne,
          euclidToComplex z,
          (mem_path_segment_image_Ioo_iff' _ _ _).mpr
            ((euclidToComplex_mem_openSegment_iff' _ _ _).mpr hz₁),
          (mem_path_segment_image_Ioo_iff' _ _ _).mpr
            ((euclidToComplex_mem_openSegment_iff' _ _ _).mpr hz₂)⟩
      have huu' : u ≠ u' := fun e ↦ hdisj u ⟨Sym2.mem_mk_left _ _, e ▸ Sym2.mem_mk_left _ _⟩
      have hvu' : v ≠ u' := fun e ↦ hdisj v ⟨Sym2.mem_mk_right _ _, e ▸ Sym2.mem_mk_left _ _⟩
      have huv' : u ≠ v' := fun e ↦ hdisj u ⟨Sym2.mem_mk_left _ _, e ▸ Sym2.mem_mk_right _ _⟩
      have hvv' : v ≠ v' := fun e ↦ hdisj v ⟨Sym2.mem_mk_right _ _, e ▸ Sym2.mem_mk_right _ _⟩
      have hprop := segmentsCrossProperly_of_completeGraph_inter hD h huu' hvu' ⟨z, hz₁, hz₂⟩
      have hprop' : SegmentsCrossProperly (ν' u) (ν' v) (ν' u') (ν' v') :=
        ⟨(hmul_neg_congr (hsign h hvu' huu') (hsign h hvv' huv')).mp hprop.1,
          (hmul_neg_congr (hsign h' huv'.symm huu'.symm)
            (hsign h' hvv'.symm hvu'.symm)).mp hprop.2⟩
      exact ((openSegment_inter_nonempty_iff_segmentsCrossProperly _ _ _ _).mpr hprop').1
  refine ⟨ν', hD', fun χ ↦ ?_⟩
  rw [monochromaticStraightLineCrossings_eq_ncard, monochromaticStraightLineCrossings_eq_ncard]
  congr 1; ext p
  refine ⟨fun ⟨u, v, u', v', h, h', hp, hne, hc, hi⟩ ↦
      ⟨u, v, u', v', h, h', hp, hne, hc, (hinter_iff h h' hne).mp hi⟩,
    fun ⟨u, v, u', v', h, h', hp, hne, hc, hi⟩ ↦
      ⟨u, v, u', v', h, h', hp, hne, hc, (hinter_iff h h' hne).mpr hi⟩⟩

/-- Any straight-line drawing `ν` of a finite complete graph (even if three edges happen to concur
at an interior point) bounds `(completeGraph V).geometricColoredCrossingNumber k` from above. -/
theorem IsStraightLineDrawing.geometricColoredCrossingNumber_completeGraph_le [Finite V]
    {ν : V → EuclideanSpace ℝ (Fin 2)} (hD : (completeGraph V).IsStraightLineDrawing ν)
    {k : ℕ} (χ : (completeGraph V).EdgeLabeling (Fin k)) :
    (completeGraph V).geometricColoredCrossingNumber k ≤
      (completeGraph V).monochromaticStraightLineCrossings ν χ := by
  obtain ⟨ν', hD', heq⟩ := hD.exists_isSimpleStraightLineDrawing_completeGraph_eq
  rw [← heq χ]
  exact hD'.geometricColoredCrossingNumber_le χ

/-- The geometric `k`-colored crossing number of `K_n` is at most $\binom{n}{4}$. -/
theorem geometricColoredCrossingNumber_completeGraph_le_choose_four (n k : ℕ) :
    (completeGraph (Fin n)).geometricColoredCrossingNumber k ≤ Nat.choose n 4 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · by_cases hn : n ≤ 1
    · interval_cases n
      · obtain ⟨ν, hD⟩ := (completeGraph (Fin 0)).exists_isSimpleStraightLineDrawing
        let χ₀ : (completeGraph (Fin 0)).EdgeLabeling (Fin 0) :=
          EdgeLabeling.mk (fun u ↦ u.elim0) (fun u ↦ u.elim0)
        exact (hD.geometricColoredCrossingNumber_le χ₀).trans
          (by simp [monochromaticStraightLineCrossings])
      · obtain ⟨ν, hD⟩ := (completeGraph (Fin 1)).exists_isSimpleStraightLineDrawing
        let χ₀ : (completeGraph (Fin 1)).EdgeLabeling (Fin 0) :=
          EdgeLabeling.mk (fun u v h ↦ (Subsingleton.elim u v |> h).elim) (fun _ _ _ ↦ rfl)
        exact (hD.geometricColoredCrossingNumber_le χ₀).trans
          (by simp [monochromaticStraightLineCrossings])
    · have hempty : {m : ℕ | ∃ (ν : Fin n → EuclideanSpace ℝ (Fin 2))
          (χ : (completeGraph (Fin n)).EdgeLabeling (Fin 0)),
          (completeGraph (Fin n)).IsSimpleStraightLineDrawing ν ∧
            (completeGraph (Fin n)).monochromaticStraightLineCrossings ν χ = m} = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        rintro m ⟨_, χ, _, _⟩
        have h01 : (completeGraph (Fin n)).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ := by
          simp [Fin.ext_iff]
        exact (χ ⟨s(⟨0, by omega⟩, ⟨1, by omega⟩), h01⟩).elim0
      rw [geometricColoredCrossingNumber, hempty, Nat.sInf_empty]
      exact Nat.zero_le _
  · obtain ⟨ν, hD⟩ := (completeGraph (Fin n)).exists_isSimpleStraightLineDrawing
    let χ₀ : (completeGraph (Fin n)).EdgeLabeling (Fin k) :=
      EdgeLabeling.mk (fun _ _ _ ↦ ⟨0, hk⟩) (fun _ _ _ ↦ rfl)
    exact (hD.geometricColoredCrossingNumber_le χ₀).trans
      (monochromaticStraightLineCrossings_completeGraph_le_choose_four n k hD.1 χ₀)

/-- **Double-counting monotonicity for complete graphs**: for every $n \ge 4$ and
$k \in \mathbb{N}$, $(n + 1)\,\overline{\overline{\mathrm{cr}}}_k(K_n) \le
(n - 3)\,\overline{\overline{\mathrm{cr}}}_k(K_{n+1})$. -/
theorem geometricColoredCrossingNumber_completeGraph_mono {n : ℕ} (hn : 4 ≤ n) (k : ℕ) :
    (n + 1) * (completeGraph (Fin n)).geometricColoredCrossingNumber k ≤
      (n - 3) * (completeGraph (Fin (n + 1))).geometricColoredCrossingNumber k := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hempty : {m : ℕ | ∃ (ν : Fin n → EuclideanSpace ℝ (Fin 2))
        (χ : (completeGraph (Fin n)).EdgeLabeling (Fin 0)),
        (completeGraph (Fin n)).IsSimpleStraightLineDrawing ν ∧
          (completeGraph (Fin n)).monochromaticStraightLineCrossings ν χ = m} = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro m ⟨_, χ, _, _⟩
      have h01 : (completeGraph (Fin n)).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ := by
        simp [Fin.ext_iff]
      exact (χ ⟨s(⟨0, by omega⟩, ⟨1, by omega⟩), h01⟩).elim0
    rw [geometricColoredCrossingNumber, hempty, Nat.sInf_empty, mul_zero]
    exact Nat.zero_le _
  · let G1 := completeGraph (Fin (n + 1))
    obtain ⟨ν, χ, hD, hcount⟩ :=
      G1.exists_isSimpleStraightLineDrawing_geometricColoredCrossingNumber_eq hk
    let crossSet := (Set.toFinite {p : Sym2 (Sym2 (Fin (n + 1))) |
      ∃ (u v u' v' : Fin (n + 1)) (h : (completeGraph (Fin (n + 1))).Adj u v)
        (h' : (completeGraph (Fin (n + 1))).Adj u' v'),
        p = s(s(u, v), s(u', v')) ∧ s(u, v) ≠ s(u', v') ∧
          χ ⟨s(u, v), h⟩ = χ ⟨s(u', v'), h'⟩ ∧
          (openSegment ℝ (ν u) (ν v) ∩ openSegment ℝ (ν u') (ν v')).Nonempty}).toFinset
    let vertsOf : Sym2 (Sym2 (Fin (n + 1))) → Finset (Fin (n + 1)) := fun p ↦
      p.toFinset.biUnion Sym2.toFinset
    have hcross_card : crossSet.card =
        (completeGraph (Fin (n + 1))).geometricColoredCrossingNumber k := by
      rw [← hcount, monochromaticStraightLineCrossings_eq_ncard, ← Set.ncard_coe_finset]
      congr 1; exact Set.Finite.coe_toFinset _
    have hverts_card : ∀ p ∈ crossSet, (vertsOf p).card = 4 := by
      intro p hp
      rw [Set.Finite.mem_toFinset] at hp
      obtain ⟨u, v, u', v', h, h', rfl, hne, _, x, hx₁, hx₂⟩ := hp
      have hcr : (completeGraph (Fin (n + 1))).EdgePairCrosses (euclidToComplex ∘ ν)
          (fun a b _ ↦ _root_.Path.segment (euclidToComplex (ν a)) (euclidToComplex (ν b)))
          s(s(u, v), s(u', v')) := by
        refine ⟨u, v, u', v', h, h', rfl, hne, euclidToComplex x, ?_, ?_⟩
        · rw [mem_path_segment_image_Ioo_iff', euclidToComplex_mem_openSegment_iff']; exact hx₁
        · rw [mem_path_segment_image_Ioo_iff', euclidToComplex_mem_openSegment_iff']; exact hx₂
      have h4 := hD.1.isGoodDrawing.ncard_endpoints_of_edgePairCrosses hcr
      rw [← Set.ncard_coe_finset, ← h4]
      congr 1; ext w; simp [vertsOf]
    have hsub_le : ∀ i : Fin (n + 1),
        (completeGraph (Fin n)).geometricColoredCrossingNumber k ≤
          (crossSet.filter fun p ↦ i ∉ vertsOf p).card := by
      intro i
      let emb : Fin n ↪ Fin (n + 1) := Fin.succAboveEmb i
      have hcomap : (completeGraph (Fin (n + 1))).comap emb = completeGraph (Fin n) := by
        ext a b; simp [emb.injective.eq_iff]
      have hDi : (completeGraph (Fin n)).IsSimpleStraightLineDrawing (ν ∘ emb) := by
        rw [← hcomap]; exact hD.comap emb.injective
      let χi : (completeGraph (Fin n)).EdgeLabeling (Fin k) :=
        EdgeLabeling.mk (fun a b hab ↦ χ.get (emb a) (emb b) (emb.injective.ne hab))
          (fun a b hab ↦ by simp [EdgeLabeling.get, Sym2.eq_swap])
      refine (hDi.geometricColoredCrossingNumber_le χi).trans ?_
      rw [monochromaticStraightLineCrossings_eq_ncard, ← Set.ncard_coe_finset]
      let φ : Sym2 (Sym2 (Fin n)) → Sym2 (Sym2 (Fin (n + 1))) :=
        Sym2.map (Sym2.map emb)
      have hφ : Injective φ := Sym2.map.injective (Sym2.map.injective emb.injective)
      rw [← Set.ncard_image_of_injective _ hφ]
      refine Set.ncard_le_ncard ?_ (Finset.finite_toSet _)
      rintro _ ⟨p, ⟨u, v, u', v', h, h', rfl, hne, hcol, hint⟩, rfl⟩
      rw [Finset.mem_coe, Finset.mem_filter, Set.Finite.mem_toFinset]
      have hne' : s(emb u, emb v) ≠ s(emb u', emb v') := fun heq ↦ hne (by
        rcases Sym2.eq_iff.mp heq with ⟨r1, r2⟩ | ⟨r1, r2⟩
        · rw [emb.injective r1, emb.injective r2]
        · rw [emb.injective r1, emb.injective r2, Sym2.eq_swap])
      refine ⟨⟨emb u, emb v, emb u', emb v', emb.injective.ne h, emb.injective.ne h',
        rfl, hne', hcol, hint⟩, ?_⟩
      dsimp only [vertsOf]
      simp only [Finset.mem_biUnion, Sym2.mem_toFinset]
      rintro ⟨e, he, hi⟩
      simp only [φ, Sym2.mem_map] at he
      rcases he with ⟨e₀, _, rfl⟩
      simp only [Sym2.mem_map] at hi
      rcases hi with ⟨x, _, hix⟩
      exact Fin.succAbove_ne i x hix
    have hsum1 : (n + 1) * (completeGraph (Fin n)).geometricColoredCrossingNumber k ≤
        ∑ i : Fin (n + 1), (crossSet.filter fun p ↦ i ∉ vertsOf p).card := by
      calc (n + 1) * (completeGraph (Fin n)).geometricColoredCrossingNumber k =
            ∑ _i : Fin (n + 1), (completeGraph (Fin n)).geometricColoredCrossingNumber k := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        _ ≤ ∑ i : Fin (n + 1), (crossSet.filter fun p ↦ i ∉ vertsOf p).card :=
            Finset.sum_le_sum fun i _ ↦ hsub_le i
    have hsum2 : ∑ i : Fin (n + 1), (crossSet.filter fun p ↦ i ∉ vertsOf p).card =
        ∑ p ∈ crossSet,
          ((Finset.univ : Finset (Fin (n + 1))).filter fun i ↦ i ∉ vertsOf p).card := by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    have hsum3 : ∑ p ∈ crossSet,
        ((Finset.univ : Finset (Fin (n + 1))).filter fun i ↦ i ∉ vertsOf p).card =
        (n - 3) * crossSet.card := by
      have hterm : ∀ p ∈ crossSet,
          ((Finset.univ : Finset (Fin (n + 1))).filter fun i ↦ i ∉ vertsOf p).card = n - 3 := by
        intro p hp
        have hdiff : ((Finset.univ : Finset (Fin (n + 1))).filter fun i ↦ i ∉ vertsOf p) =
            Finset.univ \ vertsOf p := by
          ext i; simp
        rw [hdiff, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
          hverts_card p hp]
        omega
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
    rw [← hcross_card, ← hsum3, ← hsum2]
    exact hsum1

/-- **Geometric $k$-colored crossing constant**
$\overline{\overline{\mathrm{cr}}}_k \in \mathbb{R}$, defined as the supremum (and limit as
$n \to \infty$) of $\overline{\overline{\mathrm{cr}}}_k(K_n) / \binom{n}{4}$ for $n \ge 4$. -/
noncomputable def geometricColoredCrossingConstant (k : ℕ) : ℝ :=
  ⨆ n : {n : ℕ // 4 ≤ n},
    ((completeGraph (Fin n.1)).geometricColoredCrossingNumber k : ℝ) / (Nat.choose n.1 4 : ℝ)

/-- Definitional expansion of `SimpleGraph.geometricColoredCrossingConstant`. -/
theorem geometricColoredCrossingConstant_def (k : ℕ) :
    geometricColoredCrossingConstant k =
      ⨆ n : {n : ℕ // 4 ≤ n},
        ((completeGraph (Fin n.1)).geometricColoredCrossingNumber k : ℝ) /
          (Nat.choose n.1 4 : ℝ) := by
  rfl

private lemma geometricColoredCrossingRatio_bddAbove (k : ℕ) :
    BddAbove (Set.range fun n : {n : ℕ // 4 ≤ n} ↦
      ((completeGraph (Fin n.1)).geometricColoredCrossingNumber k : ℝ) /
        (Nat.choose n.1 4 : ℝ)) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨⟨n, hn⟩, rfl⟩
  have hpos : (0 : ℝ) < (Nat.choose n 4 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hn)
  rw [div_le_one hpos]
  exact_mod_cast geometricColoredCrossingNumber_completeGraph_le_choose_four n k

private lemma geometricColoredCrossingRatio_step_le {n : ℕ} (hn : 4 ≤ n) (k : ℕ) :
    ((completeGraph (Fin n)).geometricColoredCrossingNumber k : ℝ) / (Nat.choose n 4 : ℝ) ≤
      ((completeGraph (Fin (n + 1))).geometricColoredCrossingNumber k : ℝ) /
        (Nat.choose (n + 1) 4 : ℝ) := by
  have hpos_n : (0 : ℝ) < (Nat.choose n 4 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hn)
  have hpos_n1 : (0 : ℝ) < (Nat.choose (n + 1) 4 : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  rw [div_le_div_iff₀ hpos_n hpos_n1]
  have hmono : ((n + 1 : ℕ) : ℝ) *
      ((completeGraph (Fin n)).geometricColoredCrossingNumber k : ℝ) ≤
      ((n - 3 : ℕ) : ℝ) *
        ((completeGraph (Fin (n + 1))).geometricColoredCrossingNumber k : ℝ) := by
    exact_mod_cast geometricColoredCrossingNumber_completeGraph_mono hn k
  have hchoose : (n - 3) * Nat.choose (n + 1) 4 = (n + 1) * Nat.choose n 4 := by
    have h1 : Nat.choose (n + 1) 4 = Nat.choose n 3 + Nat.choose n 4 :=
      Nat.choose_succ_succ n 3
    have h2 : Nat.choose n 4 * 4 = Nat.choose n 3 * (n - 3) :=
      Nat.choose_succ_right_eq n 3
    have h3 : (n - 3) * Nat.choose n 3 = 4 * Nat.choose n 4 := by
      rw [Nat.mul_comm (n - 3), ← h2, Nat.mul_comm]
    calc (n - 3) * Nat.choose (n + 1) 4
        = (n - 3) * Nat.choose n 3 + (n - 3) * Nat.choose n 4 := by rw [h1, Nat.mul_add]
      _ = 4 * Nat.choose n 4 + (n - 3) * Nat.choose n 4 := by rw [h3]
      _ = (4 + (n - 3)) * Nat.choose n 4 := (Nat.add_mul _ _ _).symm
      _ = (n + 1) * Nat.choose n 4 := by rw [show 4 + (n - 3) = n + 1 by omega]
  have hchoose_r : ((n - 3 : ℕ) : ℝ) * (Nat.choose (n + 1) 4 : ℝ) =
      ((n + 1 : ℕ) : ℝ) * (Nat.choose n 4 : ℝ) := by
    exact_mod_cast hchoose
  have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  nlinarith

/-- **Existence of the geometric $k$-colored crossing constant**: for every $k \in \mathbb{N}$,
$\overline{\overline{\mathrm{cr}}}_k(K_n) / \binom{n}{4} \to \overline{\overline{\mathrm{cr}}}_k$
as $n \to \infty$. -/
theorem tendsto_geometricColoredCrossingNumber_completeGraph (k : ℕ) :
    Tendsto (fun n : ℕ ↦
        ((completeGraph (Fin n)).geometricColoredCrossingNumber k : ℝ) / (Nat.choose n 4 : ℝ))
      atTop (nhds (geometricColoredCrossingConstant k)) := by
  let g : {n : ℕ // 4 ≤ n} → ℝ := fun n ↦
    ((completeGraph (Fin n.1)).geometricColoredCrossingNumber k : ℝ) / (Nat.choose n.1 4 : ℝ)
  have hmono : Monotone g := by
    intro a b hab
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hab
    have hrec : ∀ m : ℕ, (4 ≤ a.1 + m) →
        ((completeGraph (Fin a.1)).geometricColoredCrossingNumber k : ℝ) / (Nat.choose a.1 4 : ℝ) ≤
          ((completeGraph (Fin (a.1 + m))).geometricColoredCrossingNumber k : ℝ) /
            (Nat.choose (a.1 + m) 4 : ℝ) := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro _
        exact (ih (by omega)).trans (geometricColoredCrossingRatio_step_le (by omega) k)
    have hres := hrec d (hd ▸ b.2)
    rcases b with ⟨b, hb⟩
    dsimp only at hd
    subst hd
    exact hres
  have htend_sub : Tendsto g atTop (nhds (⨆ n : {n : ℕ // 4 ≤ n}, g n)) :=
    tendsto_atTop_ciSup hmono (geometricColoredCrossingRatio_bddAbove k)
  rw [geometricColoredCrossingConstant_def]
  rw [tendsto_atTop'] at htend_sub ⊢
  intro U hU
  obtain ⟨⟨N₀, hN₀⟩, hsub⟩ := htend_sub U hU
  refine ⟨N₀, fun n hn ↦ hsub ⟨n, hN₀.trans hn⟩ hn⟩

/-- For every `k : ℕ`, `0 ≤ geometricColoredCrossingConstant k`. -/
theorem geometricColoredCrossingConstant_nonneg (k : ℕ) :
    0 ≤ geometricColoredCrossingConstant k := by
  have h0 : (0 : ℝ) ≤
      ((completeGraph (Fin 4)).geometricColoredCrossingNumber k : ℝ) / (Nat.choose 4 4 : ℝ) := by
    positivity
  exact h0.trans (le_ciSup (geometricColoredCrossingRatio_bddAbove k) ⟨4, le_rfl⟩)

/-- For every `k : ℕ`, `geometricColoredCrossingConstant k ≤ 1`. -/
theorem geometricColoredCrossingConstant_le_one (k : ℕ) :
    geometricColoredCrossingConstant k ≤ 1 := by
  refine ciSup_le fun ⟨n, hn⟩ ↦ ?_
  have hpos : (0 : ℝ) < (Nat.choose n 4 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hn)
  rw [div_le_one hpos]
  exact_mod_cast geometricColoredCrossingNumber_completeGraph_le_choose_four n k

/-- Increasing the number of colors cannot increase the geometric colored crossing constant:
for `0 < k₁` and `k₁ ≤ k₂`,
`geometricColoredCrossingConstant k₂ ≤ geometricColoredCrossingConstant k₁`. -/
theorem geometricColoredCrossingConstant_antitone {k₁ k₂ : ℕ} (hk₁ : 0 < k₁) (hle : k₁ ≤ k₂) :
    geometricColoredCrossingConstant k₂ ≤ geometricColoredCrossingConstant k₁ := by
  refine ciSup_le fun ⟨n, hn⟩ ↦ ?_
  have hpos : (0 : ℝ) < (Nat.choose n 4 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hn)
  have hle_n : ((completeGraph (Fin n)).geometricColoredCrossingNumber k₂ : ℝ) /
      (Nat.choose n 4 : ℝ) ≤
      ((completeGraph (Fin n)).geometricColoredCrossingNumber k₁ : ℝ) /
        (Nat.choose n 4 : ℝ) :=
    div_le_div_of_nonneg_right
      (Nat.cast_le.mpr ((completeGraph (Fin n)).geometricColoredCrossingNumber_antitone hk₁ hle))
      hpos.le
  exact hle_n.trans (le_ciSup (geometricColoredCrossingRatio_bddAbove k₁) ⟨n, hn⟩)

end GeometricColoredCrossing

end SimpleGraph
