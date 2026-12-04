module

public import PaperLib.Combinatorics.StructuralDecomposition.NearTriangulation
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Segment

/-!
# Mated-CRT Planar Graphs, SLE Cell Embeddings, and Disk Triangulation Modifications

Develops the standard Lean axioms graph-theoretic and planar-topological infrastructure for
mated-CRT random
planar maps $\mathcal{G}^\varepsilon(L, R)$ and their SLE--Liouville quantum gravity cell
embeddings in $\mathbb{C}$:

1. **Mated-CRT intervals, Brownian infimum adjacency, and multigraph multiplicity**:
   `matedCRTCellInterval`, `matedCRTBetweenInterval`, `satisfiesMatedCRTInfCondReal`,
   `satisfiesMatedCRTInfCond`, equivalence with real-time endpoints for $\varepsilon > 0$,
   positive time-rescaling invariance, multigraph multiplicity `matedCRTEdgeMultiplicity` bounded
   by $2$, and the connected simple graph `matedCRTGraph` on $\mathbb{Z}$.
2. **Planar cell embeddings and Euclidean line-segment walk translation**:
   `cellRegionVertices`, complex dilation diameter identity `diam_image_mul_complex`,
   `IsPlanarCellEmbedding`, walk-cell distance bounds, `HasCellLineSegmentPaths`, and nonzero
   complex dilation invariance (`IsPlanarCellEmbedding.scale`, `HasCellLineSegmentPaths.scale`).
3. **Three-stage disk modification pipeline and positive-dilation covariance**:
   biconnected vertex subsets (`IsBiconnectedVertexSet`), core $2$-connected block extraction
   (`diskCoreBlockVertices`), finite complementary hole filling (`complVertexComponent`,
   `filledVertexSet`, `diskFilledVertices`), parallel double-edge enclosure removal
   (`hasMatedCRTDoubleEdge`, `isEnclosedByMatedCRTDoubleEdge`, `reducedMatedCRTVertices`,
   `diskReducedVertices`, `diskReducedSubgraph`), the combinatorial near-triangulation modification
   predicate `HasDiskTriangulationModification`, and exact invariance under positive Euclidean
   dilations (`HasDiskTriangulationModification.scale_pos`).

## Main declarations

* `ProbabilityTheory.matedCRTCellInterval`, `ProbabilityTheory.matedCRTBetweenInterval`,
  `ProbabilityTheory.satisfiesMatedCRTInfCondReal`, `ProbabilityTheory.satisfiesMatedCRTInfCond`,
  `ProbabilityTheory.satisfiesMatedCRTInfCond_iff_real`,
  `ProbabilityTheory.satisfiesMatedCRTInfCond_comp_mul`,
  `ProbabilityTheory.matedCRTEdgeMultiplicity`,
  `ProbabilityTheory.matedCRTEdgeMultiplicity_le_two`, `ProbabilityTheory.matedCRTGraph`,
  `ProbabilityTheory.matedCRTGraph_adj_consecutive`, `ProbabilityTheory.matedCRTGraph_connected`,
  `ProbabilityTheory.matedCRTGraph_comp_mul`
* `ProbabilityTheory.cellRegionVertices`, `ProbabilityTheory.cellRegionVertices_scale_ball`,
  `ProbabilityTheory.diam_image_mul_complex`, `ProbabilityTheory.IsPlanarCellEmbedding`,
  `ProbabilityTheory.IsPlanarCellEmbedding.scale`, `ProbabilityTheory.HasCellLineSegmentPaths`,
  `ProbabilityTheory.HasCellLineSegmentPaths.scale`
* `ProbabilityTheory.IsBiconnectedVertexSet`, `ProbabilityTheory.diskCoreBlockVertices`,
  `ProbabilityTheory.complVertexComponent`, `ProbabilityTheory.filledVertexSet`,
  `ProbabilityTheory.diskFilledVertices`, `ProbabilityTheory.hasMatedCRTDoubleEdge`,
  `ProbabilityTheory.isEnclosedByMatedCRTDoubleEdge`, `ProbabilityTheory.reducedMatedCRTVertices`,
  `ProbabilityTheory.diskReducedVertices`, `ProbabilityTheory.diskReducedSubgraph`,
  `ProbabilityTheory.HasDiskTriangulationModification`,
  `ProbabilityTheory.diskCoreBlockVertices_scale_pos`,
  `ProbabilityTheory.diskFilledVertices_scale_pos`,
  `ProbabilityTheory.diskReducedVertices_scale_pos`,
  `ProbabilityTheory.HasDiskTriangulationModification.scale_pos`
-/

@[expose] public section

open scoped ENNReal Topology

namespace ProbabilityTheory

/-! ### 1. Mated-CRT Intervals, Infimum Adjacency, and Underlying Simple Graph -/

section MatedCRTGraph

/-- Time strip $[(k - 1)\varepsilon, k\varepsilon]$ associated with vertex $k \in \mathbb{Z}$ at
mesh size $\varepsilon \in \mathbb{R}$. -/
def matedCRTCellInterval (ε : ℝ) (k : ℤ) : Set ℝ :=
  Set.Icc (((k : ℝ) - 1) * ε) ((k : ℝ) * ε)

/-- Definitional unfolding of `matedCRTCellInterval`. -/
theorem matedCRTCellInterval_def (ε : ℝ) (k : ℤ) :
    matedCRTCellInterval ε k = Set.Icc (((k : ℝ) - 1) * ε) ((k : ℝ) * ε) := rfl

@[simp, grind =]
theorem mem_matedCRTCellInterval {ε : ℝ} {k : ℤ} {t : ℝ} :
    t ∈ matedCRTCellInterval ε k ↔ ((k : ℝ) - 1) * ε ≤ t ∧ t ≤ (k : ℝ) * ε := Iff.rfl

/-- Intermediate time interval $[k_1\varepsilon, (k_2 - 1)\varepsilon]$ between strips $k_1$ and
$k_2$ at mesh size $\varepsilon \in \mathbb{R}$. -/
def matedCRTBetweenInterval (ε : ℝ) (k₁ k₂ : ℤ) : Set ℝ :=
  Set.Icc ((k₁ : ℝ) * ε) (((k₂ : ℝ) - 1) * ε)

/-- Definitional unfolding of `matedCRTBetweenInterval`. -/
theorem matedCRTBetweenInterval_def (ε : ℝ) (k₁ k₂ : ℤ) :
    matedCRTBetweenInterval ε k₁ k₂ = Set.Icc ((k₁ : ℝ) * ε) (((k₂ : ℝ) - 1) * ε) := rfl

@[simp, grind =]
theorem mem_matedCRTBetweenInterval {ε : ℝ} {k₁ k₂ : ℤ} {t : ℝ} :
    t ∈ matedCRTBetweenInterval ε k₁ k₂ ↔ (k₁ : ℝ) * ε ≤ t ∧ t ≤ ((k₂ : ℝ) - 1) * ε := Iff.rfl

/-- For $\varepsilon \ge 0$, every cell interval `matedCRTCellInterval ε k` is nonempty. -/
theorem matedCRTCellInterval_nonempty {ε : ℝ} (hε : 0 ≤ ε) (k : ℤ) :
    (matedCRTCellInterval ε k).Nonempty := by
  rw [matedCRTCellInterval, Set.nonempty_Icc]
  nlinarith

/-- For $\varepsilon \ge 0$ and $k_1 + 1 \le k_2$, `matedCRTBetweenInterval ε k₁ k₂` is nonempty. -/
theorem matedCRTBetweenInterval_nonempty {ε : ℝ} (hε : 0 ≤ ε) {k₁ k₂ : ℤ} (hk : k₁ + 1 ≤ k₂) :
    (matedCRTBetweenInterval ε k₁ k₂).Nonempty := by
  rw [matedCRTBetweenInterval, Set.nonempty_Icc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Int.le_sub_one_of_lt hk) hε

@[simp]
theorem matedCRTCellInterval_zero (k : ℤ) : matedCRTCellInterval 0 k = {0} := by
  simp [matedCRTCellInterval]

@[simp]
theorem matedCRTBetweenInterval_zero (k₁ k₂ : ℤ) : matedCRTBetweenInterval 0 k₁ k₂ = {0} := by
  simp [matedCRTBetweenInterval]

private lemma image_mul_Icc {c : ℝ} (hc : 0 < c) (a b : ℝ) :
    (fun t ↦ c * t) '' Set.Icc a b = Set.Icc (c * a) (c * b) := by
  ext y
  simp only [Set.mem_image, Set.mem_Icc]
  constructor
  · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
    exact ⟨mul_le_mul_of_nonneg_left ht1 hc.le, mul_le_mul_of_nonneg_left ht2 hc.le⟩
  · rintro ⟨hy1, hy2⟩
    exact ⟨y / c, ⟨(le_div_iff₀' hc).mpr hy1, (div_le_iff₀' hc).mpr hy2⟩,
      mul_div_cancel₀ y hc.ne'⟩

/-- Positive dilation of `matedCRTCellInterval` by $c > 0$. -/
theorem image_mul_matedCRTCellInterval {c : ℝ} (hc : 0 < c) (ε : ℝ) (k : ℤ) :
    (fun t ↦ c * t) '' matedCRTCellInterval ε k = matedCRTCellInterval (c * ε) k := by
  rw [matedCRTCellInterval, matedCRTCellInterval, image_mul_Icc hc]
  congr 1 <;> ring

/-- Positive dilation of `matedCRTBetweenInterval` by $c > 0$. -/
theorem image_mul_matedCRTBetweenInterval {c : ℝ} (hc : 0 < c) (ε : ℝ) (k₁ k₂ : ℤ) :
    (fun t ↦ c * t) '' matedCRTBetweenInterval ε k₁ k₂ =
      matedCRTBetweenInterval (c * ε) k₁ k₂ := by
  rw [matedCRTBetweenInterval, matedCRTBetweenInterval, image_mul_Icc hc]
  congr 1 <;> ring

/-- Real-indexed mated-CRT infimum adjacency condition at endpoints $x_1, x_2 \in \mathbb{R}$ and
scale $\varepsilon$: $x_1 + \varepsilon < x_2$ and
$\max(\inf_{[x_1 - \varepsilon, x_1]} f, \inf_{[x_2 - \varepsilon, x_2]} f) \le
\inf_{[x_1, x_2 - \varepsilon]} f$. -/
def satisfiesMatedCRTInfCondReal (f : ℝ → ℝ) (ε x₁ x₂ : ℝ) : Prop :=
  x₁ + ε < x₂ ∧
    max (sInf (f '' Set.Icc (x₁ - ε) x₁)) (sInf (f '' Set.Icc (x₂ - ε) x₂)) ≤
      sInf (f '' Set.Icc x₁ (x₂ - ε))

@[simp, grind =]
theorem satisfiesMatedCRTInfCondReal_iff {f : ℝ → ℝ} {ε x₁ x₂ : ℝ} :
    satisfiesMatedCRTInfCondReal f ε x₁ x₂ ↔
      x₁ + ε < x₂ ∧
        max (sInf (f '' Set.Icc (x₁ - ε) x₁)) (sInf (f '' Set.Icc (x₂ - ε) x₂)) ≤
          sInf (f '' Set.Icc x₁ (x₂ - ε)) := Iff.rfl

/-- Integer-indexed mated-CRT infimum adjacency condition on $k_1, k_2 \in \mathbb{Z}$ at mesh
$\varepsilon$: $k_1 + 1 < k_2$ and
$\max(\inf_{I^\varepsilon_{k_1}} f, \inf_{I^\varepsilon_{k_2}} f) \le
\inf_{J^\varepsilon_{k_1, k_2}} f$. -/
def satisfiesMatedCRTInfCond (f : ℝ → ℝ) (ε : ℝ) (k₁ k₂ : ℤ) : Prop :=
  k₁ + 1 < k₂ ∧
    max (sInf (f '' matedCRTCellInterval ε k₁)) (sInf (f '' matedCRTCellInterval ε k₂)) ≤
      sInf (f '' matedCRTBetweenInterval ε k₁ k₂)

@[simp, grind =]
theorem satisfiesMatedCRTInfCond_iff {f : ℝ → ℝ} {ε : ℝ} {k₁ k₂ : ℤ} :
    satisfiesMatedCRTInfCond f ε k₁ k₂ ↔
      k₁ + 1 < k₂ ∧
        max (sInf (f '' matedCRTCellInterval ε k₁)) (sInf (f '' matedCRTCellInterval ε k₂)) ≤
          sInf (f '' matedCRTBetweenInterval ε k₁ k₂) := Iff.rfl

/-- For $\varepsilon > 0$, `satisfiesMatedCRTInfCond f ε k₁ k₂` is equivalent to
`satisfiesMatedCRTInfCondReal f ε (k₁ * ε) (k₂ * ε)`. -/
theorem satisfiesMatedCRTInfCond_iff_real {ε : ℝ} (hε : 0 < ε) (f : ℝ → ℝ) (k₁ k₂ : ℤ) :
    satisfiesMatedCRTInfCond f ε k₁ k₂ ↔
      satisfiesMatedCRTInfCondReal f ε ((k₁ : ℝ) * ε) ((k₂ : ℝ) * ε) := by
  simp only [satisfiesMatedCRTInfCond, satisfiesMatedCRTInfCondReal, matedCRTCellInterval,
    matedCRTBetweenInterval, sub_mul, one_mul]
  refine and_congr_left fun _ ↦ ⟨fun hk ↦ ?_, fun hx ↦ ?_⟩
  · have hk' : (k₁ : ℝ) + 1 < (k₂ : ℝ) := by exact_mod_cast hk
    nlinarith
  · have hk' : (k₁ : ℝ) + 1 < (k₂ : ℝ) :=
      lt_of_mul_lt_mul_right (by linarith : ((k₁ : ℝ) + 1) * ε < (k₂ : ℝ) * ε) hε.le
    exact_mod_cast hk'

private lemma not_satisfiesMatedCRTInfCond_succ (f : ℝ → ℝ) (ε : ℝ) (k : ℤ) :
    ¬ satisfiesMatedCRTInfCond f ε k (k + 1) :=
  fun h ↦ by linarith [h.1]

/-- Time-rescaling invariance of `satisfiesMatedCRTInfCond` under $t \mapsto c t$ ($c > 0$). -/
theorem satisfiesMatedCRTInfCond_comp_mul {c : ℝ} (hc : 0 < c) (f : ℝ → ℝ) (ε : ℝ) (k₁ k₂ : ℤ) :
    satisfiesMatedCRTInfCond (fun t ↦ f (c * t)) ε k₁ k₂ ↔
      satisfiesMatedCRTInfCond f (c * ε) k₁ k₂ := by
  have hcomp : (fun t ↦ f (c * t)) = f ∘ fun t ↦ c * t := rfl
  simp only [satisfiesMatedCRTInfCond, hcomp, Set.image_comp,
    image_mul_matedCRTCellInterval hc, image_mul_matedCRTBetweenInterval hc]

/-- Multigraph edge multiplicity between $k_1, k_2 \in \mathbb{Z}$ in the mated-CRT map: $1$
consecutive edge when $|k_1 - k_2| = 1$, plus at most $1$ edge from $L$ and at most $1$ edge from
$R$. -/
noncomputable def matedCRTEdgeMultiplicity (L R : ℝ → ℝ) (ε : ℝ) (k₁ k₂ : ℤ) : ℕ := by
  classical
  exact (if |k₁ - k₂| = 1 then 1 else 0) +
    (if satisfiesMatedCRTInfCond L ε (min k₁ k₂) (max k₁ k₂) then 1 else 0) +
    (if satisfiesMatedCRTInfCond R ε (min k₁ k₂) (max k₁ k₂) then 1 else 0)

/-- Symmetry of `matedCRTEdgeMultiplicity`. -/
theorem matedCRTEdgeMultiplicity_symm (L R : ℝ → ℝ) (ε : ℝ) (k₁ k₂ : ℤ) :
    matedCRTEdgeMultiplicity L R ε k₁ k₂ = matedCRTEdgeMultiplicity L R ε k₂ k₁ := by
  classical
  simp only [matedCRTEdgeMultiplicity, abs_sub_comm k₁ k₂, min_comm k₁ k₂, max_comm k₁ k₂]

@[simp, grind =]
theorem matedCRTEdgeMultiplicity_self (L R : ℝ → ℝ) (ε : ℝ) (k : ℤ) :
    matedCRTEdgeMultiplicity L R ε k k = 0 := by
  classical
  simp [matedCRTEdgeMultiplicity]

/-- Every vertex pair in the mated-CRT multigraph has edge multiplicity at most $2$. -/
theorem matedCRTEdgeMultiplicity_le_two (L R : ℝ → ℝ) (ε : ℝ) (k₁ k₂ : ℤ) :
    matedCRTEdgeMultiplicity L R ε k₁ k₂ ≤ 2 := by
  classical
  dsimp [matedCRTEdgeMultiplicity]
  by_cases h1 : |k₁ - k₂| = 1
  · have hmax : max k₁ k₂ = min k₁ k₂ + 1 := by
      rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp h1 with h | h <;> omega
    have hL := hmax ▸ not_satisfiesMatedCRTInfCond_succ L ε (min k₁ k₂)
    have hR := hmax ▸ not_satisfiesMatedCRTInfCond_succ R ε (min k₁ k₂)
    split_ifs
    omega
  · split_ifs <;> omega

@[simp, grind =]
theorem matedCRTEdgeMultiplicity_succ (L R : ℝ → ℝ) (ε : ℝ) (k : ℤ) :
    matedCRTEdgeMultiplicity L R ε k (k + 1) = 1 := by
  classical
  have habs : |k - (k + 1)| = 1 := by rw [show k - (k + 1) = -1 by ring]; rfl
  have hL := not_satisfiesMatedCRTInfCond_succ L ε k
  have hR := not_satisfiesMatedCRTInfCond_succ R ε k
  dsimp [matedCRTEdgeMultiplicity]
  rw [show min k (k + 1) = k by omega, show max k (k + 1) = k + 1 by omega]
  split_ifs
  rfl

/-- Simple graph underlying the mated-CRT map $\mathcal{G}^\varepsilon(L, R)$ on $\mathbb{Z}$, in
which $k_1$ and $k_2$ are adjacent iff $|k_1 - k_2| = 1$ or the mated-CRT infimum condition holds
for $L$ or $R$. -/
def matedCRTGraph (L R : ℝ → ℝ) (ε : ℝ) : SimpleGraph ℤ where
  Adj k₁ k₂ :=
    |k₁ - k₂| = 1 ∨
      satisfiesMatedCRTInfCond L ε (min k₁ k₂) (max k₁ k₂) ∨
      satisfiesMatedCRTInfCond R ε (min k₁ k₂) (max k₁ k₂)
  symm := ⟨fun _ _ h ↦ by rwa [abs_sub_comm, min_comm, max_comm]⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with h1 | hL | hR
    · rw [sub_self, abs_zero] at h1; exact absurd h1 (by decide)
    · exact absurd hL.1 (by omega)
    · exact absurd hR.1 (by omega)⟩

@[simp, grind =]
theorem matedCRTGraph_adj {L R : ℝ → ℝ} {ε : ℝ} {k₁ k₂ : ℤ} :
    (matedCRTGraph L R ε).Adj k₁ k₂ ↔
      |k₁ - k₂| = 1 ∨
        satisfiesMatedCRTInfCond L ε (min k₁ k₂) (max k₁ k₂) ∨
        satisfiesMatedCRTInfCond R ε (min k₁ k₂) (max k₁ k₂) := Iff.rfl

/-- Adjacency in `matedCRTGraph` is equivalent to positive multigraph edge multiplicity. -/
theorem matedCRTGraph_adj_iff_multiplicity_pos {L R : ℝ → ℝ} {ε : ℝ} {k₁ k₂ : ℤ} :
    (matedCRTGraph L R ε).Adj k₁ k₂ ↔ 0 < matedCRTEdgeMultiplicity L R ε k₁ k₂ := by
  classical
  rw [matedCRTGraph_adj, matedCRTEdgeMultiplicity]
  split_ifs <;> simp_all

/-- Consecutive integers $k$ and $k + 1$ are always adjacent in `matedCRTGraph L R ε`. -/
theorem matedCRTGraph_adj_consecutive (L R : ℝ → ℝ) (ε : ℝ) (k : ℤ) :
    (matedCRTGraph L R ε).Adj k (k + 1) :=
  Or.inl (by rw [show k - (k + 1) = -1 by ring]; rfl)

private lemma matedCRTGraph_reachable_zero (L R : ℝ → ℝ) (ε : ℝ) (k : ℤ) :
    (matedCRTGraph L R ε).Reachable 0 k := by
  induction k using Int.induction_on with
  | zero => exact SimpleGraph.Reachable.refl 0
  | succ m hm => exact hm.trans (matedCRTGraph_adj_consecutive L R ε m).reachable
  | pred m hm =>
    have hadj : (matedCRTGraph L R ε).Adj (-↑m) (-↑m - 1) := by
      have h := (matedCRTGraph_adj_consecutive L R ε (-↑m - 1)).symm
      rwa [sub_add_cancel] at h
    exact hm.trans hadj.reachable

/-- The mated-CRT graph `matedCRTGraph L R ε` is connected for all $L, R \colon \mathbb{R} \to
\mathbb{R}$ and $\varepsilon \in \mathbb{R}$. -/
theorem matedCRTGraph_connected (L R : ℝ → ℝ) (ε : ℝ) : (matedCRTGraph L R ε).Connected where
  preconnected u v :=
    (matedCRTGraph_reachable_zero L R ε u).symm.trans (matedCRTGraph_reachable_zero L R ε v)

/-- Time-rescaling invariance of `matedCRTGraph` under $t \mapsto c t$ ($c > 0$). -/
theorem matedCRTGraph_comp_mul {c : ℝ} (hc : 0 < c) (L R : ℝ → ℝ) (ε : ℝ) :
    matedCRTGraph (fun t ↦ L (c * t)) (fun t ↦ R (c * t)) ε = matedCRTGraph L R (c * ε) := by
  ext k₁ k₂
  simp only [matedCRTGraph_adj, satisfiesMatedCRTInfCond_comp_mul hc]

end MatedCRTGraph

/-! ### 2. Planar Cell Embeddings and Euclidean Line-Segment Path Translation -/

section PlanarCellEmbedding

variable {V : Type*}

/-- Vertex set $\mathcal{V}_H(D) = \{v \in V : H_v \cap D \ne \emptyset\}$ of cells intersecting a
region $D \subseteq \mathbb{C}$. -/
def cellRegionVertices (H : V → Set ℂ) (D : Set ℂ) : Set V :=
  {v : V | (H v ∩ D).Nonempty}

/-- Definitional unfolding of `cellRegionVertices`. -/
theorem cellRegionVertices_def (H : V → Set ℂ) (D : Set ℂ) :
    cellRegionVertices H D = {v : V | (H v ∩ D).Nonempty} := rfl

@[simp, grind =]
theorem mem_cellRegionVertices {H : V → Set ℂ} {D : Set ℂ} {v : V} :
    v ∈ cellRegionVertices H D ↔ (H v ∩ D).Nonempty := Iff.rfl

theorem mem_cellRegionVertices_iff_exists {H : V → Set ℂ} {D : Set ℂ} {v : V} :
    v ∈ cellRegionVertices H D ↔ ∃ z ∈ H v, z ∈ D := by
  simp [cellRegionVertices, Set.Nonempty]

theorem cellRegionVertices_mono {H : V → Set ℂ} {D₁ D₂ : Set ℂ} (h : D₁ ⊆ D₂) :
    cellRegionVertices H D₁ ⊆ cellRegionVertices H D₂ :=
  fun _ hv ↦ hv.mono (Set.inter_subset_inter_right (H _) h)

@[simp]
theorem cellRegionVertices_empty (H : V → Set ℂ) : cellRegionVertices H ∅ = ∅ := by
  ext v; simp

@[simp]
theorem cellRegionVertices_union (H : V → Set ℂ) (D₁ D₂ : Set ℂ) :
    cellRegionVertices H (D₁ ∪ D₂) = cellRegionVertices H D₁ ∪ cellRegionVertices H D₂ := by
  ext v; simp [cellRegionVertices, Set.inter_union_distrib_left, Set.union_nonempty]

theorem mem_cellRegionVertices_of_subset {H : V → Set ℂ} {D : Set ℂ} {v : V}
    (hne : (H v).Nonempty) (hsub : H v ⊆ D) : v ∈ cellRegionVertices H D := by
  rwa [mem_cellRegionVertices, Set.inter_eq_self_of_subset_left hsub]

/-- Positive Euclidean dilation of both cells and open disks centered at `0` leaves
`cellRegionVertices` invariant. -/
theorem cellRegionVertices_scale_ball (H : V → Set ℂ) {s : ℝ} (hs : 0 < s) (r : ℝ) :
    cellRegionVertices (fun v ↦ ((s : ℂ) * ·) '' H v) (Metric.ball (0 : ℂ) (s * r)) =
      cellRegionVertices H (Metric.ball (0 : ℂ) r) := by
  ext v
  simp only [mem_cellRegionVertices_iff_exists, Set.mem_image, Metric.mem_ball, dist_zero_right]
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, hlt⟩
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le, mul_lt_mul_iff_right₀ hs] at hlt
    exact ⟨z, hz, hlt⟩
  · rintro ⟨z, hz, hlt⟩
    refine ⟨(s : ℂ) * z, ⟨z, hz, rfl⟩, ?_⟩
    rwa [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le, mul_lt_mul_iff_right₀ hs]

/-- Scaling any subset $S \subseteq \mathbb{C}$ by $c \in \mathbb{C}$ scales its Euclidean diameter
by $\|c\|$. -/
theorem diam_image_mul_complex (c : ℂ) (S : Set ℂ) :
    Metric.diam ((c * ·) '' S) = ‖c‖ * Metric.diam S := by
  have hed : Metric.ediam ((c * ·) '' S) = ENNReal.ofReal ‖c‖ * Metric.ediam S := by
    simp only [Metric.ediam, iSup_image]
    have hpt (x y : ℂ) : edist (c * x) (c * y) = ENNReal.ofReal ‖c‖ * edist x y := by
      rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul,
        ENNReal.ofReal_mul (norm_nonneg c)]
    simp_rw [hpt, ← ENNReal.mul_iSup]
  rw [Metric.diam, Metric.diam, hed, ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg c)]

/-- An a priori planar cell embedding of a simple graph $G$ on $V$ assigns to each vertex $v \in V$
a compact connected cell $H_v \subseteq \mathbb{C}$ with pairwise disjoint interiors covering
$\mathbb{C}$, nonempty shared frontier across edges of $G$, and local finiteness on bounded subsets
of $\mathbb{C}$. -/
structure IsPlanarCellEmbedding (G : SimpleGraph V) (H : V → Set ℂ) : Prop where
  /-- Every cell $H_v$ is compact. -/
  isCompact_cell : ∀ v, IsCompact (H v)
  /-- Every cell $H_v$ is connected (and hence nonempty). -/
  isConnected_cell : ∀ v, IsConnected (H v)
  /-- Distinct vertices have cells with pairwise disjoint interiors. -/
  disjoint_interior : Pairwise fun u v ↦ Disjoint (interior (H u)) (interior (H v))
  /-- The union of all cells covers $\mathbb{C}$. -/
  iUnion_cell : (⋃ v, H v) = Set.univ
  /-- Adjacent vertices share a topological boundary point. -/
  adj_frontier_inter_nonempty : ∀ ⦃u v⦄, G.Adj u v → (frontier (H u) ∩ frontier (H v)).Nonempty
  /-- Every bounded region $D \subseteq \mathbb{C}$ meets only finitely many cells. -/
  finite_regionVertices_of_isBounded :
    ∀ ⦃D : Set ℂ⦄, Bornology.IsBounded D → (cellRegionVertices H D).Finite

@[simp, grind =]
theorem isPlanarCellEmbedding_iff {G : SimpleGraph V} {H : V → Set ℂ} :
    IsPlanarCellEmbedding G H ↔
      (∀ v, IsCompact (H v)) ∧
      (∀ v, IsConnected (H v)) ∧
      Pairwise (fun u v ↦ Disjoint (interior (H u)) (interior (H v))) ∧
      (⋃ v, H v) = Set.univ ∧
      (∀ ⦃u v⦄, G.Adj u v → (frontier (H u) ∩ frontier (H v)).Nonempty) ∧
      (∀ ⦃D : Set ℂ⦄, Bornology.IsBounded D → (cellRegionVertices H D).Finite) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩,
   fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨h1, h2, h3, h4, h5, h6⟩⟩

namespace IsPlanarCellEmbedding

variable {G : SimpleGraph V} {H : V → Set ℂ}

theorem nonempty_cell (h : IsPlanarCellEmbedding G H) (v : V) : (H v).Nonempty :=
  (h.isConnected_cell v).nonempty

theorem isClosed_cell (h : IsPlanarCellEmbedding G H) (v : V) : IsClosed (H v) :=
  (h.isCompact_cell v).isClosed

theorem isBounded_cell (h : IsPlanarCellEmbedding G H) (v : V) : Bornology.IsBounded (H v) :=
  (h.isCompact_cell v).isBounded

theorem exists_mem_cell (h : IsPlanarCellEmbedding G H) (z : ℂ) : ∃ v : V, z ∈ H v :=
  Set.mem_iUnion.mp (h.iUnion_cell ▸ Set.mem_univ z)

theorem inter_nonempty_of_adj (h : IsPlanarCellEmbedding G H) {u v : V} (hadj : G.Adj u v) :
    (H u ∩ H v).Nonempty :=
  (h.adj_frontier_inter_nonempty hadj).mono
    (Set.inter_subset_inter (h.isClosed_cell u).frontier_subset
      (h.isClosed_cell v).frontier_subset)

/-- Along any walk in a `IsPlanarCellEmbedding`, the distance between points in the endpoint cells
is at most the sum of cell diameters along `p.support`. -/
theorem dist_le_sum_diam_of_walk (h : IsPlanarCellEmbedding G H) {u v : V} (p : G.Walk u v)
    {z_u z_v : ℂ} (hzu : z_u ∈ H u) (hzv : z_v ∈ H v) :
    dist z_u z_v ≤ (p.support.map fun w ↦ Metric.diam (H w)).sum := by
  induction p generalizing z_u with
  | nil =>
    simp only [SimpleGraph.Walk.support_nil, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero]
    exact Metric.dist_le_diam_of_mem (h.isBounded_cell _) hzu hzv
  | @cons u v _ hadj p ih =>
    simp only [SimpleGraph.Walk.support_cons, List.map_cons, List.sum_cons]
    rcases h.inter_nonempty_of_adj hadj with ⟨z_m, hzm_u, hzm_v⟩
    exact (dist_triangle z_u z_m z_v).trans
      (add_le_add (Metric.dist_le_diam_of_mem (h.isBounded_cell u) hzu hzm_u) (ih hzm_v hzv))

/-- Nonzero complex dilation $H_v \mapsto c H_v$ ($c \ne 0$) preserves `IsPlanarCellEmbedding`. -/
theorem scale (h : IsPlanarCellEmbedding G H) {c : ℂ} (hc : c ≠ 0) :
    IsPlanarCellEmbedding G (fun v ↦ (c * ·) '' H v) := by
  let e : ℂ ≃ₜ ℂ := Homeomorph.mulLeft₀ c hc
  have he (S : Set ℂ) : (c * ·) '' S = e '' S := rfl
  refine ⟨fun v ↦ (h.isCompact_cell v).image e.continuous,
    fun v ↦ (h.isConnected_cell v).image e e.continuous.continuousOn,
    fun u v huv ↦ ?_, ?_, fun u v hadj ↦ ?_, fun D hD ↦ ?_⟩
  · dsimp only
    rw [he, he, ← e.image_interior, ← e.image_interior]
    exact Set.disjoint_image_of_injective e.injective (h.disjoint_interior huv)
  · simp_rw [he, ← Set.image_iUnion, h.iUnion_cell]
    exact Set.image_univ_of_surjective e.surjective
  · rw [he, he, ← e.image_frontier, ← e.image_frontier]
    rcases h.adj_frontier_inter_nonempty hadj with ⟨z, hzu, hzv⟩
    exact ⟨e z, Set.mem_image_of_mem e hzu, Set.mem_image_of_mem e hzv⟩
  · rcases hD.subset_closedBall (0 : ℂ) with ⟨R, hR⟩
    have hD_inv : Bornology.IsBounded ((c⁻¹ * ·) '' D) := by
      refine (Metric.isBounded_closedBall (r := ‖c⁻¹‖ * max R 0) (x := (0 : ℂ))).subset ?_
      rintro _ ⟨w, hw, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right, norm_mul]
      have hwR : ‖w‖ ≤ max R 0 := (by simpa using hR hw : ‖w‖ ≤ R).trans (le_max_left R 0)
      exact mul_le_mul_of_nonneg_left hwR (norm_nonneg _)
    have hreg_eq : cellRegionVertices (fun v ↦ (c * ·) '' H v) D =
        cellRegionVertices H ((c⁻¹ * ·) '' D) := by
      ext v
      simp only [mem_cellRegionVertices_iff_exists, Set.mem_image]
      constructor
      · rintro ⟨_, ⟨z, hz, rfl⟩, hzD⟩
        exact ⟨z, hz, c * z, hzD, inv_mul_cancel_left₀ hc z⟩
      · rintro ⟨z, hz, w, hwD, rfl⟩
        exact ⟨w, ⟨c⁻¹ * w, hz, mul_inv_cancel_left₀ hc w⟩, hwD⟩
    rw [hreg_eq]
    exact h.finite_regionVertices_of_isBounded hD_inv

end IsPlanarCellEmbedding

/-- Euclidean line-segment walk translation property: every segment $[z, w] \subseteq \mathbb{C}$
with $z \in H_u$ and $w \in H_v$ admits a walk in $G$ from $u$ to $v$ whose support cells all
intersect $[z, w]$. -/
def HasCellLineSegmentPaths (G : SimpleGraph V) (H : V → Set ℂ) : Prop :=
  ∀ z w : ℂ, ∀ u v : V, z ∈ H u → w ∈ H v →
    ∃ p : G.Walk u v, ∀ x ∈ p.support, (H x ∩ segment ℝ z w).Nonempty

@[simp, grind =]
theorem hasCellLineSegmentPaths_iff {G : SimpleGraph V} {H : V → Set ℂ} :
    HasCellLineSegmentPaths G H ↔
      ∀ z w : ℂ, ∀ u v : V, z ∈ H u → w ∈ H v →
        ∃ p : G.Walk u v, ∀ x ∈ p.support, (H x ∩ segment ℝ z w).Nonempty := Iff.rfl

/-- Complex dilation $H_v \mapsto c H_v$ preserves `HasCellLineSegmentPaths`. -/
theorem HasCellLineSegmentPaths.scale {G : SimpleGraph V} {H : V → Set ℂ}
    (h : HasCellLineSegmentPaths G H) (c : ℂ) :
    HasCellLineSegmentPaths G (fun v ↦ (c * ·) '' H v) := by
  rintro _ _ u v ⟨z, hzu, rfl⟩ ⟨w, hwv, rfl⟩
  obtain ⟨p, hp⟩ := h z w u v hzu hwv
  refine ⟨p, fun x hx ↦ ?_⟩
  rcases hp x hx with ⟨y, hyH, a, b, ha, hb, hab, rfl⟩
  refine ⟨c * (a • z + b • w), Set.mem_image_of_mem _ hyH, a, b, ha, hb, hab, ?_⟩
  simp only [Complex.real_smul]
  ring

end PlanarCellEmbedding

/-! ### 3. Disk Triangulation Modifications and Positive-Dilation Covariance -/

section DiskModifications

variable {V : Type*}

/-- A vertex subset $B \subseteq V$ is biconnected ($2$-connected) in $G$ if $B$ has at least two
distinct vertices, $B$ is walk-connected inside $G$, and deleting any single vertex $x \in V$
leaves $B \setminus \{x\}$ walk-connected inside $G$. -/
def IsBiconnectedVertexSet (G : SimpleGraph V) (B : Set V) : Prop :=
  B.Nontrivial ∧
    (∀ ⦃u v : V⦄, u ∈ B → v ∈ B → ∃ p : G.Walk u v, ∀ w ∈ p.support, w ∈ B) ∧
    ∀ (x : V) ⦃u v : V⦄, u ∈ B \ {x} → v ∈ B \ {x} →
      ∃ p : G.Walk u v, ∀ w ∈ p.support, w ∈ B \ {x}

@[simp, grind =]
theorem isBiconnectedVertexSet_iff {G : SimpleGraph V} {B : Set V} :
    IsBiconnectedVertexSet G B ↔
      B.Nontrivial ∧
        (∀ ⦃u v : V⦄, u ∈ B → v ∈ B → ∃ p : G.Walk u v, ∀ w ∈ p.support, w ∈ B) ∧
        ∀ (x : V) ⦃u v : V⦄, u ∈ B \ {x} → v ∈ B \ {x} →
          ∃ p : G.Walk u v, ∀ w ∈ p.support, w ∈ B \ {x} := Iff.rfl

/-- Core $2$-connected block vertex set $\mathcal{V}_0(G, H; r_0, \delta)$ inside
`cellRegionVertices H (Metric.ball 0 r₀)` meeting `cellRegionVertices H (Metric.ball 0 (r₀ - δ))`.
-/
def diskCoreBlockVertices (G : SimpleGraph V) (H : V → Set ℂ) (r₀ δ : ℝ) : Set V :=
  {v ∈ cellRegionVertices H (Metric.ball (0 : ℂ) r₀) |
    ∃ B ⊆ cellRegionVertices H (Metric.ball (0 : ℂ) r₀),
      IsBiconnectedVertexSet G B ∧
      (B ∩ cellRegionVertices H (Metric.ball (0 : ℂ) (r₀ - δ))).Nonempty ∧
      v ∈ B}

/-- Definitional unfolding of `diskCoreBlockVertices`. -/
theorem diskCoreBlockVertices_def (G : SimpleGraph V) (H : V → Set ℂ) (r₀ δ : ℝ) :
    diskCoreBlockVertices G H r₀ δ =
      {v ∈ cellRegionVertices H (Metric.ball (0 : ℂ) r₀) |
        ∃ B ⊆ cellRegionVertices H (Metric.ball (0 : ℂ) r₀),
          IsBiconnectedVertexSet G B ∧
          (B ∩ cellRegionVertices H (Metric.ball (0 : ℂ) (r₀ - δ))).Nonempty ∧
          v ∈ B} := rfl

@[simp, grind =]
theorem mem_diskCoreBlockVertices {G : SimpleGraph V} {H : V → Set ℂ} {r₀ δ : ℝ} {v : V} :
    v ∈ diskCoreBlockVertices G H r₀ δ ↔
      v ∈ cellRegionVertices H (Metric.ball (0 : ℂ) r₀) ∧
      ∃ B ⊆ cellRegionVertices H (Metric.ball (0 : ℂ) r₀),
        IsBiconnectedVertexSet G B ∧
        (B ∩ cellRegionVertices H (Metric.ball (0 : ℂ) (r₀ - δ))).Nonempty ∧
        v ∈ B := Iff.rfl

theorem diskCoreBlockVertices_subset (G : SimpleGraph V) (H : V → Set ℂ) (r₀ δ : ℝ) :
    diskCoreBlockVertices G H r₀ δ ⊆ cellRegionVertices H (Metric.ball (0 : ℂ) r₀) :=
  fun _ hv ↦ hv.1

/-- Connected component of $w \in V$ in the subgraph of $G$ avoiding $S \subseteq V$. -/
def complVertexComponent (G : SimpleGraph V) (S : Set V) (w : V) : Set V :=
  {u : V | ∃ p : G.Walk w u, ∀ x ∈ p.support, x ∉ S}

/-- Definitional unfolding of `complVertexComponent`. -/
theorem complVertexComponent_def (G : SimpleGraph V) (S : Set V) (w : V) :
    complVertexComponent G S w = {u : V | ∃ p : G.Walk w u, ∀ x ∈ p.support, x ∉ S} := rfl

@[simp, grind =]
theorem mem_complVertexComponent {G : SimpleGraph V} {S : Set V} {w u : V} :
    u ∈ complVertexComponent G S w ↔ ∃ p : G.Walk w u, ∀ x ∈ p.support, x ∉ S := Iff.rfl

theorem complVertexComponent_eq_empty_of_mem {G : SimpleGraph V} {S : Set V} {w : V}
    (hw : w ∈ S) : complVertexComponent G S w = ∅ := by
  ext u
  simp only [mem_complVertexComponent, Set.mem_empty_iff_false, iff_false, not_exists, not_forall]
  exact fun p ↦ ⟨w, SimpleGraph.Walk.start_mem_support p, not_not.mpr hw⟩

theorem mem_complVertexComponent_comm {G : SimpleGraph V} {S : Set V} {w u : V} :
    u ∈ complVertexComponent G S w ↔ w ∈ complVertexComponent G S u := by
  constructor <;> exact fun ⟨p, hp⟩ ↦ ⟨p.reverse, fun x hx ↦ hp x (by simpa using hx)⟩

theorem mem_complVertexComponent_trans {G : SimpleGraph V} {S : Set V} {w u v : V}
    (hu : u ∈ complVertexComponent G S w) (hv : v ∈ complVertexComponent G S u) :
    v ∈ complVertexComponent G S w := by
  rcases hu with ⟨p, hp⟩
  rcases hv with ⟨q, hq⟩
  refine ⟨p.append q, fun x hx ↦ ?_⟩
  rcases List.mem_append.mp (SimpleGraph.Walk.support_append p q ▸ hx) with hxp | hxq
  · exact hp x hxp
  · exact hq x (List.tail_subset _ hxq)

theorem complVertexComponent_eq_of_mem {G : SimpleGraph V} {S : Set V} {w u : V}
    (hu : u ∈ complVertexComponent G S w) :
    complVertexComponent G S w = complVertexComponent G S u := by
  ext v
  exact ⟨mem_complVertexComponent_trans (mem_complVertexComponent_comm.mp hu),
    mem_complVertexComponent_trans hu⟩

/-- Finite-hole filling operator: adjoins to $S \subseteq V$ every vertex whose complementary
component in $G \setminus S$ is finite. -/
def filledVertexSet (G : SimpleGraph V) (S : Set V) : Set V :=
  {w : V | w ∈ S ∨ (complVertexComponent G S w).Finite}

/-- Definitional unfolding of `filledVertexSet`. -/
theorem filledVertexSet_def (G : SimpleGraph V) (S : Set V) :
    filledVertexSet G S = {w : V | w ∈ S ∨ (complVertexComponent G S w).Finite} := rfl

@[simp, grind =]
theorem mem_filledVertexSet {G : SimpleGraph V} {S : Set V} {w : V} :
    w ∈ filledVertexSet G S ↔ w ∈ S ∨ (complVertexComponent G S w).Finite := Iff.rfl

theorem mem_filledVertexSet_iff_finite {G : SimpleGraph V} {S : Set V} {w : V} :
    w ∈ filledVertexSet G S ↔ (complVertexComponent G S w).Finite := by
  rw [mem_filledVertexSet]
  refine ⟨?_, Or.inr⟩
  rintro (hw | hfin)
  · rw [complVertexComponent_eq_empty_of_mem hw]; exact Set.finite_empty
  · exact hfin

theorem subset_filledVertexSet (G : SimpleGraph V) (S : Set V) : S ⊆ filledVertexSet G S :=
  fun _ hw ↦ Or.inl hw

/-- Filled disk vertex set $\mathcal{V}_1(G, H; r_0, \delta)$ obtained by filling all finite
complementary components of `diskCoreBlockVertices G H r₀ δ`. -/
def diskFilledVertices (G : SimpleGraph V) (H : V → Set ℂ) (r₀ δ : ℝ) : Set V :=
  filledVertexSet G (diskCoreBlockVertices G H r₀ δ)

/-- Definitional unfolding of `diskFilledVertices`. -/
theorem diskFilledVertices_def (G : SimpleGraph V) (H : V → Set ℂ) (r₀ δ : ℝ) :
    diskFilledVertices G H r₀ δ = filledVertexSet G (diskCoreBlockVertices G H r₀ δ) := rfl

theorem diskCoreBlockVertices_subset_diskFilledVertices (G : SimpleGraph V) (H : V → Set ℂ)
    (r₀ δ : ℝ) : diskCoreBlockVertices G H r₀ δ ⊆ diskFilledVertices G H r₀ δ :=
  subset_filledVertexSet G (diskCoreBlockVertices G H r₀ δ)

/-- Two vertices $k_1, k_2 \in \mathbb{Z}$ form a parallel double edge in $\mathcal{G}^\varepsilon$
when both the $L$ and $R$ mated-CRT infimum conditions hold. -/
def hasMatedCRTDoubleEdge (L R : ℝ → ℝ) (ε : ℝ) (k₁ k₂ : ℤ) : Prop :=
  satisfiesMatedCRTInfCond L ε k₁ k₂ ∧ satisfiesMatedCRTInfCond R ε k₁ k₂

@[simp, grind =]
theorem hasMatedCRTDoubleEdge_iff {L R : ℝ → ℝ} {ε : ℝ} {k₁ k₂ : ℤ} :
    hasMatedCRTDoubleEdge L R ε k₁ k₂ ↔
      satisfiesMatedCRTInfCond L ε k₁ k₂ ∧ satisfiesMatedCRTInfCond R ε k₁ k₂ := Iff.rfl

/-- Under `hasMatedCRTDoubleEdge L R ε k₁ k₂`, the multigraph edge multiplicity equals $2$. -/
theorem matedCRTEdgeMultiplicity_eq_two_of_hasMatedCRTDoubleEdge {L R : ℝ → ℝ} {ε : ℝ}
    {k₁ k₂ : ℤ} (h : hasMatedCRTDoubleEdge L R ε k₁ k₂) :
    matedCRTEdgeMultiplicity L R ε k₁ k₂ = 2 := by
  classical
  have hk : k₁ + 1 < k₂ := h.1.1
  have habs : ¬ |k₁ - k₂| = 1 := by rw [abs_of_neg (by omega)]; omega
  have hL : satisfiesMatedCRTInfCond L ε k₁ k₂ := h.1
  have hR : satisfiesMatedCRTInfCond R ε k₁ k₂ := h.2
  dsimp [matedCRTEdgeMultiplicity]
  rw [show min k₁ k₂ = k₁ by omega, show max k₁ k₂ = k₂ by omega]
  split_ifs
  rfl

/-- A vertex $k \in \mathbb{Z}$ is enclosed by a parallel double edge of $S \subseteq \mathbb{Z}$
if there exist $k_1, k_2 \in S$ with $k_1 < k < k_2$ satisfying
`hasMatedCRTDoubleEdge L R ε k₁ k₂`. -/
def isEnclosedByMatedCRTDoubleEdge (L R : ℝ → ℝ) (ε : ℝ) (S : Set ℤ) (k : ℤ) : Prop :=
  ∃ k₁ ∈ S, ∃ k₂ ∈ S, hasMatedCRTDoubleEdge L R ε k₁ k₂ ∧ k₁ < k ∧ k < k₂

@[simp, grind =]
theorem isEnclosedByMatedCRTDoubleEdge_iff {L R : ℝ → ℝ} {ε : ℝ} {S : Set ℤ} {k : ℤ} :
    isEnclosedByMatedCRTDoubleEdge L R ε S k ↔
      ∃ k₁ ∈ S, ∃ k₂ ∈ S, hasMatedCRTDoubleEdge L R ε k₁ k₂ ∧ k₁ < k ∧ k < k₂ := Iff.rfl

/-- Reduced vertex subset obtained from $S \subseteq \mathbb{Z}$ by erasing all vertices enclosed
by parallel mated-CRT double edges of $S$. -/
def reducedMatedCRTVertices (L R : ℝ → ℝ) (ε : ℝ) (S : Set ℤ) : Set ℤ :=
  {k ∈ S | ¬ isEnclosedByMatedCRTDoubleEdge L R ε S k}

/-- Definitional unfolding of `reducedMatedCRTVertices`. -/
theorem reducedMatedCRTVertices_def (L R : ℝ → ℝ) (ε : ℝ) (S : Set ℤ) :
    reducedMatedCRTVertices L R ε S = {k ∈ S | ¬ isEnclosedByMatedCRTDoubleEdge L R ε S k} := rfl

@[simp, grind =]
theorem mem_reducedMatedCRTVertices {L R : ℝ → ℝ} {ε : ℝ} {S : Set ℤ} {k : ℤ} :
    k ∈ reducedMatedCRTVertices L R ε S ↔ k ∈ S ∧ ¬ isEnclosedByMatedCRTDoubleEdge L R ε S k :=
  Iff.rfl

theorem reducedMatedCRTVertices_subset (L R : ℝ → ℝ) (ε : ℝ) (S : Set ℤ) :
    reducedMatedCRTVertices L R ε S ⊆ S :=
  fun _ hk ↦ hk.1

/-- Reduced disk vertex set $\mathcal{V}_2(L, R, H; \varepsilon, r_0, \delta)$ obtained by erasing
vertices enclosed by parallel double edges from `diskFilledVertices (matedCRTGraph L R ε) H r₀ δ`.
-/
def diskReducedVertices (L R : ℝ → ℝ) (H : ℤ → Set ℂ) (ε r₀ δ : ℝ) : Set ℤ :=
  reducedMatedCRTVertices L R ε (diskFilledVertices (matedCRTGraph L R ε) H r₀ δ)

/-- Definitional unfolding of `diskReducedVertices`. -/
theorem diskReducedVertices_def (L R : ℝ → ℝ) (H : ℤ → Set ℂ) (ε r₀ δ : ℝ) :
    diskReducedVertices L R H ε r₀ δ =
      reducedMatedCRTVertices L R ε (diskFilledVertices (matedCRTGraph L R ε) H r₀ δ) := rfl

theorem diskReducedVertices_subset_diskFilledVertices (L R : ℝ → ℝ) (H : ℤ → Set ℂ)
    (ε r₀ δ : ℝ) :
    diskReducedVertices L R H ε r₀ δ ⊆ diskFilledVertices (matedCRTGraph L R ε) H r₀ δ :=
  reducedMatedCRTVertices_subset L R ε _

/-- Induced simple submap $\mathcal{G}_2^\varepsilon(L, R, H; r_0, \delta)$ of `matedCRTGraph L R ε`
on `diskReducedVertices L R H ε r₀ δ`. -/
def diskReducedSubgraph (L R : ℝ → ℝ) (H : ℤ → Set ℂ) (ε r₀ δ : ℝ) :
    SimpleGraph (diskReducedVertices L R H ε r₀ δ) :=
  (matedCRTGraph L R ε).induce (diskReducedVertices L R H ε r₀ δ)

/-- Definitional unfolding of `diskReducedSubgraph`. -/
theorem diskReducedSubgraph_def (L R : ℝ → ℝ) (H : ℤ → Set ℂ) (ε r₀ δ : ℝ) :
    diskReducedSubgraph L R H ε r₀ δ =
      (matedCRTGraph L R ε).induce (diskReducedVertices L R H ε r₀ δ) := rfl

@[simp, grind =]
theorem diskReducedSubgraph_adj {L R : ℝ → ℝ} {H : ℤ → Set ℂ} {ε r₀ δ : ℝ}
    {u v : diskReducedVertices L R H ε r₀ δ} :
    (diskReducedSubgraph L R H ε r₀ δ).Adj u v ↔ (matedCRTGraph L R ε).Adj u.1 v.1 := Iff.rfl

/-- Disk triangulation modification property at mesh $\varepsilon$, radius $r_0$, and margin
$\delta$: `diskReducedVertices` is finite, `diskReducedSubgraph` is $2$-vertex-connected and admits
a combinatorial planar map $M_2$ with outer-face dart $d_{\mathrm{out}}$ and interior root $\rho$
near the origin such that all interior faces are triangles, all outer-face cells meet
$\partial B(0, r_0)$, and every walk in $\mathcal{G}^\varepsilon$ from $\rho$ outside
`diskFilledVertices` contains a subwalk in `diskReducedSubgraph` to an outer-face vertex. -/
def HasDiskTriangulationModification (L R : ℝ → ℝ) (H : ℤ → Set ℂ) (ε r₀ δ : ℝ) : Prop :=
  (diskReducedVertices L R H ε r₀ δ).Finite ∧
  ∃ (M₂ : SimpleGraph.PlanarMap (diskReducedSubgraph L R H ε r₀ δ))
    (d_out : (diskReducedSubgraph L R H ε r₀ δ).Dart)
    (ρ : diskReducedVertices L R H ε r₀ δ),
    (diskReducedSubgraph L R H ε r₀ δ).IsVertexConnected 2 ∧
    (∀ ⦃d : (diskReducedSubgraph L R H ε r₀ δ).Dart⦄,
      ¬ M₂.SameFace d d_out → (M₂.facePerm ^ 3) d = d) ∧
    ¬ SimpleGraph.onOuter M₂ d_out ρ ∧
    (∃ z ∈ H ρ.1, ‖z‖ ≤ 2 * δ) ∧
    (∀ u : diskReducedVertices L R H ε r₀ δ,
      SimpleGraph.onOuter M₂ d_out u → (H u.1 ∩ Metric.sphere (0 : ℂ) r₀).Nonempty) ∧
    (∀ w : ℤ, w ∉ diskFilledVertices (matedCRTGraph L R ε) H r₀ δ →
      ∀ p : (matedCRTGraph L R ε).Walk ρ.1 w,
        ∃ b : diskReducedVertices L R H ε r₀ δ,
          SimpleGraph.onOuter M₂ d_out b ∧
          ∃ q_walk : (diskReducedSubgraph L R H ε r₀ δ).Walk ρ b,
            ∀ x ∈ q_walk.support, x.1 ∈ p.support)

@[simp, grind =]
theorem hasDiskTriangulationModification_iff {L R : ℝ → ℝ} {H : ℤ → Set ℂ} {ε r₀ δ : ℝ} :
    HasDiskTriangulationModification L R H ε r₀ δ ↔
      (diskReducedVertices L R H ε r₀ δ).Finite ∧
      ∃ (M₂ : SimpleGraph.PlanarMap (diskReducedSubgraph L R H ε r₀ δ))
        (d_out : (diskReducedSubgraph L R H ε r₀ δ).Dart)
        (ρ : diskReducedVertices L R H ε r₀ δ),
        (diskReducedSubgraph L R H ε r₀ δ).IsVertexConnected 2 ∧
        (∀ ⦃d : (diskReducedSubgraph L R H ε r₀ δ).Dart⦄,
          ¬ M₂.SameFace d d_out → (M₂.facePerm ^ 3) d = d) ∧
        ¬ SimpleGraph.onOuter M₂ d_out ρ ∧
        (∃ z ∈ H ρ.1, ‖z‖ ≤ 2 * δ) ∧
        (∀ u : diskReducedVertices L R H ε r₀ δ,
          SimpleGraph.onOuter M₂ d_out u → (H u.1 ∩ Metric.sphere (0 : ℂ) r₀).Nonempty) ∧
        (∀ w : ℤ, w ∉ diskFilledVertices (matedCRTGraph L R ε) H r₀ δ →
          ∀ p : (matedCRTGraph L R ε).Walk ρ.1 w,
            ∃ b : diskReducedVertices L R H ε r₀ δ,
              SimpleGraph.onOuter M₂ d_out b ∧
              ∃ q_walk : (diskReducedSubgraph L R H ε r₀ δ).Walk ρ b,
                ∀ x ∈ q_walk.support, x.1 ∈ p.support) := Iff.rfl

/-- Positive Euclidean dilation leaves `diskCoreBlockVertices` identically unchanged when
$(r_0, \delta)$ scales to $(s r_0, s \delta)$ ($s > 0$). -/
theorem diskCoreBlockVertices_scale_pos (G : SimpleGraph V) (H : V → Set ℂ)
    {s : ℝ} (hs : 0 < s) (r₀ δ : ℝ) :
    diskCoreBlockVertices G (fun v ↦ ((s : ℂ) * ·) '' H v) (s * r₀) (s * δ) =
      diskCoreBlockVertices G H r₀ δ := by
  rw [diskCoreBlockVertices, diskCoreBlockVertices,
    show s * r₀ - s * δ = s * (r₀ - δ) by ring,
    cellRegionVertices_scale_ball H hs r₀,
    cellRegionVertices_scale_ball H hs (r₀ - δ)]

/-- Positive Euclidean dilation leaves `diskFilledVertices` identically unchanged when
$(r_0, \delta)$ scales to $(s r_0, s \delta)$ ($s > 0$). -/
theorem diskFilledVertices_scale_pos (G : SimpleGraph V) (H : V → Set ℂ)
    {s : ℝ} (hs : 0 < s) (r₀ δ : ℝ) :
    diskFilledVertices G (fun v ↦ ((s : ℂ) * ·) '' H v) (s * r₀) (s * δ) =
      diskFilledVertices G H r₀ δ := by
  rw [diskFilledVertices, diskFilledVertices, diskCoreBlockVertices_scale_pos G H hs r₀ δ]

/-- Positive Euclidean dilation leaves `diskReducedVertices` identically unchanged when
$(r_0, \delta)$ scales to $(s r_0, s \delta)$ ($s > 0$). -/
theorem diskReducedVertices_scale_pos (L R : ℝ → ℝ) (H : ℤ → Set ℂ)
    {s : ℝ} (hs : 0 < s) (ε r₀ δ : ℝ) :
    diskReducedVertices L R (fun v ↦ ((s : ℂ) * ·) '' H v) ε (s * r₀) (s * δ) =
      diskReducedVertices L R H ε r₀ δ := by
  rw [diskReducedVertices, diskReducedVertices,
    diskFilledVertices_scale_pos (matedCRTGraph L R ε) H hs r₀ δ]

/-- **Positive-dilation covariance of `HasDiskTriangulationModification`**: for $s > 0$, scaling
every cell $H_v \mapsto s H_v$ while scaling $(r_0, \delta) \mapsto (s r_0, s \delta)$ preserves
`HasDiskTriangulationModification`. -/
theorem HasDiskTriangulationModification.scale_pos {L R : ℝ → ℝ} {H : ℤ → Set ℂ}
    {ε r₀ δ s : ℝ} (hs : 0 < s) (h : HasDiskTriangulationModification L R H ε r₀ δ) :
    HasDiskTriangulationModification L R (fun v ↦ ((s : ℂ) * ·) '' H v) ε (s * r₀) (s * δ) := by
  rw [HasDiskTriangulationModification, diskReducedSubgraph_def,
    diskReducedVertices_scale_pos L R H hs ε r₀ δ,
    diskFilledVertices_scale_pos (matedCRTGraph L R ε) H hs r₀ δ, ← diskReducedSubgraph_def]
  rcases h with ⟨hfin, M₂, d_out, ρ, h2conn, htri, hnouter, ⟨z₀, hz₀, hnorm₀⟩, houter, hwalk⟩
  refine ⟨hfin, M₂, d_out, ρ, h2conn, htri, hnouter, ?_, ?_, hwalk⟩
  · refine ⟨(s : ℂ) * z₀, Set.mem_image_of_mem _ hz₀, ?_⟩
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le,
      show 2 * (s * δ) = s * (2 * δ) by ring]
    exact mul_le_mul_of_nonneg_left hnorm₀ hs.le
  · intro u hu
    rcases houter u hu with ⟨z, hzH, hzS⟩
    rw [Metric.mem_sphere, dist_zero_right] at hzS
    refine ⟨(s : ℂ) * z, Set.mem_image_of_mem _ hzH, ?_⟩
    rw [Metric.mem_sphere, dist_zero_right, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hs.le, hzS]

end DiskModifications

end ProbabilityTheory
