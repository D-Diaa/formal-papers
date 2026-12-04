module

public import PaperLib.Geometry.SubRiemannian.CarnotWord
public import PaperLib.MeasureTheory.Geometric.CurveFragment

/-!
# Self-Similar Dyadic Tilings, Cone Coverings, and Horizontal Subtile Chains in Carnot Groups

This module formalizes self-similar dyadic tilings in Carnot groups and their interaction with
bounded horizontal word generation and $\xi$-separated directional cones in the horizontal layer:

1. **Self-similar dyadic tiles (`CarnotDyadicTile`)**: Chousionis–Tyson compact self-similar tiles
   $T \subseteq G$ with $m$ pieces (`m = 2 ^ Q`), inscribed/circumscribed homogeneous balls around
   the identity, Haar-null frontier, pairwise Haar-null piece overlaps, equivalent expanded
   self-similarity $\bigcup_j q_j \cdot T = \delta_2(T)$, small-translation stability
   `CarnotDyadicTile.translate`, and an unconditional Euclidean cube witness
   `euclideanCarnotDyadicTile`.
2. **Multiscale dyadic hierarchy (`dyadicCenter`, `dyadicTile`)**: generation-$k$ dyadic subtile
   centers and pieces, nesting, inscribed/circumscribed homogeneous balls of radius $\asymp 2^{-k}$,
   frontier nullity, pairwise Haar-null overlaps, and exact Haar measure scaling $2^{-k Q} \mu(T)$.
3. **Scaled forward–backward stability and non-degenerate tile translations**: uniform open target
   balls for dilated forward–backward horizontal word maps under basis perturbations, global
   injectivity of $\tau \mapsto \tau^{-1} \delta_r(\tau)$ for all $r \in [0, 1)$, and existence of
   arbitrarily small translations $\tau$ keeping all shifted points away from the group identity.
4. **Horizontal subtile reachability and cone-covering good tile families**: uniform horizontal
   word reachability of shifted subtile centers under basis perturbations, $\xi$-separation
   stability under narrow subcones, narrow subcone coverings of separated horizontal cones, and
   translated dyadic tiles whose child centers are uniformly reachable by bounded horizontal words
   from every basis selected in a tuple of narrow subcones.

## Main declarations

- `CarnotGroup.CarnotDyadicTile`, `CarnotGroup.HasCarnotDyadicTiling`,
  `CarnotGroup.CarnotDyadicTile.subtile`, `CarnotGroup.CarnotDyadicTile.expandedCenter`,
  `CarnotGroup.CarnotDyadicTile.iUnion_expandedCenter_mul_tileSet`,
  `CarnotGroup.CarnotDyadicTile.haarMeasure_tileSet_pos`,
  `CarnotGroup.CarnotDyadicTile.numPieces_eq_two_rpow_homDim`,
  `CarnotGroup.CarnotDyadicTile.translate`: self-similar Carnot dyadic tiles, exact piece-count
  formula $m = 2^Q$, and small-translation stability.
- `CarnotGroup.euclideanCarnotDyadicTile`, `CarnotGroup.hasCarnotDyadicTiling_euclidean`:
  unconditional `[Fact (1 ≤ n)]` Euclidean centered unit-cube witness $[-2^{-1}, 2^{-1}]^n$.
- `CarnotGroup.CarnotDyadicTile.dyadicCenter`, `CarnotGroup.CarnotDyadicTile.dyadicTile`,
  `CarnotGroup.CarnotDyadicTile.ball_subset_interior_dyadicTile`,
  `CarnotGroup.CarnotDyadicTile.dyadicTile_subset_ball`,
  `CarnotGroup.CarnotDyadicTile.haarMeasure_dyadicTile`,
  `CarnotGroup.CarnotDyadicTile.haarMeasure_dyadicTile_inter_eq_zero`: multiscale dyadic subtile
  hierarchy, metric comparability, exact Haar scaling, and pairwise null overlap.
- `CarnotGroup.inj_inv_mul_dilation`, `CarnotGroup.inj_inv_mul_dilation_half`,
  `CarnotGroup.exists_uniform_open_neighborhood_of_basis_perturb`,
  `CarnotGroup.exists_translate_avoiding_one`,
  `CarnotGroup.exists_translate_avoiding_coordHyperplanes`,
  `CarnotGroup.exists_horizontalWord_landing_in_subtile`: scaled forward–backward diffeomorphism
  stability, global injectivity of $\tau \mapsto \tau^{-1}\delta_r(\tau)$ ($r \in [0, 1)$),
  small translations keeping shifted subtile centers away from $1 \in G$, and uniform horizontal
  word reachability of shifted subtile centers.
- `CarnotGroup.exists_cone_covering_subtile_words`, `CarnotGroup.exists_good_subtile_chain`:
  countable narrow subcone coverings of separated horizontal cones and translated dyadic tiles with
  uniform horizontal subtile chains.
-/

public section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal NNReal Topology InnerProductSpace

namespace CarnotGroup

/-! ### 1. Self-Similar Dyadic Tiles and Small-Translation Stability -/

section DyadicTileDefs

/-- A **self-similar Carnot dyadic tile** (`CarnotDyadicTile G`) on a Carnot group $G$ consists of
a compact set $T \subseteq G$ equal to the closure of its interior, containing an open ball
$B(1, r_{\mathrm{in}})$ ($r_{\mathrm{in}} > 0$) in its interior and contained in
$B(1, r_{\mathrm{out}})$, with Haar-null frontier, together with a nonempty finite family of
centers $p : \mathrm{Fin}\,m \to G$ such that $T = \bigcup_j p_j \cdot \delta_{1/2}(T)$ with
pairwise Haar-null overlaps. -/
structure CarnotDyadicTile (G : Type*) [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [CarnotGroup G] where
  /-- Underlying compact tile $T \subseteq G$. -/
  tileSet : Set G
  /-- Number of first-generation self-similar pieces ($m = 2^Q$). -/
  numPieces : ℕ
  /-- Positivity of the number of pieces. -/
  numPieces_pos : 0 < numPieces
  /-- First-generation subtile centers $p_j \in G$. -/
  centers : Fin numPieces → G
  /-- Compactness of $T$. -/
  isCompact_tileSet : IsCompact tileSet
  /-- Regular-closedness $\overline{\mathrm{int}(T)} = T$. -/
  closure_interior_eq : closure (interior tileSet) = tileSet
  /-- Inner homogeneous ball radius $r_{\mathrm{in}} > 0$ around $1 \in G$. -/
  rIn : ℝ
  /-- Outer homogeneous ball radius $r_{\mathrm{out}}$ around $1 \in G$. -/
  rOut : ℝ
  /-- Strict positivity $0 < r_{\mathrm{in}}$. -/
  rIn_pos : 0 < rIn
  /-- Inscribed ball inclusion $B(1, r_{\mathrm{in}}) \subseteq \mathrm{int}(T)$. -/
  ball_subset_interior : ball (1 : G) rIn ⊆ interior tileSet
  /-- Circumscribed ball inclusion $T \subseteq B(1, r_{\mathrm{out}})$. -/
  tileSet_subset_ball : tileSet ⊆ ball (1 : G) rOut
  /-- Self-similar decomposition $T = \bigcup_j p_j \cdot \delta_{1/2}(T)$. -/
  iUnion_subtile_eq :
    (⋃ j : Fin numPieces,
      (centers j * ·) '' (HomogeneousGroup.dilation (1 / 2 : ℝ) '' tileSet)) =
      tileSet
  /-- Haar nullity of the topological boundary $\partial T$. -/
  haarMeasure_frontier : HomogeneousGroup.haarMeasure G (frontier tileSet) = 0
  /-- Pairwise Haar-null overlap of distinct first-generation subtiles. -/
  haarMeasure_subtile_inter : ∀ ⦃i j : Fin numPieces⦄, i ≠ j →
    HomogeneousGroup.haarMeasure G
      (((centers i * ·) '' (HomogeneousGroup.dilation (1 / 2 : ℝ) '' tileSet)) ∩
        ((centers j * ·) '' (HomogeneousGroup.dilation (1 / 2 : ℝ) '' tileSet))) = 0

/-- Existence predicate for a self-similar Carnot dyadic tiling on $G$. -/
@[expose] def HasCarnotDyadicTiling (G : Type*) [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [CarnotGroup G] : Prop :=
  Nonempty (CarnotDyadicTile G)

/-- Definitional `Prop`-equality unfolding of `HasCarnotDyadicTiling`
(prefer `hasCarnotDyadicTiling_iff` for rewriting). -/
theorem hasCarnotDyadicTiling_def (G : Type*) [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [CarnotGroup G] :
    HasCarnotDyadicTiling G = Nonempty (CarnotDyadicTile G) := rfl

@[simp, grind =]
theorem hasCarnotDyadicTiling_iff (G : Type*) [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [CarnotGroup G] :
    HasCarnotDyadicTiling G ↔ Nonempty (CarnotDyadicTile G) := Iff.rfl

namespace CarnotDyadicTile

variable {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CarnotGroup G] (tile : CarnotDyadicTile G)

/-- Nonemptiness of the index type `Fin tile.numPieces`. -/
@[expose] instance instNonemptyFinNumPieces : Nonempty (Fin tile.numPieces) :=
  ⟨⟨0, tile.numPieces_pos⟩⟩

/-- The $j$-th first-generation subtile $p_j \cdot \delta_{1/2}(T)$. -/
@[expose] noncomputable def subtile (j : Fin tile.numPieces) : Set G :=
  (tile.centers j * ·) '' (HomogeneousGroup.dilation (1 / 2 : ℝ) '' tile.tileSet)

theorem subtile_def (j : Fin tile.numPieces) :
    tile.subtile j =
      (tile.centers j * ·) '' (HomogeneousGroup.dilation (1 / 2 : ℝ) '' tile.tileSet) := rfl

/-- Expanded center $q_j = \delta_2(p_j)$ for the equivalent $\delta_2(T) = \bigcup_j q_j \cdot T$
presentation. -/
@[expose] noncomputable def expandedCenter (j : Fin tile.numPieces) : G :=
  HomogeneousGroup.dilation 2 (tile.centers j)

theorem expandedCenter_def (j : Fin tile.numPieces) :
    tile.expandedCenter j = HomogeneousGroup.dilation 2 (tile.centers j) := rfl

/-- The identity $1 \in G$ lies in $\mathrm{int}(T)$. -/
theorem one_mem_interior : (1 : G) ∈ interior tile.tileSet :=
  tile.ball_subset_interior (mem_ball_self tile.rIn_pos)

/-- The identity $1 \in G$ lies in $T$. -/
theorem one_mem_tileSet : (1 : G) ∈ tile.tileSet :=
  interior_subset tile.one_mem_interior

/-- The inner radius does not exceed the outer radius: $r_{\mathrm{in}} \le r_{\mathrm{out}}$. -/
theorem rIn_le_rOut : tile.rIn ≤ tile.rOut := by
  have h1_out : (1 : G) ∈ ball (1 : G) tile.rOut := tile.tileSet_subset_ball tile.one_mem_tileSet
  have hrOut_pos : 0 < tile.rOut := by simpa [mem_ball, dist_self] using h1_out
  by_contra hlt; push Not at hlt
  let i₀ : Fin (horDim G) := ⟨0, horDim_pos (G := G)⟩
  let r : ℝ := (tile.rIn + tile.rOut) / 2
  have hr_pos : 0 < r := by dsimp [r]; linarith [tile.rIn_pos]
  let g : G := horizontalEmbed (r • EuclideanSpace.single i₀ 1)
  have hnorm : homNorm g = r := by
    rw [homNorm_horizontalEmbed, norm_smul, Real.norm_of_nonneg hr_pos.le,
      PiLp.norm_single, norm_one, mul_one]
  have hg_in : g ∈ ball (1 : G) tile.rIn := by
    rw [mem_ball, dist_one_right, hnorm]; dsimp [r]; linarith
  have hg_out : g ∈ ball (1 : G) tile.rOut :=
    tile.tileSet_subset_ball (interior_subset (tile.ball_subset_interior hg_in))
  rw [mem_ball, dist_one_right, hnorm] at hg_out
  dsimp [r] at hg_out; linarith

/-- Strict positivity $0 < r_{\mathrm{out}}$ of the outer ball radius. -/
theorem rOut_pos : 0 < tile.rOut := tile.rIn_pos.trans_le tile.rIn_le_rOut

/-- Every first-generation subtile is contained in $T$. -/
theorem subtile_subset_tileSet (j : Fin tile.numPieces) : tile.subtile j ⊆ tile.tileSet := by
  rw [← tile.iUnion_subtile_eq]; exact subset_iUnion tile.subtile j

/-- Every subtile center $p_j$ lies in its own subtile $p_j \cdot \delta_{1/2}(T)$ and in $T$. -/
theorem centers_mem_subtile (j : Fin tile.numPieces) : tile.centers j ∈ tile.subtile j :=
  ⟨1, ⟨1, tile.one_mem_tileSet, HomogeneousGroup.dilation_apply_one (1 / 2)⟩, mul_one _⟩

theorem centers_mem_tileSet (j : Fin tile.numPieces) : tile.centers j ∈ tile.tileSet :=
  tile.subtile_subset_tileSet j (tile.centers_mem_subtile j)

/-- Equivalent expanded self-similarity $\bigcup_j q_j \cdot T = \delta_2(T)$. -/
theorem iUnion_expandedCenter_mul_tileSet :
    (⋃ j : Fin tile.numPieces, (tile.expandedCenter j * ·) '' tile.tileSet) =
      HomogeneousGroup.dilation 2 '' tile.tileSet := by
  have h2 : (0 : ℝ) < 2 := two_pos
  have hhalf : (1 / 2 : ℝ) = 2⁻¹ := one_div 2
  calc
    (⋃ j : Fin tile.numPieces, (tile.expandedCenter j * ·) '' tile.tileSet)
      = ⋃ j : Fin tile.numPieces, HomogeneousGroup.dilation 2 '' (tile.subtile j) := by
          refine iUnion_congr fun j ↦ ?_
          ext y; constructor
          · rintro ⟨x, hx, rfl⟩
            refine ⟨tile.centers j * HomogeneousGroup.dilation (1 / 2) x,
              ⟨_, ⟨x, hx, rfl⟩, rfl⟩, ?_⟩
            rw [HomogeneousGroup.dilation_mul h2, hhalf,
              HomogeneousGroup.dilation_dilation_inv h2, expandedCenter_def]
          · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
            refine ⟨x, hx, ?_⟩
            rw [HomogeneousGroup.dilation_mul h2, hhalf,
              HomogeneousGroup.dilation_dilation_inv h2, expandedCenter_def]
    _ = HomogeneousGroup.dilation 2 '' (⋃ j : Fin tile.numPieces, tile.subtile j) :=
          image_iUnion.symm
    _ = HomogeneousGroup.dilation 2 '' tile.tileSet := by
          rw [show (⋃ j, tile.subtile j) = _ from tile.iUnion_subtile_eq]

/-- Pairwise Haar-null overlap for expanded pieces $(q_i \cdot T) \cap (q_j \cdot T)$. -/
theorem haarMeasure_expandedCenter_inter {i j : Fin tile.numPieces} (hij : i ≠ j) :
    HomogeneousGroup.haarMeasure G
      (((tile.expandedCenter i * ·) '' tile.tileSet) ∩
        ((tile.expandedCenter j * ·) '' tile.tileSet)) = 0 := by
  have h2 : (0 : ℝ) < 2 := two_pos
  have hhalf : (1 / 2 : ℝ) = 2⁻¹ := one_div 2
  have himg : ∀ k : Fin tile.numPieces,
      (tile.expandedCenter k * ·) '' tile.tileSet =
        HomogeneousGroup.dilation 2 '' (tile.subtile k) := fun k ↦ by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨tile.centers k * HomogeneousGroup.dilation (1 / 2) x,
        ⟨_, ⟨x, hx, rfl⟩, rfl⟩, by
        rw [HomogeneousGroup.dilation_mul h2, hhalf, HomogeneousGroup.dilation_dilation_inv h2,
          expandedCenter_def]⟩
    · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
      exact ⟨x, hx, by
        rw [HomogeneousGroup.dilation_mul h2, hhalf, HomogeneousGroup.dilation_dilation_inv h2,
          expandedCenter_def]⟩
  have hinj : Injective (HomogeneousGroup.dilation (G := G) 2) :=
    (HomogeneousGroup.dilationHomeomorph (G := G) 2 h2).injective
  rw [himg i, himg j, ← image_inter hinj, HomogeneousGroup.haarMeasure_image_dilation h2,
    subtile_def, subtile_def, tile.haarMeasure_subtile_inter hij, mul_zero]

/-- `tileSet` is Borel measurable. -/
theorem measurableSet_tileSet : MeasurableSet tile.tileSet :=
  tile.isCompact_tileSet.isClosed.measurableSet

/-- Positive finite Haar measure $0 < \mu(T) < \infty$. -/
theorem haarMeasure_tileSet_pos : 0 < HomogeneousGroup.haarMeasure G tile.tileSet :=
  (isOpen_ball.measure_pos (HomogeneousGroup.haarMeasure G)
    ⟨1, mem_ball_self tile.rIn_pos⟩).trans_le
    (measure_mono (tile.ball_subset_interior.trans interior_subset))

theorem haarMeasure_tileSet_lt_top : HomogeneousGroup.haarMeasure G tile.tileSet < ⊤ :=
  tile.isCompact_tileSet.measure_lt_top

/-- Exact Haar measure of each first-generation subtile: $\mu(T_j) = 2^{-Q} \mu(T)$. -/
theorem haarMeasure_subtile (j : Fin tile.numPieces) :
    HomogeneousGroup.haarMeasure G (tile.subtile j) =
      ENNReal.ofReal ((1 / 2 : ℝ) ^ HomogeneousGroup.homDim G) *
        HomogeneousGroup.haarMeasure G tile.tileSet := by
  rw [subtile_def, image_mul_left, measure_preimage_mul,
    HomogeneousGroup.haarMeasure_image_dilation (by norm_num : (0 : ℝ) < 1 / 2)]

/-- Exact piece-count identity $(m : \mathbb{R}) = 2^Q$ deduced from self-similarity and null
overlaps. -/
theorem numPieces_eq_two_rpow_homDim :
    (tile.numPieces : ℝ) = (2 : ℝ) ^ HomogeneousGroup.homDim G := by
  have hmeas_sub : ∀ j : Fin tile.numPieces,
      NullMeasurableSet (tile.subtile j) (HomogeneousGroup.haarMeasure G) := fun j ↦
    ((tile.isCompact_tileSet.image (HomogeneousGroup.continuous_dilation (1 / 2))).image
      (continuous_const_mul _)).isClosed.measurableSet.nullMeasurableSet
  have hae : Pairwise (AEDisjoint (HomogeneousGroup.haarMeasure G) on tile.subtile) :=
    fun i j hij ↦ tile.haarMeasure_subtile_inter hij
  have hsum : HomogeneousGroup.haarMeasure G tile.tileSet =
      ∑ j : Fin tile.numPieces, HomogeneousGroup.haarMeasure G (tile.subtile j) := by
    have hunion : (⋃ j, tile.subtile j) = tile.tileSet := tile.iUnion_subtile_eq
    rw [← hunion, measure_iUnion₀ hae hmeas_sub, tsum_fintype]
  simp only [tile.haarMeasure_subtile, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← mul_assoc] at hsum
  have h1 : (1 : ℝ≥0∞) * HomogeneousGroup.haarMeasure G tile.tileSet =
      ((tile.numPieces : ℝ≥0∞) * ENNReal.ofReal ((1 / 2 : ℝ) ^ HomogeneousGroup.homDim G)) *
        HomogeneousGroup.haarMeasure G tile.tileSet := by
    rw [one_mul]; exact hsum
  have h2 : ((tile.numPieces : ℝ≥0∞) *
      ENNReal.ofReal ((1 / 2 : ℝ) ^ HomogeneousGroup.homDim G)) = 1 :=
    (ENNReal.mul_left_inj tile.haarMeasure_tileSet_pos.ne' tile.haarMeasure_tileSet_lt_top.ne).mp
      h1.symm
  have hhalf_pow : (1 / 2 : ℝ) ^ HomogeneousGroup.homDim G =
      ((2 : ℝ) ^ HomogeneousGroup.homDim G)⁻¹ := by
    rw [one_div, Real.inv_rpow two_pos.le]
  have hcast : (tile.numPieces : ℝ≥0∞) = ENNReal.ofReal (tile.numPieces : ℝ) :=
    (ENNReal.ofReal_natCast tile.numPieces).symm
  rw [hcast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_one] at h2
  have hreal : (tile.numPieces : ℝ) * ((1 / 2 : ℝ) ^ HomogeneousGroup.homDim G) = 1 := by
    have hnonneg : 0 ≤ (tile.numPieces : ℝ) * ((1 / 2 : ℝ) ^ HomogeneousGroup.homDim G) :=
      mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (by norm_num) _)
    exact (ENNReal.ofReal_eq_ofReal_iff hnonneg zero_le_one).mp h2
  rw [hhalf_pow] at hreal
  exact eq_of_mul_inv_eq_one hreal

/-- Translating a `CarnotDyadicTile G` on the left by any $\tau \in B(1, r_{\mathrm{in}} / 2)$
yields a new `CarnotDyadicTile G` with tile $\tau \cdot T$, shifted centers
$p'_j = \tau \cdot p_j \cdot \delta_{1/2}(\tau)^{-1}$, and inner radius $r_{\mathrm{in}} / 2$. -/
@[expose] noncomputable def translate (τ : G) (hτ : homNorm τ < tile.rIn / 2) :
    CarnotDyadicTile G where
  tileSet := (τ * ·) '' tile.tileSet
  numPieces := tile.numPieces
  numPieces_pos := tile.numPieces_pos
  centers j := τ * tile.centers j * (HomogeneousGroup.dilation (1 / 2 : ℝ) τ)⁻¹
  isCompact_tileSet := tile.isCompact_tileSet.image (continuous_const_mul τ)
  closure_interior_eq := by
    let h := Homeomorph.mulLeft τ
    change closure (interior (h '' tile.tileSet)) = h '' tile.tileSet
    rw [← h.image_interior, ← h.image_closure, tile.closure_interior_eq]
  rIn := tile.rIn / 2
  rOut := tile.rOut + tile.rIn / 2
  rIn_pos := half_pos tile.rIn_pos
  ball_subset_interior z hz := by
    let h := Homeomorph.mulLeft τ
    change z ∈ interior (h '' tile.tileSet)
    rw [← h.image_interior]
    refine ⟨τ⁻¹ * z, tile.ball_subset_interior ?_, mul_inv_cancel_left τ z⟩
    rw [mem_ball, dist_one_right] at hz ⊢
    calc homNorm (τ⁻¹ * z)
      _ ≤ homNorm τ⁻¹ + homNorm z := homNorm_mul_le _ _
      _ = homNorm τ + homNorm z := by rw [homNorm_inv]
      _ < tile.rIn / 2 + tile.rIn / 2 := add_lt_add hτ hz
      _ = tile.rIn := add_halves _
  tileSet_subset_ball := by
    rintro _ ⟨x, hx, rfl⟩
    have hx_lt : homNorm x < tile.rOut := by
      have hm := tile.tileSet_subset_ball hx; rwa [mem_ball, dist_one_right] at hm
    rw [mem_ball, dist_one_right]
    linarith [homNorm_mul_le τ x]
  iUnion_subtile_eq := by
    have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
    ext y; simp only [mem_iUnion, mem_image]
    constructor
    · rintro ⟨j, _, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
      refine ⟨tile.centers j * HomogeneousGroup.dilation (1 / 2) x,
        tile.subtile_subset_tileSet j ⟨_, ⟨x, hx, rfl⟩, rfl⟩, ?_⟩
      rw [HomogeneousGroup.dilation_mul hhalf]; group
    · rintro ⟨z, hz, rfl⟩
      rw [← tile.iUnion_subtile_eq, mem_iUnion] at hz
      obtain ⟨j, _, ⟨x, hx, rfl⟩, rfl⟩ := hz
      refine ⟨j, _, ⟨τ * x, ⟨x, hx, rfl⟩, rfl⟩, ?_⟩
      rw [HomogeneousGroup.dilation_mul hhalf]; group
  haarMeasure_frontier := by
    let h := Homeomorph.mulLeft τ
    change HomogeneousGroup.haarMeasure G (frontier (h '' tile.tileSet)) = 0
    rw [← h.image_frontier, show (h : G → G) = (τ * ·) from rfl, image_mul_left,
      measure_preimage_mul, tile.haarMeasure_frontier]
  haarMeasure_subtile_inter i j hij := by
    have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
    have hpiece : ∀ k : Fin tile.numPieces,
        ((τ * tile.centers k * (HomogeneousGroup.dilation (1 / 2 : ℝ) τ)⁻¹ * ·) ''
          (HomogeneousGroup.dilation (1 / 2 : ℝ) '' ((τ * ·) '' tile.tileSet))) =
          (τ * ·) '' (tile.subtile k) := fun k ↦ by
      ext y; simp only [mem_image, subtile_def]
      constructor
      · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
        exact ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩,
          by rw [HomogeneousGroup.dilation_mul hhalf]; group⟩
      · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
        exact ⟨_, ⟨τ * x, ⟨x, hx, rfl⟩, rfl⟩,
          by rw [HomogeneousGroup.dilation_mul hhalf]; group⟩
    rw [hpiece i, hpiece j, ← image_inter (mul_right_injective τ), image_mul_left,
      measure_preimage_mul, subtile_def, subtile_def, tile.haarMeasure_subtile_inter hij]

@[simp]
theorem translate_tileSet (τ : G) (hτ : homNorm τ < tile.rIn / 2) :
    (tile.translate τ hτ).tileSet = (τ * ·) '' tile.tileSet := rfl

@[simp]
theorem translate_numPieces (τ : G) (hτ : homNorm τ < tile.rIn / 2) :
    (tile.translate τ hτ).numPieces = tile.numPieces := rfl

@[simp]
theorem translate_centers (τ : G) (hτ : homNorm τ < tile.rIn / 2) (j : Fin tile.numPieces) :
    (tile.translate τ hτ).centers j =
      τ * tile.centers j * (HomogeneousGroup.dilation (1 / 2 : ℝ) τ)⁻¹ := rfl

@[simp]
theorem translate_rIn (τ : G) (hτ : homNorm τ < tile.rIn / 2) :
    (tile.translate τ hτ).rIn = tile.rIn / 2 := rfl

@[simp]
theorem translate_rOut (τ : G) (hτ : homNorm τ < tile.rIn / 2) :
    (tile.translate τ hτ).rOut = tile.rOut + tile.rIn / 2 := rfl

/-! ### 2. Multiscale Dyadic Subtile Hierarchy -/

/-- Center $c_k(w) \in G$ of the generation-$k$ dyadic subtile indexed by a word
$w : \mathrm{Fin}\,k \to \mathrm{Fin}\,m$. -/
@[expose] noncomputable def dyadicCenter : (k : ℕ) → (Fin k → Fin tile.numPieces) → G
  | 0, _ => 1
  | k + 1, w =>
      tile.centers (w 0) *
        HomogeneousGroup.dilation (1 / 2 : ℝ) (dyadicCenter k (fun i ↦ w i.succ))

/-- Generation-$k$ dyadic subtile $Q_k(w) = c_k(w) \cdot \delta_{2^{-k}}(T) \subseteq T$. -/
@[expose] noncomputable def dyadicTile (k : ℕ) (w : Fin k → Fin tile.numPieces) : Set G :=
  (tile.dyadicCenter k w * ·) '' (HomogeneousGroup.dilation ((1 / 2 : ℝ) ^ k) '' tile.tileSet)

theorem dyadicTile_def (k : ℕ) (w : Fin k → Fin tile.numPieces) :
    tile.dyadicTile k w =
      (tile.dyadicCenter k w * ·) ''
        (HomogeneousGroup.dilation ((1 / 2 : ℝ) ^ k) '' tile.tileSet) := rfl

@[simp]
theorem dyadicCenter_zero (w : Fin 0 → Fin tile.numPieces) : tile.dyadicCenter 0 w = 1 := rfl

@[simp]
theorem dyadicCenter_succ (k : ℕ) (w : Fin (k + 1) → Fin tile.numPieces) :
    tile.dyadicCenter (k + 1) w =
      tile.centers (w 0) *
        HomogeneousGroup.dilation (1 / 2 : ℝ) (tile.dyadicCenter k (fun i ↦ w i.succ)) := rfl

@[simp]
theorem dyadicTile_zero (w : Fin 0 → Fin tile.numPieces) :
    tile.dyadicTile 0 w = tile.tileSet := by
  simp [dyadicTile]

/-- Recursive decomposition of `dyadicTile (k + 1) w` under `p_{w 0} * δ_{1/2}(·)`. -/
theorem dyadicTile_succ (k : ℕ) (w : Fin (k + 1) → Fin tile.numPieces) :
    tile.dyadicTile (k + 1) w =
      (tile.centers (w 0) * ·) ''
        (HomogeneousGroup.dilation (1 / 2 : ℝ) '' tile.dyadicTile k (fun i ↦ w i.succ)) := by
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have hr : (0 : ℝ) < (1 / 2 : ℝ) ^ k := pow_pos hhalf k
  ext y; simp only [dyadicTile, dyadicCenter_succ, mem_image]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨_, ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩, ?_⟩
    rw [HomogeneousGroup.dilation_mul hhalf, HomogeneousGroup.dilation_dilation hhalf hr,
      pow_succ', mul_assoc]
  · rintro ⟨_, ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    refine ⟨_, ⟨x, hx, rfl⟩, ?_⟩
    rw [HomogeneousGroup.dilation_mul hhalf, HomogeneousGroup.dilation_dilation hhalf hr,
      pow_succ', mul_assoc]

/-- Every generation-$k$ dyadic subtile is compact. -/
theorem isCompact_dyadicTile (k : ℕ) (w : Fin k → Fin tile.numPieces) :
    IsCompact (tile.dyadicTile k w) :=
  (tile.isCompact_tileSet.image (HomogeneousGroup.continuous_dilation _)).image
    (continuous_const_mul _)

/-- Inscribed homogeneous ball $B(c_k(w), r_{\mathrm{in}} 2^{-k}) \subseteq
\mathrm{int}(Q_k(w))$. -/
theorem ball_subset_interior_dyadicTile (k : ℕ) (w : Fin k → Fin tile.numPieces) :
    ball (tile.dyadicCenter k w) (tile.rIn * (1 / 2 : ℝ) ^ k) ⊆
      interior (tile.dyadicTile k w) := by
  have hr : (0 : ℝ) < (1 / 2 : ℝ) ^ k := pow_pos (by norm_num) k
  let h₁ := HomogeneousGroup.dilationHomeomorph (G := G) ((1 / 2 : ℝ) ^ k) hr
  let h₂ := Homeomorph.mulLeft (tile.dyadicCenter k w)
  intro z hz
  change z ∈ interior (h₂ '' (h₁ '' tile.tileSet))
  rw [← h₂.image_interior, ← h₁.image_interior]
  refine ⟨_, ⟨HomogeneousGroup.dilation (((1 / 2 : ℝ) ^ k)⁻¹)
      ((tile.dyadicCenter k w)⁻¹ * z),
    tile.ball_subset_interior ?_, HomogeneousGroup.dilation_dilation_inv hr _⟩,
    mul_inv_cancel_left _ _⟩
  rw [mem_ball, dist_one_right, homNorm_dilation (inv_pos.mpr hr).le, ← dist_eq_homNorm,
    dist_comm]
  rw [mem_ball] at hz
  exact (inv_mul_lt_iff₀ hr).mpr (by linarith)

/-- Circumscribed homogeneous ball $Q_k(w) \subseteq B(c_k(w), r_{\mathrm{out}} 2^{-k})$. -/
theorem dyadicTile_subset_ball (k : ℕ) (w : Fin k → Fin tile.numPieces) :
    tile.dyadicTile k w ⊆ ball (tile.dyadicCenter k w) (tile.rOut * (1 / 2 : ℝ) ^ k) := by
  have hr_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ k := pow_pos (by norm_num) k
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  have hx_lt : homNorm x < tile.rOut := by
    have hm := tile.tileSet_subset_ball hx; rwa [mem_ball, dist_one_right] at hm
  rw [mem_ball, dist_comm, dist_eq_homNorm, inv_mul_cancel_left, homNorm_dilation hr_pos.le,
    mul_comm]
  exact mul_lt_mul_of_pos_right hx_lt hr_pos

/-- Haar nullity of the frontier $\partial Q_k(w)$ at every generation $k$. -/
theorem haarMeasure_frontier_dyadicTile (k : ℕ) (w : Fin k → Fin tile.numPieces) :
    HomogeneousGroup.haarMeasure G (frontier (tile.dyadicTile k w)) = 0 := by
  have hr : (0 : ℝ) < (1 / 2 : ℝ) ^ k := pow_pos (by norm_num) k
  let h₁ := HomogeneousGroup.dilationHomeomorph (G := G) ((1 / 2 : ℝ) ^ k) hr
  let h₂ := Homeomorph.mulLeft (tile.dyadicCenter k w)
  change HomogeneousGroup.haarMeasure G (frontier (h₂ '' (h₁ '' tile.tileSet))) = 0
  rw [← h₂.image_frontier, ← h₁.image_frontier,
    show (h₂ : G → G) = (tile.dyadicCenter k w * ·) from rfl, image_mul_left,
    measure_preimage_mul,
    show (h₁ : G → G) = HomogeneousGroup.dilation ((1 / 2 : ℝ) ^ k) from rfl,
    HomogeneousGroup.haarMeasure_image_dilation hr, tile.haarMeasure_frontier, mul_zero]

/-- Exact Haar measure scaling $\mu(Q_k(w)) = (2^{-k})^Q \mu(T)$. -/
theorem haarMeasure_dyadicTile (k : ℕ) (w : Fin k → Fin tile.numPieces) :
    HomogeneousGroup.haarMeasure G (tile.dyadicTile k w) =
      ENNReal.ofReal (((1 / 2 : ℝ) ^ k) ^ HomogeneousGroup.homDim G) *
        HomogeneousGroup.haarMeasure G tile.tileSet := by
  have hr : (0 : ℝ) < (1 / 2 : ℝ) ^ k := pow_pos (by norm_num) k
  rw [dyadicTile, image_mul_left, measure_preimage_mul,
    HomogeneousGroup.haarMeasure_image_dilation hr]

/-- Appending a child index `j` (`Fin.snoc w j`) shifts `dyadicCenter` by `δ_{2^{-k}}(p_j)`. -/
theorem dyadicCenter_snoc (k : ℕ) (w : Fin k → Fin tile.numPieces) (j : Fin tile.numPieces) :
    tile.dyadicCenter (k + 1) (Fin.snoc w j) =
      tile.dyadicCenter k w * HomogeneousGroup.dilation ((1 / 2 : ℝ) ^ k) (tile.centers j) := by
  induction k with
  | zero =>
      have hw0 : Fin.snoc (α := fun _ : Fin 1 ↦ Fin tile.numPieces) w j 0 = j := rfl
      simp [dyadicCenter, hw0]
  | succ k ih =>
      have h0 : Fin.snoc (α := fun _ : Fin (k + 2) ↦ Fin tile.numPieces) w j 0 = w 0 := by
        change Fin.snoc (α := fun _ : Fin (k + 2) ↦ Fin tile.numPieces) w j
          (Fin.castSucc 0) = w 0
        exact Fin.snoc_castSucc (α := fun _ : Fin (k + 2) ↦ Fin tile.numPieces) j w 0
      have htail : (fun i : Fin (k + 1) ↦
          Fin.snoc (α := fun _ : Fin (k + 2) ↦ Fin tile.numPieces) w j i.succ) =
          Fin.snoc (α := fun _ : Fin (k + 1) ↦ Fin tile.numPieces)
            (fun i : Fin k ↦ w i.succ) j := by
        ext i
        by_cases hi : i.val < k
        · simp [Fin.snoc, hi, Fin.succ, Fin.castLT]
        · simp [Fin.snoc, hi]
      have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
      have hr : (0 : ℝ) < (1 / 2 : ℝ) ^ k := pow_pos hhalf k
      rw [dyadicCenter_succ, h0, htail, ih, HomogeneousGroup.dilation_mul hhalf,
        HomogeneousGroup.dilation_dilation hhalf hr, ← pow_succ', ← mul_assoc,
        ← dyadicCenter_succ]

/-- Each dyadic tile $Q_k(w)$ decomposes into its $m$ child subtiles
$Q_{k+1}(\mathrm{snoc}\,w\,j)$. -/
theorem iUnion_dyadicTile_snoc (k : ℕ) (w : Fin k → Fin tile.numPieces) :
    (⋃ j : Fin tile.numPieces, tile.dyadicTile (k + 1) (Fin.snoc w j)) = tile.dyadicTile k w := by
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have hr : (0 : ℝ) < (1 / 2 : ℝ) ^ k := pow_pos hhalf k
  calc
    (⋃ j : Fin tile.numPieces, tile.dyadicTile (k + 1) (Fin.snoc w j))
      = ⋃ j : Fin tile.numPieces,
          (tile.dyadicCenter k w * ·) ''
            (HomogeneousGroup.dilation ((1 / 2 : ℝ) ^ k) '' tile.subtile j) := by
          refine iUnion_congr fun j ↦ ?_
          ext y; simp only [dyadicTile, dyadicCenter_snoc, subtile_def, mem_image]
          constructor
          · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
            refine ⟨_, ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩, ?_⟩
            rw [HomogeneousGroup.dilation_mul hr, HomogeneousGroup.dilation_dilation hr hhalf,
              pow_succ, mul_assoc]
          · rintro ⟨_, ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩, rfl⟩
            refine ⟨_, ⟨x, hx, rfl⟩, ?_⟩
            rw [HomogeneousGroup.dilation_mul hr, HomogeneousGroup.dilation_dilation hr hhalf,
              pow_succ, mul_assoc]
    _ = (tile.dyadicCenter k w * ·) ''
          (HomogeneousGroup.dilation ((1 / 2 : ℝ) ^ k) '' (⋃ j, tile.subtile j)) := by
          rw [image_iUnion, image_iUnion]
    _ = tile.dyadicTile k w := by
          rw [show (⋃ j, tile.subtile j) = _ from tile.iUnion_subtile_eq]; rfl

/-- Child nesting $Q_{k+1}(\mathrm{snoc}\,w\,j) \subseteq Q_k(w)$. -/
theorem dyadicTile_snoc_subset (k : ℕ) (w : Fin k → Fin tile.numPieces)
    (j : Fin tile.numPieces) :
    tile.dyadicTile (k + 1) (Fin.snoc w j) ⊆ tile.dyadicTile k w := by
  rw [← tile.iUnion_dyadicTile_snoc k w]
  exact subset_iUnion (fun j ↦ tile.dyadicTile (k + 1) (Fin.snoc w j)) j

/-- The generation-$k$ subtiles cover $T$. -/
theorem iUnion_dyadicTile_eq (k : ℕ) :
    (⋃ w : Fin k → Fin tile.numPieces, tile.dyadicTile k w) = tile.tileSet := by
  induction k with
  | zero =>
      ext x; simp
  | succ k ih =>
      have hdecomp : (⋃ w : Fin (k + 1) → Fin tile.numPieces, tile.dyadicTile (k + 1) w) =
          ⋃ (w' : Fin k → Fin tile.numPieces) (j : Fin tile.numPieces),
            tile.dyadicTile (k + 1) (Fin.snoc w' j) := by
        ext x; simp only [mem_iUnion]
        exact ⟨fun ⟨w, hw⟩ ↦ ⟨Fin.init w, w (Fin.last k), by rwa [Fin.snoc_init_self]⟩,
          fun ⟨w', j, hw⟩ ↦ ⟨Fin.snoc w' j, hw⟩⟩
      rw [hdecomp, iUnion_congr fun w' ↦ tile.iUnion_dyadicTile_snoc k w', ih]

theorem dyadicTile_subset_tileSet (k : ℕ) (w : Fin k → Fin tile.numPieces) :
    tile.dyadicTile k w ⊆ tile.tileSet := by
  rw [← tile.iUnion_dyadicTile_eq k]; exact subset_iUnion (tile.dyadicTile k) w

/-- Every dyadic center $c_k(w)$ lies in its own dyadic tile $Q_k(w)$ and hence in $T$. -/
theorem dyadicCenter_mem_dyadicTile (k : ℕ) (w : Fin k → Fin tile.numPieces) :
    tile.dyadicCenter k w ∈ tile.dyadicTile k w :=
  ⟨1, ⟨1, tile.one_mem_tileSet, HomogeneousGroup.dilation_apply_one _⟩, mul_one _⟩

theorem dyadicCenter_mem_tileSet (k : ℕ) (w : Fin k → Fin tile.numPieces) :
    tile.dyadicCenter k w ∈ tile.tileSet :=
  tile.dyadicTile_subset_tileSet k w (tile.dyadicCenter_mem_dyadicTile k w)

/-- Pairwise Haar-null overlap of distinct generation-$k$ dyadic subtiles. -/
theorem haarMeasure_dyadicTile_inter_eq_zero (k : ℕ) {w₁ w₂ : Fin k → Fin tile.numPieces}
    (hne : w₁ ≠ w₂) :
    HomogeneousGroup.haarMeasure G (tile.dyadicTile k w₁ ∩ tile.dyadicTile k w₂) = 0 := by
  induction k with
  | zero => exact absurd (Subsingleton.elim w₁ w₂) hne
  | succ k ih =>
      have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
      have hinj : Injective (HomogeneousGroup.dilation (G := G) (1 / 2)) :=
        (HomogeneousGroup.dilationHomeomorph (G := G) (1 / 2) hhalf).injective
      by_cases h0 : w₁ 0 = w₂ 0
      · have htail_ne : (fun i : Fin k ↦ w₁ i.succ) ≠ (fun i : Fin k ↦ w₂ i.succ) := by
          intro heq; apply hne; ext i; cases i using Fin.cases with
          | zero => exact congrArg Fin.val h0
          | succ i => exact congrArg Fin.val (congrFun heq i)
        rw [tile.dyadicTile_succ k w₁, tile.dyadicTile_succ k w₂, h0,
          ← image_inter (mul_right_injective _), ← image_inter hinj,
          image_mul_left, measure_preimage_mul,
          HomogeneousGroup.haarMeasure_image_dilation hhalf, ih htail_ne, mul_zero]
      · refine measure_mono_null ?_ (tile.haarMeasure_subtile_inter h0)
        refine inter_subset_inter ?_ ?_
        · rw [tile.dyadicTile_succ k w₁]
          exact image_mono (image_mono (tile.dyadicTile_subset_tileSet k _))
        · rw [tile.dyadicTile_succ k w₂]
          exact image_mono (image_mono (tile.dyadicTile_subset_tileSet k _))

end CarnotDyadicTile

end DyadicTileDefs

/-! ### 3. Unconditional Euclidean Cube Witness -/

section EuclideanWitness

/-- Any coordinate hyperplane `{u : Fin n → ℝ | u i = c}` has Lebesgue volume zero. -/
private theorem volume_coordHyperplane_eq_zero {n : ℕ} (i : Fin n) (c : ℝ) :
    (volume : Measure (Fin n → ℝ)) {u : Fin n → ℝ | u i = c} = 0 := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) i
      have hmp : MeasurePreserving e volume volume :=
        volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) i
      have hpre : {u : Fin (m + 1) → ℝ | u i = c} = e ⁻¹' ({c} ×ˢ univ) := by
        ext u; simp [e, MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]
      rw [hpre, hmp.measure_preimage
          ((measurableSet_singleton c).prod MeasurableSet.univ).nullMeasurableSet,
        Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]

/-- Equivalence `Fin (2 ^ n) ≃ (Fin n → Bool)`. -/
@[expose] noncomputable def finTwoPowEquiv (n : ℕ) : Fin (2 ^ n) ≃ (Fin n → Bool) :=
  (Fintype.equivFinOfCardEq (by simp)).symm

/-- Centered unit cube $[-2^{-1}, 2^{-1}]^n$ in `Multiplicative (EuclideanSpace ℝ (Fin n))`. -/
@[expose] noncomputable def euclUnitCube (n : ℕ) :
    Set (Multiplicative (EuclideanSpace ℝ (Fin n))) :=
  (euclideanCoords n) ⁻¹' Set.pi univ (fun _ : Fin n ↦ Icc (-1 / 2 : ℝ) (1 / 2))

/-- Dyadic orthant center in `Multiplicative (EuclideanSpace ℝ (Fin n))` with coordinates
$\pm 4^{-1}$ indexed by `Fin (2 ^ n)`. -/
@[expose] noncomputable def euclOrthantCenter (n : ℕ) (j : Fin (2 ^ n)) :
    Multiplicative (EuclideanSpace ℝ (Fin n)) :=
  (euclideanCoords n).symm fun i ↦ if finTwoPowEquiv n j i then (1 / 4 : ℝ) else (-1 / 4 : ℝ)

/-- Every Euclidean Carnot group `Multiplicative (EuclideanSpace ℝ (Fin n))` ($n \ge 1$) admits an
explicit self-similar dyadic tile given by the centered unit cube $[-2^{-1}, 2^{-1}]^n$ and its
$2^n$ orthant centers $\{\pm 4^{-1}\}^n$. -/
@[expose] noncomputable def euclideanCarnotDyadicTile (n : ℕ) [Fact (1 ≤ n)] :
    CarnotDyadicTile (Multiplicative (EuclideanSpace ℝ (Fin n))) where
  tileSet := euclUnitCube n
  numPieces := 2 ^ n
  numPieces_pos := pow_pos two_pos n
  centers := euclOrthantCenter n
  isCompact_tileSet := by
    have heq : euclUnitCube n =
        (euclideanCoords n).symm '' Set.pi univ (fun _ : Fin n ↦ Icc (-1 / 2 : ℝ) (1 / 2)) := by
      ext x
      refine ⟨fun hx ↦ ⟨euclideanCoords n x, hx,
        (euclideanCoords n).symm_apply_apply x⟩, ?_⟩
      rintro ⟨u, hu, rfl⟩
      change (euclideanCoords n) ((euclideanCoords n).symm u) ∈
        Set.pi univ (fun _ : Fin n ↦ Icc (-1 / 2 : ℝ) (1 / 2))
      simpa using hu
    rw [heq]
    exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image (euclideanCoords n).symm.continuous
  closure_interior_eq := by
    change closure (interior ((euclideanCoords n) ⁻¹' _)) = (euclideanCoords n) ⁻¹' _
    rw [← (euclideanCoords n).preimage_interior, ← (euclideanCoords n).preimage_closure]
    congr 1
    rw [interior_pi_set finite_univ]
    ext u
    constructor
    · intro hcl i _
      have hcl_i : u i ∈ closure (Ioo (-1 / 2 : ℝ) (1 / 2)) := by
        rw [Metric.mem_closure_iff]; intro ε hε
        obtain ⟨v, hv_ioo, hv_dist⟩ := Metric.mem_closure_iff.mp hcl ε hε
        have hvi : v i ∈ Ioo (-1 / 2 : ℝ) (1 / 2) := by
          have hm := hv_ioo i (mem_univ i); rwa [interior_Icc] at hm
        exact ⟨v i, hvi, (dist_le_pi_dist u v i).trans_lt hv_dist⟩
      rwa [closure_Ioo (by norm_num)] at hcl_i
    · intro hu
      rw [Metric.mem_closure_iff]; intro ε hε
      have hcl_i : ∀ i : Fin n, ∃ t ∈ Ioo (-1 / 2 : ℝ) (1 / 2), dist (u i) t < ε / 2 := by
        intro i
        have hm : u i ∈ closure (Ioo (-1 / 2 : ℝ) (1 / 2)) := by
          rw [closure_Ioo (by norm_num)]; exact hu i (mem_univ i)
        exact Metric.mem_closure_iff.mp hm (ε / 2) (half_pos hε)
      choose v hv_mem hv_dist using hcl_i
      refine ⟨v, fun i _ ↦ ?_,
        ((dist_pi_le_iff (half_pos hε).le).mpr fun i ↦
          (hv_dist i).le).trans_lt (half_lt_self hε)⟩
      rw [interior_Icc]; exact hv_mem i
  rIn := 1 / 2
  rOut := (n : ℝ) + 1
  rIn_pos := by norm_num
  ball_subset_interior x hx := by
    change x ∈ interior ((euclideanCoords n) ⁻¹' _)
    rw [← (euclideanCoords n).preimage_interior, interior_pi_set finite_univ]
    intro i _
    have hnorm : ‖Multiplicative.toAdd x‖ < 1 / 2 := by
      simpa [mem_ball, dist_one_right, homNorm_def] using hx
    have hlt := abs_lt.mp ((PiLp.norm_apply_le (Multiplicative.toAdd x) i).trans_lt hnorm)
    change (Multiplicative.toAdd x).ofLp i ∈ interior (Icc (-1 / 2 : ℝ) (1 / 2))
    rw [interior_Icc]
    exact ⟨by linarith [hlt.1], hlt.2⟩
  tileSet_subset_ball x hx := by
    rw [mem_ball, dist_one_right]
    have hnorm_eq : homNorm x = ‖Multiplicative.toAdd x‖ := by
      rw [homNorm_def]; exact dist_zero_left (Multiplicative.toAdd x)
    rw [hnorm_eq]
    have hsq : ‖Multiplicative.toAdd x‖ ^ 2 ≤ (n : ℝ) := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ i : Fin n, ‖(Multiplicative.toAdd x).ofLp i‖ ^ 2
        _ ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
            have hxi : (Multiplicative.toAdd x).ofLp i ∈ Icc (-1 / 2 : ℝ) (1 / 2) :=
              hx i (mem_univ i)
            rw [Real.norm_eq_abs, sq_abs]
            nlinarith [hxi.1, hxi.2]
        _ = (n : ℝ) := by simp
    have hle : ‖Multiplicative.toAdd x‖ ≤ (n : ℝ) + 1 / 2 := by
      nlinarith [sq_nonneg ‖Multiplicative.toAdd x‖,
        sq_nonneg (‖Multiplicative.toAdd x‖ - 1 / 2), Nat.cast_nonneg (α := ℝ) n]
    linarith
  iUnion_subtile_eq := by
    ext x
    simp only [mem_iUnion, mem_image]
    constructor
    · rintro ⟨j, _, ⟨y, hy, rfl⟩, rfl⟩ i _
      have hyi : (Multiplicative.toAdd y).ofLp i ∈ Icc (-1 / 2 : ℝ) (1 / 2) := hy i (mem_univ i)
      have hcoord : (euclideanCoords n (euclOrthantCenter n j *
          HomogeneousGroup.dilation (1 / 2) y)) i =
          (if finTwoPowEquiv n j i then (1 / 4 : ℝ) else -1 / 4) +
            (1 / 2 : ℝ) * (Multiplicative.toAdd y).ofLp i := by
        change (Multiplicative.toAdd (euclOrthantCenter n j)).ofLp i +
          (Multiplicative.toAdd (HomogeneousGroup.dilation (1 / 2) y)).ofLp i = _
        rw [toAdd_dilation_euclidean]; rfl
      change (euclideanCoords n _) i ∈ Icc (-1 / 2 : ℝ) (1 / 2)
      rw [hcoord]; split_ifs <;> constructor <;> linarith [hyi.1, hyi.2]
    · intro hx
      let ω : Fin n → Bool := fun i ↦ decide (0 ≤ (Multiplicative.toAdd x).ofLp i)
      let j : Fin (2 ^ n) := (finTwoPowEquiv n).symm ω
      have hjω : finTwoPowEquiv n j = ω := (finTwoPowEquiv n).apply_symm_apply ω
      let y : Multiplicative (EuclideanSpace ℝ (Fin n)) :=
        (euclideanCoords n).symm fun i ↦
          2 * ((Multiplicative.toAdd x).ofLp i - if ω i then (1 / 4 : ℝ) else -1 / 4)
      refine ⟨j, HomogeneousGroup.dilation (1 / 2) y, ⟨y, fun i _ ↦ ?_, rfl⟩, ?_⟩
      · have hxi : (Multiplicative.toAdd x).ofLp i ∈ Icc (-1 / 2 : ℝ) (1 / 2) :=
          hx i (mem_univ i)
        change 2 * ((Multiplicative.toAdd x).ofLp i - if ω i then (1 / 4 : ℝ) else -1 / 4) ∈
          Icc (-1 / 2 : ℝ) (1 / 2)
        by_cases hnonneg : 0 ≤ (Multiplicative.toAdd x).ofLp i
        · have hωi : ω i = true := decide_eq_true hnonneg
          rw [hωi]; simp only [↓reduceIte]; constructor <;> linarith [hxi.2]
        · have hωi : ω i = false := decide_eq_false hnonneg
          rw [hωi]; simp only [Bool.false_eq_true, ↓reduceIte]
          constructor <;> linarith [hxi.1]
      · apply (euclideanCoords n).injective; ext i
        have hcoord : (euclideanCoords n (euclOrthantCenter n j *
            HomogeneousGroup.dilation (1 / 2) y)) i =
            (if finTwoPowEquiv n j i then (1 / 4 : ℝ) else -1 / 4) +
              (1 / 2 : ℝ) *
                (2 * ((Multiplicative.toAdd x).ofLp i -
                  if ω i then (1 / 4 : ℝ) else -1 / 4)) := by
          change (Multiplicative.toAdd (euclOrthantCenter n j)).ofLp i +
            (Multiplicative.toAdd (HomogeneousGroup.dilation (1 / 2) y)).ofLp i = _
          rw [toAdd_dilation_euclidean]; rfl
        rw [hcoord, hjω]; change _ = (Multiplicative.toAdd x).ofLp i; ring
  haarMeasure_frontier := by
    have hcoords : (HomogeneousGroup.coords (G := Multiplicative (EuclideanSpace ℝ (Fin n)))) =
        euclideanCoords n := rfl
    rw [HomogeneousGroup.haarMeasure_def, hcoords,
      Measure.map_apply (euclideanCoords n).symm.continuous.measurable
        isClosed_frontier.measurableSet]
    refine measure_mono_null ?_
      (measure_iUnion_null fun i : Fin n ↦
        measure_union_null (volume_coordHyperplane_eq_zero i (-1 / 2))
          (volume_coordHyperplane_eq_zero i (1 / 2)))
    intro u hu
    change (euclideanCoords n).symm u ∈ frontier ((euclideanCoords n) ⁻¹' _) at hu
    rw [← (euclideanCoords n).preimage_frontier] at hu
    have hcl : u ∈ Set.pi univ (fun _ : Fin n ↦ Icc (-1 / 2 : ℝ) (1 / 2)) := by
      have hm := hu.1
      rwa [(isClosed_set_pi fun _ _ ↦ isClosed_Icc).closure_eq] at hm
    have hnot_int : ¬ ∀ i : Fin n, u i ∈ Ioo (-1 / 2 : ℝ) (1 / 2) := by
      intro hall; apply hu.2
      rw [interior_pi_set finite_univ]
      intro i _; rw [interior_Icc]; exact hall i
    push Not at hnot_int
    obtain ⟨i, hi_not⟩ := hnot_int
    have hi_icc := hcl i (mem_univ i)
    rw [mem_iUnion]; refine ⟨i, ?_⟩
    by_cases h1 : u i = -1 / 2
    · exact Or.inl h1
    · refine Or.inr (le_antisymm hi_icc.2 ?_)
      by_contra hlt; push Not at hlt
      exact hi_not ⟨lt_of_le_of_ne hi_icc.1 (Ne.symm h1), hlt⟩
  haarMeasure_subtile_inter j₁ j₂ hne := by
    have hcoords : (HomogeneousGroup.coords (G := Multiplicative (EuclideanSpace ℝ (Fin n)))) =
        euclideanCoords n := rfl
    have hω_ne : finTwoPowEquiv n j₁ ≠ finTwoPowEquiv n j₂ :=
      fun h ↦ hne ((finTwoPowEquiv n).injective h)
    have hex_i : ∃ i : Fin n, finTwoPowEquiv n j₁ i ≠ finTwoPowEquiv n j₂ i := by
      by_contra hall; push Not at hall; exact hω_ne (funext hall)
    obtain ⟨i₀, hi₀⟩ := hex_i
    have hcube_closed : IsClosed (euclUnitCube n) :=
      (isClosed_set_pi fun _ _ ↦ isClosed_Icc).preimage (euclideanCoords n).continuous
    have hpiece_closed : ∀ j : Fin (2 ^ n),
        IsClosed ((euclOrthantCenter n j * ·) ''
          (HomogeneousGroup.dilation (1 / 2 : ℝ) '' euclUnitCube n)) := fun j ↦
      ((Homeomorph.mulLeft (euclOrthantCenter n j)).isClosed_image.mpr
        ((HomogeneousGroup.dilationHomeomorph (1 / 2) (by norm_num)).isClosed_image.mpr
          hcube_closed))
    rw [HomogeneousGroup.haarMeasure_def, hcoords,
      Measure.map_apply (euclideanCoords n).symm.continuous.measurable
        ((hpiece_closed j₁).inter (hpiece_closed j₂)).measurableSet]
    refine measure_mono_null ?_ (volume_coordHyperplane_eq_zero i₀ 0)
    rintro u ⟨⟨_, ⟨y₁, hy₁, rfl⟩, hy₁_eq⟩,
      ⟨_, ⟨y₂, hy₂, rfl⟩, hy₂_eq⟩⟩
    have hc1 : u i₀ = (if finTwoPowEquiv n j₁ i₀ then (1 / 4 : ℝ) else -1 / 4) +
        (1 / 2 : ℝ) * (Multiplicative.toAdd y₁).ofLp i₀ := by
      have h := congrFun (congrArg (euclideanCoords n) hy₁_eq.symm) i₀
      rw [Homeomorph.apply_symm_apply] at h
      exact h.trans (by
        change (Multiplicative.toAdd (euclOrthantCenter n j₁)).ofLp i₀ +
          (Multiplicative.toAdd (HomogeneousGroup.dilation (1 / 2) y₁)).ofLp i₀ = _
        rw [toAdd_dilation_euclidean]; rfl)
    have hc2 : u i₀ = (if finTwoPowEquiv n j₂ i₀ then (1 / 4 : ℝ) else -1 / 4) +
        (1 / 2 : ℝ) * (Multiplicative.toAdd y₂).ofLp i₀ := by
      have h := congrFun (congrArg (euclideanCoords n) hy₂_eq.symm) i₀
      rw [Homeomorph.apply_symm_apply] at h
      exact h.trans (by
        change (Multiplicative.toAdd (euclOrthantCenter n j₂)).ofLp i₀ +
          (Multiplicative.toAdd (HomogeneousGroup.dilation (1 / 2) y₂)).ofLp i₀ = _
        rw [toAdd_dilation_euclidean]; rfl)
    have hy₁_mem : (Multiplicative.toAdd y₁).ofLp i₀ ∈ Icc (-1 / 2 : ℝ) (1 / 2) :=
      hy₁ i₀ (mem_univ i₀)
    have hy₂_mem : (Multiplicative.toAdd y₂).ofLp i₀ ∈ Icc (-1 / 2 : ℝ) (1 / 2) :=
      hy₂ i₀ (mem_univ i₀)
    change u i₀ = 0
    cases hb₁ : finTwoPowEquiv n j₁ i₀ <;> cases hb₂ : finTwoPowEquiv n j₂ i₀
    · exact absurd (hb₁.trans hb₂.symm) hi₀
    · rw [hb₁] at hc1; rw [hb₂] at hc2
      simp only [Bool.false_eq_true, ↓reduceIte] at hc1 hc2
      linarith [hy₁_mem.2, hy₂_mem.1]
    · rw [hb₁] at hc1; rw [hb₂] at hc2
      simp only [Bool.false_eq_true, ↓reduceIte] at hc1 hc2
      linarith [hy₁_mem.1, hy₂_mem.2]
    · exact absurd (hb₁.trans hb₂.symm) hi₀

/-- Every Euclidean Carnot group `Multiplicative (EuclideanSpace ℝ (Fin n))` ($n \ge 1$) satisfies
`HasCarnotDyadicTiling`. -/
theorem hasCarnotDyadicTiling_euclidean (n : ℕ) [Fact (1 ≤ n)] :
    HasCarnotDyadicTiling (Multiplicative (EuclideanSpace ℝ (Fin n))) :=
  ⟨euclideanCarnotDyadicTile n⟩

end EuclideanWitness

/-! ### 4. Scaled Forward–Backward Stability and Non-Degenerate Tile Translations -/

section SubtileReachability

variable {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CarnotGroup G]

/-- **Global injectivity** of $\tau \mapsto \tau^{-1} \delta_r(\tau)$ on any Carnot group $G$ for
$0 \le r < 1$: if $\tau_1^{-1} \delta_r(\tau_1) = \tau_2^{-1} \delta_r(\tau_2)$, then
$\tau_1 = \tau_2$. -/
theorem inj_inv_mul_dilation {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Injective (fun τ : G ↦ τ⁻¹ * HomogeneousGroup.dilation r τ) := by
  intro τ₁ τ₂ heq
  change τ₁⁻¹ * HomogeneousGroup.dilation r τ₁ =
    τ₂⁻¹ * HomogeneousGroup.dilation r τ₂ at heq
  rcases hr0.eq_or_lt with rfl | hr_pos
  · simp only [HomogeneousGroup.dilation_zero, mul_one, inv_inj] at heq; exact heq
  · have hfix : τ₂ * τ₁⁻¹ = HomogeneousGroup.dilation r (τ₂ * τ₁⁻¹) := by
      rw [HomogeneousGroup.dilation_mul hr_pos, HomogeneousGroup.dilation_inv hr_pos]
      calc τ₂ * τ₁⁻¹
        _ = τ₂ * (τ₁⁻¹ * HomogeneousGroup.dilation r τ₁) *
              (HomogeneousGroup.dilation r τ₁)⁻¹ := by group
        _ = τ₂ * (τ₂⁻¹ * HomogeneousGroup.dilation r τ₂) *
              (HomogeneousGroup.dilation r τ₁)⁻¹ := by rw [heq]
        _ = HomogeneousGroup.dilation r τ₂ * (HomogeneousGroup.dilation r τ₁)⁻¹ := by group
    have hnorm : homNorm (τ₂ * τ₁⁻¹) = r * homNorm (τ₂ * τ₁⁻¹) := by
      conv_lhs => rw [hfix]
      exact homNorm_dilation hr0 _
    have h0 : homNorm (τ₂ * τ₁⁻¹) = 0 := by nlinarith
    exact (mul_inv_eq_one.mp (homNorm_eq_zero.mp h0)).symm

/-- Specialization of `inj_inv_mul_dilation` to the dyadic scale $r = 1 / 2$. -/
theorem inj_inv_mul_dilation_half :
    Injective (fun τ : G ↦ τ⁻¹ * HomogeneousGroup.dilation (1 / 2 : ℝ) τ) :=
  inj_inv_mul_dilation (by norm_num) (by norm_num)

/-- **Uniform scaled forward–backward neighborhood stability** under perturbations of a horizontal
basis: for any linearly independent $v$ and any target radius $R > 0$, choosing a sufficiently
large scale $\Lambda \ge 1$ ensures that $\delta_\Lambda \circ \mathrm{forwardBackEndpoint}$
maps $B(\hat s, r_0) \subseteq (\xi_0, 1)^n$ onto a neighborhood containing $B(1, R)$ uniformly
for all perturbed bases $w$ with $\|w_l - v_l\| \le \sigma_0$. -/
theorem exists_uniform_open_neighborhood_of_basis_perturb
    (hgen : HasBoundedHorizontalGeneration G)
    {v : Fin (horDim G) → EuclideanSpace ℝ (Fin (horDim G))} (hv : LinearIndependent ℝ v)
    {R : ℝ} (hR : 0 < R) :
    ∃ (idx₀ : Fin (HomogeneousGroup.dim G) → Fin (horDim G))
      (sHat : Fin (HomogeneousGroup.dim G) → ℝ)
      (r₀ ξ₀ σ₀ Λ : ℝ),
      0 < r₀ ∧ 0 < ξ₀ ∧ ξ₀ ≤ 1 / 10 ∧ 0 < σ₀ ∧ σ₀ ≤ 1 ∧ 1 ≤ Λ ∧
      closedBall sHat r₀ ⊆ Set.pi univ (fun _ ↦ Ioo ξ₀ 1) ∧
      ∀ w : Fin (horDim G) → EuclideanSpace ℝ (Fin (horDim G)),
        (∀ l, ‖w l - v l‖ ≤ σ₀) →
        ∀ g ∈ ball (1 : G) R,
          ∃ s ∈ ball sHat r₀,
            HomogeneousGroup.dilation Λ (forwardBackEndpoint idx₀ sHat w s) = g := by
  obtain ⟨idx₀, sHat, r₀, ξ₀, σ₀, ζ, _, hr₀, hξ₀, hξ₀_le, hσ₀, hσ₀_le,
    hζ, _, hcb_sub, hdiffeo⟩ :=
    exists_uniform_localDiffeo_of_hasBoundedHorizontalGeneration hgen hv
  let Λ : ℝ := max 1 (2 * R / ζ)
  have hΛ_ge : 1 ≤ Λ := le_max_left _ _
  have hΛ_pos : 0 < Λ := zero_lt_one.trans_le hΛ_ge
  refine ⟨idx₀, sHat, r₀, ξ₀, σ₀, Λ, hr₀, hξ₀, hξ₀_le, hσ₀,
    hσ₀_le, hΛ_ge, hcb_sub, fun w hw g hg ↦ ?_⟩
  obtain ⟨e, he_src, he_fun, _, _, he_ball, _⟩ := hdiffeo w hw
  have hg_scaled : HomogeneousGroup.dilation Λ⁻¹ g ∈ ball (1 : G) ζ := by
    rw [mem_ball, dist_one_right, homNorm_dilation (inv_pos.mpr hΛ_pos).le]
    rw [mem_ball, dist_one_right] at hg
    have hΛ_gt : R / ζ < Λ :=
      (div_lt_div_of_pos_right (by linarith) hζ).trans_le (le_max_right _ _)
    rw [inv_mul_lt_iff₀ hΛ_pos]
    exact hg.trans ((div_lt_iff₀ hζ).mp hΛ_gt)
  have htar : HomogeneousGroup.dilation Λ⁻¹ g ∈ e.target := he_ball hg_scaled
  refine ⟨e.symm (HomogeneousGroup.dilation Λ⁻¹ g), he_src ▸ e.map_target htar, ?_⟩
  rw [← he_fun, e.right_inv htar, HomogeneousGroup.dilation_dilation_inv hΛ_pos]

/-- **Existence of arbitrarily small translations keeping all shifted points away from $1$**:
for any contraction factor $r \in [0, 1)$, any finite family $p : \mathrm{Fin}\,m \to G$, and any
$\delta > 0$, there exists $\tau \in B(1, \delta)$ such that every shifted point
$\tau \cdot p_j \cdot \delta_r(\tau)^{-1}$ is distinct from $1$. -/
theorem exists_translate_avoiding_one
    (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1)
    {m : ℕ} (p : Fin m → G) {δ : ℝ} (hδ : 0 < δ) :
    ∃ τ ∈ ball (1 : G) δ,
      ∀ j : Fin m, τ * p j * (HomogeneousGroup.dilation r τ)⁻¹ ≠ 1 := by
  let i₀ : Fin (horDim G) := ⟨0, horDim_pos (G := G)⟩
  let γ : ℕ → G := fun k ↦
    horizontalEmbed (((δ / ((k : ℝ) + 2)) : ℝ) • EuclideanSpace.single i₀ 1)
  have hγ_mem : ∀ k : ℕ, γ k ∈ ball (1 : G) δ := fun k ↦ by
    have hk_pos : (0 : ℝ) < δ / ((k : ℝ) + 2) := div_pos hδ (by positivity)
    rw [mem_ball, dist_one_right, homNorm_horizontalEmbed, norm_smul,
      Real.norm_of_nonneg hk_pos.le, PiLp.norm_single, norm_one, mul_one]
    exact div_lt_self hδ (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hγ_inj : Injective γ := by
    intro k₁ k₂ heq
    have hnorm := congrArg homNorm heq
    have hk₁ : (0 : ℝ) < δ / ((k₁ : ℝ) + 2) := div_pos hδ (by positivity)
    have hk₂ : (0 : ℝ) < δ / ((k₂ : ℝ) + 2) := div_pos hδ (by positivity)
    simp only [γ, homNorm_horizontalEmbed, norm_smul, Real.norm_of_nonneg hk₁.le,
      Real.norm_of_nonneg hk₂.le, PiLp.norm_single, norm_one, mul_one] at hnorm
    have hinv : ((k₁ : ℝ) + 2) = ((k₂ : ℝ) + 2) := by
      have h1 := (div_eq_div_iff (by positivity) (by positivity)).mp hnorm
      nlinarith [hδ]
    exact Nat.cast_injective (by linarith : (k₁ : ℝ) = (k₂ : ℝ))
  let Φ : G → G := fun τ ↦ τ⁻¹ * HomogeneousGroup.dilation r τ
  have hbad_eq : ∀ (τ : G) (j : Fin m),
      τ * p j * (HomogeneousGroup.dilation r τ)⁻¹ = 1 ↔
        Φ τ = p j := fun τ j ↦ by
    constructor
    · intro h
      calc Φ τ = τ⁻¹ * 1 * HomogeneousGroup.dilation r τ := by dsimp [Φ]; group
        _ = τ⁻¹ * (τ * p j * (HomogeneousGroup.dilation r τ)⁻¹) *
              HomogeneousGroup.dilation r τ := by rw [h]
        _ = p j := by group
    · intro h
      have h1 : p j = τ⁻¹ * HomogeneousGroup.dilation r τ := h.symm
      rw [h1]; group
  by_contra hnone; push Not at hnone
  have hex : ∀ k : Fin (m + 1), ∃ j : Fin m, Φ (γ k) = p j := fun k ↦ by
    obtain ⟨j, hj⟩ := hnone (γ k) (hγ_mem k)
    exact ⟨j, (hbad_eq (γ k) j).mp hj⟩
  choose f hf using hex
  have hfinj : Injective f := fun k₁ k₂ hfk ↦ by
    have hΦ : Φ (γ k₁) = Φ (γ k₂) :=
      (hf k₁).trans ((congrArg p hfk).trans (hf k₂).symm)
    exact Fin.ext (hγ_inj (inj_inv_mul_dilation hr0 hr1 hΦ))
  have hcard := Fintype.card_le_of_injective f hfinj
  simp only [Fintype.card_fin] at hcard; omega

/-- Specialization of `exists_translate_avoiding_one` to $r = 1 / 2$: for any finite family
$p : \mathrm{Fin}\,m \to G$ and any $\delta > 0$, there exists $\tau \in B(1, \delta)$ such that
every shifted subtile center $\tau \cdot p_j \cdot \delta_{1/2}(\tau)^{-1}$ is distinct from $1$.
(Legacy name retained for API stability; prefer `exists_translate_avoiding_one`.) -/
theorem exists_translate_avoiding_coordHyperplanes
    {m : ℕ} (p : Fin m → G) {δ : ℝ} (hδ : 0 < δ) :
    ∃ τ ∈ ball (1 : G) δ,
      ∀ j : Fin m, τ * p j * (HomogeneousGroup.dilation (1 / 2 : ℝ) τ)⁻¹ ≠ 1 :=
  exists_translate_avoiding_one (1 / 2) (by norm_num) (by norm_num) p hδ

/-- **Uniform horizontal word reachability of shifted subtile centers** under perturbations of a
linearly independent horizontal basis $v$: for any `tile : CarnotDyadicTile G`, any linearly
independent $v$, and any $\varepsilon > 0$, there exist a small translation
$\tau \in B(1, \min(\varepsilon, r_{\mathrm{in}} / 2))$, word indices
$\mathrm{idx} : \mathrm{Fin}\,(2n) \to \mathrm{Fin}\,n_1$, and uniform parameters
$\sigma_0, \rho, \xi \in (0, 10^{-1}]$, an internal dilation scale $\Lambda \ge 1$, and $c_0 > 0$
such that for every perturbed basis $u$ with $\|u_l - v_l\| \le \sigma_0$, every
$j : \mathrm{Fin}\,m$, and every $y \in \overline{B}(1, \rho)$, the element
$y^{-1} \cdot (\tau \cdot p_j \cdot \delta_{1/2}(\tau)^{-1})$ is represented as a horizontal word
in $u$ with step lengths bounded below by $\xi$ and above by $c_0 \|y^{-1} \cdot p'_j\|$. -/
theorem exists_horizontalWord_landing_in_subtile
    (hgen : HasBoundedHorizontalGeneration G) (tile : CarnotDyadicTile G)
    {v : Fin (horDim G) → EuclideanSpace ℝ (Fin (horDim G))} (hv : LinearIndependent ℝ v)
    {ε : ℝ} (hε_pos : 0 < ε) :
    ∃ (τ : G) (hτ : homNorm τ < tile.rIn / 2)
      (idx : Fin (2 * HomogeneousGroup.dim G) → Fin (horDim G))
      (σ₀ ρ ξ Λ c₀ : ℝ),
      homNorm τ < ε ∧ 0 < σ₀ ∧ σ₀ ≤ 1 / 10 ∧ 0 < ρ ∧ ρ ≤ 1 / 10 ∧
      0 < ξ ∧ ξ ≤ 1 / 10 ∧ 1 ≤ Λ ∧ 0 < c₀ ∧
      (∀ j : Fin tile.numPieces,
        (tile.translate τ hτ).centers j ∈ ball (tile.centers j) ε) ∧
      ∀ u : Fin (horDim G) → EuclideanSpace ℝ (Fin (horDim G)),
        (∀ l, ‖u l - v l‖ ≤ σ₀) →
        ∀ (j : Fin tile.numPieces) (y : G), homNorm y ≤ ρ →
          ∃ s : Fin (2 * HomogeneousGroup.dim G) → ℝ,
            y⁻¹ * (tile.translate τ hτ).centers j =
              horizontalWord (fun k ↦ u (idx k)) s ∧
            (∀ k, ξ < |s k|) ∧
            (∀ k, |s k| ≤ c₀ * homNorm (y⁻¹ * (tile.translate τ hτ).centers j)) := by
  have hcont_shift : ∀ j : Fin tile.numPieces,
      Continuous
        (fun τ : G ↦ τ * tile.centers j * (HomogeneousGroup.dilation (1 / 2 : ℝ) τ)⁻¹) :=
    fun j ↦ (continuous_id.mul continuous_const).mul
      (HomogeneousGroup.continuous_dilation (1 / 2)).inv
  have hopen_shift : IsOpen (⋂ j : Fin tile.numPieces,
      {τ : G | τ * tile.centers j * (HomogeneousGroup.dilation (1 / 2 : ℝ) τ)⁻¹ ∈
        ball (tile.centers j) ε}) :=
    isOpen_iInter_of_finite fun j ↦ isOpen_ball.preimage (hcont_shift j)
  have h1_mem_shift : (1 : G) ∈ ⋂ j : Fin tile.numPieces,
      {τ : G | τ * tile.centers j * (HomogeneousGroup.dilation (1 / 2 : ℝ) τ)⁻¹ ∈
        ball (tile.centers j) ε} := by
    rw [mem_iInter]; intro j
    change 1 * tile.centers j * (HomogeneousGroup.dilation (1 / 2 : ℝ) (1 : G))⁻¹ ∈
      ball (tile.centers j) ε
    rw [one_mul, HomogeneousGroup.dilation_apply_one, inv_one, mul_one]
    exact mem_ball_self hε_pos
  obtain ⟨δ_sh, hδ_sh_pos, hδ_sh_sub⟩ := Metric.isOpen_iff.mp hopen_shift 1 h1_mem_shift
  let δ : ℝ := min (min ε (tile.rIn / 2)) δ_sh
  have hδ_pos : 0 < δ := lt_min (lt_min hε_pos (half_pos tile.rIn_pos)) hδ_sh_pos
  obtain ⟨τ, hτ_ball, hτ_ne1⟩ :=
    exists_translate_avoiding_one (1 / 2) (by norm_num) (by norm_num) tile.centers hδ_pos
  have hτ_norm_lt_δ : homNorm τ < δ := by rwa [mem_ball, dist_one_right] at hτ_ball
  have hτ_rIn : homNorm τ < tile.rIn / 2 :=
    hτ_norm_lt_δ.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hτ_ε : homNorm τ < ε :=
    hτ_norm_lt_δ.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hτ_near : ∀ j : Fin tile.numPieces,
      (tile.translate τ hτ_rIn).centers j ∈ ball (tile.centers j) ε := fun j ↦ by
    have hm := hδ_sh_sub (ball_subset_ball (min_le_right _ _) hτ_ball)
    exact mem_iInter.mp hm j
  let T' : CarnotDyadicTile G := tile.translate τ hτ_rIn
  let j₀ : Fin tile.numPieces := ⟨0, tile.numPieces_pos⟩
  let η_min : ℝ :=
    Finset.univ.inf' ⟨j₀, Finset.mem_univ j₀⟩ (fun j ↦ homNorm (T'.centers j))
  have hη_pos : 0 < η_min :=
    (Finset.lt_inf'_iff _).mpr fun j _ ↦ homNorm_pos_iff.mpr (hτ_ne1 j)
  let ρ : ℝ := min (1 / 10) (η_min / 2)
  have hρ_pos : 0 < ρ := lt_min (by norm_num) (half_pos hη_pos)
  let R : ℝ := T'.rOut + 1
  have hR_pos : 0 < R := by linarith [T'.rOut_pos]
  obtain ⟨idx₀, sHat, r₀, ξ₀, σ₁, Λ, hr₀, hξ₀, hξ₀_le, hσ₁, _, hΛ_ge,
    hcb_sub, hreach⟩ :=
    exists_uniform_open_neighborhood_of_basis_perturb hgen hv hR_pos
  let σ₀ : ℝ := min (1 / 10) σ₁
  have hσ₀_pos : 0 < σ₀ := lt_min (by norm_num) hσ₁
  let c₀ : ℝ := 2 * Λ / η_min
  have hc₀_pos : 0 < c₀ := div_pos (by linarith) hη_pos
  refine ⟨τ, hτ_rIn, forwardBackIdx idx₀, σ₀, ρ, ξ₀, Λ, c₀, hτ_ε,
    hσ₀_pos, min_le_left _ _, hρ_pos, min_le_left _ _, hξ₀, hξ₀_le, hΛ_ge, hc₀_pos,
    hτ_near, fun u hu j y hy ↦ ?_⟩
  have hu' : ∀ l, ‖u l - v l‖ ≤ σ₁ := fun l ↦ (hu l).trans (min_le_right _ _)
  have hprod_in_R : y⁻¹ * T'.centers j ∈ ball (1 : G) R := by
    rw [mem_ball, dist_one_right]
    have hp_norm_lt : homNorm (T'.centers j) < T'.rOut := by
      simpa [mem_ball, dist_one_right] using T'.tileSet_subset_ball (T'.centers_mem_tileSet j)
    have hy_le_tenth : homNorm y ≤ 1 / 10 := hy.trans (min_le_left _ _)
    calc homNorm (y⁻¹ * T'.centers j)
      _ ≤ homNorm y⁻¹ + homNorm (T'.centers j) := homNorm_mul_le _ _
      _ = homNorm y + homNorm (T'.centers j) := by rw [homNorm_inv]
      _ < 1 + T'.rOut := by linarith
      _ = R := add_comm _ _
  have hprod_ge : η_min / 2 ≤ homNorm (y⁻¹ * T'.centers j) := by
    have htri := homNorm_mul_le y (y⁻¹ * T'.centers j)
    rw [mul_inv_cancel_left] at htri
    have hy_le_half_η : homNorm y ≤ η_min / 2 := hy.trans (min_le_right _ _)
    have hp_ge_η : η_min ≤ homNorm (T'.centers j) :=
      Finset.inf'_le (fun j ↦ homNorm (T'.centers j)) (Finset.mem_univ j)
    linarith
  obtain ⟨s, hs_ball, hs_eq⟩ := hreach u hu' (y⁻¹ * T'.centers j) hprod_in_R
  have hΛ_pos : 0 < Λ := zero_lt_one.trans_le hΛ_ge
  have hs_ioo : ∀ i, s i ∈ Ioo ξ₀ 1 := fun i ↦
    hcb_sub (ball_subset_closedBall hs_ball) i (mem_univ i)
  have hsHat_ioo : ∀ i, sHat i ∈ Ioo ξ₀ 1 := fun i ↦
    hcb_sub (mem_closedBall_self hr₀.le) i (mem_univ i)
  have hscal_bounds : ∀ k,
      ξ₀ < |forwardBackScalars s sHat k| ∧ |forwardBackScalars s sHat k| < 1 := fun k ↦ by
    change ξ₀ < |if hk : k.val < HomogeneousGroup.dim G then s ⟨k.val, hk⟩
      else -sHat ⟨2 * HomogeneousGroup.dim G - 1 - k.val, by omega⟩| ∧
      |if hk : k.val < HomogeneousGroup.dim G then s ⟨k.val, hk⟩
        else -sHat ⟨2 * HomogeneousGroup.dim G - 1 - k.val, by omega⟩| < 1
    split_ifs with hk
    · rw [abs_of_pos (hξ₀.trans (hs_ioo _).1)]; exact hs_ioo _
    · rw [abs_neg, abs_of_pos (hξ₀.trans (hsHat_ioo _).1)]; exact hsHat_ioo _
  refine ⟨Λ • forwardBackScalars s sHat, ?_, fun k ↦ ?_, fun k ↦ ?_⟩
  · rw [← hs_eq, forwardBackEndpoint_def, dilation_horizontalWord hΛ_pos]
  · change ξ₀ < |Λ * forwardBackScalars s sHat k|
    rw [abs_mul, abs_of_pos hΛ_pos]
    calc ξ₀ = 1 * ξ₀ := (one_mul ξ₀).symm
      _ < Λ * |forwardBackScalars s sHat k| :=
          mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hΛ_ge (hscal_bounds k).1 hξ₀.le hΛ_pos
  · change |Λ * forwardBackScalars s sHat k| ≤ c₀ * homNorm (y⁻¹ * T'.centers j)
    rw [abs_mul, abs_of_pos hΛ_pos]
    calc Λ * |forwardBackScalars s sHat k|
      _ ≤ Λ * 1 := mul_le_mul_of_nonneg_left (hscal_bounds k).2.le hΛ_pos.le
      _ = (2 * Λ / η_min) * (η_min / 2) := by field_simp [hη_pos.ne']
      _ ≤ c₀ * homNorm (y⁻¹ * T'.centers j) :=
          mul_le_mul_of_nonneg_left hprod_ge hc₀_pos.le

end SubtileReachability

/-! ### 5. Cone Coverings and Good Subtile Chains for Separated Horizontal Cones -/

section ConeSubtileChains

/-- Every unit vector $u \in C(w, \alpha) \cap S$ around a unit axis $w$ satisfies
$\|u - w\| \le \sqrt{2} \alpha \le 2 \alpha$ whenever $0 \le \alpha$. -/
private theorem norm_sub_le_two_mul_of_mem_albertiCone {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] {w u : V} {α : ℝ}
    (hw : ‖w‖ = 1) (hu : ‖u‖ = 1) (hα : 0 ≤ α)
    (hmem : u ∈ albertiCone w α) : ‖u - w‖ ≤ 2 * α := by
  have hin : (1 - α ^ 2) ≤ ⟪u, w⟫_ℝ := by
    have h := mem_albertiCone_iff.mp hmem; rwa [hu, mul_one] at h
  have hsq : ‖u - w‖ ^ 2 ≤ (2 * α) ^ 2 := by
    rw [norm_sub_sq_real, hu, hw]; nlinarith [sq_nonneg α]
  exact le_of_sq_le_sq hsq (by positivity)

/-- Quantitative stability of $\xi$-separation on compact unit-sphere cross-sections: if cones
$(C_i)_{i \in \iota}$ are $2\zeta$-separated ($\zeta > 0$) and closed, then for unit perturbations
within $\delta_{\mathrm{sep}} > 0$, vectors remain $\zeta$-separated. -/
private theorem exists_delta_xiSeparated_perturb {ι V : Type*} [Fintype ι] [Nonempty ι]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ζ : ℝ} (hζ : 0 < ζ) {e : ι → V} {σ : ι → ℝ}
    (hsep : AreXiSeparatedCones (2 * ζ) (fun i ↦ albertiCone (e i) (σ i))) :
    ∃ δ_sep : ℝ, 0 < δ_sep ∧
      ∀ w : ι → V, (∀ i, w i ∈ albertiCone (e i) (σ i) ∧ ‖w i‖ = 1) →
        ∀ u : ι → V, (∀ i, u i ≠ 0 ∧ ‖(‖u i‖⁻¹ • u i) - w i‖ ≤ δ_sep) →
          AreXiSeparatedVectors ζ u := by
  let card_ι : ℝ := Fintype.card ι
  have hcard_pos : 0 < card_ι := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨ζ / card_ι, div_pos hζ hcard_pos, fun w hw u hu lam hlam i ↦ ?_⟩
  let a : ι → ℝ := fun j ↦ lam j * ‖u j‖
  by_cases ha0 : a = 0
  · exfalso; apply hlam; ext j
    have hj := congrFun ha0 j
    dsimp [a] at hj
    exact (mul_eq_zero.mp hj).resolve_right (norm_ne_zero_iff.mpr (hu j).1)
  · have hw_mem : ∀ j, w j ∈ albertiCone (e j) (σ j) \ {0} := fun j ↦
      ⟨(hw j).1, fun h0 ↦ by have h := (hw j).2; rw [h0, norm_zero] at h; norm_num at h⟩
    have hsep_w := hsep w hw_mem a ha0
    let j_max : ι := (Finset.univ.exists_max_image (fun j ↦ |a j|) Finset.univ_nonempty).choose
    have hj_max_spec :=
      (Finset.univ.exists_max_image (fun j ↦ |a j|) Finset.univ_nonempty).choose_spec.2
    have haj_pos : 0 < |a j_max| := by
      by_contra hle; push Not at hle
      apply ha0; ext j
      exact abs_nonpos_iff.mp ((hj_max_spec j (Finset.mem_univ j)).trans hle)
    have hw_jmax : 2 * ζ * |a j_max| < ‖∑ j, a j • w j‖ := by
      simpa [norm_smul, (hw j_max).2] using hsep_w j_max
    have hw_i : 2 * ζ * |a i| < ‖∑ j, a j • w j‖ := by
      simpa [norm_smul, (hw i).2] using hsep_w i
    let u_hat : ι → V := fun j ↦ ‖u j‖⁻¹ • u j
    have hsum_u : ∑ j, lam j • u j = ∑ j, a j • u_hat j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hnj : ‖u j‖ ≠ 0 := norm_ne_zero_iff.mpr (hu j).1
      dsimp [a, u_hat]; rw [smul_smul, mul_assoc, mul_inv_cancel₀ hnj, mul_one]
    have hdiff_sum : ‖∑ j, a j • u_hat j - ∑ j, a j • w j‖ ≤ ζ * |a j_max| := by
      rw [← Finset.sum_sub_distrib]
      calc ‖∑ j, (a j • u_hat j - a j • w j)‖
        _ ≤ ∑ j, ‖a j • (u_hat j - w j)‖ := by
            simpa [smul_sub] using norm_sum_le Finset.univ (fun j ↦ a j • (u_hat j - w j))
        _ ≤ ∑ _j : ι, |a j_max| * (ζ / card_ι) := Finset.sum_le_sum fun j _ ↦ by
            rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul (hj_max_spec j (Finset.mem_univ j)) (hu j).2 (norm_nonneg _)
              (abs_nonneg _)
        _ = ζ * |a j_max| := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            change card_ι * (|a j_max| * (ζ / card_ι)) = ζ * |a j_max|
            field_simp [hcard_pos.ne']
    have htri : ‖∑ j, a j • w j‖ - ζ * |a j_max| ≤ ‖∑ j, a j • u_hat j‖ := by
      have h := norm_sub_norm_le (∑ j, a j • w j) (∑ j, a j • u_hat j)
      rw [norm_sub_rev] at h; linarith
    have hnorm_ai : ‖lam i • u i‖ = |a i| := by
      dsimp [a]; rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg _)]
    rw [hsum_u, hnorm_ai]
    have hai_le : |a i| ≤ |a j_max| := hj_max_spec i (Finset.mem_univ i)
    nlinarith

/-- Any compact subset $K \subseteq S(V)$ of the unit sphere in a real inner product space can be
covered by a finite (hence countable) family of directional cones $C(w_k, \alpha)$ with $w_k \in K$
for any $\alpha > 0$. -/
private theorem exists_countable_albertiCone_cover_of_compact_sphere {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {K : Set V} (hK_comp : IsCompact K) (hK_unit : ∀ x ∈ K, ‖x‖ = 1)
    {α : ℝ} (hα_pos : 0 < α) :
    K.Nonempty → ∃ w : ℕ → V, (∀ k, w k ∈ K) ∧
      ∀ x : V, x ≠ 0 → ‖x‖⁻¹ • x ∈ K →
        ∃ k : ℕ, x ∈ albertiCone (w k) α := by
  intro hK_ne
  have hcover : K ⊆ ⋃ z : K, ball z.1 α := fun z hz ↦
    mem_iUnion.mpr ⟨⟨z, hz⟩, mem_ball_self hα_pos⟩
  obtain ⟨F, hF_cov⟩ := hK_comp.elim_finite_subcover (fun z : K ↦ ball z.1 α)
    (fun _ ↦ isOpen_ball) hcover
  have hF_ne : F.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hK_ne
    obtain ⟨z, hzF, _⟩ := mem_iUnion₂.mp (hF_cov hx₀)
    exact ⟨z, hzF⟩
  let S : Set V := Subtype.val '' (F : Set K)
  have hS_ne : S.Nonempty := hF_ne.to_set.image Subtype.val
  have hS_count : S.Countable := (F.finite_toSet.image Subtype.val).countable
  obtain ⟨w, hw_range⟩ := hS_count.exists_eq_range hS_ne
  have hw_in_K : ∀ k, w k ∈ K := fun k ↦ by
    have hm : w k ∈ S := hw_range ▸ mem_range_self k
    rcases hm with ⟨z, _, hz_eq⟩; exact hz_eq ▸ z.2
  refine ⟨w, hw_in_K, fun x hx0 hxK ↦ ?_⟩
  obtain ⟨z, hzF, hxz⟩ := mem_iUnion₂.mp (hF_cov hxK)
  have hz_mem_range : z.1 ∈ range w := hw_range ▸ ⟨z, hzF, rfl⟩
  obtain ⟨k, hwk_eq⟩ := hz_mem_range
  refine ⟨k, ?_⟩
  let u : V := ‖x‖⁻¹ • x
  have hu_norm : ‖u‖ = 1 := by
    have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnx.le), inv_mul_cancel₀ hnx.ne']
  have hwk_norm : ‖w k‖ = 1 := hK_unit (w k) (hw_in_K k)
  have hdist : ‖u - w k‖ < α := by
    rw [hwk_eq]; simpa [u, dist_eq_norm] using hxz
  have hin : 1 - α ^ 2 ≤ ⟪u, w k⟫_ℝ := by
    have hsq : ‖u - w k‖ ^ 2 < α ^ 2 := sq_lt_sq' (by linarith [norm_nonneg (u - w k)]) hdist
    rw [norm_sub_sq_real, hu_norm, hwk_norm] at hsq
    nlinarith [sq_nonneg α]
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hux : x = ‖x‖ • u := by dsimp [u]; rw [smul_smul, mul_inv_cancel₀ hnx.ne', one_smul]
  rw [mem_albertiCone_iff]
  conv_rhs => rw [hux, real_inner_smul_left]
  rw [mul_comm (1 - α ^ 2) ‖x‖]
  exact mul_le_mul_of_nonneg_left hin hnx.le

variable {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CarnotGroup G]

/-- **Countable narrow-cone covering and uniform horizontal subtile words** (`prop:PD`): for any
self-similar tile `tile : CarnotDyadicTile G`, any $2\zeta$-separated horizontal cones
$C(e_i, \sigma_i)$ around unit vectors $e_i \in V_1$, and any $\varepsilon > 0$,
there exists $\ell_0 : \mathbb{N}$ ($1 \le \ell_0$) such that for every $\ell \ge \ell_0$, each
cone $C(e_i, \sigma_i) \setminus \{0\}$ is covered by countably many narrow cones
$C(w_{i, k}, \alpha)$ with $w_{i, k} \in C(e_i, \sigma_i) \cap S^{n_1 - 1}$ and
$0 < \alpha \le 1 / \ell$, such that for every multi-index $J : \mathrm{Fin}\,n_1 \to \mathbb{N}$:
1. the cones $(C(w_{i, J_i}, \alpha))_i$ are $\zeta$-separated (hence linearly independent), and
2. there exist a translated tile $T_J = \tau_J \cdot T$
   ($\|\tau_J\| < \min(\varepsilon, r_{\mathrm{in}} / 2)$) and uniform parameters
   $\rho, \xi \in (0, 10^{-1}]$, $\Lambda \ge 1$, $c_0 > 0$, and word indices $\mathrm{idx}_J$
   reaching $y^{-1} \cdot p_{J, j}$ for every unit basis $u_i \in C(w_{i, J_i}, \alpha)$ and
   every $y \in \overline{B}(1, \rho)$. -/
theorem exists_cone_covering_subtile_words
    (hgen : HasBoundedHorizontalGeneration G) (tile : CarnotDyadicTile G)
    {e : Fin (horDim G) → EuclideanSpace ℝ (Fin (horDim G))} (he_unit : ∀ i, ‖e i‖ = 1)
    {σ : Fin (horDim G) → ℝ}
    {ζ : ℝ} (hζ_pos : 0 < ζ)
    (hsep : AreXiSeparatedCones (2 * ζ) (fun i ↦ albertiCone (e i) (σ i)))
    {ε : ℝ} (hε_pos : 0 < ε) :
    ∃ ℓ₀ : ℕ, 1 ≤ ℓ₀ ∧
      ∀ ℓ : ℕ, ℓ₀ ≤ ℓ →
        ∃ (α : ℝ) (w : Fin (horDim G) → ℕ → EuclideanSpace ℝ (Fin (horDim G))),
          0 < α ∧ α ≤ 1 / (ℓ : ℝ) ∧
          (∀ i k, w i k ∈ albertiCone (e i) (σ i) ∧ ‖w i k‖ = 1) ∧
          (∀ i (x : EuclideanSpace ℝ (Fin (horDim G))),
            x ∈ albertiCone (e i) (σ i) \ {0} → ∃ k : ℕ, x ∈ albertiCone (w i k) α) ∧
          ∀ J : Fin (horDim G) → ℕ,
            AreXiSeparatedCones ζ (fun i ↦ albertiCone (w i (J i)) α) ∧
            ∃ (τ : G) (hτ : homNorm τ < tile.rIn / 2)
              (idx : Fin (2 * HomogeneousGroup.dim G) → Fin (horDim G))
              (ρ ξ Λ c₀ : ℝ),
              homNorm τ < ε ∧ 0 < ρ ∧ ρ ≤ 1 / 10 ∧
              0 < ξ ∧ ξ ≤ 1 / 10 ∧ 1 ≤ Λ ∧ 0 < c₀ ∧
              (∀ j : Fin tile.numPieces,
                (tile.translate τ hτ).centers j ∈ ball (tile.centers j) ε) ∧
              ∀ u : Fin (horDim G) → EuclideanSpace ℝ (Fin (horDim G)),
                (∀ i, u i ∈ albertiCone (w i (J i)) α ∧ ‖u i‖ = 1) →
                ∀ (j : Fin tile.numPieces) (y : G), homNorm y ≤ ρ →
                  ∃ s : Fin (2 * HomogeneousGroup.dim G) → ℝ,
                    y⁻¹ * (tile.translate τ hτ).centers j =
                      horizontalWord (fun k ↦ u (idx k)) s ∧
                    (∀ k, ξ < |s k|) ∧
                    (∀ k, |s k| ≤
                      c₀ * homNorm (y⁻¹ * (tile.translate τ hτ).centers j)) := by
  have : Nonempty (Fin (horDim G)) := ⟨⟨0, horDim_pos (G := G)⟩⟩
  obtain ⟨δ_sep, hδ_sep_pos, hsep_pert⟩ := exists_delta_xiSeparated_perturb hζ_pos hsep
  let K_slice : Fin (horDim G) → Set (EuclideanSpace ℝ (Fin (horDim G))) :=
    fun i ↦ albertiCone (e i) (σ i) ∩ sphere 0 1
  have hK_comp : ∀ i, IsCompact (K_slice i) := fun i ↦
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin (horDim G))) 1).inter_left
      (isClosed_albertiCone (e i) (σ i))
  have he_in_K : ∀ i, e i ∈ K_slice i := fun i ↦
    ⟨by rw [mem_albertiCone_iff, real_inner_self_eq_norm_sq, he_unit i]
        nlinarith [sq_nonneg (σ i)],
     by simp [he_unit i]⟩
  have hK_ne : ∀ i, (K_slice i).Nonempty := fun i ↦ ⟨e i, he_in_K i⟩
  let K_prod : Set (Fin (horDim G) → EuclideanSpace ℝ (Fin (horDim G))) :=
    Set.pi univ K_slice
  have hK_prod_comp : IsCompact K_prod := isCompact_univ_pi hK_comp
  have hindep : AreIndependentCones (fun i ↦ albertiCone (e i) (σ i)) :=
    hsep.areIndependentCones (by linarith)
  have hv_lin : ∀ v ∈ K_prod, LinearIndependent ℝ v := fun v hv ↦
    hindep v fun i ↦ ⟨(hv i (mem_univ i)).1, fun h0 ↦ by
      have hn : ‖v i‖ = 1 := by simpa using (hv i (mem_univ i)).2
      rw [h0, norm_zero] at hn; norm_num at hn⟩
  have hex_local : ∀ v : K_prod,
      ∃ (τ : G) (hτ : homNorm τ < tile.rIn / 2)
        (idx : Fin (2 * HomogeneousGroup.dim G) → Fin (horDim G))
        (σ₀ ρ ξ Λ c₀ : ℝ),
        homNorm τ < ε ∧ 0 < σ₀ ∧ σ₀ ≤ 1 / 10 ∧ 0 < ρ ∧ ρ ≤ 1 / 10 ∧
        0 < ξ ∧ ξ ≤ 1 / 10 ∧ 1 ≤ Λ ∧ 0 < c₀ ∧
        (∀ j : Fin tile.numPieces,
          (tile.translate τ hτ).centers j ∈ ball (tile.centers j) ε) ∧
        ∀ u : Fin (horDim G) → EuclideanSpace ℝ (Fin (horDim G)),
          (∀ l, ‖u l - v.1 l‖ ≤ σ₀) →
          ∀ (j : Fin tile.numPieces) (y : G), homNorm y ≤ ρ →
            ∃ s : Fin (2 * HomogeneousGroup.dim G) → ℝ,
              y⁻¹ * (tile.translate τ hτ).centers j =
                horizontalWord (fun k ↦ u (idx k)) s ∧
              (∀ k, ξ < |s k|) ∧
              (∀ k, |s k| ≤ c₀ * homNorm (y⁻¹ * (tile.translate τ hτ).centers j)) :=
    fun v ↦ exists_horizontalWord_landing_in_subtile hgen tile (hv_lin v.1 v.2) hε_pos
  choose τ_fn hτ_fn idx_fn σ₀_fn ρ_fn ξ_fn Λ_fn c₀_fn h_spec using hex_local
  have hcov_prod : K_prod ⊆ ⋃ v : K_prod, ball v.1 (σ₀_fn v / 2) := fun x hx ↦
    mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (half_pos (h_spec ⟨x, hx⟩).2.1)⟩
  obtain ⟨F_sub, hF_cov⟩ := hK_prod_comp.elim_finite_subcover
    (fun v : K_prod ↦ ball v.1 (σ₀_fn v / 2)) (fun _ ↦ isOpen_ball) hcov_prod
  have hF_ne : F_sub.Nonempty := by
    obtain ⟨v, hvF, _⟩ := mem_iUnion₂.mp (hF_cov fun i _ ↦ he_in_K i)
    exact ⟨v, hvF⟩
  let σ_min : ℝ := F_sub.inf' hF_ne (fun v ↦ σ₀_fn v / 2)
  have hσ_min_pos : 0 < σ_min :=
    (Finset.lt_inf'_iff _).mpr fun v _ ↦ half_pos (h_spec v).2.1
  let α_cap : ℝ := min (σ_min / 2) (δ_sep / 2)
  have hα_cap_pos : 0 < α_cap := lt_min (half_pos hσ_min_pos) (half_pos hδ_sep_pos)
  obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt hα_cap_pos
  refine ⟨N₀ + 1, Nat.le_add_left 1 N₀, fun ℓ hℓ ↦ ?_⟩
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by
    exact_mod_cast (Nat.lt_of_lt_of_le (Nat.succ_pos N₀) hℓ)
  let α : ℝ := 1 / (ℓ : ℝ)
  have hα_pos : 0 < α := one_div_pos.mpr hℓ_pos
  have hα_le_cap : α ≤ α_cap := by
    have hle : (N₀ + 1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
    exact (one_div_le_one_div hℓ_pos (by positivity)).mpr hle |>.trans hN₀.le
  have hex_w : ∀ i : Fin (horDim G), ∃ w_i : ℕ → EuclideanSpace ℝ (Fin (horDim G)),
      (∀ k, w_i k ∈ K_slice i) ∧
      ∀ x : EuclideanSpace ℝ (Fin (horDim G)), x ≠ 0 →
        ‖x‖⁻¹ • x ∈ K_slice i → ∃ k : ℕ, x ∈ albertiCone (w_i k) α := fun i ↦
    exists_countable_albertiCone_cover_of_compact_sphere (hK_comp i)
      (fun _ hx ↦ by simpa using hx.2) hα_pos (hK_ne i)
  choose w hw_mem hw_cov using hex_w
  refine ⟨α, w, hα_pos, le_rfl,
    fun i k ↦ ⟨(hw_mem i k).1, by simpa using (hw_mem i k).2⟩,
    fun i x hx ↦ ?_, fun J ↦ ?_⟩
  · have hx0 : x ≠ 0 := hx.2
    have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hunit_mem : ‖x‖⁻¹ • x ∈ K_slice i := by
      refine ⟨?_, ?_⟩
      · rw [mem_albertiCone_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnx.le),
          inv_mul_cancel₀ hnx.ne', mul_one, real_inner_smul_left]
        exact (le_inv_mul_iff₀ hnx).mpr (by rw [mul_comm]; exact mem_albertiCone_iff.mp hx.1)
      · simp [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnx.le), inv_mul_cancel₀ hnx.ne']
    exact hw_cov i x hx0 hunit_mem
  · have hwJ_prod : (fun i ↦ w i (J i)) ∈ K_prod := fun i _ ↦ hw_mem i (J i)
    refine ⟨fun u hu ↦ hsep_pert (fun i ↦ w i (J i))
      (fun i ↦ ⟨(hw_mem i (J i)).1, by simpa using (hw_mem i (J i)).2⟩) u fun i ↦ ?_, ?_⟩
    · have hui0 : u i ≠ 0 := (hu i).2
      have hnui : 0 < ‖u i‖ := norm_pos_iff.mpr hui0
      have hu_hat_norm : ‖‖u i‖⁻¹ • u i‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnui.le), inv_mul_cancel₀ hnui.ne']
      have hu_hat_cone : ‖u i‖⁻¹ • u i ∈ albertiCone (w i (J i)) α := by
        rw [mem_albertiCone_iff, hu_hat_norm, mul_one, real_inner_smul_left]
        exact (le_inv_mul_iff₀ hnui).mpr (by rw [mul_comm]; exact mem_albertiCone_iff.mp (hu i).1)
      have hw_norm : ‖w i (J i)‖ = 1 := by simpa using (hw_mem i (J i)).2
      refine ⟨hui0, (norm_sub_le_two_mul_of_mem_albertiCone hw_norm hu_hat_norm hα_pos.le
        hu_hat_cone).trans ?_⟩
      have h1 : α ≤ δ_sep / 2 := hα_le_cap.trans (min_le_right _ _)
      linarith
    · obtain ⟨v_r, hv_r_mem, hwJ_ball⟩ := mem_iUnion₂.mp (hF_cov hwJ_prod)
      have hsp := h_spec v_r
      refine ⟨τ_fn v_r, hτ_fn v_r, idx_fn v_r, ρ_fn v_r, ξ_fn v_r, Λ_fn v_r, c₀_fn v_r,
        hsp.1, hsp.2.2.2.1, hsp.2.2.2.2.1, hsp.2.2.2.2.2.1, hsp.2.2.2.2.2.2.1,
        hsp.2.2.2.2.2.2.2.1, hsp.2.2.2.2.2.2.2.2.1, hsp.2.2.2.2.2.2.2.2.2.1,
        fun u hu j y hy ↦ hsp.2.2.2.2.2.2.2.2.2.2 u (fun i ↦ ?_) j y hy⟩
      have hw_norm : ‖w i (J i)‖ = 1 := by simpa using (hw_mem i (J i)).2
      have h1 : ‖u i - w i (J i)‖ ≤ 2 * α :=
        norm_sub_le_two_mul_of_mem_albertiCone hw_norm (hu i).2 hα_pos.le (hu i).1
      have h2 : 2 * α ≤ σ_min := by
        have hle : α ≤ σ_min / 2 := hα_le_cap.trans (min_le_left _ _)
        linarith
      have h3 : σ_min ≤ σ₀_fn v_r / 2 := Finset.inf'_le (fun v ↦ σ₀_fn v / 2) hv_r_mem
      have h4 : ‖w i (J i) - v_r.1 i‖ < σ₀_fn v_r / 2 :=
        (dist_le_pi_dist (fun l ↦ w l (J l)) v_r.1 i).trans_lt hwJ_ball
      calc ‖u i - v_r.1 i‖
        _ ≤ ‖u i - w i (J i)‖ + ‖w i (J i) - v_r.1 i‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ σ₀_fn v_r := by linarith

/-- **Bundled good child-cube theorem (`cubofigo`)**: given a self-similar Carnot dyadic tile
`tile : CarnotDyadicTile G`, `HasBoundedHorizontalGeneration G`, and $2\zeta$-separated horizontal
cones $C(e_i, \sigma_i)$ around unit vectors $e_i \in V_1$, there exist a countable narrow subcone
covering $\{C(w_{i, k}, \alpha)\}_{k \in \mathbb{N}}$ of each $C(e_i, \sigma_i) \setminus \{0\}$
such that for every tuple $J : \mathrm{Fin}\,n_1 \to \mathbb{N}$, the cones
$(C(w_{i, J_i}, \alpha))_i$ are $\zeta$-separated and there exists a genuine self-similar dyadic
tile $T_J : \mathrm{CarnotDyadicTile}\,G$ (`T_J.numPieces = tile.numPieces`) together with uniform
horizontal word data $(\mathrm{idx}_J, \rho_J, \xi_J, \Lambda_J, c_{0, J})$ reaching
$y^{-1} \cdot T_J.\mathrm{centers}\,j$ for every unit basis $u_i \in C(w_{i, J_i}, \alpha)$ and
every $y \in \overline{B}(1, \rho_J)$. -/
theorem exists_good_subtile_chain
    (hgen : HasBoundedHorizontalGeneration G) (tile : CarnotDyadicTile G)
    {e : Fin (horDim G) → EuclideanSpace ℝ (Fin (horDim G))} (he_unit : ∀ i, ‖e i‖ = 1)
    {σ : Fin (horDim G) → ℝ}
    {ζ : ℝ} (hζ_pos : 0 < ζ)
    (hsep : AreXiSeparatedCones (2 * ζ) (fun i ↦ albertiCone (e i) (σ i))) :
    ∃ (α : ℝ) (w : Fin (horDim G) → ℕ → EuclideanSpace ℝ (Fin (horDim G))),
      0 < α ∧
      (∀ i k, w i k ∈ albertiCone (e i) (σ i) ∧ ‖w i k‖ = 1) ∧
      (∀ i (x : EuclideanSpace ℝ (Fin (horDim G))),
        x ∈ albertiCone (e i) (σ i) \ {0} → ∃ k : ℕ, x ∈ albertiCone (w i k) α) ∧
      ∀ J : Fin (horDim G) → ℕ,
        AreXiSeparatedCones ζ (fun i ↦ albertiCone (w i (J i)) α) ∧
        ∃ (T_J : CarnotDyadicTile G)
          (idx : Fin (2 * HomogeneousGroup.dim G) → Fin (horDim G))
          (ρ ξ Λ c₀ : ℝ),
          T_J.numPieces = tile.numPieces ∧
          0 < ρ ∧ ρ ≤ 1 / 10 ∧ 0 < ξ ∧ ξ ≤ 1 / 10 ∧ 1 ≤ Λ ∧ 0 < c₀ ∧
          ∀ u : Fin (horDim G) → EuclideanSpace ℝ (Fin (horDim G)),
            (∀ i, u i ∈ albertiCone (w i (J i)) α ∧ ‖u i‖ = 1) →
            ∀ (j : Fin T_J.numPieces) (y : G), homNorm y ≤ ρ →
              ∃ s : Fin (2 * HomogeneousGroup.dim G) → ℝ,
                y⁻¹ * T_J.centers j = horizontalWord (fun k ↦ u (idx k)) s ∧
                (∀ k, ξ < |s k|) ∧
                (∀ k, |s k| ≤ c₀ * homNorm (y⁻¹ * T_J.centers j)) := by
  obtain ⟨ℓ₀, _, hcov⟩ := exists_cone_covering_subtile_words
    hgen tile he_unit hζ_pos hsep (half_pos tile.rIn_pos)
  obtain ⟨α, w, hα_pos, _, hw_mem, hw_cov, hJ_all⟩ := hcov ℓ₀ le_rfl
  refine ⟨α, w, hα_pos, hw_mem, hw_cov, fun J ↦ ?_⟩
  obtain ⟨hsep_J, τ, hτ, idx, ρ, ξ, Λ, c₀, _, hρ_pos, hρ_le, hξ_pos, hξ_le,
    hΛ_ge, hc₀_pos, _, hreach⟩ := hJ_all J
  refine ⟨hsep_J, tile.translate τ hτ, idx, ρ, ξ, Λ, c₀, rfl, hρ_pos, hρ_le,
    hξ_pos, hξ_le, hΛ_ge, hc₀_pos, fun u hu j y hy ↦ hreach u hu j y hy⟩

end ConeSubtileChains

end CarnotGroup
