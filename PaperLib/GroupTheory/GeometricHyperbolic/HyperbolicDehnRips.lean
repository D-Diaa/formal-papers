module

public import PaperLib.GroupTheory.GeometricHyperbolic.RipsConstruction
public import PaperLib.GroupTheory.GeometricHyperbolic.WordHyperbolic
public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.ConedOffGraph.Defs

/-!
# Elementary Hyperbolic Groups, Dehn Presentations, and Rips' Short Exact Sequence

This module establishes the finite-subgroup, centralizer, elementary-classification, relative and
acylindrical hyperbolicity bridge, Dehn-presentation, and Rips small-cancellation short exact
sequence theorems under standard Lean axioms:

1. **Uniform finite subgroup bound, centralizers, elementary hyperbolic groups, and bridges**:
   - Uniform cardinality bound $M \ge 1$ on all finite subgroups of a word-hyperbolic group
     (`Group.exists_natCard_le_of_isWordHyperbolicGroup`);
   - Virtual cyclicity and word-quasiconvexity of centralizers of infinite-order elements
     (`Group.isVirtuallyCyclic_centralizer_of_isWordHyperbolicGroup`);
   - Four-way equivalence (`Group.isVirtuallyCyclic_tfae_of_isWordHyperbolicGroup`) characterizing
     virtually cyclic word-hyperbolic groups via `#∂_∞(G, d_S) ≤ 2` (`Finite` + `Nat.card ≤ 2`),
     `Metric.IsElementarilyEmbeddable (G, d_S)`, and failure of `Metric.IsNonElementaryHyperbolic`;
   - Bridges characterizing word-hyperbolic groups as finitely generated groups relatively
     hyperbolic with respect to an empty peripheral family
     (`Group.isWordHyperbolicGroup_iff_isRelativelyHyperbolic_of_isEmpty`) and embedding
     non-virtually-cyclic word-hyperbolic groups into `Group.IsAcylindricallyHyperbolic`
     (`Group.isAcylindricallyHyperbolic_of_isWordHyperbolicGroup`), plus Bowditch tight geodesics
     on trees (`SimpleGraph.IsTree.isFine_and_isRipsHyperbolic_iff_hasTightGeodesics`).
2. **Dehn presentations and decidable word problem**:
   - `FreeGroup.IsDehnPresentation` on finite alphabets and finite relator lists, linear
     word-reduction bound ($\le |w|$ steps), decidable word-problem predicate, and
     `DecidableEq` on `PresentedGroup (R.toFinset : Set (FreeGroup α))`
     (`FreeGroup.IsDehnPresentation.decidableEqPresentedGroup`).
3. **Rips' $C'(\lambda)$ short exact sequence construction**:
   - Using `FreeGroup.ripsRelatorList` over `α ⊕ Fin 2` (from
     `PaperLib.GroupTheory.GeometricHyperbolic.RipsConstruction`), defines `FreeGroup.RipsGroup`,
     `FreeGroup.ripsKernel`, and `FreeGroup.ripsQuotientHom` onto
     `PresentedGroup (R.toFinset : Set (FreeGroup α))`, proving normality of `ripsKernel`,
     surjectivity, exact kernel equality, and `FreeGroup.rips_shortExactSequence`.

## Main declarations

- `Group.exists_natCard_le_of_isWordHyperbolicGroup`,
  `Group.isVirtuallyCyclic_centralizer_of_isWordHyperbolicGroup`,
  `Group.isVirtuallyCyclic_tfae_of_isWordHyperbolicGroup`,
  `Group.isWordHyperbolicGroup_iff_isRelativelyHyperbolic_of_isEmpty`,
  `Group.isAcylindricallyHyperbolic_of_isWordHyperbolicGroup`,
  `SimpleGraph.IsTree.isFine_and_isRipsHyperbolic_iff_hasTightGeodesics`
- `FreeGroup.IsDehnPresentation`, `FreeGroup.IsDehnPresentation.exists_linear_reduction`,
  `FreeGroup.IsDehnPresentation.decidableWordProblem`,
  `FreeGroup.IsDehnPresentation.decidableEqPresentedGroup`
- `FreeGroup.RipsGroup`, `FreeGroup.ripsKernel`, `FreeGroup.ripsQuotientHom`,
  `FreeGroup.normal_ripsKernel`, `FreeGroup.ripsQuotientHom_surjective`,
  `FreeGroup.ker_ripsQuotientHom`, `FreeGroup.rips_shortExactSequence`
-/

@[expose] public section

open Filter Set Topology
open scoped ENNReal Pointwise

/-! ### 1. Torsion Bound, Centralizers, Elementary Hyperbolic Classification, and Bridges -/

section ElementaryAndCentralizers

namespace Group

open TauCeti

private lemma isAcylindrical_mulCayley_of_isFiniteSymmGenSet {G : Type*} [Group G] {S : Set G}
    (hS : IsFiniteSymmGenSet S) [Fact (SimpleGraph.mulCayley S).Connected] :
    MulAction.IsAcylindrical G (SimpleGraph.mulCayley S).toUnitMetricGraph.Point := by
  have _ : Finite S := hS.finite.to_subtype
  let P : Generators G S := ⟨Subtype.val, by simpa using hS.closure_eq_top⟩
  have hacyl : ∀ (T : Set G) [Fact (SimpleGraph.mulCayley T).Connected],
      Set.range P.val = T →
      MulAction.IsAcylindrical G (SimpleGraph.mulCayley T).toUnitMetricGraph.Point := by
    rintro T _ rfl; exact P.isAcylindrical_mulCayley_of_finite
  exact hacyl S Subtype.range_coe

private lemma dist_vertex_one_smul_eq_wordLen {G : Type*} [Group G] {S : Set G}
    (hS : IsFiniteSymmGenSet S) [Fact (SimpleGraph.mulCayley S).Connected] (g : G) :
    dist (MetricGraph.Point.vertex (1 : G) : (SimpleGraph.mulCayley S).toUnitMetricGraph.Point)
      (g • (.vertex (1 : G) : (SimpleGraph.mulCayley S).toUnitMetricGraph.Point)) =
      (cayleyWordLength S g : ℝ) := by
  rw [SimpleGraph.smul_mulCayley_vertex, mul_one, SimpleGraph.dist_toUnitMetricGraph_vertex_vertex,
    hS.dist_mulCayley_eq_cayleyWordDist, cayleyWordDist_one_left]

private lemma mem_cayleyBall_of_dist_vertex_one_le' {G : Type*} [Group G] {S : Set G}
    (hS : IsFiniteSymmGenSet S) [Fact (SimpleGraph.mulCayley S).Connected]
    {R : ℝ} (hR : 0 ≤ R) {g : G}
    (hg : dist (MetricGraph.Point.vertex (1 : G) :
      (SimpleGraph.mulCayley S).toUnitMetricGraph.Point)
      (g • (.vertex (1 : G) : (SimpleGraph.mulCayley S).toUnitMetricGraph.Point)) ≤ R) :
    g ∈ cayleyBall S ⌊R⌋₊ := by
  rw [dist_vertex_one_smul_eq_wordLen hS g] at hg
  exact hS.cayleyWordLength_le_iff.mp ((Nat.le_floor_iff hR).mpr hg)

private lemma finite_of_isBounded_orbit_vertex_one' {G : Type*} [Group G] {S : Set G}
    (hS : IsFiniteSymmGenSet S) [Fact (SimpleGraph.mulCayley S).Connected]
    (hbd : Bornology.IsBounded (Set.range fun g : G ↦
      g • (MetricGraph.Point.vertex (1 : G) :
        (SimpleGraph.mulCayley S).toUnitMetricGraph.Point))) :
    Finite G := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (MetricGraph.Point.vertex (1 : G) :
    (SimpleGraph.mulCayley S).toUnitMetricGraph.Point)).mp hbd
  have hR0 : 0 ≤ R := dist_nonneg.trans (Metric.mem_closedBall.mp (hR ⟨1, rfl⟩))
  have hball : ∀ g : G, g ∈ cayleyBall S ⌊R⌋₊ := fun g ↦ by
    refine mem_cayleyBall_of_dist_vertex_one_le' hS hR0 ?_
    have hd := Metric.mem_closedBall.mp (hR ⟨g, rfl⟩); rwa [dist_comm] at hd
  have _ : Finite (cayleyBall S ⌊R⌋₊) := (finite_cayleyBall hS.finite ⌊R⌋₊).to_subtype
  exact Finite.of_injective (fun g : G ↦ (⟨g, hball g⟩ : cayleyBall S ⌊R⌋₊))
    fun _ _ h ↦ congrArg Subtype.val h

private lemma isQuasiIsometry_toUnitMetricGraph_mulCayley' {G : Type*} [Group G] {S : Set G}
    (hS : IsFiniteSymmGenSet S) [Fact (SimpleGraph.mulCayley S).Connected] :
    @Metric.IsQuasiIsometry G (SimpleGraph.mulCayley S).toUnitMetricGraph.Point
      hS.wordMetricSpace.toPseudoMetricSpace _ 1 1
      (fun g : G ↦ SimpleGraph.toUnitMetricGraphVertex (SimpleGraph.mulCayley S)
        (SimpleGraph.WithGraphDist.ofVert g)) := by
  let _ : MetricSpace G := hS.wordMetricSpace
  refine ⟨⟨le_rfl, zero_le_one, fun g₁ g₂ ↦ ?_⟩, fun x ↦ ?_⟩
  · have hdist_eq : dist (SimpleGraph.toUnitMetricGraphVertex (SimpleGraph.mulCayley S)
        (SimpleGraph.WithGraphDist.ofVert g₁))
        (SimpleGraph.toUnitMetricGraphVertex (SimpleGraph.mulCayley S)
          (SimpleGraph.WithGraphDist.ofVert g₂)) = dist g₁ g₂ := by
      rw [SimpleGraph.isometry_toUnitMetricGraphVertex.dist_eq]
      exact hS.wordMetricEquivWithGraphDist.dist_eq g₁ g₂
    rw [hdist_eq, inv_one, one_mul]; exact ⟨by linarith, by linarith⟩
  · obtain ⟨g, hg⟩ := SimpleGraph.exists_smul_vertex_one_dist_le_half S x
    exact ⟨g, by simpa using hg.trans (by norm_num)⟩

private lemma isLoxodromic_mulCayley_of_not_isOfFinOrder {G : Type*} [Group G] {S : Set G}
    (hS : IsFiniteSymmGenSet S) [Fact (SimpleGraph.mulCayley S).Connected]
    [Metric.IsGromovHyperbolic (SimpleGraph.mulCayley S).toUnitMetricGraph.Point]
    {g : G} (hg : ¬ IsOfFinOrder g) :
    MulAction.IsLoxodromic (SimpleGraph.mulCayley S).toUnitMetricGraph.Point g := by
  have _ : MulAction.IsAcylindrical G (SimpleGraph.mulCayley S).toUnitMetricGraph.Point :=
    isAcylindrical_mulCayley_of_isFiniteSymmGenSet hS
  let o : (SimpleGraph.mulCayley S).toUnitMetricGraph.Point := .vertex (1 : G)
  rcases MulAction.IsAcylindrical.isBounded_orbit_or_isLoxodromic (G := G) o g with hbd | hlox
  · exfalso
    obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall o).mp hbd
    have hR0 : 0 ≤ R := dist_nonneg.trans (Metric.mem_closedBall.mp (hR ⟨1, rfl⟩))
    have hball : ∀ n : ℕ, g ^ n ∈ cayleyBall S ⌊R⌋₊ := fun n ↦ by
      refine mem_cayleyBall_of_dist_vertex_one_le' hS hR0 ?_
      have hd := Metric.mem_closedBall.mp (hR
        ⟨⟨g ^ n, Subgroup.mem_zpowers_iff.mpr ⟨(n : ℤ), zpow_natCast g n⟩⟩, rfl⟩)
      rwa [dist_comm] at hd
    have _ : Finite (cayleyBall S ⌊R⌋₊) := (finite_cayleyBall hS.finite ⌊R⌋₊).to_subtype
    obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite
      (fun n : ℕ ↦ (⟨g ^ n, hball n⟩ : cayleyBall S ⌊R⌋₊))
    have hpow_eq : g ^ i = g ^ j := congrArg Subtype.val heq
    wlog hlt : i < j generalizing i j
    · exact this j i hij.symm heq.symm hpow_eq.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
    refine hg (isOfFinOrder_iff_pow_eq_one.mpr ⟨j - i, Nat.sub_pos_of_lt hlt, ?_⟩)
    exact mul_left_cancel (by rw [← pow_add, Nat.add_sub_cancel' hlt.le, hpow_eq, mul_one])
  · exact hlox

private lemma exists_lt_of_zero_of_not'' {P : ℕ → Prop} (N : ℕ) (h0 : P 0) (hN : ¬ P N) :
    ∃ i < N, P i ∧ ¬ P (i + 1) := by
  by_contra! hall
  have hind : ∀ i ≤ N, P i := fun i ↦ by
    induction i with
    | zero => exact fun _ ↦ h0
    | succ i ih => exact fun hi ↦ hall i (Nat.lt_of_succ_le hi) (ih (Nat.le_of_succ_le hi))
  exact hN (hind N le_rfl)

private lemma exists_geodesic_point_dist_le' {X : Type*} [PseudoMetricSpace X]
    [IsGeodesicSpace X] {L C : ℝ} {f : X → ℝ}
    (hf : Metric.IsQuasiIsometricEmbedding L C f) {a b c : X}
    (hab : f a ≤ f b) (hbc : f b ≤ f c) :
    ∃ y : X, dist b y ≤ L * (L + 2 * C) ∧ dist a y + dist y c = dist a c := by
  have hL_pos : 0 < L := hf.pos
  have hC_nn : 0 ≤ C := hf.nonneg
  by_cases hbc_eq : f b = f c
  · refine ⟨c, ?_, by rw [dist_self, add_zero]⟩
    have hlo := hf.le_dist b c; rw [Real.dist_eq, hbc_eq, sub_self, abs_zero] at hlo
    have hmul := mul_le_mul_of_nonneg_left (by linarith : L⁻¹ * dist b c ≤ L + 2 * C) hL_pos.le
    rwa [mul_inv_cancel_left₀ hL_pos.ne'] at hmul
  · have hlt : f b < f c := lt_of_le_of_ne hbc hbc_eq
    obtain ⟨γ, hγ⟩ := IsGeodesicSpace.exists_isGeodesicSegment a c
    let N : ℕ := ⌈dist a c⌉₊ + 1
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.succ_pos _)
    have h0 : f (γ ((0 : ℕ) / (N : ℝ))) ≤ f b := by simpa [hγ.source] using hab
    have hN : ¬ (f (γ ((N : ℕ) / (N : ℝ))) ≤ f b) := by
      rw [div_self hN_pos.ne', hγ.target]; exact not_le.mpr hlt
    obtain ⟨k, hkN, hk_le, hk_gt⟩ :=
      exists_lt_of_zero_of_not'' N (P := fun i : ℕ ↦ f (γ ((i : ℝ) / N)) ≤ f b) h0 hN
    have hk_gt' : f b < f (γ (((k + 1 : ℕ) : ℝ) / N)) := not_le.mp hk_gt
    set t : ℝ := (k : ℝ) / N; set t' : ℝ := ((k + 1 : ℕ) : ℝ) / N
    have ht : t ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hN_pos).mpr (by exact_mod_cast hkN.le)⟩
    have ht' : t' ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hN_pos).mpr (by exact_mod_cast hkN)⟩
    have hdist_tt' : dist (γ t) (γ t') ≤ 1 := by
      rw [hγ.dist_eq t ht t' ht']
      have habs : |t - t'| = (1 : ℝ) / N := by
        dsimp only [t, t']; push_cast
        rw [show (k : ℝ) / (N : ℝ) - ((k : ℝ) + 1) / (N : ℝ) = -(1 / (N : ℝ)) by ring,
          abs_neg, abs_of_pos (one_div_pos.mpr hN_pos)]
      rw [habs, one_div_mul_eq_div]
      exact (div_le_one hN_pos).mpr
        ((Nat.le_ceil (dist a c)).trans (by exact_mod_cast Nat.le_succ ⌈dist a c⌉₊))
    have hf_step : dist (f (γ t)) (f (γ t')) ≤ L + C := by nlinarith [hf.dist_le (γ t) (γ t')]
    have hf_b : dist (f b) (f (γ t)) ≤ L + C := by
      rw [Real.dist_eq] at hf_step ⊢
      have hdiff1 : f (γ t') - f (γ t) ≤ L + C := (abs_sub_le_iff.mp hf_step).2
      rw [abs_of_nonneg (by linarith)]; linarith
    have hlo := hf.le_dist b (γ t)
    have hmul := mul_le_mul_of_nonneg_left (by linarith : L⁻¹ * dist b (γ t) ≤ L + 2 * C) hL_pos.le
    rw [mul_inv_cancel_left₀ hL_pos.ne'] at hmul
    exact ⟨γ t, hmul, by rw [hγ.dist_source_apply ht, hγ.dist_apply_target ht]; ring⟩

private lemma dist_le_gromovProduct_add_of_le' {X : Type*} [PseudoMetricSpace X]
    [IsGeodesicSpace X] {L C : ℝ} {f : X → ℝ}
    (hf : Metric.IsQuasiIsometricEmbedding L C f) (o a b c : X)
    (hab : f a ≤ f b) (hbc : f b ≤ f c) :
    dist o b ≤ Metric.gromovProduct o a b + Metric.gromovProduct o b c + 3 * (L * (L + 2 * C)) := by
  obtain ⟨y, hdy, hgeod⟩ := exists_geodesic_point_dist_le' hf hab hbc
  have h1 : Metric.gromovProduct o a y ≤ Metric.gromovProduct o a b + dist b y := by
    rw [Metric.gromovProduct_eq, Metric.gromovProduct_eq]
    linarith [dist_triangle o b y, dist_triangle a y b, dist_comm y b]
  have h2 : Metric.gromovProduct o y c ≤ Metric.gromovProduct o b c + dist b y := by
    rw [Metric.gromovProduct_eq, Metric.gromovProduct_eq]
    linarith [dist_triangle o b y, dist_triangle b y c]
  have hsum : Metric.gromovProduct o a y + Metric.gromovProduct o y c =
      dist o y + Metric.gromovProduct o a c := by
    rw [Metric.gromovProduct_eq, Metric.gromovProduct_eq, Metric.gromovProduct_eq]; linarith
  linarith [dist_triangle o y b, dist_comm y b, Metric.gromovProduct_nonneg o a c]

private lemma not_isElementarilyEmbeddable_of_three_distinct_boundary' {X : Type*}
    [PseudoMetricSpace X] [IsGeodesicSpace X] [Metric.IsGromovHyperbolic X]
    (o : X) {p₀ p₁ p₂ : Metric.GromovBoundary o}
    (h01 : p₀ ≠ p₁) (h02 : p₀ ≠ p₂) (h12 : p₁ ≠ p₂) :
    ¬ Metric.IsElementarilyEmbeddable X := by
  rintro ⟨L, C, f, hf⟩
  obtain ⟨δ, hδ⟩ := Metric.IsGromovHyperbolic.exists_isGromovHyperbolicWith (X := X)
  obtain ⟨u₀, hu₀, rfl⟩ := p₀.exists_rep
  obtain ⟨u₁, hu₁, rfl⟩ := p₁.exists_rep
  obtain ⟨u₂, hu₂, rfl⟩ := p₂.exists_rep
  have hpair_bd : ∀ {u v : ℕ → X}, Metric.IsGromovSeq o u → Metric.IsGromovSeq o v →
      ¬ Metric.GromovSeqEquiv o u v →
      ∃ M : ℝ, ∃ N : ℕ, 0 ≤ M ∧ ∀ n ≥ N, Metric.gromovProduct o (u n) (v n) ≤ M := by
    intro u v hu hv hneq
    obtain ⟨M₀, hM₀⟩ := not_forall.mp hneq; push Not at hM₀
    let M₁ : ℝ := max M₀ 0
    obtain ⟨Nu, hNu⟩ := hu (M₁ + 2 * δ + 1); obtain ⟨Nv, hNv⟩ := hv (M₁ + 2 * δ + 1)
    obtain ⟨m₀, hm₀, n₀, hn₀, hgp0⟩ := hM₀ (max Nu Nv)
    refine ⟨M₁ + 2 * δ, max Nu Nv, by linarith [le_max_right M₀ 0, hδ.nonneg], fun n hn ↦ ?_⟩
    have h1 := hδ.le_gromovProduct o (u m₀) (u n) (v n₀)
    have hku := hNu m₀ ((le_max_left Nu Nv).trans hm₀) n ((le_max_left Nu Nv).trans hn)
    have hgp_unv : Metric.gromovProduct o (u n) (v n₀) ≤ M₁ + δ := by
      rcases min_le_iff.mp (sub_le_iff_le_add.mp h1) with ha | hb
      · linarith [lt_of_lt_of_le hgp0 (le_max_left M₀ 0), hδ.nonneg]
      · exact hb.trans (by linarith [le_max_left M₀ 0])
    have h2 := hδ.le_gromovProduct o (v n₀) (v n) (u n)
    have hkv := hNv n₀ ((le_max_right Nu Nv).trans hn₀) n ((le_max_right Nu Nv).trans hn)
    rw [Metric.gromovProduct_comm o (v n) (u n), Metric.gromovProduct_comm o (v n₀) (u n)] at h2
    rcases min_le_iff.mp (sub_le_iff_le_add.mp h2) with ha | hb <;> linarith [hδ.nonneg]
  obtain ⟨M₀₁, N₀₁, _, hbd01⟩ :=
    hpair_bd hu₀ hu₁ (fun h ↦ h01 ((Metric.GromovBoundary.mk_eq_mk_iff hu₀ hu₁).mpr h))
  obtain ⟨M₀₂, N₀₂, _, hbd02⟩ :=
    hpair_bd hu₀ hu₂ (fun h ↦ h02 ((Metric.GromovBoundary.mk_eq_mk_iff hu₀ hu₂).mpr h))
  obtain ⟨M₁₂, N₁₂, _, hbd12⟩ :=
    hpair_bd hu₁ hu₂ (fun h ↦ h12 ((Metric.GromovBoundary.mk_eq_mk_iff hu₁ hu₂).mpr h))
  let M : ℝ := max M₀₁ (max M₀₂ M₁₂)
  let B : ℝ := 2 * M + 3 * (L * (L + 2 * C)) + 1
  obtain ⟨K₀, hK₀⟩ := tendsto_atTop_atTop.mp hu₀.tendsto_dist_atTop B
  obtain ⟨K₁, hK₁⟩ := tendsto_atTop_atTop.mp hu₁.tendsto_dist_atTop B
  obtain ⟨K₂, hK₂⟩ := tendsto_atTop_atTop.mp hu₂.tendsto_dist_atTop B
  let n : ℕ := max (max N₀₁ (max N₀₂ N₁₂)) (max K₀ (max K₁ K₂))
  have hnN : max N₀₁ (max N₀₂ N₁₂) ≤ n := le_max_left _ _
  have hnK : max K₀ (max K₁ K₂) ≤ n := le_max_right _ _
  have g01 : Metric.gromovProduct o (u₀ n) (u₁ n) ≤ M :=
    (hbd01 n ((le_max_left N₀₁ (max N₀₂ N₁₂)).trans hnN)).trans (le_max_left M₀₁ (max M₀₂ M₁₂))
  have g02 : Metric.gromovProduct o (u₀ n) (u₂ n) ≤ M :=
    (hbd02 n (((le_max_left N₀₂ N₁₂).trans (le_max_right N₀₁ (max N₀₂ N₁₂))).trans hnN)).trans
      ((le_max_left M₀₂ M₁₂).trans (le_max_right M₀₁ (max M₀₂ M₁₂)))
  have g12 : Metric.gromovProduct o (u₁ n) (u₂ n) ≤ M :=
    (hbd12 n (((le_max_right N₀₂ N₁₂).trans (le_max_right N₀₁ (max N₀₂ N₁₂))).trans hnN)).trans
      ((le_max_right M₀₂ M₁₂).trans (le_max_right M₀₁ (max M₀₂ M₁₂)))
  have d0 := hK₀ n ((le_max_left K₀ (max K₁ K₂)).trans hnK)
  have d1 := hK₁ n (((le_max_left K₁ K₂).trans (le_max_right K₀ (max K₁ K₂))).trans hnK)
  have d2 := hK₂ n (((le_max_right K₁ K₂).trans (le_max_right K₀ (max K₁ K₂))).trans hnK)
  have hmid : ∀ a b c : X, f a ≤ f b → f b ≤ f c → B ≤ dist o b →
      Metric.gromovProduct o a b ≤ M → Metric.gromovProduct o b c ≤ M → False :=
    fun a b c hab hbc hdb hgab hgbc ↦ by
      linarith [dist_le_gromovProduct_add_of_le' hf o a b c hab hbc]
  have g10 : Metric.gromovProduct o (u₁ n) (u₀ n) ≤ M := Metric.gromovProduct_comm o _ _ ▸ g01
  have g20 : Metric.gromovProduct o (u₂ n) (u₀ n) ≤ M := Metric.gromovProduct_comm o _ _ ▸ g02
  have g21 : Metric.gromovProduct o (u₂ n) (u₁ n) ≤ M := Metric.gromovProduct_comm o _ _ ▸ g12
  rcases le_total (f (u₀ n)) (f (u₁ n)) with h01' | h10' <;>
    rcases le_total (f (u₁ n)) (f (u₂ n)) with h12' | h21' <;>
    rcases le_total (f (u₀ n)) (f (u₂ n)) with h02' | h20'
  · exact hmid _ _ _ h01' h12' d1 g01 g12
  · exact hmid _ _ _ h01' h12' d1 g01 g12
  · exact hmid _ _ _ h02' h21' d2 g02 g21
  · exact hmid _ _ _ h20' h01' d0 g20 g01
  · exact hmid _ _ _ h10' h02' d0 g10 g02
  · exact hmid _ _ _ h12' h20' d2 g12 g20
  · exact hmid _ _ _ h10' h02' d0 g10 g02
  · exact hmid _ _ _ h21' h10' d1 g21 g10

/-- **Uniform Finite Subgroup Cardinality Bound** (Bridson–Haefliger III.$\Gamma$.3.2): every
word-hyperbolic group $G$ admits a uniform upper bound $M \ge 1$ on `Nat.card F` across all finite
subgroups $F \le G$. -/
theorem exists_natCard_le_of_isWordHyperbolicGroup {G : Type*} [Group G]
    (hG : IsWordHyperbolicGroup G) :
    ∃ M : ℕ, 1 ≤ M ∧ ∀ F : Subgroup G, Finite F → Nat.card F ≤ M := by
  rcases hG with ⟨_, S, hS, hS_hyp⟩
  have hG' : IsWordHyperbolicGroup G := ⟨hS.fg, S, hS, hS_hyp⟩
  let _ : Fact (SimpleGraph.mulCayley S).Connected := ⟨hS.connected_mulCayley⟩
  have _ : Metric.IsGromovHyperbolic (SimpleGraph.mulCayley S).toUnitMetricGraph.Point :=
    (isWordHyperbolicGroup_iff_toUnitMetricGraph_mulCayley hS).mp hG'
  obtain ⟨δ, hδ⟩ := Metric.IsGromovHyperbolic.exists_isGromovHyperbolicWith
    (X := (SimpleGraph.mulCayley S).toUnitMetricGraph.Point)
  let R : ℕ := ⌊4 * δ + 2⌋₊
  have hR_nn : 0 ≤ 4 * δ + 2 := by linarith [hδ.nonneg]
  have _ : Finite (cayleyBall S R) := (finite_cayleyBall hS.finite R).to_subtype
  have _ : Nonempty (cayleyBall S R) := ⟨⟨1, one_mem_cayleyBall hS.one_mem R⟩⟩
  refine ⟨Nat.card (cayleyBall S R), Nat.card_pos, fun F hF ↦ ?_⟩
  let _ : Finite F := hF
  let o : (SimpleGraph.mulCayley S).toUnitMetricGraph.Point := .vertex (1 : G)
  have hbd : Bornology.IsBounded (MulAction.orbit F o) :=
    (Set.finite_range (fun f : F ↦ f • o)).isBounded
  obtain ⟨y, hy⟩ := Metric.IsGromovHyperbolicWith.exists_dist_smul_le_of_isBounded_orbit
    hδ F o hbd zero_lt_one
  obtain ⟨g, hg⟩ := SimpleGraph.exists_smul_vertex_one_dist_le_half S y
  have hconj_mem : ∀ f : F, g⁻¹ * f.1 * g ∈ cayleyBall S R := fun f ↦ by
    refine mem_cayleyBall_of_dist_vertex_one_le' hS hR_nn ?_
    have hdist_eq : dist o ((g⁻¹ * f.1 * g) • o) = dist (g • o) (f.1 • (g • o)) := by
      have heq : g * (g⁻¹ * f.1 * g) = f.1 * g := by group
      rw [← dist_smul g o ((g⁻¹ * f.1 * g) • o), ← mul_smul, heq, mul_smul]
    have h3 : dist (f.1 • y) (f.1 • (g • o)) ≤ 1 / 2 := by rw [dist_smul, dist_comm]; exact hg
    linarith [dist_triangle4 (g • o) y (f.1 • y) (f.1 • (g • o)), hy f.1 f.2]
  exact Nat.card_le_card_of_injective
    (fun f : F ↦ (⟨g⁻¹ * f.1 * g, hconj_mem f⟩ : cayleyBall S R))
    fun f₁ f₂ h ↦ Subtype.ext (mul_left_cancel (mul_right_cancel (congrArg Subtype.val h)))

/-- **Centralizer Virtual Cyclicity and Quasiconvexity in Word-Hyperbolic Groups**: for any element
$g \in G$ of infinite order in a word-hyperbolic group $G$, its centralizer $C_G(g)$ is virtually
cyclic and word-quasiconvex (hence finitely generated and quasi-isometrically embedded). -/
theorem isVirtuallyCyclic_centralizer_of_isWordHyperbolicGroup
    {G : Type*} [Group G] (hG : IsWordHyperbolicGroup G) {g : G} (hg : ¬ IsOfFinOrder g) :
    IsVirtuallyCyclic (Subgroup.centralizer ({g} : Set G)) ∧
      (Subgroup.centralizer ({g} : Set G)).IsWordQuasiconvex := by
  rcases hG with ⟨_, S, hS, hS_hyp⟩
  have hG' : IsWordHyperbolicGroup G := ⟨hS.fg, S, hS, hS_hyp⟩
  let _ : Fact (SimpleGraph.mulCayley S).Connected := ⟨hS.connected_mulCayley⟩
  have _ : Metric.IsGromovHyperbolic (SimpleGraph.mulCayley S).toUnitMetricGraph.Point :=
    (isWordHyperbolicGroup_iff_toUnitMetricGraph_mulCayley hS).mp hG'
  have _ : MulAction.IsAcylindrical G (SimpleGraph.mulCayley S).toUnitMetricGraph.Point :=
    isAcylindrical_mulCayley_of_isFiniteSymmGenSet hS
  let o : (SimpleGraph.mulCayley S).toUnitMetricGraph.Point := .vertex (1 : G)
  have hlox := isLoxodromic_mulCayley_of_not_isOfFinOrder hS hg
  let Csub := Subgroup.centralizer ({g} : Set G)
  let P : Subgroup G := MulAction.pairStabilizer G o (hlox.posFix o) (hlox.negFix o)
  have hsub : Csub ≤ P := fun z hz ↦ by
    have hcomm : g * z = z * g := Subgroup.mem_centralizer_iff.mp hz g (Set.mem_singleton g)
    have hconj : z * g * z⁻¹ = g := by rw [← hcomm, mul_inv_cancel_right]
    rw [MulAction.mem_pairStabilizer_iff, ← hlox.boundaryFixSet_eq_pair o,
      ← MulAction.boundaryFixSet_conj, hconj]
  have hvc : IsVirtuallyCyclic Csub := by
    rcases MulAction.IsAcylindrical.pairStabilizer_virtuallyCyclic_or_finite (G := G)
        (hlox.posFix_ne_negFix o) with ⟨hvcP, _⟩ | hfinP
    · have _ := hvcP
      exact IsVirtuallyCyclic.of_injective (Subgroup.inclusion hsub)
        (Subgroup.inclusion_injective hsub)
    · have _ : Finite P := hfinP
      exact IsVirtuallyCyclic.of_injective (Subgroup.inclusion hsub)
        (Subgroup.inclusion_injective hsub)
  refine ⟨hvc, ?_⟩
  have _ : IsVirtuallyCyclic Csub := hvc
  obtain ⟨H₀, hH₀_cyc, hH₀_fi, hH₀_norm⟩ :=
    IsVirtuallyCyclic.exists_isCyclic_and_finiteIndex_and_normal Csub
  let gC : Csub :=
    ⟨g, Subgroup.mem_centralizer_iff.mpr fun _ hx ↦ by rw [Set.mem_singleton_iff.mp hx]⟩
  have _ : Finite (Csub ⧸ H₀) := Subgroup.finite_quotient_of_finiteIndex
  obtain ⟨i, j, hij, heq_q⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun n : ℕ ↦ (QuotientGroup.mk (gC ^ n) : Csub ⧸ H₀))
  have hpow_mem : ∃ m : ℕ, 0 < m ∧ gC ^ m ∈ H₀ := by
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · refine ⟨j - i, Nat.sub_pos_of_lt hlt, ?_⟩
      have hm := QuotientGroup.eq.mp heq_q
      rwa [(Nat.add_sub_cancel' hlt.le).symm, pow_add, inv_mul_cancel_left] at hm
    · refine ⟨i - j, Nat.sub_pos_of_lt hgt, ?_⟩
      have hm := QuotientGroup.eq.mp heq_q.symm
      rwa [(Nat.add_sub_cancel' hgt.le).symm, pow_add, inv_mul_cancel_left] at hm
  obtain ⟨m, hm_pos, hm_H₀⟩ := hpow_mem
  obtain ⟨z, hz⟩ := IsCyclic.exists_generator (α := H₀)
  obtain ⟨k, hk⟩ := hz ⟨gC ^ m, hm_H₀⟩
  have hz_inf : ¬ IsOfFinOrder (z.1.1 : G) := fun hfin ↦ by
    have hpow_k : IsOfFinOrder ((z.1.1 : G) ^ k) := hfin.zpow
    have heq_gm : (z.1.1 : G) ^ k = g ^ m := by simpa using congrArg (fun x : H₀ ↦ x.1.1) hk
    rw [heq_gm] at hpow_k
    obtain ⟨n, hn_pos, hgn⟩ := isOfFinOrder_iff_pow_eq_one.mp hpow_k
    exact hg (isOfFinOrder_iff_pow_eq_one.mpr ⟨m * n, Nat.mul_pos hm_pos hn_pos,
      by rw [pow_mul, hgn]⟩)
  have hz_lox := isLoxodromic_mulCayley_of_not_isOfFinOrder hS hz_inf
  obtain ⟨Lz, Cz, hqie_z⟩ :=
    (MulAction.stableTranslationLength_pos_iff_isQuasiIsometricEmbedding_zpow o (z.1.1 : G)).mp
      (hz_lox.stableTranslationLength_pos o)
  let _ : Fintype (Csub ⧸ H₀) := Fintype.ofFinite (Csub ⧸ H₀)
  let T₀ : Set Csub := insert z.1 (Set.range fun q : Csub ⧸ H₀ ↦ Quotient.out q)
  have hT₀_fin : T₀.Finite := (Set.finite_range _).insert z.1
  have hT₀_cl : Subgroup.closure T₀ = ⊤ := by
    rw [eq_top_iff]; intro c _
    let q : Csub ⧸ H₀ := QuotientGroup.mk c
    let r : Csub := Quotient.out q
    have hcr : c * r⁻¹ ∈ H₀ := by
      have hc := hH₀_norm.conj_mem (r⁻¹ * c) (QuotientGroup.eq.mp (Quotient.out_eq' q)) c
      rwa [show c * (r⁻¹ * c) * c⁻¹ = c * r⁻¹ by group] at hc
    obtain ⟨n, hn⟩ := hz ⟨c * r⁻¹, hcr⟩
    have hc_eq : c = z.1 ^ n * r := by
      have hv : z.1 ^ n = c * r⁻¹ := congrArg Subtype.val hn; rw [hv, inv_mul_cancel_right]
    rw [hc_eq]
    exact mul_mem (zpow_mem (Subgroup.subset_closure (Set.mem_insert _ _)) n)
      (Subgroup.subset_closure (Set.mem_insert_of_mem _ ⟨q, rfl⟩))
  let T : Set Csub := symmUnit T₀
  have hT : IsFiniteSymmGenSet T := isFiniteSymmGenSet_symmUnit hT₀_fin hT₀_cl
  let M_T : ℕ := by
    classical
    exact max (hT.finite.toFinset.sup (fun t : Csub ↦ cayleyWordLength S t.1)) 1
  have h_upper : ∀ x y : Csub,
      (cayleyWordDist S x.1 y.1 : ℝ) ≤ (M_T : ℝ) * (cayleyWordDist T x y : ℝ) := by
    classical
    intro x y
    have hsub' : ∀ d : ℕ, ∀ c : Csub, c ∈ cayleyBall T d →
        cayleyWordLength S c.1 ≤ M_T * d := fun d ↦ by
      induction d with
      | zero => intro c hc; rw [cayleyBall_zero, Set.mem_singleton_iff] at hc; subst hc; simp
      | succ d ih =>
        intro c hc; rw [cayleyBall_succ] at hc
        obtain ⟨a, ha, b, hb, rfl⟩ := hc
        have h1 := ih a ha
        have h2 : cayleyWordLength S b.1 ≤ M_T :=
          (Finset.le_sup (f := fun t : Csub ↦ cayleyWordLength S t.1)
            (hT.finite.mem_toFinset.mpr hb)).trans (le_max_left _ 1)
        have hmul := hS.cayleyWordLength_mul_le a.1 b.1
        rw [Subgroup.coe_mul, Nat.mul_succ]; omega
    exact_mod_cast hsub' _ (x⁻¹ * y) (hT.mem_cayleyBall_cayleyWordLength (x⁻¹ * y))
  let D_S : ℕ := Finset.univ.sup fun q : Csub ⧸ H₀ ↦ cayleyWordLength S (Quotient.out q).1
  have hzT : z.1 ∈ T := mem_symmUnit_iff.mpr (Or.inl (Set.mem_insert _ _))
  have hzT_inv : (z.1)⁻¹ ∈ T := hT.inv_eq_self ▸ Set.inv_mem_inv.mpr hzT
  have hz_len_T : ∀ n : ℤ, cayleyWordLength T (z.1 ^ n) ≤ n.natAbs := fun n ↦ by
    have hpow : ∀ u : Csub, u ∈ T → ∀ d : ℕ, u ^ d ∈ cayleyBall T d := fun u hu d ↦ by
      induction d with
      | zero => rw [pow_zero]; exact one_mem_cayleyBall hT.one_mem 0
      | succ d ih => rw [pow_succ, cayleyBall_succ]; exact ⟨u ^ d, ih, u, hu, rfl⟩
    cases n with
    | ofNat d => exact cayleyWordLength_le_of_mem (by simpa using hpow z.1 hzT d)
    | negSucc d =>
      exact cayleyWordLength_le_of_mem (by
        simpa [zpow_negSucc, inv_pow, Int.natAbs_negSucc] using hpow (z.1)⁻¹ hzT_inv (d + 1))
  have h_lower : ∀ c : Csub,
      (cayleyWordLength T c : ℝ) ≤
        Lz * (cayleyWordLength S c.1 : ℝ) + (Lz * (D_S + Cz) + 1) := fun c ↦ by
    let q : Csub ⧸ H₀ := QuotientGroup.mk c
    let r : Csub := Quotient.out q
    have hcr : c * r⁻¹ ∈ H₀ := by
      have hc := hH₀_norm.conj_mem (r⁻¹ * c) (QuotientGroup.eq.mp (Quotient.out_eq' q)) c
      rwa [show c * (r⁻¹ * c) * c⁻¹ = c * r⁻¹ by group] at hc
    obtain ⟨n, hn⟩ := hz ⟨c * r⁻¹, hcr⟩
    have hc_eq : c = z.1 ^ n * r := by
      have hv : z.1 ^ n = c * r⁻¹ := congrArg Subtype.val hn; rw [hv, inv_mul_cancel_right]
    have hrT : r ∈ T := mem_symmUnit_iff.mpr (Or.inl (Set.mem_insert_of_mem _ ⟨q, rfl⟩))
    have hc_T : cayleyWordLength T c ≤ n.natAbs + 1 := by
      rw [hc_eq]
      exact (hT.cayleyWordLength_mul_le _ _).trans
        (Nat.add_le_add (hz_len_T n) (cayleyWordLength_le_of_mem
          (by rw [cayleyBall_one]; exact hrT)))
    have hzn_dist := hqie_z.le_dist 0 n
    have hd0n : dist (0 : ℤ) n = (n.natAbs : ℝ) := by
      rw [Int.dist_eq, Int.cast_zero, zero_sub, abs_neg, ← Int.cast_abs, Int.abs_eq_natAbs]; rfl
    rw [hd0n, zpow_zero, one_smul] at hzn_dist
    have hdist_X : dist o (((z.1.1 : G) ^ n) • o) = (cayleyWordLength S ((z.1 ^ n).1) : ℝ) :=
      dist_vertex_one_smul_eq_wordLen hS ((z.1 ^ n).1)
    rw [show (z.1 ^ n).1 = (z.1.1 : G) ^ n from rfl] at hdist_X
    rw [hdist_X] at hzn_dist
    have hr_S : cayleyWordLength S r.1 ≤ D_S :=
      Finset.le_sup (f := fun q' : Csub ⧸ H₀ ↦ cayleyWordLength S (Quotient.out q').1)
        (Finset.mem_univ q)
    have hzn_S : cayleyWordLength S ((z.1 ^ n).1) ≤ cayleyWordLength S c.1 + D_S := by
      have hzn_eq : (z.1 ^ n).1 = c.1 * r.1⁻¹ := by
        rw [hc_eq, Subgroup.coe_mul, mul_inv_cancel_right]
      rw [hzn_eq]
      have hmul := hS.cayleyWordLength_mul_le c.1 r.1⁻¹
      rw [hS.cayleyWordLength_inv] at hmul; omega
    have hzn_dist' : Lz⁻¹ * (n.natAbs : ℝ) ≤ (cayleyWordLength S ((z.1 ^ n).1) : ℝ) + Cz := by
      have hcoe : ((z.1 : G) ^ n) = (z.1 ^ n).1 := rfl
      rw [← hcoe]; exact sub_le_iff_le_add.mp hzn_dist
    have hmul_Lz := mul_le_mul_of_nonneg_left hzn_dist' hqie_z.pos.le
    rw [mul_inv_cancel_left₀ hqie_z.pos.ne'] at hmul_Lz
    have hc_TR : (cayleyWordLength T c : ℝ) ≤ (n.natAbs : ℝ) + 1 := by exact_mod_cast hc_T
    have hzn_SR : (cayleyWordLength S ((z.1 ^ n).1) : ℝ) ≤
        (cayleyWordLength S c.1 : ℝ) + (D_S : ℝ) := by exact_mod_cast hzn_S
    nlinarith [hqie_z.pos]
  let L_tot : ℝ := max Lz (M_T : ℝ)
  let C_tot : ℝ := Lz * (D_S + Cz) + 1
  have hL_tot1 : 1 ≤ L_tot := hqie_z.one_le.trans (le_max_left _ _)
  have hL_tot_pos : 0 < L_tot := zero_lt_one.trans_le hL_tot1
  have hC_tot0 : 0 ≤ C_tot := by
    have := hqie_z.pos; have := hqie_z.nonneg; positivity
  have hqie_C : @Metric.IsQuasiIsometricEmbedding Csub G hT.wordMetricSpace.toPseudoMetricSpace
      hS.wordMetricSpace.toPseudoMetricSpace L_tot C_tot Subtype.val := by
    refine ⟨hL_tot1, hC_tot0, fun x y ↦ ?_⟩
    change L_tot⁻¹ * (cayleyWordDist T x y : ℝ) - C_tot ≤ (cayleyWordDist S x.1 y.1 : ℝ) ∧
      (cayleyWordDist S x.1 y.1 : ℝ) ≤ L_tot * (cayleyWordDist T x y : ℝ) + C_tot
    refine ⟨?_, ?_⟩
    · have hlow := h_lower (x⁻¹ * y)
      have h1 : (cayleyWordLength T (x⁻¹ * y) : ℝ) ≤
          L_tot * (cayleyWordLength S (x⁻¹ * y).1 : ℝ) + L_tot * C_tot := by
        have hLz : Lz ≤ L_tot := le_max_left _ _
        nlinarith [Nat.cast_nonneg (α := ℝ) (cayleyWordLength S (x⁻¹ * y).1)]
      have hmul := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hL_tot_pos.le)
      rw [mul_add, inv_mul_cancel_left₀ hL_tot_pos.ne', inv_mul_cancel_left₀ hL_tot_pos.ne'] at hmul
      change L_tot⁻¹ * (cayleyWordLength T (x⁻¹ * y) : ℝ) - C_tot ≤
        (cayleyWordLength S (x.1⁻¹ * y.1) : ℝ)
      have hcoe : (x⁻¹ * y).1 = x.1⁻¹ * y.1 := rfl
      linarith [hcoe ▸ hmul]
    · have hup := h_upper x y
      have hMT : (M_T : ℝ) ≤ L_tot := le_max_right _ _
      nlinarith [Nat.cast_nonneg (α := ℝ) (cayleyWordDist T x y)]
  obtain ⟨σ, hσ⟩ := Subgroup.isWordQuasiconvexWith_of_isQuasiIsometricEmbedding hS hG' hT hqie_C
  exact ⟨S, hS, σ, hσ⟩

private lemma exists_isQuasiIsometry_int_of_isVirtuallyCyclic {G : Type*} [Group G]
    {S : Set G} (hS : IsFiniteSymmGenSet S) [Fact (SimpleGraph.mulCayley S).Connected]
    [Metric.IsGromovHyperbolic (SimpleGraph.mulCayley S).toUnitMetricGraph.Point]
    [IsVirtuallyCyclic G] (hfinG : ¬ Finite G) :
    ∃ (L C' : ℝ) (z : G),
      Metric.IsQuasiIsometry L C' (fun n : ℤ ↦ (z ^ n) •
        (MetricGraph.Point.vertex (1 : G) :
          (SimpleGraph.mulCayley S).toUnitMetricGraph.Point)) := by
  let oX : (SimpleGraph.mulCayley S).toUnitMetricGraph.Point := .vertex (1 : G)
  obtain ⟨H, hH_cyc, hH_fi, hH_norm⟩ :=
    IsVirtuallyCyclic.exists_isCyclic_and_finiteIndex_and_normal G
  have hH_nfin : ¬ Finite H := fun hH_fin ↦
    hfinG ((Subgroup.finite_iff_finite_and_finiteIndex H).mpr ⟨hH_fin, hH_fi⟩)
  obtain ⟨z, hz⟩ := IsCyclic.exists_generator (α := H)
  have hz_inf : ¬ IsOfFinOrder (z : G) := fun hfin ↦ by
    obtain ⟨n, hn_pos, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
    have hzn : z ^ n = 1 :=
      Subtype.ext (by simpa only [Subgroup.coe_pow, Subgroup.coe_one] using hpow)
    have hsurj : Function.Surjective (fun i : Fin n ↦ z ^ (i : ℕ)) := fun y ↦ by
      obtain ⟨k, rfl⟩ := hz y
      have hnn : 0 ≤ k % (n : ℤ) := Int.emod_nonneg k (by omega)
      refine ⟨⟨(k % (n : ℤ)).toNat, (Int.toNat_lt hnn).mpr
        (Int.emod_lt_of_pos k (by omega))⟩, ?_⟩
      change z ^ (k % (n : ℤ)).toNat = z ^ k
      conv_rhs => rw [← Int.mul_ediv_add_emod k n, zpow_add, zpow_mul, zpow_natCast, hzn,
        one_zpow, one_mul]
      rw [← zpow_natCast, Int.toNat_of_nonneg hnn]
    exact hH_nfin (Finite.of_surjective _ hsurj)
  have hz_lox := isLoxodromic_mulCayley_of_not_isOfFinOrder hS hz_inf
  obtain ⟨L, C, hqie⟩ :=
    (MulAction.stableTranslationLength_pos_iff_isQuasiIsometricEmbedding_zpow oX (z : G)).mp
      (hz_lox.stableTranslationLength_pos oX)
  have _ : Finite (G ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
  let _ : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
  let D : ℝ := Finset.univ.sup' Finset.univ_nonempty fun q : G ⧸ H ↦
    dist oX ((Quotient.out q) • oX)
  let C' : ℝ := max C (D + 1 / 2)
  refine ⟨L, C', (z : G), ⟨⟨hqie.one_le, le_trans hqie.nonneg (le_max_left _ _), fun m n ↦ ?_⟩,
    fun x ↦ ?_⟩⟩
  · have hmn := hqie.2.2 m n; have hle : C ≤ C' := le_max_left _ _
    exact ⟨by linarith, by linarith⟩
  · obtain ⟨g, hg_half⟩ := SimpleGraph.exists_smul_vertex_one_dist_le_half S x
    let q : G ⧸ H := QuotientGroup.mk g
    let r : G := Quotient.out q
    have hmem_left : g * r⁻¹ ∈ H := by
      have hconj := hH_norm.conj_mem (r⁻¹ * g) (QuotientGroup.eq.mp (Quotient.out_eq' q)) g
      rwa [show g * (r⁻¹ * g) * g⁻¹ = g * r⁻¹ by group] at hconj
    obtain ⟨k, hk⟩ := hz ⟨g * r⁻¹, hmem_left⟩
    have hg_eq : g = (z : G) ^ k * r := by
      have hv : (z : G) ^ k = g * r⁻¹ := by simpa using congrArg Subtype.val hk
      rw [hv, inv_mul_cancel_right]
    have hdist_r : dist (((z : G) ^ k) • oX) (g • oX) ≤ D := by
      have h1 : dist (((z : G) ^ k) • oX) (g • oX) = dist oX (r • oX) := by
        conv_lhs => rw [hg_eq, mul_smul]
        exact dist_smul ((z : G) ^ k) oX (r • oX)
      rw [h1]
      exact Finset.le_sup' (fun q' : G ⧸ H ↦ dist oX ((Quotient.out q') • oX))
        (Finset.mem_univ q)
    refine ⟨k, ?_⟩
    have htri := dist_triangle (((z : G) ^ k) • oX) (g • oX) x
    linarith [le_max_right C (D + 1 / 2)]

/-- **Elementary Hyperbolic Group Classification (`List.TFAE`)**: for any word-hyperbolic group $G$
and any finite symmetric generating set $S \ni 1$ with basepoint $o \in G$, the following are
equivalent:
1. $G$ is virtually cyclic (`Group.IsVirtuallyCyclic G`);
2. $\partial_\infty(G, d_S)$ is finite of cardinality at most $2$;
3. $(G, d_S)$ is elementarily embeddable into $\mathbb{R}$ (`Metric.IsElementarilyEmbeddable`);
4. $(G, d_S)$ fails `Metric.IsNonElementaryHyperbolic`. -/
theorem isVirtuallyCyclic_tfae_of_isWordHyperbolicGroup {G : Type*} [Group G]
    (hG : IsWordHyperbolicGroup G) {S : Set G} (hS : IsFiniteSymmGenSet S) (o : G) :
    let mG := hS.wordMetricSpace.toPseudoMetricSpace
    let hhypG := hG.isGromovHyperbolic hS
    List.TFAE [
      IsVirtuallyCyclic G,
      Finite (@Metric.GromovBoundary G mG o hhypG) ∧
        Nat.card (@Metric.GromovBoundary G mG o hhypG) ≤ 2,
      @Metric.IsElementarilyEmbeddable G mG,
      ¬ @Metric.IsNonElementaryHyperbolic G mG] := by
  intro mG hhypG
  let _ : Fact (SimpleGraph.mulCayley S).Connected := ⟨hS.connected_mulCayley⟩
  have hhypX : Metric.IsGromovHyperbolic (SimpleGraph.mulCayley S).toUnitMetricGraph.Point :=
    (isWordHyperbolicGroup_iff_toUnitMetricGraph_mulCayley hS).mp hG
  have _ : MulAction.IsAcylindrical G (SimpleGraph.mulCayley S).toUnitMetricGraph.Point :=
    isAcylindrical_mulCayley_of_isFiniteSymmGenSet hS
  let X := (SimpleGraph.mulCayley S).toUnitMetricGraph.Point
  let oX : X := .vertex (1 : G)
  have hqi_GX : @Metric.IsQuasiIsometry G X mG _ 1 1
      (fun g : G ↦ SimpleGraph.toUnitMetricGraphVertex (SimpleGraph.mulCayley S)
        (SimpleGraph.WithGraphDist.ofVert g)) :=
    isQuasiIsometry_toUnitMetricGraph_mulCayley' hS
  let e_bd : @Metric.GromovBoundary G mG o hhypG ≃ₜ Metric.GromovBoundary oX :=
    @Metric.gromovBoundaryHomeomorph G X mG _ hhypG hhypX hS.isRoughlyGeodesic
      (by infer_instance) 1 1 _ hqi_GX o oX
  tfae_have 3 ↔ 4 := by
    rw [@Metric.isNonElementaryHyperbolic_iff G mG]
    exact ⟨fun helem hne ↦ hne.2 helem, fun hnot ↦ by
      by_contra hnel; exact hnot ⟨hhypG, hnel⟩⟩
  tfae_have 1 → 2 := by
    intro hvc
    by_cases hfinG : Finite G
    · let _ : MetricSpace G := hS.wordMetricSpace
      let _ : Metric.IsGromovHyperbolic G := hhypG
      have hbd : BoundedSpace G := ⟨Set.finite_univ.isBounded⟩
      have hemp : IsEmpty (Metric.GromovBoundary o) :=
        Metric.isEmpty_gromovBoundary_of_boundedSpace o
      exact ⟨Finite.of_subsingleton, by rw [Nat.card_of_isEmpty]; omega⟩
    · obtain ⟨L, C', z, hqi_ZX⟩ := exists_isQuasiIsometry_int_of_isVirtuallyCyclic hS hfinG
      let e_ZX : Metric.GromovBoundary (0 : ℤ) ≃ₜ Metric.GromovBoundary oX :=
        Metric.gromovBoundaryHomeomorph hqi_ZX (0 : ℤ) oX
      let e_bool : @Metric.GromovBoundary G mG o hhypG ≃ₜ Bool :=
        e_bd.trans (e_ZX.symm.trans Metric.gromovBoundaryIntHomeomorphBool)
      exact ⟨Finite.of_equiv Bool e_bool.symm.toEquiv,
        by rw [Nat.card_congr e_bool.toEquiv, Nat.card_eq_fintype_card, Fintype.card_bool]⟩
  tfae_have 2 → 3 := by
    rintro ⟨_, _⟩
    by_contra hnot_elem
    have hnot_X : ¬ Metric.IsElementarilyEmbeddable X := fun hX ↦
      hnot_elem
        ((@Metric.IsQuasiIsometry.isElementarilyEmbeddable_iff G X mG _ 1 1 _ hqi_GX).mpr hX)
    have _ : Finite (Metric.GromovBoundary oX) := Finite.of_equiv _ e_bd.toEquiv
    have hnot_ne : ¬ PaperLib.MulAction.IsNonelementary G oX := fun hne ↦
      hne.infinite_limitSet (Set.toFinite _)
    rw [MulAction.IsAcylindrical.isNonelementary_iff_not_isBounded_and_not_isVirtuallyCyclic
      (G := G) oX] at hnot_ne
    push Not at hnot_ne
    by_cases hbd_orb : Bornology.IsBounded (Set.range fun g : G ↦ g • oX)
    · have _ : Finite G := finite_of_isBounded_orbit_vertex_one' hS hbd_orb
      let _ : MetricSpace G := hS.wordMetricSpace
      obtain ⟨D, hD⟩ := Set.finite_univ.isBounded.subset_closedBall (1 : G)
      have hD0 : 0 ≤ D := dist_nonneg.trans (Metric.mem_closedBall.mp (hD (Set.mem_univ 1)))
      refine hnot_elem ⟨1, 2 * D, fun _ ↦ 0, ⟨le_rfl, by positivity, fun x y ↦ ?_⟩⟩
      rw [Real.dist_eq, sub_zero, abs_zero, inv_one, one_mul]
      have hx : dist x 1 ≤ D := Metric.mem_closedBall.mp (hD (Set.mem_univ x))
      have hy : dist y 1 ≤ D := Metric.mem_closedBall.mp (hD (Set.mem_univ y))
      have hxy : dist x y ≤ 2 * D := by linarith [dist_triangle x 1 y, dist_comm y 1]
      have h0 : 0 ≤ dist x y := dist_nonneg
      exact ⟨by linarith, by linarith⟩
    · have _ : IsVirtuallyCyclic G := hnot_ne hbd_orb
      have hfinG : ¬ Finite G := fun _ ↦
        hbd_orb (Set.finite_range (fun g : G ↦ g • oX)).isBounded
      obtain ⟨L, C', z, hqi_ZX⟩ := exists_isQuasiIsometry_int_of_isVirtuallyCyclic hS hfinG
      exact hnot_X (hqi_ZX.isElementarilyEmbeddable_iff.mp Metric.isElementarilyEmbeddable_int)
  tfae_have 3 → 1 := by
    intro helem
    have hX_elem : Metric.IsElementarilyEmbeddable X :=
      (@Metric.IsQuasiIsometry.isElementarilyEmbeddable_iff G X mG _ 1 1 _ hqi_GX).mp helem
    by_contra hnvc
    by_cases hbd_orb : Bornology.IsBounded (Set.range fun g : G ↦ g • oX)
    · have _ : Finite G := finite_of_isBounded_orbit_vertex_one' hS hbd_orb
      exact hnvc inferInstance
    · have hne : PaperLib.MulAction.IsNonelementary G oX :=
        (MulAction.IsAcylindrical.isNonelementary_iff_not_isBounded_and_not_isVirtuallyCyclic
          oX).mpr ⟨hbd_orb, hnvc⟩
      obtain ⟨p₀, p₁, p₂, _, _, _, h01, h02, h12⟩ := hne.exists_three_distinct
      exact not_isElementarilyEmbeddable_of_three_distinct_boundary' oX h01 h02 h12 hX_elem
  tfae_have 3 → 4 := fun h ↦ (tfae_3_iff_4).mp h
  tfae_have 4 → 3 := fun h ↦ (tfae_3_iff_4).mpr h
  tfae_finish

private lemma mulCayley_symmUnit {G : Type*} [Group G] (S₀ : Set G) :
    SimpleGraph.mulCayley (symmUnit S₀) = SimpleGraph.mulCayley S₀ := by
  ext u v
  simp only [SimpleGraph.mulCayley_adj, mem_symmUnit_iff]
  refine ⟨fun ⟨hne, h⟩ ↦ ⟨hne, ?_⟩, fun ⟨hne, h⟩ ↦ ⟨hne, ?_⟩⟩
  · rcases h with (h1 | h2 | h1) | (h1 | h2 | h1)
    · exact Or.inl h1
    · exact Or.inr (by simpa [mul_inv_rev] using Set.mem_inv.mp h2)
    · exact False.elim (hne (inv_mul_eq_one.mp h1))
    · exact Or.inr h1
    · exact Or.inl (by simpa [mul_inv_rev] using Set.mem_inv.mp h2)
    · exact False.elim (hne.symm (inv_mul_eq_one.mp h1))
  · rcases h with h1 | h2
    · exact Or.inl (Or.inl h1)
    · exact Or.inr (Or.inl h2)

private noncomputable def wordMetricEquivMulCayley {G : Type*} [Group G] {S : Set G}
    (hS : IsFiniteSymmGenSet S) :
    @IsometryEquiv G G hS.wordMetricSpace.toPseudoEMetricSpace
      hS.connected_mulCayley.metricSpace.toPseudoEMetricSpace :=
  @IsometryEquiv.mk G G hS.wordMetricSpace.toPseudoEMetricSpace
    hS.connected_mulCayley.metricSpace.toPseudoEMetricSpace (Equiv.refl G)
    (@Isometry.of_dist_eq G G hS.wordMetricSpace.toPseudoMetricSpace
      hS.connected_mulCayley.metricSpace.toPseudoMetricSpace (Equiv.refl G) fun x y ↦ by
        rw [SimpleGraph.Connected.metricSpace_dist_eq, hS.dist_mulCayley_eq_cayleyWordDist]; rfl)

/-- **Empty-Peripheral Relative Hyperbolicity Bridge**: a group $G$ is word-hyperbolic if and only
if $G$ is finitely generated and relatively hyperbolic with respect to an empty peripheral
family. -/
theorem isWordHyperbolicGroup_iff_isRelativelyHyperbolic_of_isEmpty
    {G : Type*} [Group G] {κ : Type*} [IsEmpty κ] {H : κ → Subgroup G} :
    IsWordHyperbolicGroup G ↔ Group.FG G ∧ IsRelativelyHyperbolic G H := by
  constructor
  · rintro ⟨hfg, S, hS, hS_hyp⟩
    refine ⟨hfg, ?_⟩
    rw [isRelativelyHyperbolic_iff]
    have hGrom_graph : @Metric.IsGromovHyperbolic G
        hS.connected_mulCayley.metricSpace.toPseudoMetricSpace :=
      (@IsometryEquiv.isGromovHyperbolic_iff G G hS.wordMetricSpace.toPseudoMetricSpace
        hS.connected_mulCayley.metricSpace.toPseudoMetricSpace
        (wordMetricEquivMulCayley hS)).mp hS_hyp
    have hrips : (SimpleGraph.mulCayley S).IsRipsHyperbolic :=
      hS.connected_mulCayley.isRipsHyperbolic_iff_isGromovHyperbolic.mpr hGrom_graph
    have hloc : (SimpleGraph.mulCayley S).LocallyFinite := fun g ↦ by
      classical
      refine (((hS.finite.union hS.finite.inv).image fun s ↦ g * s).subset fun h hh ↦ ?_).fintype
      rw [SimpleGraph.mem_neighborSet, SimpleGraph.mulCayley_adj] at hh
      exact ⟨g⁻¹ * h, hh.2.elim Or.inl
        (fun h2 ↦ Or.inr (Set.mem_inv.mpr (by simpa [mul_inv_rev] using h2))),
        mul_inv_cancel_left g h⟩
    have hfine : (SimpleGraph.mulCayley S).IsFine :=
      @SimpleGraph.isFine_of_locallyFinite G (SimpleGraph.mulCayley S) hloc
    exact ⟨inferInstance, fun k ↦ isEmptyElim k, S, hS.finite, hS.closure_eq_top,
      (conedOffCayleyGraphEmptyIso S H).isRipsHyperbolic_iff.mpr hrips,
      (conedOffCayleyGraphEmptyIso S H).isFine_iff.mpr hfine⟩
  · rintro ⟨_, hRH⟩
    rw [isRelativelyHyperbolic_iff] at hRH
    obtain ⟨_, _, S₀, hS₀_fin, hS₀_gen, hrips_cone, _⟩ := hRH
    let S : Set G := symmUnit S₀
    have hS : IsFiniteSymmGenSet S := isFiniteSymmGenSet_symmUnit hS₀_fin hS₀_gen
    have hrips_S : (SimpleGraph.mulCayley S).IsRipsHyperbolic := by
      rw [mulCayley_symmUnit]
      exact (conedOffCayleyGraphEmptyIso S₀ H).isRipsHyperbolic_iff.mp hrips_cone
    have hGrom_graph : @Metric.IsGromovHyperbolic G
        hS.connected_mulCayley.metricSpace.toPseudoMetricSpace :=
      hS.connected_mulCayley.isRipsHyperbolic_iff_isGromovHyperbolic.mp hrips_S
    exact ⟨hS.fg, S, hS,
      (@IsometryEquiv.isGromovHyperbolic_iff G G hS.wordMetricSpace.toPseudoMetricSpace
        hS.connected_mulCayley.metricSpace.toPseudoMetricSpace
        (wordMetricEquivMulCayley hS)).mpr hGrom_graph⟩

/-- **Acylindrical Hyperbolicity Bridge**: every word-hyperbolic group that is not virtually cyclic
is acylindrically hyperbolic. -/
theorem isAcylindricallyHyperbolic_of_isWordHyperbolicGroup
    {G : Type*} [Group G] (hG : IsWordHyperbolicGroup G) (hnvc : ¬ IsVirtuallyCyclic G) :
    IsAcylindricallyHyperbolic G := by
  rcases hG with ⟨_, S, hS, hS_hyp⟩
  have hG' : IsWordHyperbolicGroup G := ⟨hS.fg, S, hS, hS_hyp⟩
  let _ : Fact (SimpleGraph.mulCayley S).Connected := ⟨hS.connected_mulCayley⟩
  have hhypX : Metric.IsGromovHyperbolic (SimpleGraph.mulCayley S).toUnitMetricGraph.Point :=
    (isWordHyperbolicGroup_iff_toUnitMetricGraph_mulCayley hS).mp hG'
  have hacyl : MulAction.IsAcylindrical G (SimpleGraph.mulCayley S).toUnitMetricGraph.Point :=
    isAcylindrical_mulCayley_of_isFiniteSymmGenSet hS
  let oX : (SimpleGraph.mulCayley S).toUnitMetricGraph.Point := .vertex (1 : G)
  have hnot_bd : ¬ Bornology.IsBounded (Set.range fun g : G ↦ g • oX) := fun hbd ↦ by
    have _ : Finite G := finite_of_isBounded_orbit_vertex_one' hS hbd
    exact hnvc inferInstance
  have hne : PaperLib.MulAction.IsNonelementary G oX :=
    (MulAction.IsAcylindrical.isNonelementary_iff_not_isBounded_and_not_isVirtuallyCyclic
      oX).mpr ⟨hnot_bd, hnvc⟩
  exact HasHyperbolicAcylindricalCayley.isAcylindricallyHyperbolic
    ⟨S, hS.closure_eq_top, hhypX, hacyl, hne.infinite_limitSet⟩

end Group

namespace SimpleGraph

/-- **Bowditch Tight Geodesics on Trees**: every simple tree `Γ` is connected and fine, and
satisfies Rips hyperbolicity (`Γ.IsRipsHyperbolic`) and Bowditch tight geodesics
(`Γ.HasTightGeodesics`) unconditionally without any local finiteness hypothesis. -/
theorem IsTree.isFine_and_isRipsHyperbolic_iff_hasTightGeodesics
    {V : Type*} {Γ : SimpleGraph V} (hT : Γ.IsTree) :
    Γ.Connected ∧ Γ.IsFine ∧ Γ.HasTightGeodesics ∧
      (Γ.IsRipsHyperbolic ↔ Γ.HasTightGeodesics) :=
  ⟨hT.connected, hT.isAcyclic.isFine, hT.hasTightGeodesics,
    ⟨fun _ ↦ hT.hasTightGeodesics, fun h ↦ h.isRipsHyperbolic⟩⟩

end SimpleGraph

end ElementaryAndCentralizers

/-! ### 2. Dehn Presentations, Linear Word Reduction, and Decidable Word Problem -/

namespace FreeGroup

section DehnPresentations

/-- Computable finset version of `dehnSignedWords R`. -/
def dehnSignedWordFinset {α : Type*} [DecidableEq α] (R : List (FreeGroup α)) :
    Finset (FreeMonoid (α × Bool)) :=
  let _ : DecidableEq (FreeMonoid (α × Bool)) :=
    fun u v ↦ decidable_of_iff (u.toList = v.toList)
      ⟨fun h ↦ FreeMonoid.ext h, fun h ↦ congrArg FreeMonoid.toList h⟩
  (cyclicSymmFinset R).image fun u ↦ FreeMonoid.ofList u.toWord

/-- Finite symmetric signed relator set `FreeGroup.dehnSignedWords R ⊆ FreeMonoid (α × Bool)`
consisting of the reduced signed words of all elements in the cyclic symmetrized closure
`cyclicSymmFinset R`. -/
def dehnSignedWords {α : Type*} [DecidableEq α] (R : List (FreeGroup α)) :
    Set (FreeMonoid (α × Bool)) :=
  (cyclicSymmFinset R : Set (FreeGroup α)).image fun u ↦ FreeMonoid.ofList u.toWord

/-- Definitional unfolding of `FreeGroup.dehnSignedWords`. -/
theorem dehnSignedWords_def {α : Type*} [DecidableEq α] (R : List (FreeGroup α)) :
    dehnSignedWords R =
      (cyclicSymmFinset R : Set (FreeGroup α)).image fun u ↦ FreeMonoid.ofList u.toWord := rfl

/-- Membership characterization for `FreeGroup.dehnSignedWords`. -/
@[simp, grind =]
theorem mem_dehnSignedWords_iff {α : Type*} [DecidableEq α] {R : List (FreeGroup α)}
    {w : FreeMonoid (α × Bool)} :
    w ∈ dehnSignedWords R ↔ ∃ u ∈ cyclicSymmFinset R, FreeMonoid.ofList u.toWord = w :=
  Iff.rfl

/-- A finite presentation $\langle \alpha \mid R \rangle$ (`R : List (FreeGroup α)`) is a **Dehn
presentation** if `FreeGroup.dehnSignedWords R` is a Dehn relator set
(`PaperLib.FreeMonoid.IsDehnRelatorSet`) for `(R.toFinset : Set (FreeGroup α))`: every nonempty
freely reduced word representing `1` in `PresentedGroup R.toFinset` contains strictly more than half
of a relator in `dehnSignedWords R`. -/
def IsDehnPresentation {α : Type*} [DecidableEq α] (R : List (FreeGroup α)) : Prop :=
  PaperLib.FreeMonoid.IsDehnRelatorSet (R.toFinset : Set (FreeGroup α)) (dehnSignedWords R)

/-- Definitional unfolding of `FreeGroup.IsDehnPresentation`. -/
theorem isDehnPresentation_def {α : Type*} [DecidableEq α] (R : List (FreeGroup α)) :
    IsDehnPresentation R =
      PaperLib.FreeMonoid.IsDehnRelatorSet (R.toFinset : Set (FreeGroup α))
        (dehnSignedWords R) := rfl

/-- Logical characterization of `FreeGroup.IsDehnPresentation`. -/
@[simp, grind =]
theorem isDehnPresentation_iff {α : Type*} [DecidableEq α] {R : List (FreeGroup α)} :
    IsDehnPresentation R ↔
      PaperLib.FreeMonoid.IsDehnRelatorSet (R.toFinset : Set (FreeGroup α))
        (dehnSignedWords R) := Iff.rfl

/-- Every empty relator list `[]` is a Dehn presentation of `FreeGroup α`. -/
theorem isDehnPresentation_nil (α : Type*) [DecidableEq α] :
    IsDehnPresentation ([] : List (FreeGroup α)) := by
  have h1 : (([] : List (FreeGroup α)).toFinset : Set (FreeGroup α)) = ∅ := by simp
  have h2 : dehnSignedWords ([] : List (FreeGroup α)) = ∅ := by ext w; simp
  rw [isDehnPresentation_iff, h1, h2]; exact PaperLib.FreeMonoid.isDehnRelatorSet_empty α

/-- **Linear-Step Dehn Reduction Bound**: in a Dehn presentation `IsDehnPresentation R`, a signed
word `w : FreeMonoid (α × Bool)` evaluates to `1` in `PresentedGroup R.toFinset` if and only if
there is a sequence of at most `w.toList.length` strictly length-decreasing Dehn rewrite steps from
`w` to `1`. -/
theorem IsDehnPresentation.exists_linear_reduction {α : Type*} [DecidableEq α]
    {R : List (FreeGroup α)} (hD : IsDehnPresentation R) (w : FreeMonoid (α × Bool)) :
    PresentedGroup.mk (R.toFinset : Set (FreeGroup α)) (PaperLib.FreeMonoid.toFreeGroup w) = 1 ↔
      ∃ (k : ℕ) (seq : Fin (k + 1) → FreeMonoid (α × Bool)),
        k ≤ w.toList.length ∧ seq 0 = w ∧ seq (Fin.last k) = 1 ∧
        ∀ i : Fin k, PaperLib.FreeMonoid.RewriteStep
          (PaperLib.FreeMonoid.dehnRel α
            (PaperLib.FreeMonoid.dehnHalfRules (dehnSignedWords R)))
          (seq i.castSucc) (seq i.succ) := by
  let Rel := PaperLib.FreeMonoid.dehnRel α
    (PaperLib.FreeMonoid.dehnHalfRules (dehnSignedWords R))
  have hsound := hD.isSoundShorteningRuleSet
  rw [hD.presentedGroup_mk_toFreeGroup_eq_one_iff_rewritesTo_one]
  constructor
  · intro hrew
    have hind : ∀ {u v : FreeMonoid (α × Bool)}, PaperLib.FreeMonoid.RewritesTo Rel u v →
        ∃ (k : ℕ) (seq : Fin (k + 1) → FreeMonoid (α × Bool)),
          k + v.toList.length ≤ u.toList.length ∧ seq 0 = u ∧ seq (Fin.last k) = v ∧
          ∀ i : Fin k, PaperLib.FreeMonoid.RewriteStep Rel (seq i.castSucc) (seq i.succ) := by
      intro u v huv; induction huv with
      | refl => exact ⟨0, fun _ ↦ u, by simp, rfl, rfl, fun i ↦ Fin.elim0 i⟩
      | @tail b c _ hstep ih =>
        obtain ⟨k, seq, hk_len, h0, hlast, hsteps⟩ := ih
        have hlt := hsound.length_lt_of_rewriteStep_dehnRel hstep
        refine ⟨k + 1, Fin.snoc (α := fun _ ↦ FreeMonoid (α × Bool)) seq c, by omega,
          by simpa using h0, by simp [Fin.snoc_last], fun i ↦ ?_⟩
        refine Fin.lastCases (by simpa [Fin.snoc_castSucc, Fin.snoc_last, hlast] using hstep)
          (fun j ↦ ?_) i
        change PaperLib.FreeMonoid.RewriteStep Rel
          (Fin.snoc (α := fun _ ↦ FreeMonoid (α × Bool)) seq c j.castSucc.castSucc)
          (Fin.snoc (α := fun _ ↦ FreeMonoid (α × Bool)) seq c j.castSucc.succ)
        rw [← Fin.castSucc_succ]; simpa only [Fin.snoc_castSucc] using hsteps j
    obtain ⟨k, seq, hk_len, h0, hlast, hsteps⟩ := hind hrew
    exact ⟨k, seq, by simpa using hk_len, h0, hlast, hsteps⟩
  · rintro ⟨k, seq, _, h0, hlast, hsteps⟩
    have hchain : ∀ m : Fin (k + 1), PaperLib.FreeMonoid.RewritesTo Rel (seq 0) (seq m) := by
      intro m
      induction m using Fin.induction with
      | zero => exact .refl _
      | succ j ih => exact ih.tail (hsteps j)
    simpa [h0, hlast] using hchain (Fin.last k)

/-- `DecidableEq` on `FreeMonoid β` when `[DecidableEq β]`. -/
def decidableEqFreeMonoid {β : Type*} [DecidableEq β] : DecidableEq (FreeMonoid β) :=
  fun u v ↦ decidable_of_iff (u.toList = v.toList)
    ⟨fun h ↦ FreeMonoid.ext h, fun h ↦ congrArg FreeMonoid.toList h⟩

/-- Computable single-step Dehn rewrite decision procedure. -/
def decidableRewriteStepDehn {α : Type*} [DecidableEq α]
    (R : List (FreeGroup α)) (u v : FreeMonoid (α × Bool)) :
    Decidable (PaperLib.FreeMonoid.RewriteStep
      (PaperLib.FreeMonoid.dehnRel α
        (PaperLib.FreeMonoid.dehnHalfRules (dehnSignedWords R))) u v) :=
  let _ : DecidableEq (FreeMonoid (α × Bool)) := decidableEqFreeMonoid
  let _ : ∀ w : FreeMonoid (α × Bool), Decidable (w ∈ dehnSignedWords R) := fun w ↦
    decidable_of_iff (w ∈ dehnSignedWordFinset R)
      (by simp [dehnSignedWordFinset, mem_dehnSignedWords_iff])
  have hiff : PaperLib.FreeMonoid.RewriteStep
      (PaperLib.FreeMonoid.dehnRel α
        (PaperLib.FreeMonoid.dehnHalfRules (dehnSignedWords R))) u v ↔
      v.toList.length < u.toList.length ∧
      ∃ i : Fin (u.toList.length + 1), ∃ j : Fin (u.toList.length + 1),
        i.1 ≤ j.1 ∧
        let p := FreeMonoid.ofList (u.toList.take i.1)
        let q := FreeMonoid.ofList (u.toList.drop j.1)
        let l := FreeMonoid.ofList ((u.toList.drop i.1).take (j.1 - i.1))
        ∃ k : Fin (v.toList.length + 1),
          let r := FreeMonoid.ofList ((v.toList.drop i.1).take k.1)
          v = p * r * q ∧
          ((r = 1 ∧ ∃ a ∈ u.toList,
              l = FreeMonoid.of a * FreeMonoid.of (PaperLib.FreeMonoid.signedInv a)) ∨
           (l * PaperLib.FreeMonoid.wordInv r ∈ dehnSignedWords R ∧
              r.toList.length < l.toList.length)) := by
    constructor
    · rintro ⟨p, q, l, r, hrule, hu_eq, hv_eq⟩
      have hlt_lr : r.toList.length < l.toList.length := by
        rcases hrule with ⟨rfl, a, rfl⟩ | ⟨_, hlt⟩
        · simp
        · exact hlt
      have hu_len : u.toList.length = p.toList.length + l.toList.length + q.toList.length := by
        rw [hu_eq, FreeMonoid.toList_mul, FreeMonoid.toList_mul, List.length_append,
          List.length_append]
      have hv_len : v.toList.length = p.toList.length + r.toList.length + q.toList.length := by
        rw [hv_eq, FreeMonoid.toList_mul, FreeMonoid.toList_mul, List.length_append,
          List.length_append]
      refine ⟨by omega, ⟨p.toList.length, by omega⟩,
        ⟨p.toList.length + l.toList.length, by omega⟩, by dsimp; omega, ?_⟩
      have hp_eq : FreeMonoid.ofList (u.toList.take p.toList.length) = p := by
        rw [hu_eq, FreeMonoid.toList_mul, FreeMonoid.toList_mul, List.append_assoc,
          List.take_left, FreeMonoid.ofList_toList]
      have hq_eq : FreeMonoid.ofList (u.toList.drop (p.toList.length + l.toList.length)) = q := by
        rw [hu_eq, FreeMonoid.toList_mul, FreeMonoid.toList_mul,
          ← List.length_append (as := p.toList) (bs := l.toList), List.drop_left,
          FreeMonoid.ofList_toList]
      have hl_eq : FreeMonoid.ofList
          ((u.toList.drop p.toList.length).take
            (p.toList.length + l.toList.length - p.toList.length)) = l := by
        rw [Nat.add_sub_cancel_left, hu_eq, FreeMonoid.toList_mul, FreeMonoid.toList_mul,
          List.append_assoc, List.drop_left, List.take_left, FreeMonoid.ofList_toList]
      have hr_eq : FreeMonoid.ofList
          ((v.toList.drop p.toList.length).take r.toList.length) = r := by
        rw [hv_eq, FreeMonoid.toList_mul, FreeMonoid.toList_mul, List.append_assoc,
          List.drop_left, List.take_left, FreeMonoid.ofList_toList]
      refine ⟨⟨r.toList.length, by omega⟩, ?_⟩
      change v = FreeMonoid.ofList (u.toList.take p.toList.length) *
          FreeMonoid.ofList ((v.toList.drop p.toList.length).take r.toList.length) *
          FreeMonoid.ofList (u.toList.drop (p.toList.length + l.toList.length)) ∧ _
      rw [hp_eq, hq_eq, hl_eq, hr_eq]
      refine ⟨hv_eq, ?_⟩
      rcases hrule with ⟨rfl, a, rfl⟩ | ⟨hmem, hlt⟩
      · refine Or.inl ⟨rfl, a, ?_, rfl⟩
        rw [hu_eq, FreeMonoid.toList_mul, FreeMonoid.toList_mul, FreeMonoid.toList_mul,
          FreeMonoid.toList_of]; simp
      · exact Or.inr ⟨hmem, hlt⟩
    · rintro ⟨_, i, j, hij, k, hv_eq, hrule⟩
      let p := FreeMonoid.ofList (u.toList.take i.1)
      let q := FreeMonoid.ofList (u.toList.drop j.1)
      let l := FreeMonoid.ofList ((u.toList.drop i.1).take (j.1 - i.1))
      let r := FreeMonoid.ofList ((v.toList.drop i.1).take k.1)
      have hu_eq : u = p * l * q := by
        apply FreeMonoid.ext
        have h1 : (u.toList.drop i.1).take (j.1 - i.1) ++ u.toList.drop j.1 =
            u.toList.drop i.1 := by
          rw [show u.toList.drop j.1 = (u.toList.drop i.1).drop (j.1 - i.1) by
            rw [List.drop_drop, Nat.add_sub_of_le hij], List.take_append_drop]
        change u.toList = (p * l * q).toList
        rw [FreeMonoid.toList_mul, FreeMonoid.toList_mul, FreeMonoid.toList_ofList,
          FreeMonoid.toList_ofList, FreeMonoid.toList_ofList, List.append_assoc, h1,
          List.take_append_drop]
      refine ⟨p, q, l, r, ?_, hu_eq, hv_eq⟩
      rcases hrule with ⟨hr1, a, _, hl_eq⟩ | ⟨hmem, hlt⟩
      · exact Or.inl ⟨hr1, a, hl_eq⟩
      · exact Or.inr ⟨hmem, hlt⟩
  decidable_of_iff' _ hiff

/-- Finite set of all signed words of length strictly less than `n`. -/
def signedWordsLt (α : Type*) [DecidableEq α] [Fintype α] :
    ℕ → Finset (FreeMonoid (α × Bool))
  | 0 => ∅
  | n + 1 =>
    let _ : DecidableEq (FreeMonoid (α × Bool)) := decidableEqFreeMonoid
    insert 1 ((signedWordsLt α n).biUnion fun w ↦
      Finset.univ.image fun a : α × Bool ↦ FreeMonoid.of a * w)

/-- Membership characterization for `FreeGroup.signedWordsLt`. -/
theorem mem_signedWordsLt_iff {α : Type*} [DecidableEq α] [Fintype α] :
    ∀ {n : ℕ} {w : FreeMonoid (α × Bool)},
      w ∈ signedWordsLt α n ↔ w.toList.length < n
  | 0, w => by simp [signedWordsLt]
  | n + 1, w => by
    let _ : DecidableEq (FreeMonoid (α × Bool)) := decidableEqFreeMonoid
    change w ∈ insert 1 ((signedWordsLt α n).biUnion fun w' ↦
      Finset.univ.image fun a : α × Bool ↦ FreeMonoid.of a * w') ↔ w.toList.length < n + 1
    rw [Finset.mem_insert, Finset.mem_biUnion]
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro (rfl | ⟨u, hu, a, rfl⟩)
      · simp
      · have hu' := mem_signedWordsLt_iff.mp hu
        rw [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append, List.length_cons]
        omega
    · intro hlen
      cases hL : w.toList with
      | nil => left; exact FreeMonoid.ext hL
      | cons a tl =>
        right
        have hlen' : tl.length < n := by rw [hL, List.length_cons] at hlen; omega
        refine ⟨FreeMonoid.ofList tl, ?_, a, ?_⟩
        · rw [mem_signedWordsLt_iff, FreeMonoid.toList_ofList]; exact hlen'
        · apply FreeMonoid.ext
          rw [FreeMonoid.toList_mul, FreeMonoid.toList_of, FreeMonoid.toList_ofList,
            List.singleton_append, hL]

/-- Computable decision procedure for `PaperLib.FreeMonoid.RewritesTo ... w 1`. -/
def decidableRewritesToOneDehn {α : Type*} [DecidableEq α] [Fintype α]
    (R : List (FreeGroup α)) :
    ∀ w : FreeMonoid (α × Bool),
      Decidable (PaperLib.FreeMonoid.RewritesTo
        (PaperLib.FreeMonoid.dehnRel α
          (PaperLib.FreeMonoid.dehnHalfRules (dehnSignedWords R))) w 1)
  | w =>
    let Rel := PaperLib.FreeMonoid.dehnRel α
      (PaperLib.FreeMonoid.dehnHalfRules (dehnSignedWords R))
    let _ : DecidableEq (FreeMonoid (α × Bool)) := decidableEqFreeMonoid
    have hiff : PaperLib.FreeMonoid.RewritesTo Rel w 1 ↔
        w = 1 ∨ ∃ v : {u // u ∈ signedWordsLt α w.toList.length},
          PaperLib.FreeMonoid.RewriteStep Rel w v.1 ∧
            PaperLib.FreeMonoid.RewritesTo Rel v.1 1 := by
      constructor
      · intro h
        rcases h.cases_head with rfl | ⟨v, hstep, hv1⟩
        · exact Or.inl rfl
        · have hlt : v.toList.length < w.toList.length := by
            rcases hstep with ⟨p, q, l, r, hrule, hw_eq, hv_eq⟩
            have hrl : r.toList.length < l.toList.length := by
              rcases hrule with ⟨rfl, a, rfl⟩ | ⟨_, hlt⟩
              · simp
              · exact hlt
            rw [hw_eq, hv_eq, FreeMonoid.toList_mul, FreeMonoid.toList_mul,
              FreeMonoid.toList_mul, FreeMonoid.toList_mul, List.length_append,
              List.length_append, List.length_append, List.length_append]
            omega
          exact Or.inr ⟨⟨v, mem_signedWordsLt_iff.mpr hlt⟩, hstep, hv1⟩
      · rintro (rfl | ⟨v, hstep, hv1⟩)
        · exact .refl 1
        · exact .head hstep hv1
    let _ : ∀ v : {u // u ∈ signedWordsLt α w.toList.length},
        Decidable (PaperLib.FreeMonoid.RewriteStep Rel w v.1 ∧
          PaperLib.FreeMonoid.RewritesTo Rel v.1 1) :=
      fun v ↦
        have hv_len : v.1.toList.length < w.toList.length := mem_signedWordsLt_iff.mp v.2
        let _ := decidableRewriteStepDehn R w v.1
        let _ := decidableRewritesToOneDehn R v.1
        instDecidableAnd
    decidable_of_iff' _ hiff
termination_by w => w.toList.length

/-- **Decidable Word Problem for Finite Dehn Presentations**: for any finite alphabet `α` and
Dehn presentation `IsDehnPresentation R`, identity of signed words in `PresentedGroup R.toFinset`
is computably decidable. -/
def IsDehnPresentation.decidableWordProblem {α : Type*} [DecidableEq α] [Fintype α]
    {R : List (FreeGroup α)} (hD : IsDehnPresentation R) (w : FreeMonoid (α × Bool)) :
    Decidable (PresentedGroup.mk (R.toFinset : Set (FreeGroup α))
      (PaperLib.FreeMonoid.toFreeGroup w) = 1) :=
  let _ := decidableRewritesToOneDehn R w
  decidable_of_iff _ hD.presentedGroup_mk_toFreeGroup_eq_one_iff_rewritesTo_one.symm

/-- Computable **`DecidableEq` on `PresentedGroup R.toFinset`** for any finite Dehn presentation
`IsDehnPresentation R` over a finite alphabet `α`. -/
def IsDehnPresentation.decidableEqPresentedGroup {α : Type*} [DecidableEq α]
    [Fintype α] {R : List (FreeGroup α)} (hD : IsDehnPresentation R) :
    DecidableEq (PresentedGroup (R.toFinset : Set (FreeGroup α))) := fun x y ↦
  Quotient.recOnSubsingleton₂ x y fun u v ↦ by
    let w : FreeMonoid (α × Bool) := FreeMonoid.ofList (u⁻¹ * v).toWord
    have hiff : PresentedGroup.mk (R.toFinset : Set (FreeGroup α)) u =
        PresentedGroup.mk (R.toFinset : Set (FreeGroup α)) v ↔
        PresentedGroup.mk (R.toFinset : Set (FreeGroup α))
          (PaperLib.FreeMonoid.toFreeGroup w) = 1 := by
      have hw : PaperLib.FreeMonoid.toFreeGroup w = u⁻¹ * v := by
        dsimp only [w]
        rw [PaperLib.FreeMonoid.toFreeGroup_ofList, mk_toWord]
      rw [hw, MonoidHom.map_mul, MonoidHom.map_inv, inv_mul_eq_one]
    let _ := hD.decidableWordProblem w
    exact decidable_of_iff _ hiff.symm

/-- Concrete benchmark witness: for `α = Fin 2`, the empty relator list `[]` yields a Dehn
presentation of $F_2$ whose word problem is decidable and in which `of 0 * of 1 ≠ 1`. -/
theorem isDehnPresentation_freeGroup_fin2_witness :
    IsDehnPresentation ([] : List (FreeGroup (Fin 2))) ∧
      PresentedGroup.mk (([] : List (FreeGroup (Fin 2))).toFinset : Set (FreeGroup (Fin 2)))
        (FreeGroup.of 0 * FreeGroup.of 1) ≠ 1 := by
  refine ⟨isDehnPresentation_nil (Fin 2), ?_⟩
  intro h
  have hmem : FreeGroup.of (0 : Fin 2) * FreeGroup.of 1 ∈
      Subgroup.normalClosure (([] : List (FreeGroup (Fin 2))).toFinset : Set (FreeGroup (Fin 2))) :=
    (QuotientGroup.eq_one_iff _).mp h
  have hemp : (([] : List (FreeGroup (Fin 2))).toFinset : Set (FreeGroup (Fin 2))) = ∅ := by simp
  rw [hemp, Subgroup.normalClosure_empty] at hmem
  have h1 : FreeGroup.of (0 : Fin 2) * FreeGroup.of 1 = 1 := Subgroup.mem_bot.mp hmem
  have hw := congrArg FreeGroup.toWord h1
  have hl : (FreeGroup.of (0 : Fin 2) * FreeGroup.of 1).toWord = [(0, true), (1, true)] := by
    decide
  rw [hl] at hw
  simp at hw

end DehnPresentations

/-! ### 3. Rips' $C'(\lambda)$ Short Exact Sequence $1 \to N \to \Gamma \to Q \to 1$ -/

section RipsShortExactSequence

/-- The finite Rips relator set `ripsRelatorSet α R lam` as a `Set (FreeGroup (α ⊕ Fin 2))`. -/
noncomputable def ripsRelatorSet (α : Type*) [Fintype α] [DecidableEq α]
    (R : List (FreeGroup α)) (lam : ℝ) : Set (FreeGroup (α ⊕ Fin 2)) :=
  ↑(ripsRelatorList α R lam).toFinset

/-- The finitely presented small-cancellation Rips group
$\Gamma = \langle \alpha, b_0, b_1 \mid W_{\mathrm{Rips}}(\alpha, R, \lambda) \rangle$. -/
abbrev RipsGroup (α : Type*) [Fintype α] [DecidableEq α]
    (R : List (FreeGroup α)) (lam : ℝ) : Type _ := PresentedGroup (ripsRelatorSet α R lam)

/-- The canonical $2$-generated subgroup $N = \langle \bar{b}_0, \bar{b}_1 \rangle \le \Gamma$. -/
noncomputable def ripsKernel (α : Type*) [Fintype α] [DecidableEq α]
    (R : List (FreeGroup α)) (lam : ℝ) : Subgroup (RipsGroup α R lam) :=
  Subgroup.closure {PresentedGroup.of (Sum.inr 0), PresentedGroup.of (Sum.inr 1)}

/-- Every auxiliary generator `Sum.inr d` lies in `ripsKernel α R lam`. -/
theorem of_inr_mem_ripsKernel {α : Type*} [Fintype α] [DecidableEq α]
    (R : List (FreeGroup α)) (lam : ℝ) (d : Fin 2) :
    PresentedGroup.of (Sum.inr d) ∈ ripsKernel α R lam := by
  match d with
  | ⟨0, _⟩ => exact Subgroup.subset_closure (Set.mem_insert _ _)
  | ⟨1, _⟩ => exact Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))

private lemma mk_append_eq_mul' {β : Type*} (l₁ l₂ : List (β × Bool)) :
    FreeGroup.mk (l₁ ++ l₂) = FreeGroup.mk l₁ * FreeGroup.mk l₂ := rfl

private lemma ripsRunList_mk_mem_ripsKernel {α : Type*} [Fintype α] [DecidableEq α]
    (R : List (FreeGroup α)) (lam : ℝ) (s k : ℕ) :
    PresentedGroup.mk (ripsRelatorSet α R lam) (FreeGroup.mk (ripsRunList α s k)) ∈
      ripsKernel α R lam := by
  rw [PresentedGroup.mk_mk]
  induction k with
  | zero => rw [ripsRunList_zero]; simp
  | succ k ih =>
    rw [ripsRunList_succ, List.map_append, List.prod_append]
    refine (ripsKernel α R lam).mul_mem ih ?_
    rw [ripsSingleRun_def, List.map_cons, List.prod_cons]
    refine (ripsKernel α R lam).mul_mem (of_inr_mem_ripsKernel R lam 0) ?_; clear ih
    induction (s + k + 1) with
    | zero => simp
    | succ t iht =>
      rw [List.replicate_succ, List.map_cons, List.prod_cons]
      exact (ripsKernel α R lam).mul_mem (of_inr_mem_ripsKernel R lam 1) iht

private lemma conj_inr_mem_ripsKernel {α : Type*} [Fintype α] [DecidableEq α]
    (R : List (FreeGroup α)) (lam : ℝ) (x : α ⊕ Fin 2) (eps : Bool) (d : Fin 2) :
    (cond eps (PresentedGroup.of x) (PresentedGroup.of x)⁻¹) *
        PresentedGroup.of (Sum.inr d) *
        (cond eps (PresentedGroup.of x) (PresentedGroup.of x)⁻¹)⁻¹ ∈
      ripsKernel α R lam := by
  rcases x with a | d'
  · let aIdx : ℕ := (Fintype.equivFin α a).1
    have ha_lt : aIdx < Fintype.card α := (Fintype.equivFin α a).2
    have hd_lt : d.1 < 2 := d.2
    let eNat : ℕ := if eps then 0 else 1
    have heNat : eNat ≤ 1 := by dsimp [eNat]; split_ifs <;> omega
    let idxNat : ℕ := aIdx * 4 + eNat * 2 + d.1
    have hlt_a : idxNat < Fintype.card α * 4 := by dsimp [idxNat]; omega
    let i : Fin (Fintype.card α * 4 + R.length) := ⟨idxNat, by omega⟩
    have hmem_rel : FreeGroup.mk (ripsRelatorWordList R lam i) ∈ ripsRelatorSet α R lam := by
      rw [ripsRelatorSet, Finset.mem_coe, List.mem_toFinset, mem_ripsRelatorList_iff]
      exact ⟨i, rfl⟩
    have hmk_one : PresentedGroup.mk (ripsRelatorSet α R lam)
        (FreeGroup.mk (ripsRelatorWordList R lam i)) = 1 :=
      PresentedGroup.mk_eq_one_iff.mpr (Subgroup.subset_normalClosure hmem_rel)
    have hword_one : PresentedGroup.mk (ripsRelatorSet α R lam)
        (FreeGroup.mk (ripsPrefixWord R i)) *
        PresentedGroup.mk (ripsRelatorSet α R lam)
          (FreeGroup.mk (ripsRunList α (ripsRelatorStart α R lam i.1)
            (ripsBlockCount lam))) = 1 := by
      rw [← MonoidHom.map_mul, ← mk_append_eq_mul']; exact hmk_one
    have hpref_mem : PresentedGroup.mk (ripsRelatorSet α R lam)
        (FreeGroup.mk (ripsPrefixWord R i)) ∈ ripsKernel α R lam := by
      rw [eq_inv_of_mul_eq_one_left hword_one]
      exact (ripsKernel α R lam).inv_mem
        (ripsRunList_mk_mem_ripsKernel R lam (ripsRelatorStart α R lam i.1) (ripsBlockCount lam))
    have hpref_eq : ripsPrefixWord R i =
        [(Sum.inl a, eps), (Sum.inr d, true), (Sum.inl a, !eps)] := by
      rw [ripsPrefixWord_of_lt R hlt_a]
      have ha_div : i.1 / 4 = aIdx := by dsimp only [i, idxNat]; omega
      have hrem : i.1 % 4 = eNat * 2 + d.1 := by dsimp only [i, idxNat]; omega
      have hsymm : (Fintype.equivFin α).symm ⟨i.1 / 4, by rw [ha_div]; exact ha_lt⟩ = a := by
        rw [show (⟨i.1 / 4, by rw [ha_div]; exact ha_lt⟩ : Fin (Fintype.card α)) =
          Fintype.equivFin α a from Fin.ext ha_div, Equiv.symm_apply_apply]
      have hd_mod : (i.1 % 4) % 2 = d.1 := by rw [hrem]; omega
      have hd_fin : (⟨(i.1 % 4) % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = d :=
        Fin.ext hd_mod
      have heps_eq : decide ((i.1 % 4) / 2 = 0) = eps := by
        rw [hrem, show (eNat * 2 + d.1) / 2 = eNat by omega]; cases eps <;> simp [eNat]
      rw [hsymm, hd_fin, heps_eq]
    rw [hpref_eq, PresentedGroup.mk_mk] at hpref_mem
    cases eps <;> simpa [mul_assoc] using hpref_mem
  · refine (ripsKernel α R lam).mul_mem ((ripsKernel α R lam).mul_mem ?_
        (of_inr_mem_ripsKernel R lam d)) ?_ <;> cases eps <;>
      simp [of_inr_mem_ripsKernel R lam d']

/-- `ripsKernel α R lam` is normal in `RipsGroup α R lam`. -/
theorem normal_ripsKernel {α : Type*} [Fintype α] [DecidableEq α]
    (R : List (FreeGroup α)) (lam : ℝ) :
    (ripsKernel α R lam).Normal where
  conj_mem n hn g := by
    obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective (rels := ripsRelatorSet α R lam) g
    have hconj_gen : ∀ (x : α ⊕ Fin 2) (eps : Bool) (m : RipsGroup α R lam),
        m ∈ ripsKernel α R lam →
        (cond eps (PresentedGroup.of x) (PresentedGroup.of x)⁻¹) * m *
          (cond eps (PresentedGroup.of x) (PresentedGroup.of x)⁻¹)⁻¹ ∈ ripsKernel α R lam := by
      intro x eps m hm
      set c : RipsGroup α R lam := cond eps (PresentedGroup.of x) (PresentedGroup.of x)⁻¹
      refine Subgroup.closure_induction (p := fun m _ ↦ c * m * c⁻¹ ∈ ripsKernel α R lam)
        (fun y hy ↦ (Set.mem_insert_iff.mp hy).elim
          (fun h ↦ h ▸ conj_inr_mem_ripsKernel R lam x eps 0)
          (fun h ↦ Set.mem_singleton_iff.mp h ▸ conj_inr_mem_ripsKernel R lam x eps 1))
        (by simp)
        (fun a b _ _ iha ihb ↦ by
          have h1 : c * (a * b) * c⁻¹ = (c * a * c⁻¹) * (c * b * c⁻¹) := by group
          exact h1 ▸ (ripsKernel α R lam).mul_mem iha ihb)
        (fun a _ iha ↦ by
          have h1 : c * a⁻¹ * c⁻¹ = (c * a * c⁻¹)⁻¹ := by group
          exact h1 ▸ (ripsKernel α R lam).inv_mem iha)
        hm
    have hconj_word : ∀ (w' : FreeGroup (α ⊕ Fin 2)) (m : RipsGroup α R lam),
        m ∈ ripsKernel α R lam →
        PresentedGroup.mk (ripsRelatorSet α R lam) w' * m *
          (PresentedGroup.mk (ripsRelatorSet α R lam) w')⁻¹ ∈ ripsKernel α R lam := by
      intro w'; induction w' using FreeGroup.induction_on with
      | one => intro m hm; simpa using hm
      | of x => exact hconj_gen x true
      | inv_of x => exact hconj_gen x false
      | mul x y hx hy =>
        intro m hm
        have h1 : PresentedGroup.mk (ripsRelatorSet α R lam) (x * y) * m *
            (PresentedGroup.mk (ripsRelatorSet α R lam) (x * y))⁻¹ =
            PresentedGroup.mk (ripsRelatorSet α R lam) x *
              (PresentedGroup.mk (ripsRelatorSet α R lam) y * m *
                (PresentedGroup.mk (ripsRelatorSet α R lam) y)⁻¹) *
              (PresentedGroup.mk (ripsRelatorSet α R lam) x)⁻¹ := by
          rw [MonoidHom.map_mul]; group
        exact h1 ▸ hx _ (hy _ hm)
    exact hconj_word w n hn

/-- Canonical quotient homomorphism from `RipsGroup α R lam` onto `PresentedGroup R.toFinset`
sending `Sum.inl a ↦ PresentedGroup.of a` and killing `Sum.inr d ↦ 1`. -/
noncomputable def ripsQuotientHom {α : Type*} [Fintype α] [DecidableEq α]
    (R : List (FreeGroup α)) (lam : ℝ) :
    RipsGroup α R lam →* PresentedGroup (↑R.toFinset : Set (FreeGroup α)) :=
  PresentedGroup.toGroup (f := Sum.elim PresentedGroup.of (fun _ ↦ 1)) (by
    intro r hr
    rw [ripsRelatorSet, Finset.mem_coe, List.mem_toFinset, mem_ripsRelatorList_iff] at hr
    obtain ⟨i, rfl⟩ := hr
    let killInr : α ⊕ Fin 2 → PresentedGroup (↑R.toFinset : Set (FreeGroup α)) :=
      Sum.elim PresentedGroup.of (fun _ ↦ 1)
    change FreeGroup.lift killInr (FreeGroup.mk (ripsRelatorWordList R lam i)) = 1
    have hrun_one : FreeGroup.lift killInr
        (FreeGroup.mk (ripsRunList α (ripsRelatorStart α R lam i.1) (ripsBlockCount lam))) = 1 := by
      rw [FreeGroup.lift_mk]
      have hrun_all : ∀ k, (List.map (fun p ↦ cond p.2 (killInr p.1) (killInr p.1)⁻¹)
          (ripsRunList α (ripsRelatorStart α R lam i.1) k)).prod = 1 := by
        intro k; induction k with
        | zero => rw [ripsRunList_zero]; rfl
        | succ k' ih =>
          rw [ripsRunList_succ, List.map_append, List.prod_append, ih, one_mul]
          rw [ripsSingleRun_def]; dsimp only [killInr]; simp [List.prod_replicate]
      exact hrun_all _
    have hmul : FreeGroup.lift killInr (FreeGroup.mk (ripsRelatorWordList R lam i)) =
        FreeGroup.lift killInr (FreeGroup.mk (ripsPrefixWord R i)) *
          FreeGroup.lift killInr
            (FreeGroup.mk (ripsRunList α (ripsRelatorStart α R lam i.1) (ripsBlockCount lam))) := by
      rw [← MonoidHom.map_mul, ← mk_append_eq_mul']; rfl
    rw [hmul, hrun_one, mul_one]
    by_cases hi : i.1 < Fintype.card α * 4
    · rw [ripsPrefixWord_of_lt R hi, FreeGroup.lift_mk]; dsimp only [killInr]
      rcases Bool.dichotomy (decide (i.1 % 4 / 2 = 0)) with hfalse | htrue
      · simp only [hfalse, Bool.not_false, List.map_cons, List.map_nil, List.prod_cons,
          List.prod_nil, Bool.cond_false, Bool.cond_true, Sum.elim_inl, Sum.elim_inr, mul_one,
          one_mul, inv_mul_cancel]
      · simp only [htrue, Bool.not_true, List.map_cons, List.map_nil, List.prod_cons,
          List.prod_nil, Bool.cond_true, Bool.cond_false, Sum.elim_inl, Sum.elim_inr, mul_one,
          one_mul, mul_inv_cancel]
    · rw [ripsPrefixWord_of_not_lt R hi]
      let r' : FreeGroup α := R[i.1 - Fintype.card α * 4]'(by omega)
      have hmap : FreeGroup.mk (r'.toWord.map fun p ↦ ((Sum.inl p.1 : α ⊕ Fin 2), p.2)) =
          FreeGroup.lift (fun a ↦ FreeGroup.of (Sum.inl a : α ⊕ Fin 2)) r' := by
        conv_rhs => rw [← FreeGroup.mk_toWord (x := r')]
        rw [FreeGroup.lift_mk]; clear hrun_one hmul
        induction r'.toWord with
        | nil => rfl
        | cons hd tl ih =>
          rcases hd with ⟨a, s⟩
          rw [List.map_cons, List.map_cons, List.prod_cons, ← ih]
          cases s <;> rfl
      change FreeGroup.lift killInr (FreeGroup.mk (r'.toWord.map fun p ↦ (Sum.inl p.1, p.2))) = 1
      rw [hmap, ← MonoidHom.comp_apply]
      have hlift_eq : (FreeGroup.lift killInr).comp
            (FreeGroup.lift fun a ↦ FreeGroup.of (Sum.inl a)) =
          (FreeGroup.lift PresentedGroup.of :
            FreeGroup α →* PresentedGroup (↑R.toFinset : Set (FreeGroup α))) := by
        ext a; simp [killInr]
      rw [hlift_eq, PresentedGroup.lift_of_eq_mk]
      exact PresentedGroup.mk_eq_one_iff.mpr (Subgroup.subset_normalClosure (by simp [r'])))

/-- Evaluation of `ripsQuotientHom R lam` on `PresentedGroup.mk`. -/
theorem ripsQuotientHom_mk {α : Type*} [Fintype α] [DecidableEq α]
    (R : List (FreeGroup α)) (lam : ℝ) (w : FreeGroup (α ⊕ Fin 2)) :
    ripsQuotientHom R lam (PresentedGroup.mk (ripsRelatorSet α R lam) w) =
      FreeGroup.lift (Sum.elim PresentedGroup.of
        (fun _ : Fin 2 ↦ (1 : PresentedGroup (↑R.toFinset : Set (FreeGroup α))))) w := by
  induction w using FreeGroup.induction_on with
  | one => rw [MonoidHom.map_one, MonoidHom.map_one, MonoidHom.map_one]
  | of x => rcases x with a | d <;> rfl
  | inv_of x =>
    have hinv : PresentedGroup.mk (ripsRelatorSet α R lam) (FreeGroup.of x)⁻¹ =
        (PresentedGroup.of x)⁻¹ := MonoidHom.map_inv _ _
    rw [hinv, MonoidHom.map_inv, MonoidHom.map_inv]; rcases x with a | d <;> rfl
  | mul x y hx hy => rw [MonoidHom.map_mul, MonoidHom.map_mul, MonoidHom.map_mul, hx, hy]

/-- `ripsQuotientHom R lam` is surjective. -/
theorem ripsQuotientHom_surjective {α : Type*} [Fintype α] [DecidableEq α]
    (R : List (FreeGroup α)) (lam : ℝ) :
    Function.Surjective (ripsQuotientHom R lam) := by
  intro y
  obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective (rels := (↑R.toFinset : Set (FreeGroup α))) y
  refine ⟨PresentedGroup.mk (ripsRelatorSet α R lam)
    (FreeGroup.lift (fun a ↦ FreeGroup.of (Sum.inl a)) w), ?_⟩
  rw [ripsQuotientHom_mk, ← MonoidHom.comp_apply]
  have hcomp : (FreeGroup.lift (Sum.elim PresentedGroup.of
      (fun _ : Fin 2 ↦ (1 : PresentedGroup (↑R.toFinset : Set (FreeGroup α)))))).comp
      (FreeGroup.lift fun a ↦ FreeGroup.of (Sum.inl a)) =
      FreeGroup.lift (PresentedGroup.of :
        α → PresentedGroup (↑R.toFinset : Set (FreeGroup α))) := by
    ext a; simp
  rw [hcomp, PresentedGroup.lift_of_eq_mk]

private lemma freeGroup_lift_toQuotient_ripsKernel {α : Type*} [Fintype α] [DecidableEq α]
    (R : List (FreeGroup α)) (lam : ℝ) (r : FreeGroup α)
    (hr : r ∈ (↑R.toFinset : Set (FreeGroup α))) :
    let _ : (ripsKernel α R lam).Normal := normal_ripsKernel R lam
    FreeGroup.lift
      (fun a ↦ QuotientGroup.mk' (ripsKernel α R lam) (PresentedGroup.of (Sum.inl a))) r = 1 := by
  have _ : (ripsKernel α R lam).Normal := normal_ripsKernel R lam
  let q : RipsGroup α R lam →* RipsGroup α R lam ⧸ ripsKernel α R lam :=
    QuotientGroup.mk' (ripsKernel α R lam)
  simp only [Finset.mem_coe, List.mem_toFinset, List.mem_iff_getElem] at hr
  obtain ⟨k, hk, hrk⟩ := hr
  let i : Fin (Fintype.card α * 4 + R.length) := ⟨Fintype.card α * 4 + k, by omega⟩
  have hmem_rel : FreeGroup.mk (ripsRelatorWordList R lam i) ∈ ripsRelatorSet α R lam := by
    rw [ripsRelatorSet, Finset.mem_coe, List.mem_toFinset, mem_ripsRelatorList_iff]; exact ⟨i, rfl⟩
  have hq_one : q (PresentedGroup.mk (ripsRelatorSet α R lam)
      (FreeGroup.mk (ripsRelatorWordList R lam i))) = 1 := by
    have h1 := PresentedGroup.mk_eq_one_iff.mpr (Subgroup.subset_normalClosure hmem_rel)
    rw [h1]; exact MonoidHom.map_one q
  have hi_not : ¬ i.1 < Fintype.card α * 4 := by dsimp [i]; omega
  have hpref_eq : ripsPrefixWord R i = r.toWord.map fun (a, s) ↦ (Sum.inl a, s) := by
    rw [ripsPrefixWord_of_not_lt R hi_not]
    simp only [show i.1 - Fintype.card α * 4 = k by dsimp [i]; omega, hrk]
  have hq_run : q (PresentedGroup.mk (ripsRelatorSet α R lam)
      (FreeGroup.mk (ripsRunList α (ripsRelatorStart α R lam i.1) (ripsBlockCount lam)))) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr
      (ripsRunList_mk_mem_ripsKernel R lam (ripsRelatorStart α R lam i.1) (ripsBlockCount lam))
  have hq_mul : q (PresentedGroup.mk (ripsRelatorSet α R lam)
      (FreeGroup.mk (ripsRelatorWordList R lam i))) =
      q (PresentedGroup.mk (ripsRelatorSet α R lam) (FreeGroup.mk (ripsPrefixWord R i))) *
        q (PresentedGroup.mk (ripsRelatorSet α R lam)
          (FreeGroup.mk (ripsRunList α (ripsRelatorStart α R lam i.1) (ripsBlockCount lam)))) := by
    rw [← MonoidHom.map_mul, ← MonoidHom.map_mul, ← mk_append_eq_mul']; rfl
  rw [hq_mul, hq_run, mul_one, hpref_eq] at hq_one
  have hcomp_lift : FreeGroup.lift (fun a ↦ q (PresentedGroup.of (Sum.inl a))) r =
      q (PresentedGroup.mk (ripsRelatorSet α R lam)
        (FreeGroup.mk (r.toWord.map fun p ↦ (Sum.inl p.1, p.2)))) := by
    conv_lhs => rw [← FreeGroup.mk_toWord (x := r)]
    rw [FreeGroup.lift_mk, PresentedGroup.mk_mk]
    induction r.toWord with
    | nil => simp
    | cons hd tl ih =>
      rcases hd with ⟨a, s⟩; simp only [List.map_cons, List.prod_cons]
      rw [MonoidHom.map_mul, ih]; cases s <;> rfl
  exact hcomp_lift.trans hq_one

/-- Exact kernel characterization: `(ripsQuotientHom R lam).ker = ripsKernel α R lam`. -/
theorem ker_ripsQuotientHom {α : Type*} [Fintype α] [DecidableEq α]
    (R : List (FreeGroup α)) (lam : ℝ) :
    (ripsQuotientHom R lam).ker = ripsKernel α R lam := by
  have _ : (ripsKernel α R lam).Normal := normal_ripsKernel R lam
  apply le_antisymm
  · intro x hx; rw [MonoidHom.mem_ker] at hx
    obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective (rels := ripsRelatorSet α R lam) x
    rw [ripsQuotientHom_mk] at hx
    let q := QuotientGroup.mk' (ripsKernel α R lam)
    let toQ : PresentedGroup (↑R.toFinset : Set (FreeGroup α)) →*
        RipsGroup α R lam ⧸ ripsKernel α R lam :=
      PresentedGroup.toGroup (f := fun a ↦ q (PresentedGroup.of (Sum.inl a)))
        (freeGroup_lift_toQuotient_ripsKernel R lam)
    have hleft : toQ.comp (ripsQuotientHom R lam) = q := by
      apply PresentedGroup.ext; intro y; rcases y with a | d
      · change toQ (ripsQuotientHom R lam (PresentedGroup.mk _ (FreeGroup.of (Sum.inl a)))) = _
        rw [ripsQuotientHom_mk, FreeGroup.lift_apply_of]; rfl
      · change toQ (ripsQuotientHom R lam (PresentedGroup.mk _ (FreeGroup.of (Sum.inr d)))) =
          q (PresentedGroup.of (Sum.inr d))
        have h1 : ripsQuotientHom R lam (PresentedGroup.mk (ripsRelatorSet α R lam)
            (FreeGroup.of (Sum.inr d))) = 1 := by
          rw [ripsQuotientHom_mk, FreeGroup.lift_apply_of]; rfl
        rw [h1, MonoidHom.map_one]
        exact ((QuotientGroup.eq_one_iff _).mpr (of_inr_mem_ripsKernel R lam d)).symm
    have hq_x : q (PresentedGroup.mk (ripsRelatorSet α R lam) w) = 1 := by
      have h1 := congrArg (fun f : RipsGroup α R lam →* RipsGroup α R lam ⧸ ripsKernel α R lam ↦
        f (PresentedGroup.mk (ripsRelatorSet α R lam) w)) hleft
      dsimp only [MonoidHom.comp_apply] at h1; rw [← h1]
      change toQ (ripsQuotientHom R lam (PresentedGroup.mk (ripsRelatorSet α R lam) w)) = 1
      rw [ripsQuotientHom_mk, hx, MonoidHom.map_one]
    exact (QuotientGroup.eq_one_iff _).mp hq_x
  · intro x hx; rw [MonoidHom.mem_ker]
    refine Subgroup.closure_induction (p := fun y _ ↦ ripsQuotientHom R lam y = 1)
      (fun y hy ↦ by
        rcases Set.mem_insert_iff.mp hy with rfl | hmem'
        · change ripsQuotientHom R lam (PresentedGroup.mk _ (FreeGroup.of (Sum.inr 0))) = 1
          rw [ripsQuotientHom_mk, FreeGroup.lift_apply_of]; rfl
        · rw [Set.mem_singleton_iff.mp hmem']
          change ripsQuotientHom R lam (PresentedGroup.mk _ (FreeGroup.of (Sum.inr 1))) = 1
          rw [ripsQuotientHom_mk, FreeGroup.lift_apply_of]; rfl)
      rfl (fun a b _ _ ha hb ↦ by simp [ha, hb]) (fun a _ ha ↦ by simp [ha]) hx

/-- **Rips' Theorem ($C'(\lambda)$ Small-Cancellation Short Exact Sequence)**: for every finite
alphabet `α`, every finite relator list `R : List (FreeGroup α)`, and every `0 < λ ≤ 1`,
Rips' finitely presented group $\Gamma = \langle \alpha, b_0, b_1 \mid W_{\mathrm{Rips}}(\alpha,
R, \lambda) \rangle$ satisfies `IsMetricSmallCancellation lam`, normality of the $2$-generated
kernel `ripsKernel α R lam`, and exactness of $1 \to N \to \Gamma \to \langle \alpha \mid R
\rangle \to 1$. -/
theorem rips_shortExactSequence {α : Type*} [Fintype α] [DecidableEq α]
    (R : List (FreeGroup α)) {lam : ℝ} (hpos : 0 < lam) (hle : lam ≤ 1) :
    FreeGroup.IsMetricSmallCancellation lam (ripsRelatorList α R lam) ∧
    (ripsKernel α R lam).Normal ∧ Function.Surjective (ripsQuotientHom R lam) ∧
    (ripsQuotientHom R lam).ker = ripsKernel α R lam :=
  ⟨isMetricSmallCancellation_ripsRelatorList R hpos hle, normal_ripsKernel R lam,
    ripsQuotientHom_surjective R lam, ker_ripsQuotientHom R lam⟩

/-- Concrete benchmark witness for Rips' construction: over `Fin 2` with `R = [of 0 * of 1]` and
`λ = 1/6`, `ripsRelatorList` satisfies $C'(1/6)$ and `ripsQuotientHom` fits into the exact
sequence onto $\langle a_0, a_1 \mid a_0 a_1 \rangle$. -/
theorem rips_shortExactSequence_fin2_witness :
    FreeGroup.IsMetricSmallCancellation (1 / 6 : ℝ)
        (ripsRelatorList (Fin 2) [FreeGroup.of 0 * FreeGroup.of 1] (1 / 6)) ∧
      Function.Surjective (ripsQuotientHom [FreeGroup.of (0 : Fin 2) * FreeGroup.of 1] (1 / 6)) ∧
      (ripsQuotientHom [FreeGroup.of (0 : Fin 2) * FreeGroup.of 1] (1 / 6)).ker =
        ripsKernel (Fin 2) [FreeGroup.of 0 * FreeGroup.of 1] (1 / 6) :=
  let h := rips_shortExactSequence [FreeGroup.of (0 : Fin 2) * FreeGroup.of 1]
    (by norm_num) (by norm_num)
  ⟨h.1, h.2.2.1, h.2.2.2⟩
end RipsShortExactSequence
end FreeGroup
