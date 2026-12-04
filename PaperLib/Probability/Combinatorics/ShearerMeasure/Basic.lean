module

public import PaperLib.Probability.Combinatorics.ShearerMeasure.Defs
public import PaperLib.Probability.Percolation.BernoulliProduct
public import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Extension

/-!
# Infinite-Graph Shearer Threshold, Kolmogorov Extension, and Minimality

Extension of Shearer's critical threshold and Shearer's measure from finite simple graphs to
arbitrary (finite or infinite) simple graphs $G$ on an arbitrary vertex type $V$:

1. **Infinite-graph Shearer critical threshold**: defines `ProbabilityTheory.shearerThreshold` as
   the supremum of `shearerFinThreshold` over finite induced subgraphs `G.induce W`, proves exact
   equivalence with `shearerFinThreshold G`, monotonicity under subgraph inclusion, injective graph
   homomorphisms, and induced embeddings, the finite-subgraph supremum formula
   ($\sup \{p_{\mathrm{Sh}}(H) : H \text{ finite subgraph of } G\}$), and approximation from below
   by finite induced subgraphs.
2. **Projective consistency and Kolmogorov extension**: proves induced-embedding functoriality of
   `IsShearerMeasure`, verifies that the finite-dimensional family `shearerFinsetMeasure G p` is
   projective for every $p \in [p_{\mathrm{Sh}}(G), 1]$, constructs the canonical infinite-graph
   Shearer measure `ProbabilityTheory.shearerMeasure G p` via
   `MeasureTheory.projectiveLimitExtension`, and proves the general-index existence-and-uniqueness
   characterization
   `(∃! μ, IsShearerMeasure G p μ) ↔ p ∈ Set.Icc (shearerThreshold G) 1`, all-`true` cylinder
   identities, monotonicity of `shearerFunction` above `shearerThreshold G`, and functoriality under
   induced graph embeddings.
3. **Infinite-graph Shearer minimality**: specializes Shearer's all-`true` and conditional
   all-`true` minimality inequalities directly to `shearerMeasure G p` for arbitrary graphs $G$.
4. **Concrete infinite-graph witnesses**: identifies `shearerMeasure (⊥ : SimpleGraph V) p` with
   the homogeneous Bernoulli product measure `bernoulliHomMeasure V ⟨p, hp⟩` (in particular on `ℕ`),
   and proves $1 / 2 \le p_{\mathrm{Sh}}(G)$ and nonexistence of a Shearer measure at $p = 1 / 4$ on
   the infinite line graphs `SimpleGraph.natLineGraph` and `SimpleGraph.intLineGraph`.

## Main declarations

- `ProbabilityTheory.shearerThreshold`, `shearerThreshold_def`, `shearerThreshold_eq_iSup_induce`,
  `shearerThreshold_eq_shearerFinThreshold`, `shearerThreshold_nonneg`, `shearerThreshold_le_one`,
  `shearerThreshold_mem_Icc`, `shearerFinThreshold_induce_le_shearerThreshold`,
  `shearerThreshold_mono_embedding`, `shearerThreshold_mono`, `shearerThreshold_mono_injective`,
  `shearerThreshold_bot`, `shearerThreshold_eq_sSup_finSubgraph`,
  `exists_finset_shearerThreshold_lt`.
- `ProbabilityTheory.isShearerMeasure_map_embedding`, `shearerFinsetMeasure`,
  `isProjectiveMeasureFamily_shearerFinsetMeasure`, `shearerMeasure`, `shearerMeasure_def`,
  `shearerMeasure_eq_projectiveLimit`, `shearerMeasure_of_notMem`,
  `isProjectiveLimit_shearerMeasure`, `isProbabilityMeasure_shearerMeasure`,
  `map_restrict_shearerMeasure`, `isShearerMeasure_shearerMeasure`,
  `IsShearerMeasure.shearerThreshold_le`, `IsShearerMeasure.eq_shearerMeasure`,
  `shearerMeasure_eq_shearerFinMeasure`, `existsUnique_isShearerMeasure_iff`,
  `shearerMeasure_real_allTrue_eq_shearerFunction`, `shearerFunction_mono_of_shearerThreshold_le`,
  `map_embedding_shearerMeasure`.
- `ProbabilityTheory.shearerMeasure_le_of_isStrongDependencyGraph`,
  `shearerMeasure_cond_le_of_isStrongDependencyGraph`.
- `ProbabilityTheory.isShearerMeasure_bernoulliHomMeasure`, `shearerMeasure_bot`,
  `shearerMeasure_bot_nat`, `half_le_shearerThreshold_natLineGraph`,
  `half_le_shearerThreshold_intLineGraph`, `not_exists_isShearerMeasure_natLineGraph_quarter`,
  `not_exists_isShearerMeasure_intLineGraph_quarter`.
-/

@[expose] public section

namespace ProbabilityTheory

open MeasureTheory
open scoped ENNReal

section Helpers

private lemma measurableSet_eval {V : Type*} (v : V) (b : Bool) :
    MeasurableSet {σ : V → Bool | σ v = b} :=
  (measurableSet_singleton b).preimage (measurable_pi_apply v)

private lemma measurableSet_pair_false {V : Type*} (u v : V) :
    MeasurableSet {σ : V → Bool | σ u = false ∧ σ v = false} :=
  (measurableSet_eval u false).inter (measurableSet_eval v false)

private lemma isStrongDependencyGraph_map {V Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {G : SimpleGraph V} {ν : Measure Ω} {φ : Ω → Ω'} (hφ : Measurable φ)
    {X : V → Ω' → Bool} (hX : ∀ v, Measurable (X v))
    (h : IsStrongDependencyGraph G (fun v ↦ X v ∘ φ) ν) :
    IsStrongDependencyGraph G X (ν.map φ) := by
  refine isStrongDependencyGraph_iff.mpr ⟨hX, fun A B hAB hadj ↦ ?_⟩
  have hfA : Measurable (fun ω' (a : A) ↦ X a.1 ω') := Measurable.of_eval fun a ↦ hX a.1
  have hfB : Measurable (fun ω' (b : B) ↦ X b.1 ω') := Measurable.of_eval fun b ↦ hX b.1
  rw [indepFun_iff_measure_inter_preimage_eq_mul]; intro s t hs ht
  rw [Measure.map_apply hφ ((hfA hs).inter (hfB ht)), Measure.map_apply hφ (hfA hs),
    Measure.map_apply hφ (hfB ht), Set.preimage_inter]
  exact (h.indepFun_finset hAB hadj).measure_inter_preimage_eq_mul s t hs ht

private lemma shearerFinThreshold_mono_fintype {V : Type*} [Finite V] {H G : SimpleGraph V}
    (hHG : H ≤ G) : shearerFinThreshold H ≤ shearerFinThreshold G := by
  have : Fintype V := Fintype.ofFinite V
  by_cases hne : Nonempty V
  · by_contra hgt; push Not at hgt
    let p₀ : ℝ := shearerFinThreshold H
    have hp₀ : 0 ≤ p₀ ∧ p₀ < 1 := shearerFinThreshold_mem_Ico H
    have hμ : IsShearerMeasure H p₀ (shearerFinMeasure H p₀) :=
      isShearerMeasure_shearerFinMeasure H ⟨le_rfl, hp₀.2.le⟩
    have _ : IsProbabilityMeasure (shearerFinMeasure H p₀) := hμ.isProbabilityMeasure
    have hpos : ∀ S : Finset V, 0 < shearerFunction G S p₀ := fun S ↦
      shearerFunction_pos_of_shearerFinThreshold_lt G hgt hp₀.2.le S
    have hmin := shearer_minimality_allTrue (W := Finset.univ)
      (hμ.isStrongDependencyGraph.mono hHG) ⟨hp₀.1, hp₀.2.le⟩
      (fun v _ ↦ by rw [hμ.measureReal_eval_true v]) (fun S _ ↦ (hpos S).le)
    rw [hμ.measureReal_allTrue_eq_shearerFunction Finset.univ,
      shearerFunction_univ_shearerFinThreshold_eq_zero H] at hmin
    linarith [hpos Finset.univ]
  · have _ : IsEmpty V := not_nonempty_iff.mp hne
    have hH0 : shearerFinThreshold H = 0 := by
      rw [shearerFinThreshold_eq_sSup_univ,
        show {p ∈ Set.Icc (0 : ℝ) 1 | shearerFunction H Finset.univ p ≤ 0} = ∅ from
          Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨_, hW⟩ ↦ by
            rw [Finset.eq_empty_of_isEmpty Finset.univ, shearerFunction_empty] at hW; linarith,
        Real.sSup_empty]
    rw [hH0]
    exact shearerFinThreshold_nonneg G

end Helpers

/-! ### Infinite-graph Shearer critical threshold -/

section ShearerThreshold

variable {V W' : Type*}

/-- The critical Shearer threshold $p_{\mathrm{Sh}}(G)$ of an arbitrary (finite or infinite) simple
graph $G$, defined as the supremum of `shearerFinThreshold` over all finite induced subgraphs
`G.induce W`. -/
noncomputable def shearerThreshold (G : SimpleGraph V) : ℝ :=
  sSup (Set.range fun W : Finset V ↦ shearerFinThreshold (G.induce (W : Set V)))

/-- Definitional unfolding of `ProbabilityTheory.shearerThreshold`. -/
theorem shearerThreshold_def (G : SimpleGraph V) :
    shearerThreshold G =
      sSup (Set.range fun W : Finset V ↦ shearerFinThreshold (G.induce (W : Set V))) := rfl

/-- `shearerThreshold G` equals the indexed supremum over finite induced subgraphs. -/
theorem shearerThreshold_eq_iSup_induce (G : SimpleGraph V) :
    shearerThreshold G = ⨆ W : Finset V, shearerFinThreshold (G.induce (W : Set V)) := rfl

private lemma shearerThreshold_range_bddAbove (G : SimpleGraph V) :
    BddAbove (Set.range fun W : Finset V ↦ shearerFinThreshold (G.induce (W : Set V))) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨W, rfl⟩
  exact (shearerFinThreshold_mem_Ico (G.induce (W : Set V))).2.le

/-- Every finite induced subgraph has threshold at most `shearerThreshold G`. -/
theorem shearerFinThreshold_induce_le_shearerThreshold (G : SimpleGraph V) (W : Finset V) :
    shearerFinThreshold (G.induce (W : Set V)) ≤ shearerThreshold G :=
  le_csSup (shearerThreshold_range_bddAbove G) ⟨W, rfl⟩

/-- `shearerThreshold G` is always nonnegative. -/
theorem shearerThreshold_nonneg (G : SimpleGraph V) : 0 ≤ shearerThreshold G :=
  (shearerFinThreshold_nonneg (G.induce ((∅ : Finset V) : Set V))).trans
    (shearerFinThreshold_induce_le_shearerThreshold G ∅)

/-- `shearerThreshold G` is always at most $1$. -/
theorem shearerThreshold_le_one (G : SimpleGraph V) : shearerThreshold G ≤ 1 :=
  csSup_le (Set.range_nonempty _) fun _ ⟨W, hW⟩ ↦
    hW ▸ (shearerFinThreshold_mem_Ico (G.induce (W : Set V))).2.le

/-- `shearerThreshold G` always lies in $[0, 1]$. -/
theorem shearerThreshold_mem_Icc (G : SimpleGraph V) :
    shearerThreshold G ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨shearerThreshold_nonneg G, shearerThreshold_le_one G⟩

/-- Exact identification of the infinite-graph threshold `shearerThreshold G` with
`shearerFinThreshold G` for every simple graph $G$ (finite or infinite, empty or nonempty). -/
theorem shearerThreshold_eq_shearerFinThreshold (G : SimpleGraph V) :
    shearerThreshold G = shearerFinThreshold G := by
  refine le_antisymm ?_ ?_
  · refine csSup_le (Set.range_nonempty _) fun _ ⟨W, hW⟩ ↦ ?_
    rw [← hW]
    exact shearerFinThreshold_mono_embedding
      (⟨⟨Subtype.val, Subtype.val_injective⟩, Iff.rfl⟩ : G.induce (W : Set V) ↪g G)
  · rw [shearerFinThreshold_def]
    refine Real.sSup_le (fun p ⟨hpIcc, W, hWle⟩ ↦ ?_) (shearerThreshold_nonneg G)
    have hmap :
        (Finset.univ : Finset (W : Set V)).map ⟨Subtype.val, Subtype.val_injective⟩ = W := by
      ext v; simp
    have hW_ind : shearerFunction (G.induce (W : Set V)) Finset.univ p ≤ 0 := by
      rwa [shearerFunction_induce, hmap]
    have hle_ind : p ≤ shearerFinThreshold (G.induce (W : Set V)) :=
      le_csSup ⟨1, fun _ hq ↦ hq.1.2⟩ ⟨hpIcc, Finset.univ, hW_ind⟩
    exact hle_ind.trans (shearerFinThreshold_induce_le_shearerThreshold G W)

/-- Strictly above `shearerThreshold G` (and at most $1$), `shearerFunction G W p > 0`. -/
theorem shearerFunction_pos_of_shearerThreshold_lt (G : SimpleGraph V) {p : ℝ}
    (hlt : shearerThreshold G < p) (hp1 : p ≤ 1) (W : Finset V) :
    0 < shearerFunction G W p :=
  shearerFunction_pos_of_shearerFinThreshold_lt G
    (shearerThreshold_eq_shearerFinThreshold G ▸ hlt) hp1 W

/-- On $[p_{\mathrm{Sh}}(G), 1]$, `shearerFunction G W p ≥ 0` for every finite subset
$W \subseteq V$. -/
theorem shearerFunction_nonneg_of_shearerThreshold_le (G : SimpleGraph V) {p : ℝ}
    (hle : shearerThreshold G ≤ p) (hp1 : p ≤ 1) (W : Finset V) :
    0 ≤ shearerFunction G W p :=
  shearerFunction_nonneg_of_shearerFinThreshold_le G
    (shearerThreshold_eq_shearerFinThreshold G ▸ hle) hp1 W

/-- Monotonicity of `shearerThreshold` under induced embeddings $e : H \hookrightarrow_g G$. -/
theorem shearerThreshold_mono_embedding {H : SimpleGraph V} {G : SimpleGraph W'} (e : H ↪g G) :
    shearerThreshold H ≤ shearerThreshold G := by
  rw [shearerThreshold_eq_shearerFinThreshold, shearerThreshold_eq_shearerFinThreshold]
  exact shearerFinThreshold_mono_embedding e

/-- Monotonicity of `shearerThreshold` under spanning subgraph inclusion $H \le G$. -/
theorem shearerThreshold_mono {H G : SimpleGraph V} (hHG : H ≤ G) :
    shearerThreshold H ≤ shearerThreshold G := by
  refine csSup_le (Set.range_nonempty _) fun _ ⟨W, hW⟩ ↦ ?_
  rw [← hW]
  have hind : H.induce (W : Set V) ≤ G.induce (W : Set V) := fun _ _ hadj ↦ hHG hadj
  exact (shearerFinThreshold_mono_fintype hind).trans
    (shearerFinThreshold_induce_le_shearerThreshold G W)

/-- Monotonicity of `shearerThreshold` under any vertex-injective graph homomorphism
$f : H \to_g G$. -/
theorem shearerThreshold_mono_injective {H : SimpleGraph V} {G : SimpleGraph W'} (f : H →g G)
    (hf : Function.Injective f) : shearerThreshold H ≤ shearerThreshold G := by
  have hle : H ≤ G.comap f := fun _ _ hadj ↦ f.map_rel hadj
  exact (shearerThreshold_mono hle).trans
    (shearerThreshold_mono_embedding (⟨⟨f, hf⟩, Iff.rfl⟩ : G.comap f ↪g G))

/-- The critical Shearer threshold of the edgeless graph $\bot$ is $0$. -/
@[simp]
theorem shearerThreshold_bot : shearerThreshold (⊥ : SimpleGraph V) = 0 := by
  rw [shearerThreshold_eq_shearerFinThreshold, shearerFinThreshold_bot]

/-- Supremum characterization over all finite subgraphs of $G$:
$p_{\mathrm{Sh}}(G) = \sup \{p_{\mathrm{Sh}}(H) : H \text{ finite subgraph of } G\}$. -/
theorem shearerThreshold_eq_sSup_finSubgraph (G : SimpleGraph V) :
    shearerThreshold G =
      sSup {p : ℝ | ∃ H : G.Subgraph, H.verts.Finite ∧ p = shearerFinThreshold H.coe} := by
  let S : Set ℝ := {p : ℝ | ∃ H : G.Subgraph, H.verts.Finite ∧ p = shearerFinThreshold H.coe}
  have hbdd : BddAbove S := by
    refine ⟨1, ?_⟩
    rintro _ ⟨H, hfin, rfl⟩
    have _ : Finite H.verts := hfin.to_subtype
    exact (shearerFinThreshold_mem_Ico H.coe).2.le
  refine le_antisymm ?_ ?_
  · refine csSup_le (Set.range_nonempty _) fun _ ⟨W, hW⟩ ↦ ?_
    rw [← hW]
    let H : G.Subgraph := (⊤ : G.Subgraph).induce (W : Set V)
    have hH_coe : H.coe = G.induce (W : Set V) := by
      ext ⟨u, hu⟩ ⟨v, hv⟩
      exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hu, hv, h⟩⟩
    refine le_csSup hbdd ⟨H, W.finite_toSet, ?_⟩
    rw [hH_coe]
    rfl
  · refine Real.sSup_le (fun _ ⟨H, _, hp⟩ ↦ ?_) (shearerThreshold_nonneg G)
    rw [hp, ← shearerThreshold_eq_shearerFinThreshold]
    exact shearerThreshold_mono_injective
      ⟨Subtype.val, fun hadj ↦ H.adj_sub hadj⟩ Subtype.val_injective

/-- Strict approximation from below by finite induced subgraphs: whenever
$p < p_{\mathrm{Sh}}(G)$, there exists a finite subset $W \subseteq V$ with
$p < p_{\mathrm{Sh}}(G[W])$. -/
theorem exists_finset_shearerThreshold_lt {G : SimpleGraph V} {p : ℝ}
    (hlt : p < shearerThreshold G) :
    ∃ W : Finset V, p < shearerFinThreshold (G.induce (W : Set V)) := by
  rw [shearerThreshold_def, lt_csSup_iff (shearerThreshold_range_bddAbove G)
    (Set.range_nonempty _)] at hlt
  rcases hlt with ⟨_, ⟨W, rfl⟩, hW⟩
  exact ⟨W, hW⟩

end ShearerThreshold

/-! ### Projective consistency, Kolmogorov extension, and characterization -/

section ShearerMeasure

variable {V W' : Type*}

/-- Pushing a Shearer measure on $G$ forward along coordinate precomposition by an induced graph
embedding $e : H \hookrightarrow_g G$ yields a Shearer measure on $H$ with the same parameter $p$.
-/
theorem isShearerMeasure_map_embedding {H : SimpleGraph V} {G : SimpleGraph W'} (e : H ↪g G)
    {p : ℝ} {μ : Measure (W' → Bool)} (hμ : IsShearerMeasure G p μ) :
    IsShearerMeasure H p (μ.map fun σ v ↦ σ (e v)) := by
  have _ : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  let φ : (W' → Bool) → (V → Bool) := fun σ v ↦ σ (e v)
  have hφ : Measurable φ := Measurable.of_eval fun v ↦ measurable_pi_apply (e v)
  have hcomap : G.comap e = H := by ext u v; exact e.map_rel_iff
  refine ⟨hμ.mem_Icc,
    ⟨by rw [Measure.map_apply hφ MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩, ?_,
    fun v ↦ ?_, fun u v hadj ↦ ?_⟩
  · refine isStrongDependencyGraph_map hφ (fun v ↦ measurable_pi_apply v) ?_
    rw [← hcomap]
    exact hμ.isStrongDependencyGraph.comap e.injective
  · rw [measureReal_def, Measure.map_apply hφ (measurableSet_eval v true), ← measureReal_def]
    exact hμ.measureReal_eval_true (e v)
  · rw [Measure.map_apply hφ (measurableSet_pair_false u v)]
    exact hμ.measure_adj_false (e.map_rel_iff.mpr hadj)

/-- The finite-dimensional Shearer marginal family on finite subsets $I \subseteq V$, assigning
`shearerFinMeasure (G.induce (I : Set V)) p` to each $I : \mathrm{Finset}\ V$. -/
noncomputable def shearerFinsetMeasure (G : SimpleGraph V) (p : ℝ) (I : Finset V) :
    Measure (I → Bool) :=
  shearerFinMeasure (G.induce (I : Set V)) p

/-- Definitional unfolding of `ProbabilityTheory.shearerFinsetMeasure`. -/
theorem shearerFinsetMeasure_def (G : SimpleGraph V) (p : ℝ) (I : Finset V) :
    shearerFinsetMeasure G p I = shearerFinMeasure (G.induce (I : Set V)) p := rfl

/-- Every finite-dimensional marginal `shearerFinsetMeasure G p I` is a finite measure. -/
instance instIsFiniteMeasureShearerFinsetMeasure (G : SimpleGraph V) (p : ℝ) (I : Finset V) :
    IsFiniteMeasure (shearerFinsetMeasure G p I) := by
  classical
  refine ⟨?_⟩
  rw [shearerFinsetMeasure_def, shearerFinMeasure_def, Measure.sum_apply _ MeasurableSet.univ,
    tsum_fintype]
  exact ENNReal.sum_lt_top.mpr fun σ _ ↦ by
    simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, mul_one]
    exact ENNReal.ofReal_lt_top

/-- When $p \in [p_{\mathrm{Sh}}(G), 1]$, each finite-dimensional marginal
`shearerFinsetMeasure G p I` is a Shearer measure for `(G.induce I, p)`. -/
theorem isShearerMeasure_shearerFinsetMeasure (G : SimpleGraph V) {p : ℝ}
    (hp : p ∈ Set.Icc (shearerThreshold G) 1) (I : Finset V) :
    IsShearerMeasure (G.induce (I : Set V)) p (shearerFinsetMeasure G p I) :=
  isShearerMeasure_shearerFinMeasure (G.induce (I : Set V))
    ⟨(shearerFinThreshold_induce_le_shearerThreshold G I).trans hp.1, hp.2⟩

/-- **Kolmogorov consistency**: whenever $p \in [p_{\mathrm{Sh}}(G), 1]$, the finite-dimensional
Shearer marginals `shearerFinsetMeasure G p` form a projective measure family. -/
theorem isProjectiveMeasureFamily_shearerFinsetMeasure (G : SimpleGraph V) {p : ℝ}
    (hp : p ∈ Set.Icc (shearerThreshold G) 1) :
    IsProjectiveMeasureFamily (α := fun _ : V ↦ Bool) (shearerFinsetMeasure G p) := by
  intro I J hJI
  let eJI : G.induce (J : Set V) ↪g G.induce (I : Set V) :=
    ⟨⟨fun x ↦ ⟨x.1, hJI x.2⟩, fun ⟨_, _⟩ ⟨_, _⟩ h ↦ Subtype.ext (Subtype.mk.inj h)⟩, Iff.rfl⟩
  have hsh : IsShearerMeasure (G.induce (J : Set V)) p
      ((shearerFinsetMeasure G p I).map (Finset.restrict₂ (π := fun _ : V ↦ Bool) hJI)) :=
    isShearerMeasure_map_embedding eJI (isShearerMeasure_shearerFinsetMeasure G hp I)
  exact hsh.eq_shearerFinMeasure.symm

/-- The canonical **Shearer measure** on an arbitrary (finite or infinite) simple graph $G$ at
parameter $p$, constructed via Kolmogorov's projective extension theorem for
$p \in [p_{\mathrm{Sh}}(G), 1]$ and defaulted to `0` outside that interval. -/
noncomputable def shearerMeasure (G : SimpleGraph V) (p : ℝ) : Measure (V → Bool) :=
  if hp : p ∈ Set.Icc (shearerThreshold G) 1 then
    projectiveLimitExtension (α := fun _ : V ↦ Bool) (shearerFinsetMeasure G p)
      (isProjectiveMeasureFamily_shearerFinsetMeasure G hp)
  else 0

/-- Definitional unfolding of `ProbabilityTheory.shearerMeasure`. -/
theorem shearerMeasure_def (G : SimpleGraph V) (p : ℝ) :
    shearerMeasure G p =
      if hp : p ∈ Set.Icc (shearerThreshold G) 1 then
        projectiveLimitExtension (α := fun _ : V ↦ Bool) (shearerFinsetMeasure G p)
          (isProjectiveMeasureFamily_shearerFinsetMeasure G hp)
      else 0 := rfl

/-- On $[p_{\mathrm{Sh}}(G), 1]$, `shearerMeasure G p` equals the Kolmogorov projective limit of
`shearerFinsetMeasure G p`. -/
theorem shearerMeasure_eq_projectiveLimit (G : SimpleGraph V) {p : ℝ}
    (hp : p ∈ Set.Icc (shearerThreshold G) 1) :
    shearerMeasure G p =
      projectiveLimitExtension (α := fun _ : V ↦ Bool) (shearerFinsetMeasure G p)
        (isProjectiveMeasureFamily_shearerFinsetMeasure G hp) := by
  simp [shearerMeasure_def, hp]

/-- Outside $[p_{\mathrm{Sh}}(G), 1]$, `shearerMeasure G p` defaults to the zero measure. -/
theorem shearerMeasure_of_notMem (G : SimpleGraph V) {p : ℝ}
    (hp : p ∉ Set.Icc (shearerThreshold G) 1) : shearerMeasure G p = 0 := by
  simp [shearerMeasure_def, hp]

/-- For $p \in [p_{\mathrm{Sh}}(G), 1]$, `shearerMeasure G p` is a projective limit of
`shearerFinsetMeasure G p`. -/
theorem isProjectiveLimit_shearerMeasure (G : SimpleGraph V) {p : ℝ}
    (hp : p ∈ Set.Icc (shearerThreshold G) 1) :
    IsProjectiveLimit (α := fun _ : V ↦ Bool) (shearerMeasure G p) (shearerFinsetMeasure G p) := by
  rw [shearerMeasure_eq_projectiveLimit G hp]
  exact isProjectiveLimit_projectiveLimit_extension _ _

/-- For $p \in [p_{\mathrm{Sh}}(G), 1]$, `shearerMeasure G p` is a probability measure. -/
theorem isProbabilityMeasure_shearerMeasure (G : SimpleGraph V) {p : ℝ}
    (hp : p ∈ Set.Icc (shearerThreshold G) 1) :
    IsProbabilityMeasure (shearerMeasure G p) := by
  have _ : ∀ I : Finset V, IsProbabilityMeasure (shearerFinsetMeasure G p I) := fun I ↦
    (isShearerMeasure_shearerFinsetMeasure G hp I).isProbabilityMeasure
  rw [shearerMeasure_eq_projectiveLimit G hp]
  infer_instance

/-- Pushing `shearerMeasure G p` forward along `I.restrict` recovers the finite Shearer measure on
`G.induce I`. -/
theorem map_restrict_shearerMeasure (G : SimpleGraph V) {p : ℝ}
    (hp : p ∈ Set.Icc (shearerThreshold G) 1) (I : Finset V) :
    (shearerMeasure G p).map I.restrict = shearerFinMeasure (G.induce (I : Set V)) p :=
  isProjectiveLimit_shearerMeasure G hp I

/-- For every $p \in [p_{\mathrm{Sh}}(G), 1]$, `shearerMeasure G p` satisfies `IsShearerMeasure`
on the (possibly infinite) graph $G$. -/
theorem isShearerMeasure_shearerMeasure (G : SimpleGraph V) {p : ℝ}
    (hp : p ∈ Set.Icc (shearerThreshold G) 1) :
    IsShearerMeasure G p (shearerMeasure G p) := by
  classical
  have hprob : IsProbabilityMeasure (shearerMeasure G p) :=
    isProbabilityMeasure_shearerMeasure G hp
  have hfin : ∀ I : Finset V,
      IsShearerMeasure (G.induce (I : Set V)) p
        ((shearerMeasure G p).map (Finset.restrict (π := fun _ : V ↦ Bool) I)) := fun I ↦ by
    rw [map_restrict_shearerMeasure G hp I]
    exact isShearerMeasure_shearerFinsetMeasure G hp I
  refine ⟨⟨(shearerThreshold_nonneg G).trans hp.1, hp.2⟩, hprob,
    isStrongDependencyGraph_iff.mpr ⟨fun v ↦ measurable_pi_apply v, fun A B hAB hadj ↦ ?_⟩,
    fun v ↦ ?_, fun u v hadj ↦ ?_⟩
  · let I : Finset V := A ∪ B
    let A' : Finset (I : Set V) := Finset.univ.filter fun x : (I : Set V) ↦ x.1 ∈ A
    let B' : Finset (I : Set V) := Finset.univ.filter fun x : (I : Set V) ↦ x.1 ∈ B
    have hA'B' : Disjoint A' B' := Finset.disjoint_left.mpr fun x hxA hxB ↦
      Finset.disjoint_left.mp hAB (Finset.mem_filter.mp hxA).2 (Finset.mem_filter.mp hxB).2
    have hadj' : ∀ a ∈ A', ∀ b ∈ B', ¬ (G.induce (I : Set V)).Adj a b := fun a ha b hb ↦
      hadj a.1 (Finset.mem_filter.mp ha).2 b.1 (Finset.mem_filter.mp hb).2
    have hindI := (hfin I).isStrongDependencyGraph.indepFun_finset hA'B' hadj'
    let ψA : (A' → Bool) → (A → Bool) := fun f a ↦
      f ⟨⟨a.1, Finset.mem_union_left B a.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩⟩
    let ψB : (B' → Bool) → (B → Bool) := fun f b ↦
      f ⟨⟨b.1, Finset.mem_union_right A b.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩⟩
    have hψA : Measurable ψA := Measurable.of_eval fun a ↦ measurable_pi_apply _
    have hψB : Measurable ψB := Measurable.of_eval fun b ↦ measurable_pi_apply _
    have hind_comp := hindI.comp hψA hψB
    let φA : (I → Bool) → (A → Bool) := fun τ a ↦ τ ⟨a.1, Finset.mem_union_left B a.2⟩
    let φB : (I → Bool) → (B → Bool) := fun τ b ↦ τ ⟨b.1, Finset.mem_union_right A b.2⟩
    have hφA : Measurable φA := Measurable.of_eval fun a ↦ measurable_pi_apply _
    have hφB : Measurable φB := Measurable.of_eval fun b ↦ measurable_pi_apply _
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro s t hs ht
    have hI := hind_comp.measure_inter_preimage_eq_mul s t hs ht
    rw [Measure.map_apply (Finset.measurable_restrict I) ((hφA hs).inter (hφB ht)),
      Measure.map_apply (Finset.measurable_restrict I) (hφA hs),
      Measure.map_apply (Finset.measurable_restrict I) (hφB ht), Set.preimage_inter] at hI
    exact hI
  · let I : Finset V := {v}
    let v' : (I : Set V) := ⟨v, Finset.mem_singleton_self v⟩
    have hv := (hfin I).measureReal_eval_true v'
    rw [measureReal_def, Measure.map_apply (Finset.measurable_restrict I)
      (measurableSet_eval v' true)] at hv
    exact hv
  · let I : Finset V := {u, v}
    let u' : (I : Set V) := ⟨u, Finset.mem_insert_self u {v}⟩
    let v' : (I : Set V) := ⟨v, Finset.mem_insert_of_mem (Finset.mem_singleton_self v)⟩
    have h0 := (hfin I).measure_adj_false (u := u') (v := v') hadj
    rw [Measure.map_apply (Finset.measurable_restrict I) (measurableSet_pair_false u' v')] at h0
    exact h0

/-- Any Shearer measure for $(G, p)$ forces $p_{\mathrm{Sh}}(G) \le p$. -/
theorem IsShearerMeasure.shearerThreshold_le {G : SimpleGraph V} {p : ℝ} {μ : Measure (V → Bool)}
    (hμ : IsShearerMeasure G p μ) : shearerThreshold G ≤ p := by
  refine csSup_le (Set.range_nonempty _) fun _ ⟨W, hW⟩ ↦ ?_
  rw [← hW]
  have hmap : IsShearerMeasure (G.induce (W : Set V)) p (μ.map W.restrict) :=
    isShearerMeasure_map_embedding
      (⟨⟨Subtype.val, Subtype.val_injective⟩, Iff.rfl⟩ : G.induce (W : Set V) ↪g G) hμ
  exact ((existsUnique_isShearerMeasure_fintype_iff (G.induce (W : Set V)) p).mp
    ⟨μ.map W.restrict, hmap,
      fun _ h' ↦ h'.eq_shearerFinMeasure.trans hmap.eq_shearerFinMeasure.symm⟩).1

/-- Global uniqueness on arbitrary (finite or infinite) graphs: every Shearer measure for $(G, p)$
coincides with `shearerMeasure G p`. -/
theorem IsShearerMeasure.eq_shearerMeasure {G : SimpleGraph V} {p : ℝ} {μ : Measure (V → Bool)}
    (hμ : IsShearerMeasure G p μ) : μ = shearerMeasure G p := by
  have hp : p ∈ Set.Icc (shearerThreshold G) 1 := ⟨hμ.shearerThreshold_le, hμ.mem_Icc.2⟩
  rw [shearerMeasure_eq_projectiveLimit G hp]
  refine projectiveLimit_eq_of_isProjectiveLimit (α := fun _ : V ↦ Bool)
    (isProjectiveMeasureFamily_shearerFinsetMeasure G hp) fun I ↦ ?_
  have hmap : IsShearerMeasure (G.induce (I : Set V)) p
      (μ.map (Finset.restrict (π := fun _ : V ↦ Bool) I)) :=
    isShearerMeasure_map_embedding
      (⟨⟨Subtype.val, Subtype.val_injective⟩, Iff.rfl⟩ : G.induce (I : Set V) ↪g G) hμ
  exact hmap.eq_shearerFinMeasure

/-- On a finite vertex type, `shearerMeasure G p` agrees with `shearerFinMeasure G p` whenever
$p \in [p_{\mathrm{Sh}}(G), 1]$. -/
theorem shearerMeasure_eq_shearerFinMeasure [Fintype V] (G : SimpleGraph V) {p : ℝ}
    (hp : p ∈ Set.Icc (shearerThreshold G) 1) :
    shearerMeasure G p = shearerFinMeasure G p :=
  (isShearerMeasure_shearerMeasure G hp).eq_shearerFinMeasure

/-- **General-graph characterization of Shearer's measure**: for any simple graph $G$ on an
arbitrary (finite or infinite) vertex type $V$ and any $p \in \mathbb{R}$, there exists a unique
Shearer measure for $(G, p)$ iff $p \in [p_{\mathrm{Sh}}(G), 1]$. -/
theorem existsUnique_isShearerMeasure_iff (G : SimpleGraph V) (p : ℝ) :
    (∃! μ : Measure (V → Bool), IsShearerMeasure G p μ) ↔
      p ∈ Set.Icc (shearerThreshold G) 1 :=
  ⟨fun ⟨_, hμ, _⟩ ↦ ⟨hμ.shearerThreshold_le, hμ.mem_Icc.2⟩,
    fun hp ↦ ⟨shearerMeasure G p, isShearerMeasure_shearerMeasure G hp,
      fun _ hμ ↦ hμ.eq_shearerMeasure⟩⟩

/-- Under `shearerMeasure G p` ($p \in [p_{\mathrm{Sh}}(G), 1]$), the probability that all vertices
in a finite subset $W \subseteq V$ are `true` equals `shearerFunction G W p`. -/
theorem shearerMeasure_real_allTrue_eq_shearerFunction (G : SimpleGraph V) {p : ℝ}
    (hp : p ∈ Set.Icc (shearerThreshold G) 1) (W : Finset V) :
    (shearerMeasure G p).real {σ | ∀ v ∈ W, σ v = true} = shearerFunction G W p :=
  (isShearerMeasure_shearerMeasure G hp).measureReal_allTrue_eq_shearerFunction W

/-- Monotonicity of `shearerFunction G W` on $[p_{\mathrm{Sh}}(G), 1]$ for an arbitrary (possibly
infinite) graph $G$. -/
theorem shearerFunction_mono_of_shearerThreshold_le (G : SimpleGraph V) (W : Finset V)
    {p₁ p₂ : ℝ} (h1 : shearerThreshold G ≤ p₁) (h12 : p₁ ≤ p₂) (h2 : p₂ ≤ 1) :
    shearerFunction G W p₁ ≤ shearerFunction G W p₂ := by
  have hp₂ : p₂ ∈ Set.Icc (shearerThreshold G) 1 := ⟨h1.trans h12, h2⟩
  have hμ := isShearerMeasure_shearerMeasure G hp₂
  have _ : IsProbabilityMeasure (shearerMeasure G p₂) := hμ.isProbabilityMeasure
  have hle := shearer_minimality_allTrue (W := W) hμ.isStrongDependencyGraph
    ⟨(shearerThreshold_nonneg G).trans h1, h12.trans h2⟩
    (fun v _ ↦ by rw [hμ.measureReal_eval_true v]; exact h12)
    (fun S _ ↦ shearerFunction_nonneg_of_shearerThreshold_le G h1 (h12.trans h2) S)
  rwa [hμ.measureReal_allTrue_eq_shearerFunction W] at hle

/-- **Induced-embedding functoriality of `shearerMeasure`**: for any induced graph embedding
$e : H \hookrightarrow_g G$ and $p \in [p_{\mathrm{Sh}}(G), 1]$, pushing `shearerMeasure G p`
forward along coordinate pullback $\sigma \mapsto \sigma \circ e$ yields `shearerMeasure H p`. -/
theorem map_embedding_shearerMeasure {H : SimpleGraph V} {G : SimpleGraph W'} (e : H ↪g G)
    {p : ℝ} (hp : p ∈ Set.Icc (shearerThreshold G) 1) :
    (shearerMeasure G p).map (fun σ v ↦ σ (e v)) = shearerMeasure H p :=
  (isShearerMeasure_map_embedding e (isShearerMeasure_shearerMeasure G hp)).eq_shearerMeasure

end ShearerMeasure

/-! ### Infinite-graph Shearer minimality -/

section ShearerMinimality

variable {V : Type*}

/-- **Infinite-graph Shearer minimality (all-`true` cylinder)**: for any probability measure $\mu$
on $V \to \mathrm{Bool}$ with strong dependency graph $G$, $p \in [p_{\mathrm{Sh}}(G), 1]$, and
finite $W \subseteq V$ whose coordinate marginals are at least $p$, the all-`true` probability on
$W$ under `shearerMeasure G p` is at most that under $\mu$. -/
theorem shearerMeasure_le_of_isStrongDependencyGraph {G : SimpleGraph V} {μ : Measure (V → Bool)}
    [IsProbabilityMeasure μ] (hdep : IsStrongDependencyGraph G (fun v σ ↦ σ v) μ) {p : ℝ}
    (hp : p ∈ Set.Icc (shearerThreshold G) 1) {W : Finset V}
    (hmarg : ∀ v ∈ W, p ≤ μ.real {σ | σ v = true}) :
    (shearerMeasure G p).real {σ | ∀ v ∈ W, σ v = true} ≤
      μ.real {σ | ∀ v ∈ W, σ v = true} := by
  rw [shearerMeasure_real_allTrue_eq_shearerFunction G hp W]
  exact shearer_minimality_allTrue hdep ⟨(shearerThreshold_nonneg G).trans hp.1, hp.2⟩ hmarg
    fun S _ ↦ shearerFunction_nonneg_of_shearerThreshold_le G hp.1 hp.2 S

/-- **Infinite-graph Shearer minimality (conditional all-`true` ratio)**: under the hypotheses of
`shearerMeasure_le_of_isStrongDependencyGraph`, for every $S \subseteq W$ with
$\Xi_S(p) > 0$, one has $\mu(\forall v \in S,\, \sigma_v = \mathrm{true}) > 0$ and the conditional
all-`true` ratio under `shearerMeasure G p` is at most that under $\mu$. -/
theorem shearerMeasure_cond_le_of_isStrongDependencyGraph {G : SimpleGraph V}
    {μ : Measure (V → Bool)} [IsProbabilityMeasure μ]
    (hdep : IsStrongDependencyGraph G (fun v σ ↦ σ v) μ) {p : ℝ}
    (hp : p ∈ Set.Icc (shearerThreshold G) 1) {W S : Finset V}
    (hmarg : ∀ v ∈ W, p ≤ μ.real {σ | σ v = true}) (hSW : S ⊆ W)
    (hSpos : 0 < shearerFunction G S p) :
    0 < μ.real {σ | ∀ v ∈ S, σ v = true} ∧
      (shearerMeasure G p).real {σ | ∀ v ∈ W, σ v = true} /
          (shearerMeasure G p).real {σ | ∀ v ∈ S, σ v = true} ≤
        μ.real {σ | ∀ v ∈ W, σ v = true} / μ.real {σ | ∀ v ∈ S, σ v = true} := by
  rw [shearerMeasure_real_allTrue_eq_shearerFunction G hp W,
    shearerMeasure_real_allTrue_eq_shearerFunction G hp S]
  exact shearer_minimality_cond_allTrue hdep ⟨(shearerThreshold_nonneg G).trans hp.1, hp.2⟩ hmarg
    (fun U _ ↦ shearerFunction_nonneg_of_shearerThreshold_le G hp.1 hp.2 U) hSW hSpos

end ShearerMinimality

/-! ### Concrete infinite-graph witnesses -/

section ConcreteWitnesses

/-- On the edgeless graph $\bot$ over an arbitrary index type $V$, the homogeneous Bernoulli product
measure `bernoulliHomMeasure V p` is a Shearer measure with parameter $p$. -/
theorem isShearerMeasure_bernoulliHomMeasure (V : Type*) (p : unitInterval) :
    IsShearerMeasure (⊥ : SimpleGraph V) (p : ℝ) (bernoulliHomMeasure V p) :=
  ⟨⟨p.2.1, p.2.2⟩, inferInstance,
    isStrongDependencyGraph_bot_iff.mpr
      ⟨fun v ↦ measurable_pi_apply v, iIndepFun_eval_bernoulliProdMeasure (fun _ : V ↦ p)⟩,
    fun v ↦ bernoulliProdMeasure_real_eval_true (fun _ : V ↦ p) v,
    fun _ _ hadj ↦ False.elim hadj⟩

/-- On the edgeless graph $\bot$ over any index type $V$ and any $p \in [0, 1]$, `shearerMeasure`
coincides with `bernoulliHomMeasure V ⟨p, hp⟩`. -/
theorem shearerMeasure_bot (V : Type*) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    shearerMeasure (⊥ : SimpleGraph V) p = bernoulliHomMeasure V ⟨p, hp⟩ :=
  (isShearerMeasure_bernoulliHomMeasure V ⟨p, hp⟩).eq_shearerMeasure.symm

/-- Concrete positive infinite-graph witness: on `(⊥ : SimpleGraph ℕ)`, the critical threshold is
$0$ and `shearerMeasure (⊥ : SimpleGraph ℕ) p` equals `bernoulliHomMeasure ℕ ⟨p, hp⟩`. -/
theorem shearerMeasure_bot_nat {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    shearerThreshold (⊥ : SimpleGraph ℕ) = 0 ∧
      shearerMeasure (⊥ : SimpleGraph ℕ) p = bernoulliHomMeasure ℕ ⟨p, hp⟩ :=
  ⟨shearerThreshold_bot, shearerMeasure_bot ℕ hp⟩

private def pathGraphTwoToNatLineEmbedding :
    SimpleGraph.pathGraph 2 ↪g SimpleGraph.natLineGraph where
  toFun := Fin.val
  inj' := Fin.val_injective
  map_rel_iff' := by
    intro a b
    fin_cases a <;> fin_cases b <;>
      simp [SimpleGraph.natLineGraph_adj, SimpleGraph.pathGraph_adj]

private def natLineToIntLineEmbedding :
    SimpleGraph.natLineGraph ↪g SimpleGraph.intLineGraph where
  toFun := Nat.cast
  inj' := Nat.cast_injective
  map_rel_iff' := by
    intro a b
    simp [SimpleGraph.intLineGraph_adj, SimpleGraph.natLineGraph_adj]

/-- Lower bound $1 / 2 \le p_{\mathrm{Sh}}(\mathrm{natLineGraph})$ via embedding `pathGraph 2`. -/
theorem half_le_shearerThreshold_natLineGraph :
    (1 / 2 : ℝ) ≤ shearerThreshold SimpleGraph.natLineGraph := by
  rw [← shearerFinThreshold_pathGraph_two, ← shearerThreshold_eq_shearerFinThreshold]
  exact shearerThreshold_mono_embedding pathGraphTwoToNatLineEmbedding

/-- Lower bound $1 / 2 \le p_{\mathrm{Sh}}(\mathrm{intLineGraph})$ via embedding `natLineGraph`. -/
theorem half_le_shearerThreshold_intLineGraph :
    (1 / 2 : ℝ) ≤ shearerThreshold SimpleGraph.intLineGraph :=
  half_le_shearerThreshold_natLineGraph.trans
    (shearerThreshold_mono_embedding natLineToIntLineEmbedding)

/-- Concrete negative infinite-graph witness: no Shearer measure exists on `natLineGraph` at
$p = 1 / 4$. -/
theorem not_exists_isShearerMeasure_natLineGraph_quarter :
    ¬ ∃ μ : Measure (ℕ → Bool), IsShearerMeasure SimpleGraph.natLineGraph (1 / 4) μ := by
  rintro ⟨μ, hμ⟩
  linarith [half_le_shearerThreshold_natLineGraph, hμ.shearerThreshold_le]

/-- Concrete negative infinite-graph witness: no Shearer measure exists on `intLineGraph` at
$p = 1 / 4$. -/
theorem not_exists_isShearerMeasure_intLineGraph_quarter :
    ¬ ∃ μ : Measure (ℤ → Bool), IsShearerMeasure SimpleGraph.intLineGraph (1 / 4) μ := by
  rintro ⟨μ, hμ⟩
  linarith [half_le_shearerThreshold_intLineGraph, hμ.shearerThreshold_le]

end ConcreteWitnesses

end ProbabilityTheory
