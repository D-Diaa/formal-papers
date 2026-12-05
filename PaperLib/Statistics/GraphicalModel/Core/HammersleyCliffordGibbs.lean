module

public import PaperLib.Probability.GraphicalModel.HammersleyClifford
public import PaperLib.Probability.GraphicalModel.MarkovRandomField
public import PaperLib.Probability.GraphicalModel.Graphoid
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Normalized Gibbs Clique Factorizations, Hammersley–Clifford Equivalence, and Canonical Models

Normalized strictly positive clique-potential Gibbs distributions on finite product configuration
spaces, their equivalence with positive clique factorizations, explicit Möbius-inversion vacuum
log-potentials and uniqueness, the four-way Hammersley–Clifford equivalence theorem, canonical
undirected graphical model families (general pairwise Gibbs models, Ising models, $q$-state Potts
models, and pairwise factorization on acyclic graphs and trees), and concrete non-vacuity and
positivity-sharpness witnesses. All results are proved under standard Lean axioms.

## Main declarations

- `PaperLib.Statistics.GraphicalModel.Core.cliqueSet`,
  `PaperLib.Statistics.GraphicalModel.Core.gibbsPartitionFn`,
  `PaperLib.Statistics.GraphicalModel.Core.gibbsCliqueDist`,
  `PaperLib.Statistics.GraphicalModel.Core.HasPositiveGibbsFactorization`,
  and `hasPositiveGibbsFactorization_iff_hasPosCliqueFactorization`
- `PaperLib.Statistics.GraphicalModel.Core.mobiusCliqueLogPotential`,
  `PaperLib.Statistics.GraphicalModel.Core.vacuumCliquePotential`,
  `PaperLib.Statistics.GraphicalModel.Core.gibbsPartitionFn_vacuumCliquePotential`,
  `PaperLib.Statistics.GraphicalModel.Core.eq_gibbsCliqueDist_vacuumCliquePotential`,
  `PaperLib.Statistics.GraphicalModel.Core.eq_mobiusCliqueLogPotential_of_gibbs_exp`
- `PaperLib.Statistics.GraphicalModel.Core.hammersleyClifford_positive_cliqueFactorization`,
  `PaperLib.Statistics.GraphicalModel.Core.hasPositiveGibbsFactorization_iff_isPairwiseMarkov`,
  `PaperLib.Statistics.GraphicalModel.Core.hasPositiveGibbsFactorization_iff_isLocalMarkov`,
  `PaperLib.Statistics.GraphicalModel.Core.hasPositiveGibbsFactorization_iff_isGlobalMarkov`,
  and `isPairwiseMarkov_iff_isLocalMarkov_iff_isGlobalMarkov_of_pos`
- `PaperLib.Statistics.GraphicalModel.Core.pairwiseGibbsWeight`,
  `PaperLib.Statistics.GraphicalModel.Core.pairwiseGibbsDist`,
  `PaperLib.Statistics.GraphicalModel.Core.hasPositiveGibbsFactorization_pairwiseGibbsDist`,
  `PaperLib.Statistics.GraphicalModel.Core.clique_card_le_two_of_isTree`,
  `PaperLib.Statistics.GraphicalModel.Core.hasPositiveGibbsFactorization_iff_pairwise_of_isTree`
- `PaperLib.Statistics.GraphicalModel.Core.isingSpin`,
  `PaperLib.Statistics.GraphicalModel.Core.isingEnergy`,
  `PaperLib.Statistics.GraphicalModel.Core.isingDist`,
  `PaperLib.Statistics.GraphicalModel.Core.isGlobalMarkov_isingDist`
- `PaperLib.Statistics.GraphicalModel.Core.pottsEnergy`,
  `PaperLib.Statistics.GraphicalModel.Core.pottsDist`,
  `PaperLib.Statistics.GraphicalModel.Core.isGlobalMarkov_pottsDist`
- `PaperLib.Statistics.GraphicalModel.Core.pathGraphFinThree`,
  `PaperLib.Statistics.GraphicalModel.Core.isTree_pathGraphFinThree`,
  `PaperLib.Statistics.GraphicalModel.Core.pathIsingDist`,
  `PaperLib.Statistics.GraphicalModel.Core.pathPottsDist`,
  `PaperLib.Statistics.GraphicalModel.Core.not_hasPositiveGibbsFactorization_moussourisDist`
-/

public section

open ProbabilityTheory
open scoped BigOperators

namespace PaperLib.Statistics.GraphicalModel.Core

/-! ### 1. Normalized Positive Clique-Potential Gibbs Factorization -/

section NormalizedGibbs

variable {V ι : Type*} {α : V → Type*}

/-- The finite set of all cliques of a simple graph `G` on a finite vertex type `V`. -/
@[expose] noncomputable def cliqueSet [Fintype V] (G : SimpleGraph V) : Finset (Finset V) := by
  classical exact (Finset.univ : Finset V).powerset.filter fun C ↦ G.IsClique (C : Set V)

/-- Definitional equality for `cliqueSet`. -/
lemma cliqueSet_def [Fintype V] (G : SimpleGraph V) :
    cliqueSet G = by
      classical exact (Finset.univ : Finset V).powerset.filter fun C ↦ G.IsClique (C : Set V) := rfl

/-- Membership in `cliqueSet G` characterizes finite cliques of `G`. -/
@[simp, grind =] lemma mem_cliqueSet [Fintype V] {G : SimpleGraph V} {C : Finset V} :
    C ∈ cliqueSet G ↔ G.IsClique (C : Set V) := by classical simp [cliqueSet_def]

/-- The empty set is always a clique of `G`. -/
lemma empty_mem_cliqueSet [Fintype V] (G : SimpleGraph V) : ∅ ∈ cliqueSet G := by simp

/-- Every singleton vertex subset is a clique of `G`. -/
lemma singleton_mem_cliqueSet [Fintype V] (G : SimpleGraph V) (v : V) :
    ({v} : Finset V) ∈ cliqueSet G := by simp

/-- A two-element subset `{u, v}` with `u ≠ v` lies in `cliqueSet G` iff `G.Adj u v`. -/
lemma pair_mem_cliqueSet_iff [Fintype V] [DecidableEq V] {G : SimpleGraph V} {u v : V}
    (huv : u ≠ v) : ({u, v} : Finset V) ∈ cliqueSet G ↔ G.Adj u v := by
  rw [mem_cliqueSet, Finset.coe_pair, SimpleGraph.isClique_iff, Set.pairwise_pair]
  exact ⟨fun h ↦ (h huv).1, fun hadj _ ↦ ⟨hadj, hadj.symm⟩⟩

/-- Spanning-supergraph monotonicity of `cliqueSet`. -/
lemma cliqueSet_mono [Fintype V] {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂) :
    cliqueSet G₁ ⊆ cliqueSet G₂ :=
  fun _ hC ↦ mem_cliqueSet.mpr ((mem_cliqueSet.mp hC).mono hle)

/-- Over the complete graph `⊤`, `cliqueSet ⊤` equals the full powerset of `Finset.univ`. -/
@[simp] lemma cliqueSet_top [Fintype V] :
    cliqueSet (⊤ : SimpleGraph V) = (Finset.univ : Finset V).powerset := by ext C; simp

/-- The normalizing partition function `Z(G, ψ) = ∑ x, ∏ C ∈ cliqueSet G, ψ C x`. -/
@[expose] noncomputable def gibbsPartitionFn [Fintype V] [Fintype (∀ v, α v)]
    (G : SimpleGraph V) (ψ : Finset V → (∀ v, α v) → ℝ) : ℝ :=
  ∑ x : ∀ v, α v, ∏ C ∈ cliqueSet G, ψ C x

/-- Definitional equality for `gibbsPartitionFn`. -/
lemma gibbsPartitionFn_def [Fintype V] [Fintype (∀ v, α v)]
    (G : SimpleGraph V) (ψ : Finset V → (∀ v, α v) → ℝ) :
    gibbsPartitionFn G ψ = ∑ x : ∀ v, α v, ∏ C ∈ cliqueSet G, ψ C x := rfl

/-- The partition function is nonnegative when every clique potential is nonnegative. -/
lemma gibbsPartitionFn_nonneg [Fintype V] [Fintype (∀ v, α v)] {G : SimpleGraph V}
    {ψ : Finset V → (∀ v, α v) → ℝ} (hψ : ∀ C x, 0 ≤ ψ C x) :
    0 ≤ gibbsPartitionFn G ψ :=
  Finset.sum_nonneg fun x _ ↦ Finset.prod_nonneg fun C _ ↦ hψ C x

/-- The partition function is strictly positive on a nonempty configuration space when every clique
potential is strictly positive. -/
lemma gibbsPartitionFn_pos [Fintype V] [Fintype (∀ v, α v)] [Nonempty (∀ v, α v)]
    {G : SimpleGraph V} {ψ : Finset V → (∀ v, α v) → ℝ} (hψ : ∀ C x, 0 < ψ C x) :
    0 < gibbsPartitionFn G ψ :=
  Finset.sum_pos (fun x _ ↦ Finset.prod_pos fun C _ ↦ hψ C x) Finset.univ_nonempty

/-- The normalized Gibbs clique distribution
`p(x) = (gibbsPartitionFn G ψ)⁻¹ * ∏ C ∈ cliqueSet G, ψ C x`. -/
@[expose] noncomputable def gibbsCliqueDist [Fintype V] [Fintype (∀ v, α v)]
    (G : SimpleGraph V) (ψ : Finset V → (∀ v, α v) → ℝ) (x : ∀ v, α v) : ℝ :=
  (gibbsPartitionFn G ψ)⁻¹ * ∏ C ∈ cliqueSet G, ψ C x

/-- Unapplied definitional equality for `gibbsCliqueDist`. -/
lemma gibbsCliqueDist_def [Fintype V] [Fintype (∀ v, α v)]
    (G : SimpleGraph V) (ψ : Finset V → (∀ v, α v) → ℝ) :
    gibbsCliqueDist G ψ = fun x ↦ (gibbsPartitionFn G ψ)⁻¹ * ∏ C ∈ cliqueSet G, ψ C x := rfl

/-- Evaluation formula for `gibbsCliqueDist`. -/
@[simp, grind =] lemma gibbsCliqueDist_apply [Fintype V] [Fintype (∀ v, α v)]
    (G : SimpleGraph V) (ψ : Finset V → (∀ v, α v) → ℝ) (x : ∀ v, α v) :
    gibbsCliqueDist G ψ x = (gibbsPartitionFn G ψ)⁻¹ * ∏ C ∈ cliqueSet G, ψ C x := rfl

/-- Every normalized Gibbs clique distribution with strictly positive potentials is strictly
positive at every configuration. -/
lemma gibbsCliqueDist_pos [Fintype V] [Fintype (∀ v, α v)] {G : SimpleGraph V}
    {ψ : Finset V → (∀ v, α v) → ℝ} (hψ : ∀ C x, 0 < ψ C x) (x : ∀ v, α v) :
    0 < gibbsCliqueDist G ψ x := by
  have : Nonempty (∀ v, α v) := ⟨x⟩
  rw [gibbsCliqueDist_apply]
  exact mul_pos (inv_pos.mpr (gibbsPartitionFn_pos hψ)) (Finset.prod_pos fun C _ ↦ hψ C x)

/-- The probabilities of `gibbsCliqueDist G ψ` sum to `1` for strictly positive potentials on a
nonempty configuration space. -/
lemma sum_gibbsCliqueDist_eq_one [Fintype V] [Fintype (∀ v, α v)] [Nonempty (∀ v, α v)]
    {G : SimpleGraph V} {ψ : Finset V → (∀ v, α v) → ℝ} (hψ : ∀ C x, 0 < ψ C x) :
    ∑ x : ∀ v, α v, gibbsCliqueDist G ψ x = 1 := by
  simp only [gibbsCliqueDist_apply, ← Finset.mul_sum, ← gibbsPartitionFn_def]
  exact inv_mul_cancel₀ (gibbsPartitionFn_pos hψ).ne'

/-- Every normalized Gibbs clique distribution with strictly positive potentials on a nonempty
configuration space is a discrete probability distribution. -/
theorem isProbDist_gibbsCliqueDist [Fintype V] [Fintype (∀ v, α v)] [Nonempty (∀ v, α v)]
    {G : SimpleGraph V} {ψ : Finset V → (∀ v, α v) → ℝ} (hψ : ∀ C x, 0 < ψ C x) :
    IsProbDist (gibbsCliqueDist G ψ) :=
  isProbDist_iff.mpr ⟨fun x ↦ (gibbsCliqueDist_pos hψ x).le, sum_gibbsCliqueDist_eq_one hψ⟩

/-- A function `p : (∀ v, α v) → ℝ` admits a *normalized positive Gibbs factorization* over `G` if
there exist strictly positive clique potentials `ψ C` depending only on `C` such that
`p = gibbsCliqueDist G ψ`. -/
@[expose] def HasPositiveGibbsFactorization [Fintype V] [Fintype (∀ v, α v)]
    (G : SimpleGraph V) (p : (∀ v, α v) → ℝ) : Prop :=
  ∃ ψ : Finset V → (∀ v, α v) → ℝ,
    (∀ C x, 0 < ψ C x) ∧ (∀ C, DependsOn (ψ C) (C : Set V)) ∧ p = gibbsCliqueDist G ψ

/-- Definitional equality for `HasPositiveGibbsFactorization`. -/
lemma hasPositiveGibbsFactorization_def [Fintype V] [Fintype (∀ v, α v)]
    (G : SimpleGraph V) (p : (∀ v, α v) → ℝ) :
    HasPositiveGibbsFactorization G p =
      (∃ ψ : Finset V → (∀ v, α v) → ℝ,
        (∀ C x, 0 < ψ C x) ∧ (∀ C, DependsOn (ψ C) (C : Set V)) ∧ p = gibbsCliqueDist G ψ) := rfl

/-- Characterization of `HasPositiveGibbsFactorization G p`. -/
@[grind =] lemma hasPositiveGibbsFactorization_iff [Fintype V] [Fintype (∀ v, α v)]
    {G : SimpleGraph V} {p : (∀ v, α v) → ℝ} :
    HasPositiveGibbsFactorization G p ↔
      ∃ ψ : Finset V → (∀ v, α v) → ℝ,
        (∀ C x, 0 < ψ C x) ∧ (∀ C, DependsOn (ψ C) (C : Set V)) ∧ p = gibbsCliqueDist G ψ :=
  Iff.rfl

/-- Any function admitting a positive Gibbs factorization is strictly positive at every
configuration. -/
lemma HasPositiveGibbsFactorization.pos [Fintype V] [Fintype (∀ v, α v)] {G : SimpleGraph V}
    {p : (∀ v, α v) → ℝ} (h : HasPositiveGibbsFactorization G p) (x : ∀ v, α v) : 0 < p x := by
  rcases h with ⟨ψ, hpos, -, rfl⟩; exact gibbsCliqueDist_pos hpos x

/-- On a nonempty configuration space, any function admitting a positive Gibbs factorization is a
probability distribution. -/
lemma HasPositiveGibbsFactorization.isProbDist [Fintype V] [Fintype (∀ v, α v)]
    [Nonempty (∀ v, α v)] {G : SimpleGraph V} {p : (∀ v, α v) → ℝ}
    (h : HasPositiveGibbsFactorization G p) : IsProbDist p := by
  rcases h with ⟨ψ, hpos, -, rfl⟩; exact isProbDist_gibbsCliqueDist hpos

/-- Direct constructor showing that `gibbsCliqueDist G ψ` satisfies
`HasPositiveGibbsFactorization G`. -/
lemma hasPositiveGibbsFactorization_gibbsCliqueDist [Fintype V] [Fintype (∀ v, α v)]
    (G : SimpleGraph V) {ψ : Finset V → (∀ v, α v) → ℝ}
    (hpos : ∀ C x, 0 < ψ C x) (hdep : ∀ C, DependsOn (ψ C) (C : Set V)) :
    HasPositiveGibbsFactorization G (gibbsCliqueDist G ψ) := ⟨ψ, hpos, hdep, rfl⟩

/-- Spanning-supergraph monotonicity of `HasPositiveGibbsFactorization`. -/
theorem HasPositiveGibbsFactorization.mono [Fintype V] [Fintype (∀ v, α v)]
    {G₁ G₂ : SimpleGraph V} {p : (∀ v, α v) → ℝ} (hle : G₁ ≤ G₂)
    (h : HasPositiveGibbsFactorization G₁ p) : HasPositiveGibbsFactorization G₂ p := by
  classical
  rcases h with ⟨ψ, hpos, hdep, rfl⟩
  let ψ' : Finset V → (∀ v, α v) → ℝ := fun C x ↦ if G₁.IsClique (C : Set V) then ψ C x else 1
  have hprod_eq : ∀ x, (∏ C ∈ cliqueSet G₂, ψ' C x) = ∏ C ∈ cliqueSet G₁, ψ C x := by
    intro x
    rw [← Finset.prod_subset (cliqueSet_mono hle)]
    · refine Finset.prod_congr rfl fun C hC ↦ ?_
      simp [ψ', mem_cliqueSet.mp hC]
    · intro C _ hnot
      simp [ψ', mem_cliqueSet.not.mp hnot]
  refine ⟨ψ', fun C x ↦ by dsimp only [ψ']; split_ifs; exacts [hpos C x, zero_lt_one],
    fun C x y hxy ↦ by dsimp only [ψ']; split_ifs; exacts [hdep C hxy, rfl], ?_⟩
  funext x
  simp only [gibbsCliqueDist_apply, gibbsPartitionFn_def, hprod_eq]

/-- **Equivalence between normalized positive Gibbs factorization and positive clique
factorization**: for any discrete probability distribution `p`, `HasPositiveGibbsFactorization G p`
holds if and only if `ProbabilityTheory.HasPosCliqueFactorization G p` holds. -/
theorem hasPositiveGibbsFactorization_iff_hasPosCliqueFactorization [Fintype V]
    [Fintype (∀ v, α v)] {G : SimpleGraph V} {p : (∀ v, α v) → ℝ} (hp : IsProbDist p) :
    HasPositiveGibbsFactorization G p ↔ HasPosCliqueFactorization G p := by
  classical
  have : Nonempty (∀ v, α v) := hp.nonempty
  refine ⟨?_, ?_⟩
  · rintro ⟨ψ, hpos, hdep, rfl⟩
    let Z : ℝ := gibbsPartitionFn G ψ
    have hZ : 0 < Z := gibbsPartitionFn_pos hpos
    let ψ' : Finset V → (∀ v, α v) → ℝ := fun C x ↦
      if C = ∅ then Z⁻¹ * ψ ∅ x else if G.IsClique (C : Set V) then ψ C x else 1
    refine ⟨ψ', ?_, ?_, ?_, ?_⟩
    · intro C x; dsimp only [ψ']; split_ifs
      · exact mul_pos (inv_pos.mpr hZ) (hpos ∅ x)
      · exact hpos C x
      · exact zero_lt_one
    · intro C x y hxy; dsimp only [ψ']; split_ifs with h0
      · subst h0; rw [hdep ∅ hxy]
      · rw [hdep C hxy]
      · rfl
    · intro C hnot x
      have hne : C ≠ ∅ := by rintro rfl; exact hnot (by simp)
      simp [ψ', hne, hnot]
    · intro x
      have hsub : cliqueSet G ⊆ (Finset.univ : Finset V).powerset := fun C _ ↦
        Finset.mem_powerset.mpr (Finset.subset_univ C)
      rw [← Finset.prod_subset hsub]
      · rw [gibbsCliqueDist_apply,
          ← Finset.mul_prod_erase (cliqueSet G) (fun C ↦ ψ' C x) (empty_mem_cliqueSet G),
          ← Finset.mul_prod_erase (cliqueSet G) (fun C ↦ ψ C x) (empty_mem_cliqueSet G)]
        have htail : (∏ C ∈ (cliqueSet G).erase ∅, ψ' C x) =
            ∏ C ∈ (cliqueSet G).erase ∅, ψ C x := by
          refine Finset.prod_congr rfl fun C hC ↦ ?_
          have hne : C ≠ ∅ := (Finset.mem_erase.mp hC).1
          have hcl : G.IsClique (C : Set V) := mem_cliqueSet.mp (Finset.mem_erase.mp hC).2
          simp [ψ', hne, hcl]
        rw [htail]
        simp only [ψ', ite_true, Z, mul_assoc]
      · intro C _ hnot
        have hnot' : ¬ G.IsClique (C : Set V) := mem_cliqueSet.not.mp hnot
        have hne : C ≠ ∅ := by rintro rfl; exact hnot' (by simp)
        simp [ψ', hne, hnot']
  · rintro ⟨ψ, hpos, hdep, hcl, hprod⟩
    have hprod_cl : ∀ x, (∏ C ∈ cliqueSet G, ψ C x) = p x := fun x ↦ by
      rw [hprod x]
      refine Finset.prod_subset (fun C _ ↦ Finset.mem_powerset.mpr (Finset.subset_univ C)) ?_
      intro C _ hnot
      exact hcl C (mem_cliqueSet.not.mp hnot) x
    have hZ : gibbsPartitionFn G ψ = 1 := by
      rw [gibbsPartitionFn_def]
      simp_rw [hprod_cl]
      exact hp.sum_eq_one
    refine ⟨ψ, hpos, hdep, ?_⟩
    funext x
    rw [gibbsCliqueDist_apply, hZ, inv_one, one_mul, hprod_cl x]

/-- Finite indexed clique-factor constructor for `HasPositiveGibbsFactorization`: if a probability
distribution `p` is proportional (with positive constant `c`) to a finite product `∏ i : ι, f i x`
of strictly positive factors depending on cliques `cl i` of `G`, then `p` admits a normalized
positive Gibbs factorization over `G`. -/
theorem HasPositiveGibbsFactorization.of_prod_cliques [Fintype V] [Fintype (∀ v, α v)]
    [Fintype ι] {G : SimpleGraph V} {p : (∀ v, α v) → ℝ} (hp : IsProbDist p)
    (c : ℝ) (hc : 0 < c) (cl : ι → Finset V) (f : ι → (∀ v, α v) → ℝ)
    (hf_pos : ∀ i x, 0 < f i x) (hf_dep : ∀ i, DependsOn (f i) (cl i : Set V))
    (hcl_clique : ∀ i, G.IsClique (cl i : Set V))
    (hprop : ∀ x, p x = c * ∏ i : ι, f i x) :
    HasPositiveGibbsFactorization G p := by
  rw [hasPositiveGibbsFactorization_iff_hasPosCliqueFactorization hp]
  refine HasPosCliqueFactorization.of_prod_cliques (ι := Option ι)
    (fun o ↦ match o with | none => ∅ | some i => cl i)
    (fun o x ↦ match o with | none => c | some i => f i x)
    (fun o x ↦ by cases o with | none => exact hc | some i => exact hf_pos i x)
    (fun o ↦ by cases o with | none => exact fun _ _ _ ↦ rfl | some i => exact hf_dep i)
    (fun o ↦ by cases o with | none => simp | some i => exact hcl_clique i)
    (fun x ↦ by rw [hprop x, Fintype.prod_option])

end NormalizedGibbs

/-! ### 2. Explicit Möbius-Inversion Log-Potentials and Vacuum Uniqueness -/

section MobiusVacuum

variable {V : Type*} {α : V → Type*}

/-- Explicit Möbius-inversion clique log-potential of `p` relative to base configuration `x₀`. -/
@[expose] noncomputable def mobiusCliqueLogPotential (p : (∀ v, α v) → ℝ) (x₀ : ∀ v, α v)
    (C : Finset V) (x : ∀ v, α v) : ℝ :=
  canonicalMobiusPotential p x₀ C x

/-- Unapplied definitional equality for `mobiusCliqueLogPotential`. -/
lemma mobiusCliqueLogPotential_def (p : (∀ v, α v) → ℝ) (x₀ : ∀ v, α v) (C : Finset V) :
    mobiusCliqueLogPotential p x₀ C = canonicalMobiusPotential p x₀ C := rfl

/-- Evaluation formula for `mobiusCliqueLogPotential`. -/
@[simp, grind =] lemma mobiusCliqueLogPotential_apply (p : (∀ v, α v) → ℝ) (x₀ : ∀ v, α v)
    (C : Finset V) (x : ∀ v, α v) :
    mobiusCliqueLogPotential p x₀ C x = canonicalMobiusPotential p x₀ C x := rfl

/-- Locality of `mobiusCliqueLogPotential`: for every `C`, it depends only on coordinates in `C`. -/
theorem dependsOn_mobiusCliqueLogPotential (p : (∀ v, α v) → ℝ) (x₀ : ∀ v, α v) (C : Finset V) :
    DependsOn (mobiusCliqueLogPotential p x₀ C) (C : Set V) :=
  dependsOn_canonicalMobiusPotential p x₀ C

/-- Vacuum vanishing of `mobiusCliqueLogPotential`: if `v ∈ C` and `x v = x₀ v`, then
`mobiusCliqueLogPotential p x₀ C x = 0`. -/
theorem mobiusCliqueLogPotential_eq_zero_of_eq_base (p : (∀ v, α v) → ℝ) (x₀ : ∀ v, α v)
    {C : Finset V} {x : ∀ v, α v} {v : V} (hv : v ∈ C) (hx : x v = x₀ v) :
    mobiusCliqueLogPotential p x₀ C x = 0 :=
  canonicalMobiusPotential_eq_zero_of_eq_base p x₀ hv hx

/-- At `C = ∅`, `mobiusCliqueLogPotential p x₀ ∅ x = Real.log (p x₀)` whenever `0 < p x₀`. -/
lemma mobiusCliqueLogPotential_empty {p : (∀ v, α v) → ℝ} {x₀ : ∀ v, α v} (hx₀ : 0 < p x₀)
    (x : ∀ v, α v) : mobiusCliqueLogPotential p x₀ ∅ x = Real.log (p x₀) :=
  canonicalMobiusPotential_empty hx₀ x

/-- Under strict positivity and the pairwise Markov property over `G`, `mobiusCliqueLogPotential`
vanishes identically on every non-clique of `G`. -/
theorem mobiusCliqueLogPotential_eq_zero_of_not_isClique [Finite V] [∀ v, Finite (α v)]
    [Fintype (∀ v, α v)] {G : SimpleGraph V} {p : (∀ v, α v) → ℝ} (hp : IsProbDist p)
    (hpos : ∀ x, 0 < p x) (hPM : IsPairwiseMarkov G (configCondIndep hp)) (x₀ : ∀ v, α v)
    {C : Finset V} (hnot : ¬ G.IsClique (C : Set V)) (x : ∀ v, α v) :
    mobiusCliqueLogPotential p x₀ C x = 0 :=
  canonicalMobiusPotential_eq_zero_of_not_isClique hp hpos hPM x₀ hnot x

/-- The vacuum-normalized clique potential family associated to `p` and base configuration `x₀`,
equal to `1` on `∅` and `Real.exp (mobiusCliqueLogPotential p x₀ C x)` on nonempty `C`. -/
@[expose] noncomputable def vacuumCliquePotential (p : (∀ v, α v) → ℝ) (x₀ : ∀ v, α v)
    (C : Finset V) (x : ∀ v, α v) : ℝ := by
  classical exact if C = ∅ then 1 else Real.exp (mobiusCliqueLogPotential p x₀ C x)

/-- Unapplied definitional equality for `vacuumCliquePotential`. -/
lemma vacuumCliquePotential_def (p : (∀ v, α v) → ℝ) (x₀ : ∀ v, α v) (C : Finset V) :
    vacuumCliquePotential p x₀ C = fun x ↦ by
      classical exact if C = ∅ then 1 else Real.exp (mobiusCliqueLogPotential p x₀ C x) := rfl

/-- Evaluation formula for `vacuumCliquePotential`. -/
@[simp, grind =] lemma vacuumCliquePotential_apply (p : (∀ v, α v) → ℝ) (x₀ : ∀ v, α v)
    (C : Finset V) (x : ∀ v, α v) :
    vacuumCliquePotential p x₀ C x = by
      classical exact if C = ∅ then 1 else Real.exp (mobiusCliqueLogPotential p x₀ C x) := rfl

/-- Every factor of `vacuumCliquePotential p x₀` is strictly positive. -/
lemma vacuumCliquePotential_pos (p : (∀ v, α v) → ℝ) (x₀ : ∀ v, α v) (C : Finset V)
    (x : ∀ v, α v) : 0 < vacuumCliquePotential p x₀ C x := by
  classical
  rw [vacuumCliquePotential_apply]
  split_ifs
  · exact zero_lt_one
  · exact Real.exp_pos _

/-- Each factor `vacuumCliquePotential p x₀ C` depends only on coordinates in `C`. -/
lemma dependsOn_vacuumCliquePotential (p : (∀ v, α v) → ℝ) (x₀ : ∀ v, α v) (C : Finset V) :
    DependsOn (vacuumCliquePotential p x₀ C) (C : Set V) := by
  classical
  intro x y hxy
  rw [vacuumCliquePotential_apply, vacuumCliquePotential_apply]
  split_ifs
  · rfl
  · rw [dependsOn_mobiusCliqueLogPotential p x₀ C hxy]

/-- Pointwise clique product of `vacuumCliquePotential p x₀` under pairwise Markov and positivity:
`∏ C ∈ cliqueSet G, vacuumCliquePotential p x₀ C x = (p x₀)⁻¹ * p x`. -/
theorem prod_cliqueSet_vacuumCliquePotential [Fintype V] [∀ v, Finite (α v)]
    [Fintype (∀ v, α v)] {G : SimpleGraph V} {p : (∀ v, α v) → ℝ} (hp : IsProbDist p)
    (hpos : ∀ x, 0 < p x) (hPM : IsPairwiseMarkov G (configCondIndep hp))
    (x₀ x : ∀ v, α v) :
    (∏ C ∈ cliqueSet G, vacuumCliquePotential p x₀ C x) = (p x₀)⁻¹ * p x := by
  classical
  have hcl_prod : (∏ C ∈ cliqueSet G, Real.exp (mobiusCliqueLogPotential p x₀ C x)) = p x := by
    rw [← prod_exp_canonicalMobiusPotential_eq hpos x₀ x]
    refine Finset.prod_subset (fun C _ ↦ Finset.mem_powerset.mpr (Finset.subset_univ C)) ?_
    intro C _ hnot
    rw [mobiusCliqueLogPotential_eq_zero_of_not_isClique hp hpos hPM x₀
      (mem_cliqueSet.not.mp hnot) x, Real.exp_zero]
  have hsplit : (∏ C ∈ cliqueSet G, Real.exp (mobiusCliqueLogPotential p x₀ C x)) =
      p x₀ * ∏ C ∈ (cliqueSet G).erase ∅, vacuumCliquePotential p x₀ C x := by
    rw [← Finset.mul_prod_erase (cliqueSet G)
      (fun C ↦ Real.exp (mobiusCliqueLogPotential p x₀ C x)) (empty_mem_cliqueSet G),
      mobiusCliqueLogPotential_apply, exp_canonicalMobiusPotential_empty (hpos x₀) x]
    congr 1
    refine Finset.prod_congr rfl fun C hC ↦ ?_
    rw [vacuumCliquePotential_apply,
      ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_erase.mp hC).1]
  have hvac_split : (∏ C ∈ cliqueSet G, vacuumCliquePotential p x₀ C x) =
      ∏ C ∈ (cliqueSet G).erase ∅, vacuumCliquePotential p x₀ C x := by
    rw [← Finset.mul_prod_erase (cliqueSet G) (fun C ↦ vacuumCliquePotential p x₀ C x)
      (empty_mem_cliqueSet G), vacuumCliquePotential_apply,
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), one_mul]
  rw [hvac_split]
  have hpx : p x₀ * ∏ C ∈ (cliqueSet G).erase ∅, vacuumCliquePotential p x₀ C x = p x :=
    hsplit.symm.trans hcl_prod
  calc (∏ C ∈ (cliqueSet G).erase ∅, vacuumCliquePotential p x₀ C x)
      = (p x₀)⁻¹ * (p x₀ * ∏ C ∈ (cliqueSet G).erase ∅, vacuumCliquePotential p x₀ C x) := by
          rw [inv_mul_cancel_left₀ (hpos x₀).ne']
    _ = (p x₀)⁻¹ * p x := by rw [hpx]

/-- **Explicit partition function of the vacuum Möbius potentials**: under strict positivity and
the pairwise Markov property over `G`, the partition function of `vacuumCliquePotential p x₀`
equals `(p x₀)⁻¹`. -/
theorem gibbsPartitionFn_vacuumCliquePotential [Fintype V] [∀ v, Finite (α v)]
    [Fintype (∀ v, α v)] {G : SimpleGraph V} {p : (∀ v, α v) → ℝ} (hp : IsProbDist p)
    (hpos : ∀ x, 0 < p x) (hPM : IsPairwiseMarkov G (configCondIndep hp)) (x₀ : ∀ v, α v) :
    gibbsPartitionFn G (vacuumCliquePotential p x₀) = (p x₀)⁻¹ := by
  rw [gibbsPartitionFn_def]
  simp_rw [prod_cliqueSet_vacuumCliquePotential hp hpos hPM x₀]
  rw [← Finset.mul_sum, hp.sum_eq_one, mul_one]

/-- **Normalized vacuum Gibbs representation**: under strict positivity and the pairwise Markov
property over `G`, `p` equals `gibbsCliqueDist G (vacuumCliquePotential p x₀)`. -/
theorem eq_gibbsCliqueDist_vacuumCliquePotential [Fintype V] [∀ v, Finite (α v)]
    [Fintype (∀ v, α v)] {G : SimpleGraph V} {p : (∀ v, α v) → ℝ} (hp : IsProbDist p)
    (hpos : ∀ x, 0 < p x) (hPM : IsPairwiseMarkov G (configCondIndep hp)) (x₀ : ∀ v, α v) :
    p = gibbsCliqueDist G (vacuumCliquePotential p x₀) := by
  funext x
  rw [gibbsCliqueDist_apply, gibbsPartitionFn_vacuumCliquePotential hp hpos hPM x₀, inv_inv,
    prod_cliqueSet_vacuumCliquePotential hp hpos hPM x₀ x, mul_inv_cancel_left₀ (hpos x₀).ne']

/-- **Uniqueness of vacuum-gauge log-potentials in a normalized Gibbs representation**: if `φ` is a
vacuum-gauge potential family relative to `x₀` vanishing on non-cliques of `G` whose normalized
Gibbs distribution `gibbsCliqueDist G (fun C x ↦ Real.exp (φ C x))` equals `p`, then on every
nonempty subset `C`, `φ C` coincides with `mobiusCliqueLogPotential p x₀ C`. -/
theorem eq_mobiusCliqueLogPotential_of_gibbs_exp [Fintype V] [Fintype (∀ v, α v)]
    {G : SimpleGraph V} {p : (∀ v, α v) → ℝ} {x₀ : ∀ v, α v}
    {φ : Finset V → (∀ v, α v) → ℝ} (hvac : IsVacuumPotentialFamily x₀ φ)
    (hcl : ∀ C : Finset V, ¬ G.IsClique (C : Set V) → ∀ x, φ C x = 0)
    (hp_eq : p = gibbsCliqueDist G (fun C x ↦ Real.exp (φ C x)))
    {C : Finset V} (hC : C ≠ ∅) :
    φ C = mobiusCliqueLogPotential p x₀ C := by
  classical
  have hpos_exp : ∀ D x, 0 < Real.exp (φ D x) := fun _ _ ↦ Real.exp_pos _
  have hpx₀_pos : 0 < p x₀ := hp_eq ▸ gibbsCliqueDist_pos hpos_exp x₀
  set Z : ℝ := gibbsPartitionFn G (fun D x ↦ Real.exp (φ D x))
  have hprod_x₀ : (∏ D ∈ cliqueSet G, Real.exp (φ D x₀)) = Real.exp (φ ∅ x₀) := by
    rw [← Finset.mul_prod_erase (cliqueSet G) (fun D ↦ Real.exp (φ D x₀)) (empty_mem_cliqueSet G)]
    have htail : (∏ D ∈ (cliqueSet G).erase ∅, Real.exp (φ D x₀)) = 1 :=
      Finset.prod_eq_one fun D hD ↦ by
        obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hD).1
        rw [hvac.eq_zero_of_mem hv rfl, Real.exp_zero]
    rw [htail, mul_one]
  have hpx₀_eq : p x₀ = Z⁻¹ * Real.exp (φ ∅ x₀) := by
    rw [hp_eq, gibbsCliqueDist_apply, hprod_x₀]
  let φ' : Finset V → (∀ v, α v) → ℝ := fun D x ↦ if D = ∅ then Real.log (p x₀) else φ D x
  have hvac' : IsVacuumPotentialFamily x₀ φ' := by
    refine ⟨fun D x y hxy ↦ ?_, fun D x ⟨v, hvD, hvx⟩ ↦ ?_⟩
    · dsimp only [φ']; split_ifs
      · rfl
      · exact hvac.dependsOn D hxy
    · have hne : D ≠ ∅ := Finset.nonempty_iff_ne_empty.mp ⟨v, hvD⟩
      simp only [φ', hne, ite_false]
      exact hvac.eq_zero_of_mem hvD hvx
  have hprod' : ∀ x, (∏ D ∈ (Finset.univ : Finset V).powerset, Real.exp (φ' D x)) = p x := by
    intro x
    rw [← Finset.prod_subset (fun D _ ↦ Finset.mem_powerset.mpr (Finset.subset_univ D))]
    · rw [← Finset.mul_prod_erase (cliqueSet G) (fun D ↦ Real.exp (φ' D x))
        (empty_mem_cliqueSet G)]
      have h0 : Real.exp (φ' ∅ x) = p x₀ := by simp [φ', Real.exp_log hpx₀_pos]
      have htail : (∏ D ∈ (cliqueSet G).erase ∅, Real.exp (φ' D x)) =
          ∏ D ∈ (cliqueSet G).erase ∅, Real.exp (φ D x) :=
        Finset.prod_congr rfl fun D hD ↦ by simp [φ', (Finset.mem_erase.mp hD).1]
      have hφ_empty : φ ∅ x = φ ∅ x₀ := hvac.dependsOn ∅ (by simp)
      rw [h0, htail, hpx₀_eq, mul_assoc, ← hφ_empty,
        Finset.mul_prod_erase (cliqueSet G) (fun D ↦ Real.exp (φ D x)) (empty_mem_cliqueSet G),
        hp_eq, gibbsCliqueDist_apply]
    · intro D _ hnot
      have hnot' : ¬ G.IsClique (D : Set V) := mem_cliqueSet.not.mp hnot
      have hne : D ≠ ∅ := by rintro rfl; exact hnot' (by simp)
      simp [φ', hne, hcl D hnot' x]
  have heq := eq_canonicalMobiusPotential_of_prod_exp hvac' hprod' C
  have hC' : φ' C = φ C := by funext x; simp [φ', hC]
  exact hC'.symm.trans heq

/-- Under vacuum normalization `φ ∅ x₀ = 0`, the partition function of `exp ∘ φ` in a Gibbs
representation of `p` equals `(p x₀)⁻¹`. -/
theorem gibbsPartitionFn_eq_inv_of_gibbs_exp [Fintype V] [Fintype (∀ v, α v)]
    {G : SimpleGraph V} {p : (∀ v, α v) → ℝ} {x₀ : ∀ v, α v}
    {φ : Finset V → (∀ v, α v) → ℝ} (hvac : IsVacuumPotentialFamily x₀ φ)
    (h0 : φ ∅ x₀ = 0)
    (hp_eq : p = gibbsCliqueDist G (fun C x ↦ Real.exp (φ C x))) :
    gibbsPartitionFn G (fun C x ↦ Real.exp (φ C x)) = (p x₀)⁻¹ := by
  classical
  have hprod_x₀ : (∏ D ∈ cliqueSet G, Real.exp (φ D x₀)) = 1 := by
    rw [← Finset.mul_prod_erase (cliqueSet G) (fun D ↦ Real.exp (φ D x₀)) (empty_mem_cliqueSet G),
      h0, Real.exp_zero, one_mul]
    exact Finset.prod_eq_one fun D hD ↦ by
      obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hD).1
      rw [hvac.eq_zero_of_mem hv rfl, Real.exp_zero]
  have hpx₀ : p x₀ = (gibbsPartitionFn G (fun C x ↦ Real.exp (φ C x)))⁻¹ := by
    rw [hp_eq, gibbsCliqueDist_apply, hprod_x₀, mul_one]
  rw [hpx₀, inv_inv]

end MobiusVacuum

/-! ### 3. Headline Hammersley–Clifford Equivalence Theorem -/

section HammersleyCliffordEquivalence

variable {V : Type*} [Fintype V] {α : V → Type*} [∀ v, Finite (α v)] [Fintype (∀ v, α v)]

/-- **Hammersley–Clifford equivalence theorem (normalized positive Gibbs form)**: for any strictly
positive probability distribution `p` on a finite product configuration space `∀ v, α v` and any
simple graph `G : SimpleGraph V`, the pairwise, local, and global undirected Markov properties of
`configCondIndep hp` are all equivalent to `HasPositiveGibbsFactorization G p`. -/
theorem hammersleyClifford_positive_cliqueFactorization (G : SimpleGraph V)
    {p : (∀ v, α v) → ℝ} (hp : IsProbDist p) (hpos : ∀ x, 0 < p x) :
    List.TFAE [IsPairwiseMarkov G (configCondIndep hp),
      IsLocalMarkov G (configCondIndep hp),
      IsGlobalMarkov G (configCondIndep hp),
      HasPositiveGibbsFactorization G p] := by
  have htfae := tfae_hammersley_clifford G hp hpos
  tfae_have 1 → 4 := fun hPM ↦
    (hasPositiveGibbsFactorization_iff_hasPosCliqueFactorization hp).mpr ((htfae.out 4 1).mp hPM)
  tfae_have 4 → 3 := fun hGibbs ↦
    (htfae.out 1 2).mp ((hasPositiveGibbsFactorization_iff_hasPosCliqueFactorization hp).mp hGibbs)
  tfae_have 3 → 2 := fun hGM ↦ (htfae.out 2 3).mp hGM
  tfae_have 2 → 1 := fun hLM ↦ (htfae.out 3 4).mp hLM
  tfae_finish

/-- Equivalence between normalized positive Gibbs factorization and the pairwise Markov property
for strictly positive discrete distributions. -/
theorem hasPositiveGibbsFactorization_iff_isPairwiseMarkov (G : SimpleGraph V)
    {p : (∀ v, α v) → ℝ} (hp : IsProbDist p) (hpos : ∀ x, 0 < p x) :
    HasPositiveGibbsFactorization G p ↔ IsPairwiseMarkov G (configCondIndep hp) :=
  (hammersleyClifford_positive_cliqueFactorization G hp hpos).out 4 1

/-- Equivalence between normalized positive Gibbs factorization and the local Markov property
for strictly positive discrete distributions. -/
theorem hasPositiveGibbsFactorization_iff_isLocalMarkov (G : SimpleGraph V)
    {p : (∀ v, α v) → ℝ} (hp : IsProbDist p) (hpos : ∀ x, 0 < p x) :
    HasPositiveGibbsFactorization G p ↔ IsLocalMarkov G (configCondIndep hp) :=
  (hammersleyClifford_positive_cliqueFactorization G hp hpos).out 4 2

/-- Equivalence between normalized positive Gibbs factorization and the global Markov property
for strictly positive discrete distributions. -/
theorem hasPositiveGibbsFactorization_iff_isGlobalMarkov (G : SimpleGraph V)
    {p : (∀ v, α v) → ℝ} (hp : IsProbDist p) (hpos : ∀ x, 0 < p x) :
    HasPositiveGibbsFactorization G p ↔ IsGlobalMarkov G (configCondIndep hp) :=
  (hammersleyClifford_positive_cliqueFactorization G hp hpos).out 4 3

end HammersleyCliffordEquivalence

/-- Pairwise, local, and global undirected Markov properties coincide for strictly positive
discrete probability distributions. -/
theorem isPairwiseMarkov_iff_isLocalMarkov_iff_isGlobalMarkov_of_pos {V : Type*} [Finite V]
    {α : V → Type*} [∀ v, Finite (α v)] [Fintype (∀ v, α v)] (G : SimpleGraph V)
    {p : (∀ v, α v) → ℝ} (hp : IsProbDist p) (hpos : ∀ x, 0 < p x) :
    (IsPairwiseMarkov G (configCondIndep hp) ↔ IsLocalMarkov G (configCondIndep hp)) ∧
    (IsLocalMarkov G (configCondIndep hp) ↔ IsGlobalMarkov G (configCondIndep hp)) := by
  let _ : Fintype V := Fintype.ofFinite V
  exact ⟨(hammersleyClifford_positive_cliqueFactorization G hp hpos).out 1 2,
    (hammersleyClifford_positive_cliqueFactorization G hp hpos).out 2 3⟩

/-! ### 4. Pairwise Gibbs Models, Trees, Ising Models, and Potts Models -/

section PairwiseAndTreeModels

variable {V : Type*} {α : V → Type*}

/-- Unnormalized weight of a pairwise Markov random field on `G` with vertex potentials `φV` and
edge potentials `φE`. -/
@[expose] noncomputable def pairwiseGibbsWeight [Fintype V] (G : SimpleGraph V)
    (φV : ∀ v, α v → ℝ) (φE : ∀ u v, α u → α v → ℝ) (x : ∀ v, α v) : ℝ := by
  classical
  exact (∏ v : V, φV v (x v)) *
    ∏ u : V, ∏ v : V, if G.Adj u v then φE u v (x u) (x v) else 1

/-- Unapplied definitional equality for `pairwiseGibbsWeight`. -/
lemma pairwiseGibbsWeight_def [Fintype V] (G : SimpleGraph V)
    (φV : ∀ v, α v → ℝ) (φE : ∀ u v, α u → α v → ℝ) :
    pairwiseGibbsWeight G φV φE = fun x ↦ by
      classical
      exact (∏ v : V, φV v (x v)) *
        ∏ u : V, ∏ v : V, if G.Adj u v then φE u v (x u) (x v) else 1 := rfl

/-- Evaluation formula for `pairwiseGibbsWeight`. -/
@[simp, grind =] lemma pairwiseGibbsWeight_apply [Fintype V] (G : SimpleGraph V)
    (φV : ∀ v, α v → ℝ) (φE : ∀ u v, α u → α v → ℝ) (x : ∀ v, α v) :
    pairwiseGibbsWeight G φV φE x = by
      classical
      exact (∏ v : V, φV v (x v)) *
        ∏ u : V, ∏ v : V, if G.Adj u v then φE u v (x u) (x v) else 1 := rfl

/-- `pairwiseGibbsWeight` is strictly positive whenever `φV` and `φE` are strictly positive. -/
lemma pairwiseGibbsWeight_pos [Fintype V] {G : SimpleGraph V}
    {φV : ∀ v, α v → ℝ} {φE : ∀ u v, α u → α v → ℝ}
    (hV : ∀ v a, 0 < φV v a) (hE : ∀ u v a b, 0 < φE u v a b) (x : ∀ v, α v) :
    0 < pairwiseGibbsWeight G φV φE x := by
  classical
  rw [pairwiseGibbsWeight_apply]
  refine mul_pos (Finset.prod_pos fun v _ ↦ hV v (x v))
    (Finset.prod_pos fun u _ ↦ Finset.prod_pos fun v _ ↦ ?_)
  split_ifs
  · exact hE u v (x u) (x v)
  · exact zero_lt_one

/-- Normalized pairwise Gibbs distribution on `G` with vertex potentials `φV` and edge `φE`. -/
@[expose] noncomputable def pairwiseGibbsDist [Fintype V] [Fintype (∀ v, α v)] (G : SimpleGraph V)
    (φV : ∀ v, α v → ℝ) (φE : ∀ u v, α u → α v → ℝ) (x : ∀ v, α v) : ℝ :=
  (∑ y : ∀ v, α v, pairwiseGibbsWeight G φV φE y)⁻¹ * pairwiseGibbsWeight G φV φE x

/-- Unapplied definitional equality for `pairwiseGibbsDist`. -/
lemma pairwiseGibbsDist_def [Fintype V] [Fintype (∀ v, α v)] (G : SimpleGraph V)
    (φV : ∀ v, α v → ℝ) (φE : ∀ u v, α u → α v → ℝ) :
    pairwiseGibbsDist G φV φE = fun x ↦
      (∑ y : ∀ v, α v, pairwiseGibbsWeight G φV φE y)⁻¹ * pairwiseGibbsWeight G φV φE x := rfl

/-- Evaluation formula for `pairwiseGibbsDist`. -/
@[simp, grind =] lemma pairwiseGibbsDist_apply [Fintype V] [Fintype (∀ v, α v)]
    (G : SimpleGraph V) (φV : ∀ v, α v → ℝ) (φE : ∀ u v, α u → α v → ℝ) (x : ∀ v, α v) :
    pairwiseGibbsDist G φV φE x =
      (∑ y : ∀ v, α v, pairwiseGibbsWeight G φV φE y)⁻¹ * pairwiseGibbsWeight G φV φE x := rfl

/-- Every positive pairwise Gibbs distribution is strictly positive at every configuration. -/
lemma pairwiseGibbsDist_pos [Fintype V] [Fintype (∀ v, α v)] {G : SimpleGraph V}
    {φV : ∀ v, α v → ℝ} {φE : ∀ u v, α u → α v → ℝ}
    (hV : ∀ v a, 0 < φV v a) (hE : ∀ u v a b, 0 < φE u v a b) (x : ∀ v, α v) :
    0 < pairwiseGibbsDist G φV φE x := by
  have : Nonempty (∀ v, α v) := ⟨x⟩
  rw [pairwiseGibbsDist_apply]
  exact mul_pos
    (inv_pos.mpr (Finset.sum_pos (fun y _ ↦ pairwiseGibbsWeight_pos hV hE y) Finset.univ_nonempty))
    (pairwiseGibbsWeight_pos hV hE x)

/-- Every positive pairwise Gibbs distribution on a nonempty configuration space is a valid
probability distribution. -/
theorem isProbDist_pairwiseGibbsDist [Fintype V] [Fintype (∀ v, α v)] [Nonempty (∀ v, α v)]
    {G : SimpleGraph V} {φV : ∀ v, α v → ℝ} {φE : ∀ u v, α u → α v → ℝ}
    (hV : ∀ v a, 0 < φV v a) (hE : ∀ u v a b, 0 < φE u v a b) :
    IsProbDist (pairwiseGibbsDist G φV φE) := by
  refine isProbDist_iff.mpr ⟨fun x ↦ (pairwiseGibbsDist_pos hV hE x).le, ?_⟩
  simp only [pairwiseGibbsDist_apply, ← Finset.mul_sum]
  exact inv_mul_cancel₀
    (Finset.sum_pos (fun y _ ↦ pairwiseGibbsWeight_pos hV hE y) Finset.univ_nonempty).ne'

/-- Every positive pairwise Gibbs distribution admits a normalized positive Gibbs clique
factorization over `G`. -/
theorem hasPositiveGibbsFactorization_pairwiseGibbsDist [Fintype V] [Fintype (∀ v, α v)]
    [Nonempty (∀ v, α v)] {G : SimpleGraph V}
    {φV : ∀ v, α v → ℝ} {φE : ∀ u v, α u → α v → ℝ}
    (hV : ∀ v a, 0 < φV v a) (hE : ∀ u v a b, 0 < φE u v a b) :
    HasPositiveGibbsFactorization G (pairwiseGibbsDist G φV φE) := by
  classical
  have hZ : 0 < ∑ y : ∀ v, α v, pairwiseGibbsWeight G φV φE y :=
    Finset.sum_pos (fun y _ ↦ pairwiseGibbsWeight_pos hV hE y) Finset.univ_nonempty
  refine HasPositiveGibbsFactorization.of_prod_cliques (ι := V ⊕ (V × V))
    (isProbDist_pairwiseGibbsDist hV hE) (∑ y : ∀ v, α v, pairwiseGibbsWeight G φV φE y)⁻¹
    (inv_pos.mpr hZ)
    (fun s ↦ match s with
      | Sum.inl v => {v}
      | Sum.inr p => if G.Adj p.1 p.2 then {p.1, p.2} else ∅)
    (fun s x ↦ match s with
      | Sum.inl v => φV v (x v)
      | Sum.inr p => if G.Adj p.1 p.2 then φE p.1 p.2 (x p.1) (x p.2) else 1)
    ?_ ?_ ?_ ?_
  · rintro (v | ⟨u, v⟩) x
    · exact hV v (x v)
    · dsimp only; split_ifs; exacts [hE u v (x u) (x v), zero_lt_one]
  · rintro (v | ⟨u, v⟩) x y hxy
    · exact congrArg (φV v) (hxy v (by simp))
    · dsimp only; split_ifs with hadj
      · rw [hxy u (by simp [hadj]), hxy v (by simp [hadj])]
      · rfl
  · rintro (v | ⟨u, v⟩)
    · simp
    · dsimp only; split_ifs with hadj
      · exact (pair_mem_cliqueSet_iff hadj.ne).mpr hadj |> mem_cliqueSet.mp
      · simp
  · intro x
    rw [pairwiseGibbsDist_apply, pairwiseGibbsWeight_apply, Fintype.prod_sum_type,
      Fintype.prod_prod_type]

/-- Every positive pairwise Gibbs distribution satisfies the global Markov property over `G`. -/
theorem isGlobalMarkov_pairwiseGibbsDist [Fintype V] [∀ v, Finite (α v)] [Fintype (∀ v, α v)]
    [Nonempty (∀ v, α v)] {G : SimpleGraph V}
    {φV : ∀ v, α v → ℝ} {φE : ∀ u v, α u → α v → ℝ}
    (hV : ∀ v a, 0 < φV v a) (hE : ∀ u v a b, 0 < φE u v a b) :
    IsGlobalMarkov G (configCondIndep (isProbDist_pairwiseGibbsDist (G := G) hV hE)) :=
  (hasPositiveGibbsFactorization_iff_isGlobalMarkov G
    (isProbDist_pairwiseGibbsDist (G := G) hV hE) (pairwiseGibbsDist_pos hV hE)).mp
    (hasPositiveGibbsFactorization_pairwiseGibbsDist hV hE)

/-- Every positive pairwise Gibbs distribution satisfies the local Markov property over `G`. -/
theorem isLocalMarkov_pairwiseGibbsDist [Fintype V] [∀ v, Finite (α v)] [Fintype (∀ v, α v)]
    [Nonempty (∀ v, α v)] {G : SimpleGraph V}
    {φV : ∀ v, α v → ℝ} {φE : ∀ u v, α u → α v → ℝ}
    (hV : ∀ v a, 0 < φV v a) (hE : ∀ u v a b, 0 < φE u v a b) :
    IsLocalMarkov G (configCondIndep (isProbDist_pairwiseGibbsDist (G := G) hV hE)) :=
  (isGlobalMarkov_pairwiseGibbsDist hV hE).isLocalMarkov

/-- Every positive pairwise Gibbs distribution satisfies the pairwise Markov property over `G`. -/
theorem isPairwiseMarkov_pairwiseGibbsDist [Fintype V] [∀ v, Finite (α v)] [Fintype (∀ v, α v)]
    [Nonempty (∀ v, α v)] {G : SimpleGraph V}
    {φV : ∀ v, α v → ℝ} {φE : ∀ u v, α u → α v → ℝ}
    (hV : ∀ v a, 0 < φV v a) (hE : ∀ u v a b, 0 < φE u v a b) :
    IsPairwiseMarkov G (configCondIndep (isProbDist_pairwiseGibbsDist (G := G) hV hE)) :=
  (hasPositiveGibbsFactorization_iff_isPairwiseMarkov G
    (isProbDist_pairwiseGibbsDist (G := G) hV hE) (pairwiseGibbsDist_pos hV hE)).mp
    (hasPositiveGibbsFactorization_pairwiseGibbsDist hV hE)

/-- In an acyclic simple graph `G`, every finite clique has cardinality at most `2`. -/
theorem clique_card_le_two_of_isAcyclic {G : SimpleGraph V} (hA : G.IsAcyclic)
    {C : Finset V} (hC : G.IsClique (C : Set V)) : C.card ≤ 2 := by
  classical
  by_contra hlt
  have _hgt : 2 < C.card := Nat.lt_of_not_ge hlt
  obtain ⟨a, haC⟩ := Finset.card_pos.mp (by omega : 0 < C.card)
  have hcard1 : 0 < (C.erase a).card := by
    have := Finset.card_erase_add_one haC; omega
  obtain ⟨b, hb1⟩ := Finset.card_pos.mp hcard1
  have hab : a ≠ b := (Finset.mem_erase.mp hb1).1.symm
  have hbC : b ∈ C := (Finset.mem_erase.mp hb1).2
  have hcard2 : 0 < ((C.erase a).erase b).card := by
    have h1 := Finset.card_erase_add_one haC
    have h2 := Finset.card_erase_add_one hb1
    omega
  obtain ⟨c, hc2⟩ := Finset.card_pos.mp hcard2
  have hbc : b ≠ c := (Finset.mem_erase.mp hc2).1.symm
  have hc1 : c ∈ C.erase a := (Finset.mem_erase.mp hc2).2
  have hac : a ≠ c := (Finset.mem_erase.mp hc1).1.symm
  have hcC : c ∈ C := (Finset.mem_erase.mp hc1).2
  have hadj_ab : G.Adj a b := hC (Finset.mem_coe.mpr haC) (Finset.mem_coe.mpr hbC) hab
  have hadj_bc : G.Adj b c := hC (Finset.mem_coe.mpr hbC) (Finset.mem_coe.mpr hcC) hbc
  have hadj_ca : G.Adj c a := hC (Finset.mem_coe.mpr hcC) (Finset.mem_coe.mpr haC) hac.symm
  let p : G.Walk a a := .cons hadj_ab (.cons hadj_bc (.cons hadj_ca .nil))
  have hp_cycle : p.IsCycle := by
    rw [SimpleGraph.Walk.isCycle_def, SimpleGraph.Walk.isTrail_def]
    refine ⟨?_, by simp [p], ?_⟩
    · simp [p, hab, hbc, hac, hab.symm, hac.symm]
    · simp [p, hab.symm, hbc, hac.symm]
  exact hA p hp_cycle

/-- In any tree `G.IsTree`, every finite clique has cardinality at most `2`. -/
theorem clique_card_le_two_of_isTree {G : SimpleGraph V} (hT : G.IsTree)
    {C : Finset V} (hC : G.IsClique (C : Set V)) : C.card ≤ 2 :=
  clique_card_le_two_of_isAcyclic hT.isAcyclic hC

private lemma prod_cliqueSet_eq_const_mul_pairwiseWeight_of_card_le_two [Fintype V]
    {G : SimpleGraph V} (hle2 : ∀ C : Finset V, G.IsClique (C : Set V) → C.card ≤ 2)
    {ψ : Finset V → (∀ v, α v) → ℝ} (hpos : ∀ C x, 0 < ψ C x)
    (hdep : ∀ C, DependsOn (ψ C) (C : Set V)) (x₀ : ∀ v, α v) :
    ∃ (φV : ∀ v, α v → ℝ) (φE : ∀ u v, α u → α v → ℝ),
      (∀ v a, 0 < φV v a) ∧ (∀ u v a b, 0 < φE u v a b) ∧
      ∀ x, (∏ C ∈ cliqueSet G, ψ C x) = ψ ∅ x₀ * pairwiseGibbsWeight G φV φE x := by
  classical
  let φV : ∀ v, α v → ℝ := fun v a ↦ ψ {v} (Function.update x₀ v a)
  let φE : ∀ u v, α u → α v → ℝ := fun u v a b ↦
    if u = v then 1 else Real.sqrt (ψ {u, v} (Function.update (Function.update x₀ u a) v b))
  have hV_pos : ∀ v a, 0 < φV v a := fun v a ↦ hpos {v} _
  have hE_pos : ∀ u v a b, 0 < φE u v a b := fun u v a b ↦ by
    dsimp only [φE]; split_ifs
    · exact zero_lt_one
    · exact Real.sqrt_pos.mpr (hpos {u, v} _)
  refine ⟨φV, φE, hV_pos, hE_pos, fun x ↦ ?_⟩
  have hC0 : (cliqueSet G).filter (fun C ↦ C.card = 0) = {∅} := by
    ext C
    simp only [Finset.mem_filter, mem_cliqueSet, Finset.card_eq_zero, Finset.mem_singleton]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ by simp, h⟩⟩
  have hC1 : (cliqueSet G).filter (fun C ↦ C.card = 1) =
      (Finset.univ : Finset V).image (fun v ↦ ({v} : Finset V)) := by
    ext C
    simp only [Finset.mem_filter, mem_cliqueSet, Finset.card_eq_one, Finset.mem_image,
      Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, v, hv⟩ ↦ ⟨v, hv.symm⟩, fun ⟨v, hv⟩ ↦ ⟨hv ▸ by simp, v, hv.symm⟩⟩
  have hpart : (∏ C ∈ cliqueSet G, ψ C x) =
      (∏ C ∈ (cliqueSet G).filter (fun C ↦ C.card = 0), ψ C x) *
      (∏ C ∈ (cliqueSet G).filter (fun C ↦ C.card = 1), ψ C x) *
      (∏ C ∈ (cliqueSet G).filter (fun C ↦ C.card = 2), ψ C x) := by
    have hsplit1 := (Finset.prod_filter_mul_prod_filter_not (cliqueSet G)
      (fun C : Finset V ↦ C.card = 0) (fun C ↦ ψ C x)).symm
    have hsplit2 := (Finset.prod_filter_mul_prod_filter_not
      ((cliqueSet G).filter (fun C : Finset V ↦ ¬ C.card = 0))
      (fun C : Finset V ↦ C.card = 1) (fun C ↦ ψ C x)).symm
    have hf1 : ((cliqueSet G).filter (fun C : Finset V ↦ ¬ C.card = 0)).filter
        (fun C : Finset V ↦ C.card = 1) = (cliqueSet G).filter (fun C ↦ C.card = 1) := by
      ext C; simp only [Finset.mem_filter]
      exact ⟨fun ⟨⟨hC, _⟩, h1⟩ ↦ ⟨hC, h1⟩, fun ⟨hC, h1⟩ ↦ ⟨⟨hC, by omega⟩, h1⟩⟩
    have hf2 : ((cliqueSet G).filter (fun C : Finset V ↦ ¬ C.card = 0)).filter
        (fun C : Finset V ↦ ¬ C.card = 1) = (cliqueSet G).filter (fun C ↦ C.card = 2) := by
      ext C; simp only [Finset.mem_filter, mem_cliqueSet]
      refine ⟨fun ⟨⟨hC, h0⟩, h1⟩ ↦ ⟨hC, ?_⟩, fun ⟨hC, _⟩ ↦ ⟨⟨hC, by omega⟩, by omega⟩⟩
      have := hle2 C hC; omega
    rw [hsplit1, hsplit2, hf1, hf2, mul_assoc]
  have h0_eq : (∏ C ∈ (cliqueSet G).filter (fun C ↦ C.card = 0), ψ C x) = ψ ∅ x₀ := by
    rw [hC0, Finset.prod_singleton]; exact hdep ∅ (by simp)
  have h1_eq : (∏ C ∈ (cliqueSet G).filter (fun C ↦ C.card = 1), ψ C x) =
      ∏ v : V, φV v (x v) := by
    rw [hC1, Finset.prod_image (fun a _ b _ h ↦ Finset.singleton_injective h)]
    refine Finset.prod_congr rfl fun v _ ↦ hdep {v} fun w hw ↦ ?_
    have hweq : w = v := by simpa using hw
    subst hweq; simp
  have h2_eq : (∏ C ∈ (cliqueSet G).filter (fun C ↦ C.card = 2), ψ C x) =
      ∏ u : V, ∏ v : V, if G.Adj u v then φE u v (x u) (x v) else 1 := by
    rw [← Fintype.prod_prod_type']
    have hfilt : (∏ p : V × V, if G.Adj p.1 p.2 then φE p.1 p.2 (x p.1) (x p.2) else 1) =
        ∏ p ∈ (Finset.univ : Finset (V × V)).filter (fun p ↦ G.Adj p.1 p.2),
          φE p.1 p.2 (x p.1) (x p.2) := by
      rw [Finset.prod_filter]
    rw [hfilt]
    have hmaps : ∀ p ∈ (Finset.univ : Finset (V × V)).filter (fun p ↦ G.Adj p.1 p.2),
        ({p.1, p.2} : Finset V) ∈ (cliqueSet G).filter (fun C ↦ C.card = 2) := by
      intro ⟨u, v⟩ hp
      have hadj : G.Adj u v := (Finset.mem_filter.mp hp).2
      exact Finset.mem_filter.mpr
        ⟨(pair_mem_cliqueSet_iff hadj.ne).mpr hadj, Finset.card_pair hadj.ne⟩
    rw [← Finset.prod_fiberwise_of_maps_to hmaps]
    refine Finset.prod_congr rfl fun C hC ↦ ?_
    obtain ⟨hCcl, hC2⟩ := Finset.mem_filter.mp hC
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hC2
    have hadj : G.Adj u v := (pair_mem_cliqueSet_iff huv).mp hCcl
    have hfib : ((Finset.univ : Finset (V × V)).filter (fun p ↦ G.Adj p.1 p.2)).filter
        (fun p ↦ ({p.1, p.2} : Finset V) = {u, v}) = {(u, v), (v, u)} := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq]
      refine ⟨fun ⟨hab, hpair⟩ ↦ ?_, ?_⟩
      · have ha : a = u ∨ a = v := by
          have : a ∈ ({u, v} : Finset V) := hpair ▸ Finset.mem_insert_self a {b}
          simpa using this
        have hb : b = u ∨ b = v := by
          have : b ∈ ({u, v} : Finset V) :=
            hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
          simpa using this
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact (hab.ne rfl).elim
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
        · exact (hab.ne rfl).elim
      · rintro (⟨ha, hb⟩ | ⟨ha, hb⟩)
        · rw [ha, hb]; exact ⟨hadj, rfl⟩
        · rw [ha, hb]; exact ⟨hadj.symm, Finset.pair_comm v u⟩
    have hne_pair : (u, v) ≠ (v, u) := fun h ↦ huv (congrArg Prod.fst h)
    rw [hfib, Finset.prod_pair hne_pair]
    have hval1 : φE u v (x u) (x v) = Real.sqrt (ψ {u, v} x) := by
      dsimp only [φE]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h huv]
      congr 1
      refine hdep {u, v} fun w hw ↦ ?_
      rcases by simpa using hw with rfl | rfl
      · simp [huv]
      · simp
    have hval2 : φE v u (x v) (x u) = Real.sqrt (ψ {u, v} x) := by
      dsimp only [φE]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h huv.symm, Finset.pair_comm v u]
      congr 1
      refine hdep {u, v} fun w hw ↦ ?_
      rcases by simpa using hw with rfl | rfl
      · simp
      · simp [huv.symm]
    rw [hval1, hval2, Real.mul_self_sqrt (hpos {u, v} x).le]
  rw [hpart, h0_eq, h1_eq, h2_eq, pairwiseGibbsWeight_apply, mul_assoc]

/-- **Pairwise factorization characterization on acyclic graphs**: on any finite acyclic graph `G`,
a probability distribution `p` admits a normalized positive Gibbs factorization over `G` if and
only if it is a positive pairwise Gibbs distribution over `G`. -/
theorem hasPositiveGibbsFactorization_iff_pairwise_of_isAcyclic [Fintype V] [Fintype (∀ v, α v)]
    {G : SimpleGraph V} (hA : G.IsAcyclic) {p : (∀ v, α v) → ℝ} (hp : IsProbDist p) :
    HasPositiveGibbsFactorization G p ↔
      ∃ (φV : ∀ v, α v → ℝ) (φE : ∀ u v, α u → α v → ℝ),
        (∀ v a, 0 < φV v a) ∧ (∀ u v a b, 0 < φE u v a b) ∧
        p = pairwiseGibbsDist G φV φE := by
  classical
  have : Nonempty (∀ v, α v) := hp.nonempty
  refine ⟨?_, ?_⟩
  · rintro ⟨ψ, hpos, hdep, rfl⟩
    let x₀ : ∀ v, α v := hp.nonempty.some
    obtain ⟨φV, φE, hV, hE, hprod⟩ := prod_cliqueSet_eq_const_mul_pairwiseWeight_of_card_le_two
      (fun C hC ↦ clique_card_le_two_of_isAcyclic hA hC) hpos hdep x₀
    refine ⟨φV, φE, hV, hE, ?_⟩
    funext x
    rw [gibbsCliqueDist_apply, gibbsPartitionFn_def, pairwiseGibbsDist_apply]
    simp_rw [hprod]
    rw [← Finset.mul_sum, mul_inv, mul_right_comm ((ψ ∅ x₀)⁻¹),
      inv_mul_cancel_left₀ (hpos ∅ x₀).ne', mul_comm]
  · rintro ⟨φV, φE, hV, hE, rfl⟩
    exact hasPositiveGibbsFactorization_pairwiseGibbsDist hV hE

/-- **Pairwise factorization characterization on trees**: on any finite tree `G.IsTree`, a
probability distribution `p` admits a normalized positive Gibbs factorization over `G` if and only
if it is a positive pairwise Gibbs distribution over `G`. -/
theorem hasPositiveGibbsFactorization_iff_pairwise_of_isTree [Fintype V] [Fintype (∀ v, α v)]
    {G : SimpleGraph V} (hT : G.IsTree) {p : (∀ v, α v) → ℝ} (hp : IsProbDist p) :
    HasPositiveGibbsFactorization G p ↔
      ∃ (φV : ∀ v, α v → ℝ) (φE : ∀ u v, α u → α v → ℝ),
        (∀ v a, 0 < φV v a) ∧ (∀ u v a b, 0 < φE u v a b) ∧
        p = pairwiseGibbsDist G φV φE :=
  hasPositiveGibbsFactorization_iff_pairwise_of_isAcyclic hT.isAcyclic hp

/-- On any finite tree `G.IsTree`, a strictly positive discrete probability distribution satisfies
the global Markov property over `G` if and only if it is a positive pairwise Gibbs distribution
over `G`. -/
theorem isGlobalMarkov_iff_pairwise_of_isTree [Fintype V] [∀ v, Finite (α v)] [Fintype (∀ v, α v)]
    {G : SimpleGraph V} (hT : G.IsTree) {p : (∀ v, α v) → ℝ} (hp : IsProbDist p)
    (hpos : ∀ x, 0 < p x) :
    IsGlobalMarkov G (configCondIndep hp) ↔
      ∃ (φV : ∀ v, α v → ℝ) (φE : ∀ u v, α u → α v → ℝ),
        (∀ v a, 0 < φV v a) ∧ (∀ u v a b, 0 < φE u v a b) ∧
        p = pairwiseGibbsDist G φV φE :=
  (hasPositiveGibbsFactorization_iff_isGlobalMarkov G hp hpos).symm.trans
    (hasPositiveGibbsFactorization_iff_pairwise_of_isTree hT hp)

end PairwiseAndTreeModels

section IsingModel

variable {V : Type*}

/-- Binary spin encoding `true ↦ 1`, `false ↦ -1`. -/
@[expose] def isingSpin (b : Bool) : ℝ := if b then 1 else -1

/-- Unapplied definitional equality for `isingSpin`. -/
lemma isingSpin_def : isingSpin = fun b ↦ if b then (1 : ℝ) else -1 := rfl

/-- Evaluation of `isingSpin` at `true`. -/
@[simp, grind =] lemma isingSpin_true : isingSpin true = 1 := rfl

/-- Evaluation of `isingSpin` at `false`. -/
@[simp, grind =] lemma isingSpin_false : isingSpin false = -1 := rfl

/-- The square of any Ising spin equals `1`. -/
@[simp] lemma isingSpin_sq (b : Bool) : isingSpin b ^ 2 = 1 := by cases b <;> norm_num

/-- Ising Hamiltonian / negative energy on a finite graph `G` with edge couplings `J` and vertex
external fields `h`. -/
@[expose] noncomputable def isingEnergy [Fintype V] (G : SimpleGraph V) (J : V → V → ℝ)
    (h : V → ℝ) (x : V → Bool) : ℝ := by
  classical
  exact (∑ v : V, h v * isingSpin (x v)) +
    (1 / 2 : ℝ) * ∑ u : V, ∑ v : V,
      if G.Adj u v then J u v * isingSpin (x u) * isingSpin (x v) else 0

/-- Unapplied definitional equality for `isingEnergy`. -/
lemma isingEnergy_def [Fintype V] (G : SimpleGraph V) (J : V → V → ℝ) (h : V → ℝ) :
    isingEnergy G J h = fun x ↦ by
      classical
      exact (∑ v : V, h v * isingSpin (x v)) +
        (1 / 2 : ℝ) * ∑ u : V, ∑ v : V,
          if G.Adj u v then J u v * isingSpin (x u) * isingSpin (x v) else 0 :=
  rfl

/-- Evaluation formula for `isingEnergy`. -/
@[simp, grind =] lemma isingEnergy_apply [Fintype V] (G : SimpleGraph V) (J : V → V → ℝ)
    (h : V → ℝ) (x : V → Bool) :
    isingEnergy G J h x = by
      classical
      exact (∑ v : V, h v * isingSpin (x v)) +
        (1 / 2 : ℝ) * ∑ u : V, ∑ v : V,
          if G.Adj u v then J u v * isingSpin (x u) * isingSpin (x v) else 0 := rfl

/-- The normalized Ising Gibbs distribution at inverse temperature `β` on a finite graph `G`. -/
@[expose] noncomputable def isingDist [Fintype V] [DecidableEq V] (G : SimpleGraph V) (β : ℝ)
    (J : V → V → ℝ) (h : V → ℝ) (x : V → Bool) : ℝ :=
  (∑ y : V → Bool, Real.exp (β * isingEnergy G J h y))⁻¹ * Real.exp (β * isingEnergy G J h x)

/-- Unapplied definitional equality for `isingDist`. -/
lemma isingDist_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) (β : ℝ)
    (J : V → V → ℝ) (h : V → ℝ) :
    isingDist G β J h = fun x ↦
      (∑ y : V → Bool, Real.exp (β * isingEnergy G J h y))⁻¹ *
        Real.exp (β * isingEnergy G J h x) := rfl

/-- Evaluation formula for `isingDist`. -/
@[simp, grind =] lemma isingDist_apply [Fintype V] [DecidableEq V] (G : SimpleGraph V) (β : ℝ)
    (J : V → V → ℝ) (h : V → ℝ) (x : V → Bool) :
    isingDist G β J h x =
      (∑ y : V → Bool, Real.exp (β * isingEnergy G J h y))⁻¹ *
        Real.exp (β * isingEnergy G J h x) := rfl

private lemma exp_mul_isingEnergy_eq_pairwiseGibbsWeight [Fintype V] (G : SimpleGraph V) (β : ℝ)
    (J : V → V → ℝ) (h : V → ℝ) (x : V → Bool) :
    Real.exp (β * isingEnergy G J h x) =
      pairwiseGibbsWeight G (fun v b ↦ Real.exp (β * h v * isingSpin b))
        (fun u v a b ↦ Real.exp ((β / 2) * J u v * isingSpin a * isingSpin b)) x := by
  classical
  rw [isingEnergy_apply, pairwiseGibbsWeight_apply, mul_add, Real.exp_add, Finset.mul_sum,
    Real.exp_sum]
  congr 1
  · refine Finset.prod_congr rfl fun v _ ↦ by ring_nf
  · rw [← mul_assoc, Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_congr rfl fun u _ ↦ ?_
    rw [Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    split_ifs
    · congr 1; ring
    · simp

/-- `isingDist` is an instance of `pairwiseGibbsDist` with exponential vertex and edge factors. -/
theorem isingDist_eq_pairwiseGibbsDist [Fintype V] [DecidableEq V] (G : SimpleGraph V) (β : ℝ)
    (J : V → V → ℝ) (h : V → ℝ) :
    isingDist G β J h =
      pairwiseGibbsDist G (fun v b ↦ Real.exp (β * h v * isingSpin b))
        (fun u v a b ↦ Real.exp ((β / 2) * J u v * isingSpin a * isingSpin b)) := by
  funext x
  rw [isingDist_apply, pairwiseGibbsDist_apply]
  simp_rw [exp_mul_isingEnergy_eq_pairwiseGibbsWeight]

/-- The Ising distribution is strictly positive at every spin configuration. -/
lemma isingDist_pos [Fintype V] [DecidableEq V] (G : SimpleGraph V) (β : ℝ) (J : V → V → ℝ)
    (h : V → ℝ) (x : V → Bool) : 0 < isingDist G β J h x := by
  rw [isingDist_eq_pairwiseGibbsDist]
  exact pairwiseGibbsDist_pos (fun _ _ ↦ Real.exp_pos _) (fun _ _ _ _ ↦ Real.exp_pos _) x

/-- The Ising distribution is a valid discrete probability distribution on `V → Bool`. -/
theorem isProbDist_isingDist [Fintype V] [DecidableEq V] (G : SimpleGraph V) (β : ℝ)
    (J : V → V → ℝ) (h : V → ℝ) : IsProbDist (isingDist G β J h) := by
  rw [isingDist_eq_pairwiseGibbsDist]
  exact isProbDist_pairwiseGibbsDist (fun _ _ ↦ Real.exp_pos _) (fun _ _ _ _ ↦ Real.exp_pos _)

/-- The Ising distribution admits a normalized positive Gibbs factorization over `G`. -/
theorem hasPositiveGibbsFactorization_isingDist [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (β : ℝ) (J : V → V → ℝ) (h : V → ℝ) :
    HasPositiveGibbsFactorization G (isingDist G β J h) := by
  rw [isingDist_eq_pairwiseGibbsDist]
  exact hasPositiveGibbsFactorization_pairwiseGibbsDist
    (fun _ _ ↦ Real.exp_pos _) (fun _ _ _ _ ↦ Real.exp_pos _)

/-- The Ising distribution satisfies the global Markov property over `G`. -/
theorem isGlobalMarkov_isingDist [Fintype V] [DecidableEq V] (G : SimpleGraph V) (β : ℝ)
    (J : V → V → ℝ) (h : V → ℝ) :
    IsGlobalMarkov G (configCondIndep (p := isingDist G β J h) (isProbDist_isingDist G β J h)) :=
  (hasPositiveGibbsFactorization_iff_isGlobalMarkov G (isProbDist_isingDist G β J h)
    (isingDist_pos G β J h)).mp (hasPositiveGibbsFactorization_isingDist G β J h)

/-- The Ising distribution satisfies the local Markov property over `G`. -/
theorem isLocalMarkov_isingDist [Fintype V] [DecidableEq V] (G : SimpleGraph V) (β : ℝ)
    (J : V → V → ℝ) (h : V → ℝ) :
    IsLocalMarkov G (configCondIndep (p := isingDist G β J h) (isProbDist_isingDist G β J h)) :=
  (isGlobalMarkov_isingDist G β J h).isLocalMarkov

/-- The Ising distribution satisfies the pairwise Markov property over `G`. -/
theorem isPairwiseMarkov_isingDist [Fintype V] [DecidableEq V] (G : SimpleGraph V) (β : ℝ)
    (J : V → V → ℝ) (h : V → ℝ) :
    IsPairwiseMarkov G (configCondIndep (p := isingDist G β J h) (isProbDist_isingDist G β J h)) :=
  (hasPositiveGibbsFactorization_iff_isPairwiseMarkov G (isProbDist_isingDist G β J h)
    (isingDist_pos G β J h)).mp (hasPositiveGibbsFactorization_isingDist G β J h)

end IsingModel

section PottsModel

variable {V : Type*} {q : ℕ}

/-- $q$-state Potts Hamiltonian / negative energy on a finite graph `G` with edge couplings `J` and
vertex fields `h`. -/
@[expose] noncomputable def pottsEnergy [Fintype V] (G : SimpleGraph V) (J : V → V → ℝ)
    (h : V → Fin q → ℝ) (x : V → Fin q) : ℝ := by
  classical
  exact (∑ v : V, h v (x v)) +
    (1 / 2 : ℝ) * ∑ u : V, ∑ v : V,
      if G.Adj u v then (if x u = x v then J u v else 0) else 0

/-- Unapplied definitional equality for `pottsEnergy`. -/
lemma pottsEnergy_def [Fintype V] (G : SimpleGraph V) (J : V → V → ℝ) (h : V → Fin q → ℝ) :
    pottsEnergy G J h = fun x ↦ by
      classical
      exact (∑ v : V, h v (x v)) +
        (1 / 2 : ℝ) * ∑ u : V, ∑ v : V,
          if G.Adj u v then (if x u = x v then J u v else 0) else 0 := rfl

/-- Evaluation formula for `pottsEnergy`. -/
@[simp, grind =] lemma pottsEnergy_apply [Fintype V] (G : SimpleGraph V) (J : V → V → ℝ)
    (h : V → Fin q → ℝ) (x : V → Fin q) :
    pottsEnergy G J h x = by
      classical
      exact (∑ v : V, h v (x v)) +
        (1 / 2 : ℝ) * ∑ u : V, ∑ v : V,
          if G.Adj u v then (if x u = x v then J u v else 0) else 0 := rfl

/-- The normalized $q$-state Potts Gibbs distribution at inverse temperature `β` on a finite graph
`G`. -/
@[expose] noncomputable def pottsDist [Fintype V] [DecidableEq V] (G : SimpleGraph V) (β : ℝ)
    (J : V → V → ℝ) (h : V → Fin q → ℝ) (x : V → Fin q) : ℝ :=
  (∑ y : V → Fin q, Real.exp (β * pottsEnergy G J h y))⁻¹ * Real.exp (β * pottsEnergy G J h x)

/-- Unapplied definitional equality for `pottsDist`. -/
lemma pottsDist_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) (β : ℝ)
    (J : V → V → ℝ) (h : V → Fin q → ℝ) :
    pottsDist G β J h = fun x ↦
      (∑ y : V → Fin q, Real.exp (β * pottsEnergy G J h y))⁻¹ *
        Real.exp (β * pottsEnergy G J h x) := rfl

/-- Evaluation formula for `pottsDist`. -/
@[simp, grind =] lemma pottsDist_apply [Fintype V] [DecidableEq V] (G : SimpleGraph V) (β : ℝ)
    (J : V → V → ℝ) (h : V → Fin q → ℝ) (x : V → Fin q) :
    pottsDist G β J h x =
      (∑ y : V → Fin q, Real.exp (β * pottsEnergy G J h y))⁻¹ *
        Real.exp (β * pottsEnergy G J h x) := rfl

private lemma exp_mul_pottsEnergy_eq_pairwiseGibbsWeight [Fintype V] (G : SimpleGraph V) (β : ℝ)
    (J : V → V → ℝ) (h : V → Fin q → ℝ) (x : V → Fin q) :
    Real.exp (β * pottsEnergy G J h x) =
      pairwiseGibbsWeight G (fun v a ↦ Real.exp (β * h v a))
        (fun u v a b ↦ Real.exp ((β / 2) * if a = b then J u v else 0)) x := by
  classical
  rw [pottsEnergy_apply, pairwiseGibbsWeight_apply, mul_add, Real.exp_add, Finset.mul_sum,
    Real.exp_sum]
  congr 1
  rw [← mul_assoc, Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_congr rfl fun u _ ↦ ?_
  rw [Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  split_ifs
  · congr 1; ring
  · simp
  · simp

/-- `pottsDist` is an instance of `pairwiseGibbsDist` with exponential vertex and Kronecker-edge
factors. -/
theorem pottsDist_eq_pairwiseGibbsDist [Fintype V] [DecidableEq V] (G : SimpleGraph V) (β : ℝ)
    (J : V → V → ℝ) (h : V → Fin q → ℝ) :
    pottsDist G β J h =
      pairwiseGibbsDist G (fun v a ↦ Real.exp (β * h v a))
        (fun u v a b ↦ Real.exp ((β / 2) * if a = b then J u v else 0)) := by
  funext x
  rw [pottsDist_apply, pairwiseGibbsDist_apply]
  simp_rw [exp_mul_pottsEnergy_eq_pairwiseGibbsWeight]

/-- The $q$-state Potts distribution is strictly positive at every configuration. -/
lemma pottsDist_pos [Fintype V] [DecidableEq V] (G : SimpleGraph V) (β : ℝ)
    (J : V → V → ℝ) (h : V → Fin q → ℝ) (x : V → Fin q) : 0 < pottsDist G β J h x := by
  rw [pottsDist_eq_pairwiseGibbsDist]
  exact pairwiseGibbsDist_pos (fun _ _ ↦ Real.exp_pos _) (fun _ _ _ _ ↦ Real.exp_pos _) x

/-- The $q$-state Potts distribution is a valid probability distribution on `V → Fin q`. -/
theorem isProbDist_pottsDist [Fintype V] [DecidableEq V] [NeZero q] (G : SimpleGraph V) (β : ℝ)
    (J : V → V → ℝ) (h : V → Fin q → ℝ) : IsProbDist (pottsDist G β J h) := by
  rw [pottsDist_eq_pairwiseGibbsDist]
  exact isProbDist_pairwiseGibbsDist (fun _ _ ↦ Real.exp_pos _) (fun _ _ _ _ ↦ Real.exp_pos _)

/-- The $q$-state Potts distribution admits a normalized positive Gibbs factorization over `G`. -/
theorem hasPositiveGibbsFactorization_pottsDist [Fintype V] [DecidableEq V] [NeZero q]
    (G : SimpleGraph V) (β : ℝ) (J : V → V → ℝ) (h : V → Fin q → ℝ) :
    HasPositiveGibbsFactorization G (pottsDist G β J h) := by
  rw [pottsDist_eq_pairwiseGibbsDist]
  exact hasPositiveGibbsFactorization_pairwiseGibbsDist
    (fun _ _ ↦ Real.exp_pos _) (fun _ _ _ _ ↦ Real.exp_pos _)

/-- The $q$-state Potts distribution satisfies the global Markov property over `G`. -/
theorem isGlobalMarkov_pottsDist [Fintype V] [DecidableEq V] [NeZero q] (G : SimpleGraph V) (β : ℝ)
    (J : V → V → ℝ) (h : V → Fin q → ℝ) :
    IsGlobalMarkov G (configCondIndep (p := pottsDist G β J h) (isProbDist_pottsDist G β J h)) :=
  (hasPositiveGibbsFactorization_iff_isGlobalMarkov G (isProbDist_pottsDist G β J h)
    (pottsDist_pos G β J h)).mp (hasPositiveGibbsFactorization_pottsDist G β J h)

/-- The $q$-state Potts distribution satisfies the local Markov property over `G`. -/
theorem isLocalMarkov_pottsDist [Fintype V] [DecidableEq V] [NeZero q] (G : SimpleGraph V) (β : ℝ)
    (J : V → V → ℝ) (h : V → Fin q → ℝ) :
    IsLocalMarkov G (configCondIndep (p := pottsDist G β J h) (isProbDist_pottsDist G β J h)) :=
  (isGlobalMarkov_pottsDist G β J h).isLocalMarkov

/-- The $q$-state Potts distribution satisfies the pairwise Markov property over `G`. -/
theorem isPairwiseMarkov_pottsDist [Fintype V] [DecidableEq V] [NeZero q] (G : SimpleGraph V)
    (β : ℝ) (J : V → V → ℝ) (h : V → Fin q → ℝ) :
    IsPairwiseMarkov G
      (configCondIndep (p := pottsDist G β J h) (isProbDist_pottsDist G β J h)) :=
  (hasPositiveGibbsFactorization_iff_isPairwiseMarkov G (isProbDist_pottsDist G β J h)
    (pottsDist_pos G β J h)).mp (hasPositiveGibbsFactorization_pottsDist G β J h)

end PottsModel

/-! ### 5. Concrete Non-Vacuity and Positivity-Sharpness Witnesses -/

section ConcreteWitnesses

/-- The 3-vertex path graph `0 - 1 - 2` on `Fin 3`. -/
@[expose] def pathGraphFinThree : SimpleGraph (Fin 3) :=
  SimpleGraph.fromRel fun i j : Fin 3 ↦ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2)

/-- Definitional equality for `pathGraphFinThree`. -/
lemma pathGraphFinThree_def :
    pathGraphFinThree =
      SimpleGraph.fromRel fun i j : Fin 3 ↦ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) := rfl

/-- Explicit adjacency characterization for `pathGraphFinThree`. -/
@[simp, grind =] lemma pathGraphFinThree_adj (i j : Fin 3) :
    pathGraphFinThree.Adj i j ↔
      (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) := by
  rw [pathGraphFinThree_def, SimpleGraph.fromRel_adj]
  fin_cases i <;> fin_cases j <;> decide

/-- `pathGraphFinThree` is nonempty (`≠ ⊥`). -/
lemma pathGraphFinThree_ne_bot : pathGraphFinThree ≠ ⊥ := by
  intro h
  have hadj : pathGraphFinThree.Adj 0 1 := (pathGraphFinThree_adj 0 1).mpr (Or.inl ⟨rfl, rfl⟩)
  rw [h] at hadj; exact hadj

/-- `pathGraphFinThree` is non-complete (`≠ ⊤`). -/
lemma pathGraphFinThree_ne_top : pathGraphFinThree ≠ ⊤ := by
  intro h
  have hadj : pathGraphFinThree.Adj 0 2 := by rw [h]; decide
  have hnot : ¬ pathGraphFinThree.Adj 0 2 := by rw [pathGraphFinThree_adj]; decide
  exact hnot hadj

/-- The 3-vertex path graph `0 - 1 - 2` is a tree. -/
theorem isTree_pathGraphFinThree : pathGraphFinThree.IsTree := by
  have h01 : pathGraphFinThree.Adj 0 1 := (pathGraphFinThree_adj 0 1).mpr (Or.inl ⟨rfl, rfl⟩)
  have h12 : pathGraphFinThree.Adj 1 2 :=
    (pathGraphFinThree_adj 1 2).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  have hconn : pathGraphFinThree.Connected := by
    refine ⟨fun u v ↦ ?_⟩
    have hreach1 : ∀ w : Fin 3, pathGraphFinThree.Reachable w 1 := fun w ↦ by
      fin_cases w
      · exact h01.reachable
      · exact SimpleGraph.Reachable.refl 1
      · exact h12.symm.reachable
    exact (hreach1 u).trans (hreach1 v).symm
  refine ⟨hconn, fun v p hp ↦ ?_⟩
  have hge3 : 3 ≤ p.length := hp.three_le_length
  have hle3 : p.length ≤ 3 := by
    have hlen : p.support.tail.length = p.length := by simp [SimpleGraph.Walk.length_support]
    have hcard : p.support.tail.length ≤ Fintype.card (Fin 3) := hp.support_nodup.length_le_card
    simpa [hlen] using hcard
  have hlen3 : p.length = 3 := le_antisymm hle3 hge3
  match p with
  | .nil => simp at hlen3
  | .cons _ .nil => simp at hlen3
  | .cons _ (.cons _ .nil) => simp at hlen3
  | .cons h1 (.cons h2 (.cons h3 .nil)) =>
      have hnd := hp.support_nodup
      simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons,
        List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
      rw [pathGraphFinThree_adj] at h1 h2 h3
      fin_cases v <;> omega
  | .cons _ (.cons _ (.cons _ (.cons _ q))) =>
      simp only [SimpleGraph.Walk.length_cons] at hlen3; omega

/-- In `pathGraphFinThree`, the middle vertex `{1}` separates `{0}` from `{2}`. -/
lemma separates_pathGraphFinThree_zero_two : pathGraphFinThree.SetSeparates {0} {2} {1} := by
  rw [SimpleGraph.setSeparates_iff]
  rintro a rfl b rfl p
  cases p with
  | @cons _ w _ hadj q =>
      have hw : w = 1 := by
        rw [pathGraphFinThree_adj] at hadj
        fin_cases w <;> simp_all
      exact ⟨w, List.mem_cons_of_mem _ q.start_mem_support, by simp [hw]⟩

/-- Ferromagnetic unit-coupling Ising distribution on `pathGraphFinThree`. -/
@[expose] noncomputable def pathIsingDist : (Fin 3 → Bool) → ℝ :=
  isingDist pathGraphFinThree 1 (fun _ _ ↦ 1) (fun _ ↦ 0)

/-- Definitional equality for `pathIsingDist`. -/
lemma pathIsingDist_def : pathIsingDist = isingDist pathGraphFinThree 1 (fun _ _ ↦ 1) (fun _ ↦ 0) :=
  rfl

/-- Evaluation formula for `pathIsingDist`. -/
@[simp, grind =] lemma pathIsingDist_apply (x : Fin 3 → Bool) :
    pathIsingDist x = isingDist pathGraphFinThree 1 (fun _ _ ↦ 1) (fun _ ↦ 0) x := rfl

/-- `pathIsingDist` is strictly positive everywhere. -/
lemma pathIsingDist_pos (x : Fin 3 → Bool) : 0 < pathIsingDist x :=
  isingDist_pos pathGraphFinThree 1 (fun _ _ ↦ 1) (fun _ ↦ 0) x

/-- `pathIsingDist` is a valid probability distribution on `Fin 3 → Bool`. -/
theorem isProbDist_pathIsingDist : IsProbDist pathIsingDist :=
  isProbDist_isingDist pathGraphFinThree 1 (fun _ _ ↦ 1) (fun _ ↦ 0)

/-- `pathIsingDist` admits a normalized positive Gibbs factorization over `pathGraphFinThree`. -/
theorem hasPositiveGibbsFactorization_pathIsingDist :
    HasPositiveGibbsFactorization pathGraphFinThree pathIsingDist :=
  hasPositiveGibbsFactorization_isingDist pathGraphFinThree 1 (fun _ _ ↦ 1) (fun _ ↦ 0)

/-- `pathIsingDist` satisfies the global Markov property over `pathGraphFinThree`. -/
theorem isGlobalMarkov_pathIsingDist :
    IsGlobalMarkov pathGraphFinThree (configCondIndep isProbDist_pathIsingDist) :=
  isGlobalMarkov_isingDist pathGraphFinThree 1 (fun _ _ ↦ 1) (fun _ ↦ 0)

/-- Under `pathIsingDist`, vertices `0` and `2` are conditionally independent given `1`. -/
theorem configCondIndep_pathIsingDist_zero_two_given_one :
    configCondIndep isProbDist_pathIsingDist {0} {2} {1} :=
  isGlobalMarkov_pathIsingDist (by simp) (by simp) (by simp) separates_pathGraphFinThree_zero_two

private lemma pathIsingEnergy_apply (x : Fin 3 → Bool) :
    isingEnergy pathGraphFinThree (fun _ _ ↦ 1) (fun _ ↦ 0) x =
      isingSpin (x 0) * isingSpin (x 1) + isingSpin (x 1) * isingSpin (x 2) := by
  classical
  rw [isingEnergy_apply]
  simp only [zero_mul, Finset.sum_const_zero, zero_add, one_mul, Fin.sum_univ_three,
    pathGraphFinThree_adj]
  simp only [Fin.reduceEq, and_self, and_false, false_and, or_false, or_self, ite_false,
    ite_true, or_true, add_zero, zero_add]
  ring

private lemma pathIsingWeight_eval (a b c : Bool) :
    Real.exp (1 * isingEnergy pathGraphFinThree (fun _ _ ↦ 1) (fun _ ↦ 0)
      (finThreeBoolEquiv (a, b, c))) =
      Real.exp (isingSpin a * isingSpin b + isingSpin b * isingSpin c) := by
  rw [one_mul, pathIsingEnergy_apply]; rfl

private lemma finThreeBoolEquiv_zero (a b c : Bool) : finThreeBoolEquiv (a, b, c) 0 = a := rfl

private lemma finThreeBoolEquiv_two (a b c : Bool) : finThreeBoolEquiv (a, b, c) 2 = c := rfl

private lemma cylinderMarginal_pathIsingDist_eq (S : Finset (Fin 3)) (x : Fin 3 → Bool) :
    cylinderMarginal pathIsingDist (S : Set (Fin 3)) x =
      ∑ a : Bool, ∑ b : Bool, ∑ c : Bool,
        if ∀ i ∈ S, finThreeBoolEquiv (a, b, c) i = x i then
          pathIsingDist (finThreeBoolEquiv (a, b, c))
        else 0 := by
  rw [cylinderMarginal_def]
  convert (sum_fin_three_bool _).trans ?_
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
    Finset.sum_congr rfl fun c _ ↦ ?_
  classical
  simp only [Finset.mem_coe, ite_mul, one_mul, zero_mul]

/-- Under `pathIsingDist`, vertices `0` and `2` are NOT marginally independent (conditioned on
`∅`), demonstrating nontrivial long-range correlation mediated by vertex `1`. -/
theorem not_configCondIndep_pathIsingDist_zero_two_empty :
    ¬ configCondIndep isProbDist_pathIsingDist {0} {2} ∅ := by
  intro hci
  have hmarg := (configCondIndep_iff_cylinderMarginal_of_disjoint isProbDist_pathIsingDist
    (by simp)).mp hci (fun _ ↦ true)
  set Z : ℝ := ∑ y : Fin 3 → Bool,
    Real.exp (1 * isingEnergy pathGraphFinThree (fun _ _ ↦ 1) (fun _ ↦ 0) y)
  have hZ_def : (∑ y : Fin 3 → Bool,
      Real.exp (1 * isingEnergy pathGraphFinThree (fun _ _ ↦ 1) (fun _ ↦ 0) y)) = Z := rfl
  have hZ_eq : Z = 2 * Real.exp 2 + 4 + 2 * Real.exp (-2) := by
    dsimp only [Z]; rw [sum_fin_three_bool]
    simp only [Fintype.sum_bool, pathIsingWeight_eval, isingSpin_true, isingSpin_false]
    norm_num; ring
  have hZ_pos : 0 < Z := by
    rw [hZ_eq]
    have h1 : 0 < Real.exp 2 := Real.exp_pos 2
    have h2 : 0 < Real.exp (-2) := Real.exp_pos (-2)
    linarith
  have hset02 : ({0} ∪ {2} ∪ ∅ : Set (Fin 3)) = (({0, 2} : Finset (Fin 3)) : Set (Fin 3)) := by
    ext i; simp [or_comm]
  have h02 : cylinderMarginal pathIsingDist ({0} ∪ {2} ∪ ∅) (fun _ ↦ true) =
      Z⁻¹ * (Real.exp 2 + Real.exp (-2)) := by
    rw [hset02, cylinderMarginal_pathIsingDist_eq]
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq,
      finThreeBoolEquiv_zero, finThreeBoolEquiv_two, Fintype.sum_bool, Bool.false_eq_true,
      false_and, and_false, and_self, ite_true, ite_false, pathIsingDist_apply, isingDist_apply,
      hZ_def, pathIsingWeight_eval, isingSpin_true, isingSpin_false]
    norm_num; ring
  have hset0 : ({0} ∪ ∅ : Set (Fin 3)) = (({0} : Finset (Fin 3)) : Set (Fin 3)) := by ext i; simp
  have h0 : cylinderMarginal pathIsingDist ({0} ∪ ∅) (fun _ ↦ true) =
      Z⁻¹ * (Real.exp 2 + 2 + Real.exp (-2)) := by
    rw [hset0, cylinderMarginal_pathIsingDist_eq]
    simp only [Finset.mem_singleton, forall_eq, finThreeBoolEquiv_zero, Fintype.sum_bool,
      Bool.false_eq_true, ite_true, ite_false, pathIsingDist_apply, isingDist_apply, hZ_def,
      pathIsingWeight_eval, isingSpin_true, isingSpin_false]
    norm_num; ring
  have hset2 : ({2} ∪ ∅ : Set (Fin 3)) = (({2} : Finset (Fin 3)) : Set (Fin 3)) := by ext i; simp
  have h2 : cylinderMarginal pathIsingDist ({2} ∪ ∅) (fun _ ↦ true) =
      Z⁻¹ * (Real.exp 2 + 2 + Real.exp (-2)) := by
    rw [hset2, cylinderMarginal_pathIsingDist_eq]
    simp only [Finset.mem_singleton, forall_eq, finThreeBoolEquiv_two, Fintype.sum_bool,
      Bool.false_eq_true, ite_true, ite_false, pathIsingDist_apply, isingDist_apply, hZ_def,
      pathIsingWeight_eval, isingSpin_true, isingSpin_false]
    norm_num; ring
  have hemp : cylinderMarginal pathIsingDist ∅ (fun _ ↦ true) = 1 := by
    rw [cylinderMarginal_empty, isProbDist_pathIsingDist.sum_eq_one]
  rw [h02, hemp, h0, h2] at hmarg
  have hclear : (Real.exp 2 + Real.exp (-2)) * Z =
      (Real.exp 2 + 2 + Real.exp (-2)) * (Real.exp 2 + 2 + Real.exp (-2)) := by
    have hmul := congrArg (fun t ↦ Z * Z * t) hmarg
    field_simp [hZ_pos.ne'] at hmul
    linarith
  rw [hZ_eq] at hclear
  have hdiff : (Real.exp 1 - Real.exp (-1)) ^ 2 = 0 := by
    have hexp2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    have hexpm2 : Real.exp (-2) = Real.exp (-1) * Real.exp (-1) := by rw [← Real.exp_add]; norm_num
    have hexp0 : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; norm_num
    nlinarith [hclear, hexp2, hexpm2, hexp0]
  have heq : Real.exp 1 = Real.exp (-1) := sub_eq_zero.mp (sq_eq_zero_iff.mp hdiff)
  have h1 : (1 : ℝ) = -1 := Real.exp_injective heq
  norm_num at h1

/-- Ferromagnetic 3-state Potts distribution on `pathGraphFinThree`. -/
@[expose] noncomputable def pathPottsDist : (Fin 3 → Fin 3) → ℝ :=
  pottsDist pathGraphFinThree 1 (fun _ _ ↦ 1) (fun _ _ ↦ 0)

/-- Definitional equality for `pathPottsDist`. -/
lemma pathPottsDist_def :
    pathPottsDist = pottsDist pathGraphFinThree 1 (fun _ _ ↦ 1) (fun _ _ ↦ 0) := rfl

/-- Evaluation formula for `pathPottsDist`. -/
@[simp, grind =] lemma pathPottsDist_apply (x : Fin 3 → Fin 3) :
    pathPottsDist x = pottsDist pathGraphFinThree 1 (fun _ _ ↦ 1) (fun _ _ ↦ 0) x := rfl

/-- `pathPottsDist` is strictly positive everywhere. -/
lemma pathPottsDist_pos (x : Fin 3 → Fin 3) : 0 < pathPottsDist x :=
  pottsDist_pos (q := 3) pathGraphFinThree 1 (fun _ _ ↦ 1) (fun _ _ ↦ 0) x

/-- `pathPottsDist` is a valid probability distribution on `Fin 3 → Fin 3`. -/
theorem isProbDist_pathPottsDist : IsProbDist pathPottsDist :=
  isProbDist_pottsDist (q := 3) pathGraphFinThree 1 (fun _ _ ↦ 1) (fun _ _ ↦ 0)

/-- `pathPottsDist` admits a normalized positive Gibbs factorization over `pathGraphFinThree`. -/
theorem hasPositiveGibbsFactorization_pathPottsDist :
    HasPositiveGibbsFactorization pathGraphFinThree pathPottsDist :=
  hasPositiveGibbsFactorization_pottsDist (q := 3) pathGraphFinThree 1 (fun _ _ ↦ 1) (fun _ _ ↦ 0)

/-- `pathPottsDist` satisfies the global Markov property over `pathGraphFinThree`. -/
theorem isGlobalMarkov_pathPottsDist :
    IsGlobalMarkov pathGraphFinThree (configCondIndep isProbDist_pathPottsDist) :=
  isGlobalMarkov_pottsDist (q := 3) pathGraphFinThree 1 (fun _ _ ↦ 1) (fun _ _ ↦ 0)

/-- Under `pathPottsDist`, vertices `0` and `2` are conditionally independent given `1`. -/
theorem configCondIndep_pathPottsDist_zero_two_given_one :
    configCondIndep isProbDist_pathPottsDist {0} {2} {1} :=
  isGlobalMarkov_pathPottsDist (by simp) (by simp) (by simp) separates_pathGraphFinThree_zero_two

/-- **Sharpness of strict positivity**: Moussouris's four-cycle distribution satisfies
`IsGlobalMarkov` over `SimpleGraph.cycleGraph 4`, yet fails `HasPositiveGibbsFactorization`. -/
theorem not_hasPositiveGibbsFactorization_moussourisDist :
    ¬ HasPositiveGibbsFactorization (SimpleGraph.cycleGraph 4) moussourisDist := by
  rw [hasPositiveGibbsFactorization_iff_hasPosCliqueFactorization isProbDist_moussourisDist]
  exact not_hasPosCliqueFactorization_moussourisDist

/-- Existence of a nontrivial global-Markov distribution failing positive Gibbs factorization when
strict positivity is dropped (witnessed by Moussouris's distribution on `C₄`). -/
theorem exists_globalMarkov_not_hasPositiveGibbsFactorization :
    ∃ (G : SimpleGraph (Fin 4)) (p : (Fin 4 → Bool) → ℝ) (hp : IsProbDist p),
      G ≠ ⊥ ∧ G ≠ ⊤ ∧ IsGlobalMarkov G (configCondIndep hp) ∧
        ¬ HasPositiveGibbsFactorization G p := by
  have hc4_bot : SimpleGraph.cycleGraph 4 ≠ ⊥ := by
    intro h
    have hadj : (SimpleGraph.cycleGraph 4).Adj 0 1 := by decide
    rw [h] at hadj; exact hadj
  have hc4_top : SimpleGraph.cycleGraph 4 ≠ ⊤ := by
    rw [ne_eq, SimpleGraph.cycleGraph_eq_top_iff]; omega
  exact ⟨SimpleGraph.cycleGraph 4, moussourisDist, isProbDist_moussourisDist, hc4_bot, hc4_top,
    isGlobalMarkov_moussourisDist, not_hasPositiveGibbsFactorization_moussourisDist⟩

/-- Bundled non-vacuity and sharpness witness on nontrivial graphs: (1) a nontrivial tree
(`pathGraphFinThree`) with a strictly positive Ising model satisfying
`HasPositiveGibbsFactorization`, `IsGlobalMarkov`, `{0} ⊥ {2} | {1}`, and `¬ ({0} ⊥ {2} | ∅)`;
(2) a strictly positive 3-state Potts model on the same tree satisfying
`HasPositiveGibbsFactorization` and `IsGlobalMarkov`; (3) Moussouris's non-positive four-cycle
distribution satisfying `IsGlobalMarkov` while failing `HasPositiveGibbsFactorization`. -/
private theorem exists_nontrivial_gibbs_markov_witnesses :
    (∃ (G : SimpleGraph (Fin 3)), G ≠ ⊥ ∧ G ≠ ⊤ ∧ G.IsTree ∧
      (∃ (p : (Fin 3 → Bool) → ℝ) (hp : IsProbDist p),
        (∀ x, 0 < p x) ∧ HasPositiveGibbsFactorization G p ∧
        IsGlobalMarkov G (configCondIndep hp) ∧
        configCondIndep hp {0} {2} {1} ∧ ¬ configCondIndep hp {0} {2} ∅) ∧
      (∃ (p : (Fin 3 → Fin 3) → ℝ) (hp : IsProbDist p),
        (∀ x, 0 < p x) ∧ HasPositiveGibbsFactorization G p ∧
        IsGlobalMarkov G (configCondIndep hp))) ∧
    (∃ (G : SimpleGraph (Fin 4)) (p : (Fin 4 → Bool) → ℝ) (hp : IsProbDist p),
      G ≠ ⊥ ∧ G ≠ ⊤ ∧ IsGlobalMarkov G (configCondIndep hp) ∧
        ¬ HasPositiveGibbsFactorization G p) :=
  ⟨⟨pathGraphFinThree, pathGraphFinThree_ne_bot, pathGraphFinThree_ne_top, isTree_pathGraphFinThree,
      ⟨pathIsingDist, isProbDist_pathIsingDist, pathIsingDist_pos,
        hasPositiveGibbsFactorization_pathIsingDist, isGlobalMarkov_pathIsingDist,
        configCondIndep_pathIsingDist_zero_two_given_one,
        not_configCondIndep_pathIsingDist_zero_two_empty⟩,
      ⟨pathPottsDist, isProbDist_pathPottsDist, pathPottsDist_pos,
        hasPositiveGibbsFactorization_pathPottsDist, isGlobalMarkov_pathPottsDist⟩⟩,
    exists_globalMarkov_not_hasPositiveGibbsFactorization⟩

end ConcreteWitnesses

end PaperLib.Statistics.GraphicalModel.Core
