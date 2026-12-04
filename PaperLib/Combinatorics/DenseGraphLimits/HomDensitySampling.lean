module

public import PaperLib.Combinatorics.DenseGraphLimits.InducedDensity
public import Mathlib.Basic.Real.Basic
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Combinatorics.DenseGraphLimits.HomDensity.Finite
public import TauCeti.Combinatorics.DenseGraphLimits.Sampling.AlmostSure.CutDistance
public import TauCeti.Combinatorics.DenseGraphLimits.Sampling.Exposure
public import TauCeti.Combinatorics.DenseGraphLimits.Sampling.Finite
public import TauCeti.Combinatorics.DenseGraphLimits.Sampling.Infinite
public import TauCeti.Combinatorics.DenseGraphLimits.StepGraphon.FiniteGraph.Basic

import PaperLib.Statistics.HighDimensional.SubgaussianProcess
import TauCeti.Combinatorics.DenseGraphLimits.HomDensity.Closeness
import TauCeti.Combinatorics.DenseGraphLimits.Sampling.Concentration
import TauCeti.Combinatorics.DenseGraphLimits.Sampling.Expectation
import TauCeti.Combinatorics.DenseGraphLimits.Sampling.Unbiased
import TauCeti.Combinatorics.SimpleGraph.Moebius
import TauCeti.MeasureTheory.Constructions.UnitInterval
import TauCeti.MeasureTheory.Measure.Tail
import TauCeti.Probability.McDiarmid.Basic
import TauCeti.Probability.UniformSampling

/-!
# Induced Subgraph Densities in Finite Graphs, Concentration, Variance, and Sampling Convergence

This module develops finite induced homomorphism densities $t_{\mathrm{ind}}(F, G)$ alongside the
finite-sample concentration, variance, second-moment, Chebyshev, and almost-sure sampling theory for
graphon random graphs $G(n, W)$ and the infinite joint sampling law `infiniteSampleLaw W`.

## Main declarations

- **Finite induced density (`Section 1`)**: `SimpleGraph.indHomDensityFin`, its `_def` /
  counting / `[0, 1]` / degeneracy / complement / isomorphism API, partition of unity
  (`SimpleGraph.sum_indHomDensityFin_eq_one`), upward zeta sum
  (`SimpleGraph.sum_indHomDensityFin_supergraph_eq_injHomDensity`), and Möbius inclusion–exclusion
  (`SimpleGraph.indHomDensityFin_eq_sum_injHomDensity`,
  `SimpleGraph.indHomDensityFin_eq_sum_powerset_injHomDensity`).
- **Finite-graph graphon bridge (`Section 2`)**:
  `DenseGraphLimits.indHomDensity_finiteGraphGraphon_eq`,
  `DenseGraphLimits.abs_indHomDensity_finiteGraphGraphon_sub_indHomDensityFin_le`, and
  `DenseGraphLimits.tendsto_indHomDensityFin_of_tendsto_cutDist_finiteGraphGraphon`.
- **Unbiasedness (`Section 3`)**: `SimpleGraph.integral_indHomDensityFin_eq_sum_div`,
  `SimpleGraph.integral_indHomDensityFin_eq_of_forall`,
  `DenseGraphLimits.integral_indHomDensityFin_sampleGraph` ($|V| \le m$), and asymptotic
  unbiasedness for `indHomDensityFin` and `injHomDensity`.
- **Oscillation, McDiarmid sub-Gaussianity & concentration (`Section 4`)**:
  `SimpleGraph.abs_injHomDensity_sub_le_of_adj_iff`,
  `SimpleGraph.abs_indHomDensityFin_sub_le_of_adj_iff`,
  `DenseGraphLimits.hasSubgaussianMGF_injHomDensity_sampleGraph`,
  `DenseGraphLimits.hasSubgaussianMGF_indHomDensityFin_sampleGraph`,
  `DenseGraphLimits.sampleGraph_injHomDensity_concentration`, and
  `DenseGraphLimits.sampleGraph_indHomDensityFin_concentration`.
- **Variance, MSE & Chebyshev (`Section 5`)**: `DenseGraphLimits.sampleGraph_*_variance_le`,
  `DenseGraphLimits.sampleGraph_*_second_moment_le`, and
  `DenseGraphLimits.sampleGraph_*_chebyshev` for `injHomDensity`, `indHomDensityFin`, and
  `homDensityFin`.
- **Almost-sure convergence (`Section 6`)**: `DenseGraphLimits.tsum_sampleGraph_*_tail_ne_top`,
  `DenseGraphLimits.tendsto_{injHomDensity,indHomDensityFin}_infiniteSampleLaw_ae{,_forall}`,
  `DenseGraphLimits.tendsto_indHomDensity_finiteGraphGraphon_infiniteSampleLaw_ae_forall`, and
  `DenseGraphLimits.infiniteSampleLaw_ae_tendsto_all_densities_and_cutDist`.
- **Concrete computations & separating witnesses (`Section 7`)**: edge/non-edge/triangle
  formulas (`SimpleGraph.indHomDensityFin_*`), Erdős–Rényi expectations under `Graphon.const`
  (`DenseGraphLimits.integral_*_const`), `SimpleGraph.exists_indHomDensityFin_ne_homDensityFin`,
  `SimpleGraph.exists_indHomDensityFin_ne_injHomDensity`, and
  `DenseGraphLimits.exists_indHomDensity_finiteGraphGraphon_ne_indHomDensityFin`.
-/

public section

noncomputable section

open Finset Filter Function MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

namespace SimpleGraph
open TauCeti.DenseGraphLimits

/-! ### 1. Finite induced homomorphism density and algebraic identities -/

section FiniteInduced

variable {V W : Type*} [Fintype V] [Fintype W]

/-- The **finite induced homomorphism density** $t_{\mathrm{ind}}(F, G)$ of a finite simple graph
`F` in a finite simple graph `G`: the number of graph embeddings `F ↪g G` (labelled induced copies
of `F` in `G`) divided by the falling factorial `(|V(G)|)_{|V(F)|}`.

Counted with `Nat.card`, so no `Fintype` or decidability instance on the embedding type or on
`F.Adj`/`G.Adj` is needed. Use `indHomDensityFin_def` to unfold. -/
def indHomDensityFin (F : SimpleGraph V) (G : SimpleGraph W) : ℝ :=
  (Nat.card (F ↪g G) : ℝ) / ((Fintype.card W).descFactorial (Fintype.card V) : ℝ)

/-- Defining formula for `indHomDensityFin`. -/
theorem indHomDensityFin_def (F : SimpleGraph V) (G : SimpleGraph W) :
    indHomDensityFin F G =
      (Nat.card (F ↪g G) : ℝ) / ((Fintype.card W).descFactorial (Fintype.card V) : ℝ) :=
  (rfl)

/-- Expresses `indHomDensityFin F G` by counting injective vertex maps `V ↪ W` that preserve both
edges and non-edges. -/
theorem indHomDensityFin_eq_card_adj_iff_div (F : SimpleGraph V) (G : SimpleGraph W) :
    indHomDensityFin F G =
      (Nat.card {ψ : V ↪ W // ∀ a b, F.Adj a b ↔ G.Adj (ψ a) (ψ b)} : ℝ) /
        ((Fintype.card W).descFactorial (Fintype.card V) : ℝ) := by
  let e : (F ↪g G) ≃ {ψ : V ↪ W // ∀ a b, F.Adj a b ↔ G.Adj (ψ a) (ψ b)} :=
    { toFun := fun φ ↦ ⟨φ.toEmbedding, fun a b ↦ φ.map_adj_iff.symm⟩
      invFun := fun ψ ↦ ⟨ψ.1, fun {a b} ↦ (ψ.2 a b).symm⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [indHomDensityFin_def, Nat.card_congr e]

/-- Expresses `indHomDensityFin F G` by counting injective vertex maps `ψ : V ↪ W` whose pullback
graph `G.comap ψ` equals `F`. -/
theorem indHomDensityFin_eq_card_comap_div (F : SimpleGraph V) (G : SimpleGraph W) :
    indHomDensityFin F G =
      (Nat.card {ψ : V ↪ W // G.comap ψ = F} : ℝ) /
        ((Fintype.card W).descFactorial (Fintype.card V) : ℝ) := by
  let e : (F ↪g G) ≃ {ψ : V ↪ W // G.comap ψ = F} :=
    { toFun := fun φ ↦ ⟨φ.toEmbedding, by ext a b; exact φ.map_adj_iff⟩
      invFun := fun ψ ↦ ⟨ψ.1, fun {a b} ↦
        iff_of_eq (congrFun (congrFun (SimpleGraph.ext_iff.mp ψ.2) a) b)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [indHomDensityFin_def, Nat.card_congr e]

/-- Finite induced homomorphism densities are nonnegative. -/
theorem indHomDensityFin_nonneg (F : SimpleGraph V) (G : SimpleGraph W) :
    0 ≤ indHomDensityFin F G :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Every finite induced homomorphism density is bounded above by the corresponding injective
homomorphism density. -/
theorem indHomDensityFin_le_injHomDensity (F : SimpleGraph V) (G : SimpleGraph W) :
    indHomDensityFin F G ≤ injHomDensity F G := by
  rw [indHomDensityFin_def, injHomDensity_def]
  gcongr
  refine Nat.card_le_card_of_injective (fun φ : F ↪g G ↦ ⟨φ.toHom, φ.injective⟩)
    fun φ₁ φ₂ h ↦ by ext v; exact congrArg (fun x ↦ x.1 v) h

/-- Finite induced homomorphism densities are bounded above by `1`. -/
theorem indHomDensityFin_le_one (F : SimpleGraph V) (G : SimpleGraph W) :
    indHomDensityFin F G ≤ 1 :=
  (indHomDensityFin_le_injHomDensity F G).trans (injHomDensity_le_one F G)

/-- On an empty pattern vertex type `V`, every host graph has `indHomDensityFin F G = 1`. -/
@[simp, grind =]
theorem indHomDensityFin_of_isEmpty [IsEmpty V] (F : SimpleGraph V) (G : SimpleGraph W) :
    indHomDensityFin F G = 1 := by
  have huniq : Unique (F ↪g G) :=
    { default := ⟨Embedding.ofIsEmpty, fun {a} ↦ isEmptyElim a⟩
      uniq := fun φ ↦ by ext v; exact isEmptyElim v }
  rw [indHomDensityFin_def, Nat.card_unique, Fintype.card_eq_zero (α := V),
    Nat.descFactorial_zero, Nat.cast_one, div_one]

/-- On a subsingleton pattern vertex type `V` and nonempty host `W`, `indHomDensityFin F G = 1`. -/
@[simp, grind =]
theorem indHomDensityFin_subsingleton [Subsingleton V] [Nonempty W]
    (F : SimpleGraph V) (G : SimpleGraph W) :
    indHomDensityFin F G = 1 := by
  let e : (F ↪g G) ≃ (V ↪ W) :=
    { toFun := fun φ ↦ φ.toEmbedding
      invFun := fun ψ ↦
        ⟨ψ, fun {a b} ↦ by obtain rfl : a = b := Subsingleton.elim a b; simp⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [indHomDensityFin_def, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_embedding_eq]
  have hVW : Fintype.card V ≤ Fintype.card W :=
    (Fintype.card_le_one_iff_subsingleton.mpr ‹_›).trans Fintype.card_pos
  exact div_self (Nat.cast_ne_zero.2 (Nat.descFactorial_pos.mpr hVW).ne')

/-- When the host graph has strictly fewer vertices than the pattern, `indHomDensityFin F G = 0`. -/
theorem indHomDensityFin_eq_zero_of_lt {F : SimpleGraph V} {G : SimpleGraph W}
    (h : Fintype.card W < Fintype.card V) :
    indHomDensityFin F G = 0 := by
  rw [indHomDensityFin_def, Nat.descFactorial_eq_zero_iff_lt.mpr h, Nat.cast_zero, div_zero]

/-- For the complete pattern graph `⊤`, `indHomDensityFin` equals `injHomDensity`. -/
@[simp, grind =]
theorem indHomDensityFin_top (G : SimpleGraph W) :
    indHomDensityFin (⊤ : SimpleGraph V) G = injHomDensity (⊤ : SimpleGraph V) G := by
  let e : ((⊤ : SimpleGraph V) ↪g G) ≃ {φ : (⊤ : SimpleGraph V) →g G // Function.Injective φ} :=
    { toFun := fun φ ↦ ⟨φ.toHom, φ.injective⟩
      invFun := fun φ ↦ ⟨⟨φ.1, φ.2⟩, fun {a b} ↦
        ⟨fun h ↦ (top_adj a b).mpr (fun hab ↦ G.ne_of_adj h (by rw [hab])),
          fun h ↦ φ.1.map_rel h⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [indHomDensityFin_def, injHomDensity_def, Nat.card_congr e]

/-- Complementing both pattern and host graphs leaves `indHomDensityFin` invariant. -/
@[simp, grind =]
theorem indHomDensityFin_compl_compl (F : SimpleGraph V) (G : SimpleGraph W) :
    indHomDensityFin Fᶜ Gᶜ = indHomDensityFin F G := by
  rw [indHomDensityFin_def, indHomDensityFin_def,
    Nat.card_congr (SimpleGraph.Embedding.complEquiv (G := F) (H := G)).symm]

/-- Complementing the host graph is equivalent to complementing the pattern graph. -/
theorem indHomDensityFin_compl_right (F : SimpleGraph V) (G : SimpleGraph W) :
    indHomDensityFin F Gᶜ = indHomDensityFin Fᶜ G := by
  simpa only [compl_compl] using indHomDensityFin_compl_compl Fᶜ G

/-- Complementing the pattern graph is equivalent to complementing the host graph. -/
theorem indHomDensityFin_compl_left (F : SimpleGraph V) (G : SimpleGraph W) :
    indHomDensityFin Fᶜ G = indHomDensityFin F Gᶜ :=
  (indHomDensityFin_compl_right F G).symm

/-- The induced density of the edgeless graph in `G` equals the injective density of the complete
graph in the complement `Gᶜ`. -/
theorem indHomDensityFin_bot_eq_injHomDensity_top_compl (G : SimpleGraph W) :
    indHomDensityFin (⊥ : SimpleGraph V) G = injHomDensity (⊤ : SimpleGraph V) Gᶜ := by
  rw [← compl_top (α := SimpleGraph V), indHomDensityFin_compl_left, indHomDensityFin_top]

end FiniteInduced

/-- Every edgeless pattern with at least two vertices has zero induced density in a complete
host graph. -/
theorem indHomDensityFin_bot_top_eq_zero {V : Type*} [Fintype V] (hV : 2 ≤ Fintype.card V)
    (W : Type*) [Fintype W] :
    indHomDensityFin (⊥ : SimpleGraph V) (⊤ : SimpleGraph W) = 0 := by
  have h1 : IsEmpty ((⊥ : SimpleGraph V) ↪g (⊤ : SimpleGraph W)) := by
    refine ⟨fun φ ↦ ?_⟩
    obtain ⟨u, v, huv⟩ := Fintype.one_lt_card_iff.mp hV
    have hadj : (⊤ : SimpleGraph W).Adj (φ u) (φ v) := φ.injective.ne huv
    exact (SimpleGraph.bot_adj u v).mp (φ.map_adj_iff.mp hadj)
  rw [indHomDensityFin_def, Nat.card_of_isEmpty, Nat.cast_zero, zero_div]

/-- Invariance of `indHomDensityFin` under graph isomorphisms of both the pattern and the host. -/
theorem indHomDensityFin_congr {V₁ V₂ W₁ W₂ : Type*} [Fintype V₁] [Fintype V₂]
    [Fintype W₁] [Fintype W₂] {F₁ : SimpleGraph V₁} {F₂ : SimpleGraph V₂}
    {G₁ : SimpleGraph W₁} {G₂ : SimpleGraph W₂} (eF : F₁ ≃g F₂) (eG : G₁ ≃g G₂) :
    indHomDensityFin F₁ G₁ = indHomDensityFin F₂ G₂ := by
  let e : (F₁ ↪g G₁) ≃ (F₂ ↪g G₂) :=
    { toFun := fun φ ↦ (φ.comp eF.symm.toRelEmbedding).trans eG.toRelEmbedding
      invFun := fun ψ ↦ (ψ.comp eF.toRelEmbedding).trans eG.symm.toRelEmbedding
      left_inv := fun φ ↦ by ext v; simp
      right_inv := fun ψ ↦ by ext v; simp }
  rw [indHomDensityFin_def, indHomDensityFin_def, Nat.card_congr e,
    Fintype.card_congr eF.toEquiv, Fintype.card_congr eG.toEquiv]

/-- Invariance of `indHomDensityFin` under pattern graph isomorphism. -/
theorem indHomDensityFin_eq_of_iso_left {V₁ V₂ W : Type*} [Fintype V₁] [Fintype V₂] [Fintype W]
    {F₁ : SimpleGraph V₁} {F₂ : SimpleGraph V₂} (eF : F₁ ≃g F₂) (G : SimpleGraph W) :
    indHomDensityFin F₁ G = indHomDensityFin F₂ G :=
  indHomDensityFin_congr eF Iso.refl

/-- Invariance of `indHomDensityFin` under host graph isomorphism. -/
theorem indHomDensityFin_eq_of_iso_right {V W₁ W₂ : Type*} [Fintype V] [Fintype W₁] [Fintype W₂]
    (F : SimpleGraph V) {G₁ : SimpleGraph W₁} {G₂ : SimpleGraph W₂} (eG : G₁ ≃g G₂) :
    indHomDensityFin F G₁ = indHomDensityFin F G₂ :=
  indHomDensityFin_congr Iso.refl eG

section FiniteInducedSums

variable {V W : Type*} [Fintype V] [Fintype W]

/-- **Partition of unity for finite induced densities.** Whenever the host has at least as many
vertices as `V`, summing `indHomDensityFin F G` over all simple graphs `F` on `V` gives `1`. -/
theorem sum_indHomDensityFin_eq_one [DecidableEq V] (hVW : Fintype.card V ≤ Fintype.card W)
    (G : SimpleGraph W) :
    ∑ F : SimpleGraph V, indHomDensityFin F G = 1 := by
  classical
  have hden : ((Fintype.card W).descFactorial (Fintype.card V) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr hVW).ne'
  simp_rw [indHomDensityFin_eq_card_comap_div]
  rw [← Finset.sum_div]
  have hsum : ∑ F : SimpleGraph V, Nat.card {ψ : V ↪ W // G.comap ψ = F} =
      (Fintype.card W).descFactorial (Fintype.card V) := by
    let e : (Σ F : SimpleGraph V, {ψ : V ↪ W // G.comap ψ = F}) ≃ (V ↪ W) :=
      { toFun := fun p ↦ p.2.1
        invFun := fun ψ ↦ ⟨G.comap ψ, ⟨ψ, rfl⟩⟩
        left_inv := fun ⟨F, ⟨ψ, hψ⟩⟩ ↦ by subst hψ; rfl
        right_inv := fun _ ↦ rfl }
    rw [← Nat.card_sigma, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_embedding_eq]
  rw [show ∑ F : SimpleGraph V, (Nat.card {ψ : V ↪ W // G.comap ψ = F} : ℝ) =
      ((Fintype.card W).descFactorial (Fintype.card V) : ℝ) by exact_mod_cast hsum,
    div_self hden]

/-- **Upward zeta sum.** Summing `indHomDensityFin H G` over all supergraphs `F ≤ H` on `V`
recovers the injective homomorphism density `injHomDensity F G`. -/
theorem sum_indHomDensityFin_supergraph_eq_injHomDensity [DecidableEq V]
    (F : SimpleGraph V) [DecidablePred (F ≤ ·)] (G : SimpleGraph W) :
    ∑ H ∈ Finset.univ.filter (F ≤ ·), indHomDensityFin H G = injHomDensity F G := by
  classical
  simp_rw [indHomDensityFin_eq_card_comap_div]
  rw [← Finset.sum_div, injHomDensity_def]
  congr 1
  have hsum : ∑ H ∈ Finset.univ.filter (F ≤ ·), Nat.card {ψ : V ↪ W // G.comap ψ = H} =
      Nat.card {φ : F →g G // Function.Injective φ} := by
    let e₁ : (Σ H : {H : SimpleGraph V // F ≤ H}, {ψ : V ↪ W // G.comap ψ = H.1}) ≃
        {ψ : V ↪ W // F ≤ G.comap ψ} :=
      { toFun := fun ⟨⟨H, hFH⟩, ⟨ψ, hψ⟩⟩ ↦ ⟨ψ, hψ.symm ▸ hFH⟩
        invFun := fun ⟨ψ, hψ⟩ ↦ ⟨⟨G.comap ψ, hψ⟩, ⟨ψ, rfl⟩⟩
        left_inv := fun ⟨⟨H, hFH⟩, ⟨ψ, hψ⟩⟩ ↦ by cases hψ; rfl
        right_inv := fun _ ↦ rfl }
    let e₂ : {ψ : V ↪ W // F ≤ G.comap ψ} ≃ {φ : F →g G // Function.Injective φ} :=
      { toFun := fun ⟨ψ, hψ⟩ ↦ ⟨⟨ψ, fun {a b} hab ↦ hψ hab⟩, ψ.injective⟩
        invFun := fun ⟨φ, hφ⟩ ↦ ⟨⟨φ, hφ⟩, fun {a b} hab ↦ φ.map_rel hab⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hcoe : (∑ H : {H : SimpleGraph V // F ≤ H},
          Nat.card {ψ : V ↪ W // G.comap ψ = H.1}) =
        ∑ H ∈ Finset.univ.filter (F ≤ ·), Nat.card {ψ : V ↪ W // G.comap ψ = H} := by
      refine (Fintype.sum_equiv (Equiv.subtypeEquivRight (by simp)) _
        (fun H : ↥(Finset.univ.filter (F ≤ ·)) ↦
          Nat.card {ψ : V ↪ W // G.comap ψ = H.1}) fun _ ↦ rfl).trans ?_
      exact Finset.sum_coe_sort (Finset.univ.filter (F ≤ ·))
        (fun H ↦ Nat.card {ψ : V ↪ W // G.comap ψ = H})
    rw [← hcoe, ← Nat.card_sigma, Nat.card_congr (e₁.trans e₂)]
  exact_mod_cast hsum

/-- **Inclusion–exclusion (Möbius inversion) for finite induced densities.** On any finite vertex
type `V`,
$t_{\mathrm{ind}}(F, G) = \sum_{F \le H} (-1)^{|E(H)| - |E(F)|} t_0(H, G)$. -/
theorem indHomDensityFin_eq_sum_injHomDensity [DecidableEq V] (F : SimpleGraph V)
    [DecidablePred (F ≤ ·)] (G : SimpleGraph W) :
    indHomDensityFin F G =
      ∑ H ∈ Finset.univ.filter (F ≤ ·),
        (-1 : ℝ) ^ (Nat.card H.edgeSet - Nat.card F.edgeSet) * injHomDensity H G := by
  classical
  symm
  calc
    ∑ H ∈ Finset.univ.filter (F ≤ ·),
        (-1 : ℝ) ^ (Nat.card H.edgeSet - Nat.card F.edgeSet) * injHomDensity H G
      = ∑ H : SimpleGraph V, if F ≤ H then
          (-1 : ℝ) ^ (H.edgeSet.ncard - F.edgeSet.ncard) *
            ∑ K ∈ Finset.univ.filter (H ≤ ·), indHomDensityFin K G else 0 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun H _ ↦ ?_
        split_ifs
        · rw [← sum_indHomDensityFin_supergraph_eq_injHomDensity H G,
            Nat.card_coe_set_eq, Nat.card_coe_set_eq]
        · rfl
    _ = ∑ H : SimpleGraph V, ∑ K : SimpleGraph V,
          (if F ≤ H ∧ H ≤ K then (-1 : ℝ) ^ (H.edgeSet.ncard - F.edgeSet.ncard) else 0) *
            indHomDensityFin K G := by
        refine Finset.sum_congr rfl fun H _ ↦ ?_
        rw [Finset.sum_filter]
        split_ifs with hFH
        · simp [Finset.mul_sum, hFH]
        · simp [hFH]
    _ = ∑ K : SimpleGraph V,
          (∑ H ∈ Finset.univ.filter (fun H ↦ F ≤ H ∧ H ≤ K),
            (-1 : ℝ) ^ (H.edgeSet.ncard - F.edgeSet.ncard)) * indHomDensityFin K G := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun K _ ↦ ?_
        rw [← Finset.sum_mul, Finset.sum_filter]
    _ = ∑ K : SimpleGraph V, (if F = K then (1 : ℝ) else 0) * indHomDensityFin K G := by
        refine Finset.sum_congr rfl fun K _ ↦ ?_
        rw [SimpleGraph.sum_neg_one_pow_ncard_edgeSet_sub_left F K]
    _ = indHomDensityFin F G := by simp

/-- **Subset-of-nonedges inclusion–exclusion for finite induced density.** Summing over all subsets
`A` of nonedges `(⊤ : SimpleGraph V).edgeFinset \ F.edgeFinset` gives
$t_{\mathrm{ind}}(F, G) = \sum_{A \subseteq E(F^{\mathrm{c}})} (-1)^{|A|} t_0(F \sqcup A, G)$. -/
theorem indHomDensityFin_eq_sum_powerset_injHomDensity [DecidableEq V]
    (F : SimpleGraph V) [DecidableRel F.Adj] (G : SimpleGraph W) :
    indHomDensityFin F G =
      ∑ A ∈ ((⊤ : SimpleGraph V).edgeFinset \ F.edgeFinset).powerset,
        (-1 : ℝ) ^ #A * injHomDensity (F ⊔ fromEdgeSet (A : Set (Sym2 V))) G := by
  classical
  have hrec (H : SimpleGraph V) (hFH : F ≤ H) :
      F ⊔ fromEdgeSet (↑(H.edgeFinset \ F.edgeFinset) : Set (Sym2 V)) = H := by
    apply edgeSet_injective
    rw [edgeSet_sup, Finset.coe_sdiff, coe_edgeFinset, coe_edgeFinset,
      edgeSet_fromEdgeSet_of_subset (G := H) Set.sdiff_subset,
      Set.union_sdiff_cancel (edgeSet_mono hFH)]
  rw [indHomDensityFin_eq_sum_injHomDensity F G]
  refine Finset.sum_nbij'
    (fun H ↦ H.edgeFinset \ F.edgeFinset)
    (fun A ↦ F ⊔ fromEdgeSet (A : Set (Sym2 V)))
    (fun H _ ↦ Finset.mem_powerset.mpr
      (Finset.sdiff_subset_sdiff (edgeFinset_mono le_top) Finset.Subset.rfl))
    (fun A _ ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and, le_sup_left])
    (fun H hH ↦ hrec H (Finset.mem_filter.mp hH).2)
    (fun A hA ↦ ?_) (fun H hH ↦ ?_)
  · have hAsub := Finset.mem_powerset.mp hA
    apply Finset.coe_injective
    rw [Finset.coe_sdiff, coe_edgeFinset, coe_edgeFinset, edgeSet_sup,
      edgeSet_fromEdgeSet_of_subset (G := (⊤ : SimpleGraph V)) fun e he ↦
        mem_edgeFinset.mp (Finset.sdiff_subset (hAsub (Finset.mem_coe.mp he)))]
    ext e
    simp only [Set.mem_sdiff, Set.mem_union, Finset.mem_coe]
    exact ⟨fun h ↦ h.1.resolve_left h.2, fun heA ↦
      ⟨Or.inr heA, fun heF ↦ (Finset.mem_sdiff.mp (hAsub heA)).2 (mem_edgeFinset.mpr heF)⟩⟩
  · have hFH : F ≤ H := (Finset.mem_filter.mp hH).2
    rw [show Nat.card H.edgeSet = #H.edgeFinset by rw [Nat.card_eq_fintype_card, card_edgeSet],
      show Nat.card F.edgeSet = #F.edgeFinset by rw [Nat.card_eq_fintype_card, card_edgeSet],
      ← Finset.card_sdiff_of_subset (edgeFinset_mono hFH), hrec H hFH]

end FiniteInducedSums

end SimpleGraph

/-! ### 2. Finite-graph graphon bridge for induced density -/

namespace DenseGraphLimits
open SimpleGraph TauCeti.DenseGraphLimits

private theorem map_valEmbedding_adj_iff {m : ℕ} (G : SimpleGraph (Fin m)) (i j : Fin m) :
    (G.map Fin.valEmbedding).Adj (i : ℕ) (j : ℕ) ↔ G.Adj i j := by
  simpa only [Fin.valEmbedding_apply] using
    (SimpleGraph.map_adj_apply (G := G) (f := Fin.valEmbedding) (a := i) (b := j))

/-- **Exact evaluation of `indHomDensity` on `finiteGraphGraphon`.** When `0 < m`,
$t_{\mathrm{ind}}(F, W_G)$ equals the proportion of all vertex maps `ψ : V → Fin m` (possibly
non-injective) satisfying `F.Adj a b ↔ G.Adj (ψ a) (ψ b)`. -/
theorem indHomDensity_finiteGraphGraphon_eq {V : Type*} [Fintype V] (F : SimpleGraph V)
    {m : ℕ} (hm : 0 < m) (G : SimpleGraph (Fin m)) :
    indHomDensity F (finiteGraphGraphon G) =
      (Nat.card {ψ : V → Fin m // ∀ a b, F.Adj a b ↔ G.Adj (ψ a) (ψ b)} : ℝ) /
        (m : ℝ) ^ Fintype.card V := by
  classical
  have hind (x : V → I) :
      indHomIntegrand F (finiteGraphGraphon G) x =
        if ∀ a b, F.Adj a b ↔
            (G.map Fin.valEmbedding).Adj (TauCeti.unitInterval.cellIdx m (x a))
              (TauCeti.unitInterval.cellIdx m (x b))
          then (1 : ℝ) else 0 := by
    let p : Sym2 V → Prop := Sym2.lift
      ⟨fun a b ↦ F.Adj a b ↔
          (G.map Fin.valEmbedding).Adj (TauCeti.unitInterval.cellIdx m (x a))
            (TauCeti.unitInterval.cellIdx m (x b)),
        fun a b ↦ propext
          (iff_congr (F.adj_comm a b) ((G.map Fin.valEmbedding).adj_comm _ _))⟩
    have hfac : ∀ e ∈ (⊤ : SimpleGraph V).edgeFinset,
        (if e ∈ F.edgeFinset then edgeFactor (finiteGraphGraphon G) x e
          else 1 - edgeFactor (finiteGraphGraphon G) x e) =
        if p e then (1 : ℝ) else 0 := by
      intro e _
      induction e using Sym2.ind with | _ a b =>
        rw [edgeFactor_mk, finiteGraphGraphon_apply]
        have hpab : p s(a, b) ↔ (F.Adj a b ↔
            (G.map Fin.valEmbedding).Adj (TauCeti.unitInterval.cellIdx m (x a))
              (TauCeti.unitInterval.cellIdx m (x b))) := Iff.rfl
        by_cases hF : F.Adj a b <;>
          by_cases hG : (G.map Fin.valEmbedding).Adj (TauCeti.unitInterval.cellIdx m (x a))
            (TauCeti.unitInterval.cellIdx m (x b))
        · simp only [mem_edgeFinset, mem_edgeSet, hF, ↓reduceIte, hG, hpab, iff_self]
        · simp only [mem_edgeFinset, mem_edgeSet, hF, ↓reduceIte, hG, hpab, iff_false,
            not_true_eq_false]
        · simp only [mem_edgeFinset, mem_edgeSet, hF, ↓reduceIte, hG, hpab, false_iff,
            not_true_eq_false, sub_self]
        · simp only [mem_edgeFinset, mem_edgeSet, hF, ↓reduceIte, hG, hpab, sub_zero]
    have hp_iff : (∀ e ∈ (⊤ : SimpleGraph V).edgeFinset, p e) ↔
        ∀ a b, F.Adj a b ↔
          (G.map Fin.valEmbedding).Adj (TauCeti.unitInterval.cellIdx m (x a))
            (TauCeti.unitInterval.cellIdx m (x b)) := by
      constructor
      · intro h a b
        by_cases hab : a = b
        · subst hab; simp
        · exact h s(a, b) (by simpa [mem_edgeFinset] using hab)
      · intro h e _
        induction e using Sym2.ind with | _ a b => exact h a b
    rw [indHomIntegrand_eq_prod_edgeFinset_top, Finset.prod_congr rfl hfac, Finset.prod_boole]
    by_cases h : ∀ a b, F.Adj a b ↔
        (G.map Fin.valEmbedding).Adj (TauCeti.unitInterval.cellIdx m (x a))
          (TauCeti.unitInterval.cellIdx m (x b)) <;>
      simp only [hp_iff, h]
  have hsum : (∑ ψ : V → Fin m, if ∀ a b, F.Adj a b ↔
        (G.map Fin.valEmbedding).Adj ((ψ a : ℕ)) ((ψ b : ℕ)) then (1 : ℝ) else 0) =
      (Nat.card {ψ : V → Fin m // ∀ a b, F.Adj a b ↔ G.Adj (ψ a) (ψ b)} : ℝ) := by
    simp_rw [map_valEmbedding_adj_iff G]
    rw [Finset.sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hpi : (∫ x : V → I, (if ∀ a b, F.Adj a b ↔
          (G.map Fin.valEmbedding).Adj (TauCeti.unitInterval.cellIdx m (x a))
            (TauCeti.unitInterval.cellIdx m (x b)) then (1 : ℝ) else 0)
        ∂(Measure.pi fun _ : V ↦ (volume : Measure I))) =
      (∑ ψ : V → Fin m, if ∀ a b, F.Adj a b ↔
          (G.map Fin.valEmbedding).Adj (ψ a : ℕ) (ψ b : ℕ) then (1 : ℝ) else 0) /
        (m : ℝ) ^ Fintype.card V := by
    simpa [smul_eq_mul, div_eq_inv_mul] using
      (TauCeti.unitInterval.integral_pi_comp_cellIdx_eq_inv_smul_sum (V := V) hm
        (fun ν : V → ℕ ↦ if ∀ a b, F.Adj a b ↔ (G.map Fin.valEmbedding).Adj (ν a) (ν b)
          then (1 : ℝ) else 0))
  rw [indHomDensity_def]
  simp_rw [hind]
  exact hpi.trans (congrArg (· / (m : ℝ) ^ Fintype.card V) hsum)

/-- **Sharp comparison between `indHomDensity F (finiteGraphGraphon G)` and
`indHomDensityFin F G`.** For any nonempty finite host `G` on `Fin m`, they differ by at most
$\binom{|V(F)|}{2} / m$. -/
theorem abs_indHomDensity_finiteGraphGraphon_sub_indHomDensityFin_le {V : Type*} [Fintype V]
    (F : SimpleGraph V) {m : ℕ} (hm : 0 < m) (G : SimpleGraph (Fin m)) :
    |indHomDensity F (finiteGraphGraphon G) - indHomDensityFin F G| ≤
      ((Fintype.card V).choose 2 : ℝ) / m := by
  classical
  let _ : MeasurableSpace (Fin m) := ⊤
  let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let A : Set (V → Fin m) := {ψ | ∀ a b, F.Adj a b ↔ G.Adj (ψ a) (ψ b)}
  let E : Set (V → Fin m) := {ψ | Function.Injective ψ}
  have hU0 : Nat.card {ψ : V → Fin m // ψ ∈ Set.univ} = m ^ Fintype.card V := by
    rw [Nat.card_congr (Equiv.Set.univ (V → Fin m)), Nat.card_fun,
      Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hUA : Nat.card {ψ : V → Fin m // ψ ∈ Set.univ ∩ A} =
      Nat.card {ψ : V → Fin m // ∀ a b, F.Adj a b ↔ G.Adj (ψ a) (ψ b)} := by
    rw [Set.univ_inter]; rfl
  have hE : Nat.card {ψ : V → Fin m // ψ ∈ E} = m.descFactorial (Fintype.card V) := by
    change Nat.card {ψ : V → Fin m // Function.Injective ψ} = m.descFactorial (Fintype.card V)
    rw [Nat.card_congr (Equiv.subtypeInjectiveEquivEmbedding V (Fin m)),
      Nat.card_eq_fintype_card, Fintype.card_embedding_eq, Fintype.card_fin]
  have hEA : Nat.card {ψ : V → Fin m // ψ ∈ E ∩ A} =
      Nat.card {ψ : V ↪ Fin m // ∀ a b, F.Adj a b ↔ G.Adj (ψ a) (ψ b)} := by
    refine Nat.card_congr
      { toFun := fun ψ ↦ ⟨⟨ψ.1, ψ.2.1⟩, ψ.2.2⟩
        invFun := fun ψ ↦ ⟨ψ.1, ⟨ψ.1.injective, ψ.2⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  have hleft := TauCeti.Probability.uniformOn_injective_le_add_choose_two_div
    (ι := V) (κ := Fin m) A
  have hright := TauCeti.Probability.uniformOn_univ_le_injective_add_choose_two_div
    (ι := V) (κ := Fin m) A
  have hleftR : (uniformOn E A).toReal ≤
      (uniformOn Set.univ A).toReal + ((Fintype.card V).choose 2 : ℝ) / m := by
    have h := (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).2 hleft
    rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_div] at h
    simpa [E, ENNReal.toReal_natCast] using h
  have hrightR : (uniformOn Set.univ A).toReal ≤
      (uniformOn E A).toReal + ((Fintype.card V).choose 2 : ℝ) / m := by
    have h := (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).2 hright
    rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_div] at h
    simpa [E, ENNReal.toReal_natCast] using h
  rw [TauCeti.Probability.uniformOn_toReal E A, TauCeti.Probability.uniformOn_toReal Set.univ A,
    hEA, hE, hUA, hU0] at hleftR hrightR
  push_cast at hleftR hrightR
  rw [indHomDensity_finiteGraphGraphon_eq F hm G, indHomDensityFin_eq_card_adj_iff_div,
    Fintype.card_fin, abs_le]
  constructor <;> linarith

/-- When a sequence of finite graphs on `Fin (m n)` with growing vertex count `m n → ∞` converges
in cut distance to a graphon `W`, its finite induced homomorphism densities `indHomDensityFin`
converge to `indHomDensity F W` for every finite pattern graph `F`. -/
theorem tendsto_indHomDensityFin_of_tendsto_cutDist_finiteGraphGraphon
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m : ℕ → ℕ} (hm : ∀ n, 0 < m n) (hm_top : Tendsto m atTop atTop)
    (G : ∀ n, SimpleGraph (Fin (m n))) (W : Graphon Ω μ)
    (hcut : Tendsto (fun n ↦ cutDist (finiteGraphGraphon (G n)) W) atTop (𝓝 0))
    {V : Type*} [Fintype V] (F : SimpleGraph V) :
    Tendsto (fun n ↦ indHomDensityFin F (G n)) atTop (𝓝 (indHomDensity F W)) := by
  have hind : Tendsto (fun n ↦ indHomDensity F (finiteGraphGraphon (G n))) atTop
      (𝓝 (indHomDensity F W)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have hmul : Tendsto (fun n ↦
        ((Fintype.card V).choose 2 : ℝ) * cutDist (finiteGraphGraphon (G n)) W) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul hcut
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) hmul
    rw [Real.dist_eq]
    exact abs_indHomDensity_sub_le_cutDist F (finiteGraphGraphon (G n)) W
  have hdiff : Tendsto
      (fun n ↦ indHomDensityFin F (G n) - indHomDensity F (finiteGraphGraphon (G n)))
      atTop (𝓝 0) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have hzero : Tendsto (fun n ↦ ((Fintype.card V).choose 2 : ℝ) / (m n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hm_top)
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) hzero
    rw [Real.dist_eq, sub_zero, abs_sub_comm]
    exact abs_indHomDensity_finiteGraphGraphon_sub_indHomDensityFin_le F (hm n) (G n)
  simpa using hind.add hdiff

end DenseGraphLimits

/-! ### 3. Exact unbiasedness under graphon sampling -/

namespace SimpleGraph
open TauCeti.DenseGraphLimits

/-- Averaging `indHomDensityFin F` against any finite measure `ν` on host graphs averages, over
all vertex embeddings `f : V ↪ W`, the mass of hosts whose induced subgraph on `f` equals `F`. -/
theorem integral_indHomDensityFin_eq_sum_div {V W : Type*} [Fintype V] [Fintype W]
    (F : SimpleGraph V) (ν : Measure (SimpleGraph W)) [IsFiniteMeasure ν] :
    ∫ G, indHomDensityFin F G ∂ν =
      (∑ f : V ↪ W, ν.real {G | G.comap f = F}) /
        ((Fintype.card W).descFactorial (Fintype.card V) : ℝ) := by
  classical
  rw [integral_fintype Integrable.of_finite]
  simp_rw [indHomDensityFin_eq_card_comap_div]
  have hcard (G : SimpleGraph W) :
      (Nat.card {ψ : V ↪ W // G.comap ψ = F} : ℝ) =
        ∑ f : V ↪ W, if G.comap f = F then (1 : ℝ) else 0 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Nat.cast_sum]
    simp
  simp_rw [hcard, smul_eq_mul, ← mul_div_assoc, Finset.mul_sum, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_div, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [← Finset.sum_filter, sum_measureReal_singleton]
  congr 1; ext G; simp

/-- If every vertex embedding `f : V ↪ W` induces `F` with the same probability `c`, then the
expectation of `indHomDensityFin F` is `c`, provided `|V| ≤ |W|`. -/
theorem integral_indHomDensityFin_eq_of_forall {V W : Type*} [Fintype V] [Fintype W]
    (F : SimpleGraph V) (ν : Measure (SimpleGraph W)) [IsFiniteMeasure ν] {c : ℝ}
    (hVW : Fintype.card V ≤ Fintype.card W) (h : ∀ f : V ↪ W, ν.real {G | G.comap f = F} = c) :
    ∫ G, indHomDensityFin F G ∂ν = c := by
  classical
  have hd : ((Fintype.card W).descFactorial (Fintype.card V) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr hVW).ne'
  rw [integral_indHomDensityFin_eq_sum_div, Finset.sum_congr rfl fun f _ ↦ h f, Finset.sum_const,
    nsmul_eq_mul, Finset.card_univ, Fintype.card_embedding_eq]
  exact mul_div_cancel_left₀ c hd

end SimpleGraph

namespace DenseGraphLimits
open SimpleGraph TauCeti.DenseGraphLimits

/-- **Unbiasedness of finite induced homomorphism density.** For any graphon `W`, finite pattern
`F`, and sample size `m ≥ |V(F)|`, `indHomDensityFin F` is an exact unbiased estimator of
`indHomDensity F W` under `sampleGraph W m`. -/
theorem integral_indHomDensityFin_sampleGraph {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (W : Graphon Ω μ) {V : Type*} [Fintype V]
    (F : SimpleGraph V) {m : ℕ} (hkm : Fintype.card V ≤ m) :
    ∫ G, indHomDensityFin F G ∂sampleGraph W m = indHomDensity F W := by
  classical
  simp_rw [indHomDensityFin_eq_sum_powerset_injHomDensity]
  rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
  have hsum :
      (∑ A ∈ ((⊤ : SimpleGraph V).edgeFinset \ F.edgeFinset).powerset,
          ∫ G, (-1 : ℝ) ^ #A * injHomDensity (F ⊔ fromEdgeSet (A : Set (Sym2 V))) G
            ∂sampleGraph W m) =
        ∑ A ∈ ((⊤ : SimpleGraph V).edgeFinset \ F.edgeFinset).powerset,
          (-1 : ℝ) ^ #A * homDensity (F ⊔ fromEdgeSet (A : Set (Sym2 V))) W := by
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    rw [integral_const_mul, integral_injHomDensity_sampleGraph W _ hkm]
  refine hsum.trans ?_
  convert (indHomDensity_eq_sum_powerset_homDensity F W).symm using 2
  · ext A; simp [Finset.subset_iff, mem_edgeFinset]
  · congr!

/-- Asymptotic unbiasedness of `indHomDensityFin` under `sampleGraph W n`. -/
theorem tendsto_integral_indHomDensityFin_sampleGraph {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {V : Type*} [Fintype V]
    (F : SimpleGraph V) (W : Graphon Ω μ) :
    Tendsto (fun n : ℕ ↦ ∫ G, indHomDensityFin F G ∂sampleGraph W n) atTop
      (𝓝 (indHomDensity F W)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (Fintype.card V)] with n hVn
  exact (integral_indHomDensityFin_sampleGraph W F hVn).symm

/-- Asymptotic unbiasedness of `injHomDensity` under `sampleGraph W n`. -/
theorem tendsto_integral_injHomDensity_sampleGraph {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {V : Type*} [Fintype V]
    (F : SimpleGraph V) [DecidableRel F.Adj] (W : Graphon Ω μ) :
    Tendsto (fun n : ℕ ↦ ∫ G, injHomDensity F G ∂sampleGraph W n) atTop
      (𝓝 (homDensity F W)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (Fintype.card V)] with n hVn
  exact (integral_injHomDensity_sampleGraph W F hVn).symm

end DenseGraphLimits

/-! ### 4. One-vertex oscillation, McDiarmid sub-Gaussianity, and concentration -/

namespace SimpleGraph
open TauCeti.DenseGraphLimits

private theorem abs_embedding_card_div_sub_le {V W : Type*} [Fintype V] [Fintype W]
    (P : SimpleGraph W → Finset (V ↪ W)) {G G' : SimpleGraph W} (w : W)
    (hagree : ∀ ψ : V ↪ W, (∀ v, ψ v ≠ w) → (ψ ∈ P G ↔ ψ ∈ P G')) :
    |(#(P G) : ℝ) / ((Fintype.card W).descFactorial (Fintype.card V) : ℝ) -
      (#(P G') : ℝ) / ((Fintype.card W).descFactorial (Fintype.card V) : ℝ)| ≤
      (Fintype.card V : ℝ) / Fintype.card W := by
  classical
  by_cases hk0 : Fintype.card V = 0
  · have hV : IsEmpty V := Fintype.card_eq_zero_iff.mp hk0
    have hEq : P G = P G' := Finset.ext fun ψ ↦ hagree ψ isEmptyElim
    rw [hEq, sub_self, abs_zero]
    positivity
  · by_cases hmk : Fintype.card W < Fintype.card V
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hmk, Nat.cast_zero, div_zero, div_zero, sub_self,
        abs_zero]
      positivity
    · have hmpos : 0 < Fintype.card W := Fintype.card_pos_iff.mpr ⟨w⟩
      obtain ⟨k', hk⟩ := Nat.exists_eq_succ_of_ne_zero hk0
      obtain ⟨m', hm⟩ := Nat.exists_eq_succ_of_ne_zero hmpos.ne'
      let S : Finset (V ↪ W) := univ.filter fun ψ ↦ ∃ v, ψ v = w
      have hsdiff : P G \ S = P G' \ S := by
        rw [Finset.ext_iff]
        intro ψ
        simp only [S, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, not_exists]
        exact ⟨fun ⟨h1, hw⟩ ↦ ⟨(hagree ψ hw).1 h1, hw⟩,
          fun ⟨h1, hw⟩ ↦ ⟨(hagree ψ hw).2 h1, hw⟩⟩
      have hG := card_sdiff_add_card_inter (P G) S
      have hG' := card_sdiff_add_card_inter (P G') S
      have hGS : #(P G ∩ S) ≤ #S := card_le_card inter_subset_right
      have hG'S : #(P G' ∩ S) ≤ #S := card_le_card inter_subset_right
      let e (v : V) : {ψ : V ↪ W // ψ v = w} ≃ ({u : V // u ≠ v} ↪ {y : W // y ≠ w}) :=
        { toFun := fun ⟨ψ, hψ⟩ ↦
            ⟨fun u ↦ ⟨ψ u.1, fun h ↦ u.2 (ψ.injective (h.trans hψ.symm))⟩,
              fun _ _ h ↦ Subtype.ext (ψ.injective (congrArg Subtype.val h))⟩
          invFun := fun φ ↦
            ⟨⟨fun u ↦ if hu : u = v then w else (φ ⟨u, hu⟩).1, fun u₁ u₂ h ↦ by
              dsimp only at h
              split_ifs at h with h₁ h₂
              · exact h₁.trans h₂.symm
              · exact ((φ ⟨u₂, h₂⟩).2 h.symm).elim
              · exact ((φ ⟨u₁, h₁⟩).2 h).elim
              · exact congrArg Subtype.val (φ.injective (Subtype.ext h))⟩,
             by simp⟩
          left_inv := fun ⟨ψ, hψ⟩ ↦ by
            ext u
            by_cases hu : u = v
            · simp [hu, hψ]
            · simp [hu]
              rfl
          right_inv := fun φ ↦ by ext ⟨u, hu⟩; simp [hu] }
      have hfib (v : V) : #(univ.filter fun ψ : V ↪ W ↦ ψ v = w) = m'.descFactorial k' := by
        rw [← Fintype.card_subtype, Fintype.card_congr (e v), Fintype.card_embedding_eq]
        have hV1 : Fintype.card {u : V // u ≠ v} = k' := by
          rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hk]; omega
        have hW1 : Fintype.card {y : W // y ≠ w} = m' := by
          rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hm]; omega
        rw [hV1, hW1]
      have hSle : #S ≤ Fintype.card V * m'.descFactorial k' := by
        have hunion : S = univ.biUnion fun v : V ↦ univ.filter fun ψ : V ↪ W ↦ ψ v = w := by
          ext ψ; simp [S]
        rw [hunion]
        refine card_biUnion_le.trans ?_
        simp_rw [hfib, sum_const, card_univ, smul_eq_mul, le_refl]
      have hdesc : (Fintype.card W).descFactorial (Fintype.card V) =
          Fintype.card W * m'.descFactorial k' := by rw [hm, hk, Nat.succ_descFactorial_succ]
      have hSbound : (#S : ℝ) * Fintype.card W ≤
          Fintype.card V * ((Fintype.card W).descFactorial (Fintype.card V) : ℝ) := by
        exact_mod_cast (by
          rw [hdesc]
          calc #S * Fintype.card W ≤ (Fintype.card V * m'.descFactorial k') * Fintype.card W :=
                Nat.mul_le_mul_right _ hSle
            _ = Fintype.card V * (Fintype.card W * m'.descFactorial k') := by ring)
      have hdpos : (0 : ℝ) < ((Fintype.card W).descFactorial (Fintype.card V) : ℝ) := by
        exact_mod_cast Nat.descFactorial_pos.mpr (not_lt.mp hmk)
      have hmR : (0 : ℝ) < Fintype.card W := by exact_mod_cast hmpos
      rw [← hG, ← hG', hsdiff, ← sub_div, abs_div, abs_of_pos hdpos, div_le_div_iff₀ hdpos hmR]
      push_cast
      have habs : |(#(P G' \ S) + #(P G ∩ S) : ℝ) - (#(P G' \ S) + #(P G' ∩ S))| ≤ #S := by
        rw [add_sub_add_left_eq_sub, abs_le]
        constructor <;>
          linarith [(Nat.cast_le (α := ℝ)).mpr hGS, (Nat.cast_le (α := ℝ)).mpr hG'S,
            (Nat.cast_nonneg (α := ℝ) #(P G ∩ S)), (Nat.cast_nonneg (α := ℝ) #(P G' ∩ S))]
      calc
        |(#(P G' \ S) + #(P G ∩ S) : ℝ) - (#(P G' \ S) + #(P G' ∩ S))| * Fintype.card W
            ≤ #S * Fintype.card W := mul_le_mul_of_nonneg_right habs hmR.le
        _ ≤ Fintype.card V * ((Fintype.card W).descFactorial (Fintype.card V) : ℝ) := hSbound

/-- **One-vertex oscillation of injective homomorphism density.** If two host graphs `G` and
`G'` on `W` agree on every pair of vertices avoiding `w`, then
`|injHomDensity F G - injHomDensity F G'| ≤ |V(F)| / |W|`. -/
theorem abs_injHomDensity_sub_le_of_adj_iff {V W : Type*} [Fintype V] [Fintype W]
    (F : SimpleGraph V) {G G' : SimpleGraph W} (w : W)
    (h : ∀ a b, a ≠ w → b ≠ w → (G.Adj a b ↔ G'.Adj a b)) :
    |injHomDensity F G - injHomDensity F G'| ≤ (Fintype.card V : ℝ) / Fintype.card W := by
  classical
  let P : SimpleGraph W → Finset (V ↪ W) := fun H ↦
    univ.filter fun ψ ↦ ∀ a b, F.Adj a b → H.Adj (ψ a) (ψ b)
  have hcard (H : SimpleGraph W) :
      (Nat.card {φ : F →g H // Function.Injective φ} : ℝ) = #(P H) := by
    let e : {φ : F →g H // Function.Injective φ} ≃
        {ψ : V ↪ W // ∀ a b, F.Adj a b → H.Adj (ψ a) (ψ b)} :=
      { toFun := fun ⟨φ, hφ⟩ ↦ ⟨⟨φ, hφ⟩, fun a b hab ↦ φ.map_rel hab⟩
        invFun := fun ⟨ψ, hψ⟩ ↦ ⟨⟨ψ, fun {a b} hab ↦ hψ a b hab⟩, ψ.injective⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [injHomDensity_def, injHomDensity_def, hcard, hcard]
  refine abs_embedding_card_div_sub_le P w fun ψ hw ↦ ?_
  simp only [P, mem_filter, mem_univ, true_and]
  exact ⟨fun hψ a b hab ↦ (h _ _ (hw a) (hw b)).mp (hψ a b hab),
    fun hψ a b hab ↦ (h _ _ (hw a) (hw b)).mpr (hψ a b hab)⟩

/-- **One-vertex oscillation of finite induced homomorphism density.** If two host graphs `G` and
`G'` on `W` agree on every pair of vertices avoiding `w`, then
`|indHomDensityFin F G - indHomDensityFin F G'| ≤ |V(F)| / |W|`. -/
theorem abs_indHomDensityFin_sub_le_of_adj_iff {V W : Type*} [Fintype V] [Fintype W]
    (F : SimpleGraph V) {G G' : SimpleGraph W} (w : W)
    (h : ∀ a b, a ≠ w → b ≠ w → (G.Adj a b ↔ G'.Adj a b)) :
    |indHomDensityFin F G - indHomDensityFin F G'| ≤ (Fintype.card V : ℝ) / Fintype.card W := by
  classical
  let P : SimpleGraph W → Finset (V ↪ W) := fun H ↦
    univ.filter fun ψ ↦ ∀ a b, F.Adj a b ↔ H.Adj (ψ a) (ψ b)
  have hcard (H : SimpleGraph W) :
      (Nat.card {ψ : V ↪ W // ∀ a b, F.Adj a b ↔ H.Adj (ψ a) (ψ b)} : ℝ) = #(P H) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [indHomDensityFin_eq_card_adj_iff_div, indHomDensityFin_eq_card_adj_iff_div, hcard, hcard]
  refine abs_embedding_card_div_sub_le P w fun ψ hw ↦ ?_
  simp only [P, mem_filter, mem_univ, true_and]
  exact ⟨fun hψ a b ↦ (hψ a b).trans (h _ _ (hw a) (hw b)),
    fun hψ a b ↦ (hψ a b).trans (h _ _ (hw a) (hw b)).symm⟩

end SimpleGraph

namespace DenseGraphLimits
open SimpleGraph TauCeti.DenseGraphLimits

/-- Changing one exposed vertex coordinate moves `injHomDensity` by at most `|V(F)| / n`. -/
theorem abs_injHomDensity_exposedSample_update_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {V : Type*} [Fintype V] (F : SimpleGraph V) (W : Graphon Ω μ)
    {n : ℕ} (x : Fin n → Ω × (Fin n → ℝ)) (i : Fin n) (y : Ω × (Fin n → ℝ)) :
    |injHomDensity F (exposedSample W (Function.update x i y)) -
        injHomDensity F (exposedSample W x)| ≤ (Fintype.card V : ℝ) / n := by
  simpa using abs_injHomDensity_sub_le_of_adj_iff F i
    fun a b ha hb ↦ exposedSample_update_adj_iff W x i y ha hb

/-- Changing one exposed vertex coordinate moves `indHomDensityFin` by at most `|V(F)| / n`. -/
theorem abs_indHomDensityFin_exposedSample_update_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {V : Type*} [Fintype V] (F : SimpleGraph V)
    (W : Graphon Ω μ) {n : ℕ} (x : Fin n → Ω × (Fin n → ℝ)) (i : Fin n)
    (y : Ω × (Fin n → ℝ)) :
    |indHomDensityFin F (exposedSample W (Function.update x i y)) -
        indHomDensityFin F (exposedSample W x)| ≤ (Fintype.card V : ℝ) / n := by
  simpa using abs_indHomDensityFin_sub_le_of_adj_iff F i
    fun a b ha hb ↦ exposedSample_update_adj_iff W x i y ha hb

private lemma coe_mul_toNNReal_div_two_sq (q n : ℕ) :
    ((n : ℝ≥0) * (Real.toNNReal ((q : ℝ) / n) / 2) ^ 2) =
      Real.toNNReal ((q : ℝ) ^ 2 / (4 * n)) := by
  ext; push_cast
  rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity)]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · field_simp; ring

private theorem hasSubgaussianMGF_sampleGraph_sub_integral {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (W : Graphon Ω μ) {n q : ℕ}
    (g : SimpleGraph (Fin n) → ℝ)
    (hosc : ∀ (x : Fin n → Ω × (Fin n → ℝ)) (i : Fin n) (y : Ω × (Fin n → ℝ)),
      |g (exposedSample W (Function.update x i y)) - g (exposedSample W x)| ≤ (q : ℝ) / n) :
    HasSubgaussianMGF (fun G ↦ g G - ∫ H, g H ∂sampleGraph W n)
      (Real.toNNReal ((q : ℝ) ^ 2 / (4 * n))) (sampleGraph W n) := by
  let ν : Measure (Ω × (Fin n → ℝ)) :=
    μ.prod (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1)
  let f : (Fin n → Ω × (Fin n → ℝ)) → ℝ := fun x ↦ g (exposedSample W x)
  have hsub := TauCeti.Probability.hasSubgaussianMGF_of_bounded_differences_fin (fun _ ↦ ν) f
    ((measurable_of_finite g).comp (measurable_exposedSample W)) ((q : ℝ) / n) hosc
  have hν : Measure.pi (fun _ : Fin n ↦ ν) = exposureMeasure μ n := by
    simp only [ν, exposureMeasure_def]
  rw [hν, coe_mul_toNNReal_div_two_sq] at hsub
  have hint : ∫ y, f y ∂exposureMeasure μ n = ∫ H, g H ∂sampleGraph W n := by
    rw [← map_exposedSample W n, integral_map (measurable_exposedSample W).aemeasurable
      (measurable_of_finite g).aestronglyMeasurable]
  refine ⟨fun _ ↦ Integrable.of_finite, fun t ↦ ?_⟩
  rw [← map_exposedSample W n, mgf_map (measurable_exposedSample W).aemeasurable
    (measurable_of_finite _).aestronglyMeasurable]
  simpa [Function.comp_def, f, hint] using hsub.mgf_le t

/-- **McDiarmid sub-Gaussianity for sampled injective homomorphism density.** For `|V(F)| ≤ n`,
`injHomDensity F G - homDensity F W` has sub-Gaussian MGF with variance proxy
`|V(F)|^2 / (4 * n)` under `sampleGraph W n`. -/
theorem hasSubgaussianMGF_injHomDensity_sampleGraph {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (W : Graphon Ω μ) {V : Type*} [Fintype V]
    (F : SimpleGraph V) [DecidableRel F.Adj] {n : ℕ} (hVn : Fintype.card V ≤ n) :
    HasSubgaussianMGF (fun G ↦ injHomDensity F G - homDensity F W)
      (Real.toNNReal ((Fintype.card V : ℝ) ^ 2 / (4 * n))) (sampleGraph W n) := by
  have h := hasSubgaussianMGF_sampleGraph_sub_integral W (n := n) (q := Fintype.card V)
    (injHomDensity F) (abs_injHomDensity_exposedSample_update_le F W)
  simpa only [integral_injHomDensity_sampleGraph W F hVn] using h

/-- **McDiarmid sub-Gaussianity for sampled finite induced homomorphism density.** For `|V(F)| ≤ n`,
`indHomDensityFin F G - indHomDensity F W` has sub-Gaussian MGF with variance proxy
`|V(F)|^2 / (4 * n)` under `sampleGraph W n`. -/
theorem hasSubgaussianMGF_indHomDensityFin_sampleGraph {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (W : Graphon Ω μ) {V : Type*} [Fintype V]
    (F : SimpleGraph V) {n : ℕ} (hVn : Fintype.card V ≤ n) :
    HasSubgaussianMGF (fun G ↦ indHomDensityFin F G - indHomDensity F W)
      (Real.toNNReal ((Fintype.card V : ℝ) ^ 2 / (4 * n))) (sampleGraph W n) := by
  have h := hasSubgaussianMGF_sampleGraph_sub_integral W (n := n) (q := Fintype.card V)
    (indHomDensityFin F) (abs_indHomDensityFin_exposedSample_update_le F W)
  simpa only [integral_indHomDensityFin_sampleGraph W F hVn] using h

private theorem sampleGraph_concentration_of_hasSubgaussianMGF {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (W : Graphon Ω μ) {n q : ℕ}
    (g : SimpleGraph (Fin n) → ℝ) (v : ℝ)
    (hg0 : ∀ G, 0 ≤ g G) (hg1 : ∀ G, g G ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (hsub : q ≤ n →
      HasSubgaussianMGF (fun G ↦ g G - v) (Real.toNNReal ((q : ℝ) ^ 2 / (4 * n)))
        (sampleGraph W n))
    {ε : ℝ} (hε : 0 ≤ ε) :
    ((sampleGraph W n) {G | ε ≤ |g G - v|}).toReal ≤
      2 * Real.exp (-(2 * ε ^ 2 * n) / (q : ℝ) ^ 2) := by
  rw [← Measure.real_def]
  by_cases hε1 : 1 < ε
  · have hset : {G : SimpleGraph (Fin n) | ε ≤ |g G - v|} = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr fun G hG ↦ ?_
      rw [Set.mem_ofPred_eq] at hG
      have hdiff : |g G - v| ≤ 1 := abs_le.mpr ⟨by linarith [hg0 G, hv1], by linarith [hg1 G, hv0]⟩
      linarith
    rw [hset, measureReal_empty]; positivity
  · have hεle1 : ε ≤ 1 := not_lt.mp hε1
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · calc (sampleGraph W n).real {G | ε ≤ |g G - v|}
          ≤ (sampleGraph W n).real Set.univ := measureReal_mono (Set.subset_univ _)
        _ = 1 := by simp
        _ ≤ 2 * Real.exp (-(2 * ε ^ 2 * n) / ((0 : ℕ) : ℝ) ^ 2) := by norm_num
    · by_cases hqn : q ≤ n
      · have hnpos : 0 < n := hq.trans_le hqn
        have hcpos : (0 : ℝ≥0) < Real.toNNReal ((q : ℝ) ^ 2 / (4 * n)) := by
          change (0 : ℝ) < (Real.toNNReal ((q : ℝ) ^ 2 / (4 * n)) : ℝ)
          rw [Real.coe_toNNReal _ (by positivity)]; positivity
        have htail := (hsub hqn).measure_abs_ge_le hcpos hε
        have hexp : -ε ^ 2 / (2 * (Real.toNNReal ((q : ℝ) ^ 2 / (4 * n)) : ℝ)) =
            -(2 * ε ^ 2 * n) / (q : ℝ) ^ 2 := by
          rw [Real.coe_toNNReal _ (by positivity)]
          have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
          have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hnpos.ne'
          field_simp; ring
        simpa only [hexp] using htail
      · have hnq : n + 1 ≤ q := Nat.lt_of_not_ge hqn
        have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
        have hnR : (n : ℝ) ≤ (q : ℝ) - 1 := by
          have : (n + 1 : ℝ) ≤ q := by exact_mod_cast hnq
          linarith
        have hnum : 2 * ε ^ 2 * n ≤ (q : ℝ) ^ 2 / 2 := by
          have hεsq : ε ^ 2 ≤ 1 := by nlinarith
          have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          nlinarith [sq_nonneg ((q : ℝ) - 2)]
        have hexp_ge : -(1 / 2 : ℝ) ≤ -(2 * ε ^ 2 * n) / (q : ℝ) ^ 2 := by
          rw [neg_div, neg_le_neg_iff, div_le_iff₀ (sq_pos_of_pos hqR)]; linarith
        have hexp12 : Real.exp (1 / 2 : ℝ) < 2 :=
          (Real.exp_bound_div_one_sub_of_interval' (x := 1 / 2)
            (by norm_num) (by norm_num)).trans_eq (by norm_num)
        have hone_le : (1 : ℝ) ≤ 2 * Real.exp (-(1 / 2 : ℝ)) := by
          rw [Real.exp_neg, ← div_eq_mul_inv, one_le_div (Real.exp_pos _)]; exact hexp12.le
        calc (sampleGraph W n).real {G | ε ≤ |g G - v|}
            ≤ (sampleGraph W n).real Set.univ := measureReal_mono (Set.subset_univ _)
          _ = 1 := by simp
          _ ≤ 2 * Real.exp (-(1 / 2 : ℝ)) := hone_le
          _ ≤ 2 * Real.exp (-(2 * ε ^ 2 * n) / (q : ℝ) ^ 2) := by gcongr

/-- **Bias-free exponential concentration for sampled injective homomorphism density.**
Unconditionally for every `n : ℕ` and `0 ≤ ε`,
$\mathbb{P}(|t_0(F, G(n, W)) - t(F, W)| \ge \varepsilon) \le
2 \exp(-2 \varepsilon^2 n / |V(F)|^2)$. -/
theorem sampleGraph_injHomDensity_concentration {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {V : Type*} [Fintype V]
    (F : SimpleGraph V) [DecidableRel F.Adj] (W : Graphon Ω μ) {n : ℕ} {ε : ℝ}
    (hε : 0 ≤ ε) :
    ((sampleGraph W n) {G | ε ≤ |injHomDensity F G - homDensity F W|}).toReal ≤
      2 * Real.exp (-(2 * ε ^ 2 * n) / (Fintype.card V : ℝ) ^ 2) :=
  sampleGraph_concentration_of_hasSubgaussianMGF W (injHomDensity F) (homDensity F W)
    (fun G ↦ injHomDensity_nonneg F G) (fun G ↦ injHomDensity_le_one F G)
    (homDensity_nonneg F W) (homDensity_le_one F W)
    (fun hVn ↦ hasSubgaussianMGF_injHomDensity_sampleGraph W F hVn) hε

/-- **Bias-free exponential concentration for sampled finite induced homomorphism density.**
Unconditionally for every `n : ℕ` and `0 ≤ ε`,
$\mathbb{P}(|t_{\mathrm{ind}}(F, G(n, W)) - t_{\mathrm{ind}}(F, W)| \ge \varepsilon) \le
2 \exp(-2 \varepsilon^2 n / |V(F)|^2)$. -/
theorem sampleGraph_indHomDensityFin_concentration {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {V : Type*} [Fintype V]
    (F : SimpleGraph V) (W : Graphon Ω μ) {n : ℕ} {ε : ℝ} (hε : 0 ≤ ε) :
    ((sampleGraph W n) {G | ε ≤ |indHomDensityFin F G - indHomDensity F W|}).toReal ≤
      2 * Real.exp (-(2 * ε ^ 2 * n) / (Fintype.card V : ℝ) ^ 2) :=
  sampleGraph_concentration_of_hasSubgaussianMGF W (indHomDensityFin F) (indHomDensity F W)
    (fun G ↦ indHomDensityFin_nonneg F G) (fun G ↦ indHomDensityFin_le_one F G)
    (indHomDensity_nonneg F W) (indHomDensity_le_one F W)
    (fun hVn ↦ hasSubgaussianMGF_indHomDensityFin_sampleGraph W F hVn) hε

/-! ### 5. Variance, mean-squared error, and Chebyshev inequalities -/

private theorem sampleGraph_variance_le_of_osc {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (W : Graphon Ω μ) {n q : ℕ} (g : SimpleGraph (Fin n) → ℝ)
    (hosc : ∀ (x : Fin n → Ω × (Fin n → ℝ)) (i : Fin n) (y : Ω × (Fin n → ℝ)),
      |g (exposedSample W (Function.update x i y)) - g (exposedSample W x)| ≤ (q : ℝ) / n) :
    Var[g; sampleGraph W n] ≤ (q : ℝ) ^ 2 / (4 * n) := by
  have hvar := (hasSubgaussianMGF_sampleGraph_sub_integral W g hosc).variance_le
  rwa [variance_sub_const (measurable_of_finite g).aestronglyMeasurable,
    Real.coe_toNNReal _ (by positivity)] at hvar

/-- Variance bound `Var[injHomDensity F; sampleGraph W n] ≤ |V(F)|^2 / (4 * n)` valid for all
`n : ℕ`. -/
theorem sampleGraph_injHomDensity_variance_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {V : Type*} [Fintype V] (F : SimpleGraph V)
    (W : Graphon Ω μ) (n : ℕ) :
    Var[injHomDensity F; sampleGraph W n] ≤ (Fintype.card V : ℝ) ^ 2 / (4 * n) :=
  sampleGraph_variance_le_of_osc W (injHomDensity F)
    (abs_injHomDensity_exposedSample_update_le F W)

/-- Variance bound `Var[indHomDensityFin F; sampleGraph W n] ≤ |V(F)|^2 / (4 * n)` valid for
all `n : ℕ`. -/
theorem sampleGraph_indHomDensityFin_variance_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {V : Type*} [Fintype V] (F : SimpleGraph V)
    (W : Graphon Ω μ) (n : ℕ) :
    Var[indHomDensityFin F; sampleGraph W n] ≤ (Fintype.card V : ℝ) ^ 2 / (4 * n) :=
  sampleGraph_variance_le_of_osc W (indHomDensityFin F)
    (abs_indHomDensityFin_exposedSample_update_le F W)

/-- Variance bound `Var[homDensityFin F; sampleGraph W n] ≤ |V(F)|^2 / (4 * n)` valid for all
`n : ℕ`. -/
theorem sampleGraph_homDensityFin_variance_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {V : Type*} [Fintype V] (F : SimpleGraph V)
    (W : Graphon Ω μ) (n : ℕ) :
    Var[homDensityFin F; sampleGraph W n] ≤ (Fintype.card V : ℝ) ^ 2 / (4 * n) :=
  sampleGraph_variance_le_of_osc W (homDensityFin F)
    (abs_homDensityFin_exposedSample_update_le F W)

/-- Mean-squared error of `injHomDensity F` under `sampleGraph W n` for `|V(F)| ≤ n`. -/
theorem sampleGraph_injHomDensity_second_moment_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {V : Type*} [Fintype V]
    (F : SimpleGraph V) [DecidableRel F.Adj] (W : Graphon Ω μ) {n : ℕ}
    (hVn : Fintype.card V ≤ n) :
    ∫ G, (injHomDensity F G - homDensity F W) ^ 2 ∂sampleGraph W n ≤
      (Fintype.card V : ℝ) ^ 2 / (4 * n) := by
  have hsq := (hasSubgaussianMGF_injHomDensity_sampleGraph W F hVn).integral_sq_le
  rwa [Real.coe_toNNReal _ (by positivity)] at hsq

/-- Mean-squared error of `indHomDensityFin F` under `sampleGraph W n` for `|V(F)| ≤ n`. -/
theorem sampleGraph_indHomDensityFin_second_moment_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {V : Type*} [Fintype V]
    (F : SimpleGraph V) (W : Graphon Ω μ) {n : ℕ} (hVn : Fintype.card V ≤ n) :
    ∫ G, (indHomDensityFin F G - indHomDensity F W) ^ 2 ∂sampleGraph W n ≤
      (Fintype.card V : ℝ) ^ 2 / (4 * n) := by
  have hsq := (hasSubgaussianMGF_indHomDensityFin_sampleGraph W F hVn).integral_sq_le
  rwa [Real.coe_toNNReal _ (by positivity)] at hsq

private lemma integral_sub_sq_eq_variance_add_sq {α : Type*} [MeasurableSpace α] [Finite α]
    [MeasurableSingletonClass α] (P : Measure α) [IsProbabilityMeasure P] (g : α → ℝ) (t : ℝ) :
    ∫ x, (g x - t) ^ 2 ∂P = Var[g; P] + ((∫ x, g x ∂P) - t) ^ 2 := by
  let m : ℝ := ∫ x, g x ∂P
  have hexp : (fun x ↦ (g x - t) ^ 2) =
      fun x ↦ (g x - m) ^ 2 + (2 * (m - t) * (g x - m) + (m - t) ^ 2) := by ext x; ring
  have hzero : ∫ x, (g x - m) ∂P = 0 := by
    rw [integral_sub Integrable.of_finite (integrable_const m), integral_const, probReal_univ,
      smul_eq_mul, one_mul, sub_self]
  rw [hexp, integral_add Integrable.of_finite Integrable.of_finite,
    integral_add Integrable.of_finite (integrable_const _), integral_const_mul, hzero, mul_zero,
    zero_add, integral_const, probReal_univ, smul_eq_mul, one_mul,
    variance_eq_integral (measurable_of_finite g).aemeasurable]

/-- **Mean-squared error of `homDensityFin F`** under `sampleGraph W n` for `|V(F)| ≤ n`,
decomposing into McDiarmid variance `|V(F)|^2 / (4 * n)` and squared collision bias
`(\binom{|V(F)|}{2} / n)^2`. -/
theorem sampleGraph_homDensityFin_second_moment_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {V : Type*} [Fintype V]
    (F : SimpleGraph V) [DecidableRel F.Adj] (W : Graphon Ω μ) {n : ℕ}
    (hVn : Fintype.card V ≤ n) :
    ∫ G, (homDensityFin F G - homDensity F W) ^ 2 ∂sampleGraph W n ≤
      (Fintype.card V : ℝ) ^ 2 / (4 * n) + (((Fintype.card V).choose 2 : ℝ) / n) ^ 2 := by
  rw [integral_sub_sq_eq_variance_add_sq]
  have hvar := sampleGraph_homDensityFin_variance_le F W n
  have hbias : ((∫ G, homDensityFin F G ∂sampleGraph W n) - homDensity F W) ^ 2 ≤
      (((Fintype.card V).choose 2 : ℝ) / n) ^ 2 := by
    rw [← sq_abs]
    gcongr
    exact F.abs_integral_homDensityFin_sampleGraph_sub_le W hVn
  exact add_le_add hvar hbias

private theorem sampleGraph_chebyshev_of_second_moment {α : Type*} [MeasurableSpace α] [Finite α]
    [MeasurableSingletonClass α] (P : Measure α) [IsFiniteMeasure P] (f : α → ℝ) {b ε : ℝ}
    (hε : 0 < ε) (h2 : ∫ x, (f x) ^ 2 ∂P ≤ b) :
    (P {x | ε ≤ |f x|}).toReal ≤ b / ε ^ 2 := by
  rw [← Measure.real_def]
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := P)
    (Filter.Eventually.of_forall fun x ↦ sq_nonneg (f x)) Integrable.of_finite (ε ^ 2)
  have hsub : {x | ε ≤ |f x|} ⊆ {x | ε ^ 2 ≤ (f x) ^ 2} := fun x hx ↦ by
    rw [Set.mem_ofPred_eq] at hx ⊢
    rw [← sq_abs (f x)]
    exact pow_le_pow_left₀ hε.le hx 2
  have hle : ε ^ 2 * P.real {x | ε ≤ |f x|} ≤ b := calc
    ε ^ 2 * P.real {x | ε ≤ |f x|}
        ≤ ε ^ 2 * P.real {x | ε ^ 2 ≤ (f x) ^ 2} :=
          mul_le_mul_of_nonneg_left (measureReal_mono hsub (measure_ne_top P _)) (sq_nonneg ε)
    _ ≤ ∫ x, (f x) ^ 2 ∂P := hmarkov
    _ ≤ b := h2
  exact (le_div_iff₀' (sq_pos_of_pos hε)).2 hle

/-- **Chebyshev tail bound for `injHomDensity F`** under `sampleGraph W n` when `|V(F)| ≤ n`. -/
theorem sampleGraph_injHomDensity_chebyshev {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {V : Type*} [Fintype V] (F : SimpleGraph V) [DecidableRel F.Adj]
    (W : Graphon Ω μ) {n : ℕ} (hVn : Fintype.card V ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ((sampleGraph W n) {G | ε ≤ |injHomDensity F G - homDensity F W|}).toReal ≤
      (Fintype.card V : ℝ) ^ 2 / (4 * n * ε ^ 2) := by
  simpa only [div_div] using sampleGraph_chebyshev_of_second_moment (sampleGraph W n)
    (fun G ↦ injHomDensity F G - homDensity F W) hε
    (sampleGraph_injHomDensity_second_moment_le F W hVn)

/-- **Chebyshev tail bound for `indHomDensityFin F`** under `sampleGraph W n` when
`|V(F)| ≤ n`. -/
theorem sampleGraph_indHomDensityFin_chebyshev {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {V : Type*} [Fintype V] (F : SimpleGraph V) (W : Graphon Ω μ)
    {n : ℕ} (hVn : Fintype.card V ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ((sampleGraph W n) {G | ε ≤ |indHomDensityFin F G - indHomDensity F W|}).toReal ≤
      (Fintype.card V : ℝ) ^ 2 / (4 * n * ε ^ 2) := by
  simpa only [div_div] using sampleGraph_chebyshev_of_second_moment (sampleGraph W n)
    (fun G ↦ indHomDensityFin F G - indHomDensity F W) hε
    (sampleGraph_indHomDensityFin_second_moment_le F W hVn)

/-- **Chebyshev tail bound for `homDensityFin F`** under `sampleGraph W n` when `|V(F)| ≤ n`. -/
theorem sampleGraph_homDensityFin_chebyshev {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {V : Type*} [Fintype V] (F : SimpleGraph V) [DecidableRel F.Adj]
    (W : Graphon Ω μ) {n : ℕ} (hVn : Fintype.card V ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ((sampleGraph W n) {G | ε ≤ |homDensityFin F G - homDensity F W|}).toReal ≤
      ((Fintype.card V : ℝ) ^ 2 / (4 * n) + (((Fintype.card V).choose 2 : ℝ) / n) ^ 2) /
        ε ^ 2 :=
  sampleGraph_chebyshev_of_second_moment (sampleGraph W n)
    (fun G ↦ homDensityFin F G - homDensity F W) hε
    (sampleGraph_homDensityFin_second_moment_le F W hVn)

/-! ### 6. Summable tails and almost-sure convergence under `infiniteSampleLaw` -/

private theorem tsum_sampleGraph_tail_ne_top_of_concentration {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (W : Graphon Ω μ) {q : ℕ} (hq : 0 < q)
    (g : ∀ n : ℕ, SimpleGraph (Fin n) → ℝ) (v : ℝ) {ε : ℝ} (hε : 0 < ε)
    (hconc : ∀ n : ℕ,
      ((sampleGraph W n) {G | ε ≤ |g n G - v|}).toReal ≤
        2 * Real.exp (-(2 * ε ^ 2 * n) / (q : ℝ) ^ 2)) :
    (∑' n : ℕ, (sampleGraph W (n + 1)) {G | ε ≤ |g (n + 1) G - v|}) ≠ ⊤ := by
  let c : ℝ := -(2 * ε ^ 2) / (q : ℝ) ^ 2
  have hc : c < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos zero_lt_two (sq_pos_of_pos hε)))
    (sq_pos_of_pos (Nat.cast_pos.mpr hq))
  have hgeom : Summable (fun n : ℕ ↦ 2 * Real.exp ((n : ℝ) * c)) :=
    (Real.summable_exp_nat_mul_iff.mpr hc).mul_left 2
  let a : ℕ → ℝ := fun n ↦ ((sampleGraph W (n + 1)) {G | ε ≤ |g (n + 1) G - v|}).toReal
  let b : ℕ → ℝ := fun n ↦ 2 * Real.exp (((n + 1 : ℕ) : ℝ) * c)
  have hb : Summable b := (summable_nat_add_iff 1).2 hgeom
  have hab : ∀ n : ℕ, ‖a n‖ ≤ b n := fun n ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    convert hconc (n + 1) using 2
    dsimp only [c]; push_cast; ring_nf
  have ha : Summable a := hb.of_norm_bounded hab
  have hnn : Summable fun n ↦
      ((sampleGraph W (n + 1)) {G | ε ≤ |g (n + 1) G - v|}).toNNReal := by
    simpa only [a, ENNReal.toNNReal_toReal_eq] using ha.toNNReal
  have hsum := ENNReal.tsum_coe_ne_top_iff_summable.2 hnn
  convert hsum using 1
  simp only [ENNReal.coe_toNNReal (measure_ne_top _ _)]

/-- For any finite pattern `F` and `ε > 0`, the upper-tail probabilities of `injHomDensity`
under `sampleGraph W (n + 1)` are summable. -/
theorem tsum_sampleGraph_injHomDensity_tail_ne_top {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {V : Type*} [Fintype V]
    (F : SimpleGraph V) [DecidableRel F.Adj] (W : Graphon Ω μ) {ε : ℝ} (hε : 0 < ε) :
    (∑' n : ℕ, (sampleGraph W (n + 1))
      {G | ε ≤ |injHomDensity F G - homDensity F W|}) ≠ ⊤ := by
  rcases Nat.eq_zero_or_pos (Fintype.card V) with hq | hq
  · have hV : IsEmpty V := Fintype.card_eq_zero_iff.mp hq
    have hevent (n : ℕ) :
        {G : SimpleGraph (Fin (n + 1)) | ε ≤ |injHomDensity F G - homDensity F W|} = ∅ := by
      ext G
      have hedge : F.edgeFinset = ∅ := by ext e; exact isEmptyElim e
      have huniq : Unique {φ : F →g G // Function.Injective φ} :=
        ⟨⟨⟨isEmptyElim, fun {a} ↦ isEmptyElim a⟩, fun a ↦ isEmptyElim a⟩,
          fun φ ↦ Subtype.ext (by ext v; exact isEmptyElim v)⟩
      have hfin : injHomDensity F G = 1 := by
        rw [injHomDensity_def, Nat.card_unique, Fintype.card_eq_zero (α := V),
          Nat.descFactorial_zero, Nat.cast_one, div_one]
      have hgraphon : homDensity F W = 1 := by simp [homDensity_def, hedge]
      simp only [hfin, hgraphon, sub_self, abs_zero, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
        iff_false, not_le, hε]
    simp_rw [hevent, measure_empty]; simp
  · exact tsum_sampleGraph_tail_ne_top_of_concentration W hq
      (fun n G ↦ injHomDensity F G) (homDensity F W) hε
      (fun n ↦ sampleGraph_injHomDensity_concentration F W hε.le)

/-- For any finite pattern `F` and `ε > 0`, the upper-tail probabilities of `indHomDensityFin`
under `sampleGraph W (n + 1)` are summable. -/
theorem tsum_sampleGraph_indHomDensityFin_tail_ne_top {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {V : Type*} [Fintype V]
    (F : SimpleGraph V) (W : Graphon Ω μ) {ε : ℝ} (hε : 0 < ε) :
    (∑' n : ℕ, (sampleGraph W (n + 1))
      {G | ε ≤ |indHomDensityFin F G - indHomDensity F W|}) ≠ ⊤ := by
  rcases Nat.eq_zero_or_pos (Fintype.card V) with hq | hq
  · have hV : IsEmpty V := Fintype.card_eq_zero_iff.mp hq
    have hevent (n : ℕ) :
        {G : SimpleGraph (Fin (n + 1)) | ε ≤ |indHomDensityFin F G - indHomDensity F W|} = ∅ := by
      ext G
      have hfin : indHomDensityFin F G = 1 := indHomDensityFin_of_isEmpty F G
      have hgraphon : indHomDensity F W = 1 := indHomDensity_subsingleton F W
      simp only [hfin, hgraphon, sub_self, abs_zero, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
        iff_false, not_le, hε]
    simp_rw [hevent, measure_empty]; simp
  · exact tsum_sampleGraph_tail_ne_top_of_concentration W hq
      (fun n G ↦ indHomDensityFin F G) (indHomDensity F W) hε
      (fun n ↦ sampleGraph_indHomDensityFin_concentration F W hε.le)

private theorem tendsto_density_infiniteSampleLaw_ae_of_tsum {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (W : Graphon Ω μ)
    (g : ∀ n : ℕ, SimpleGraph (Fin n) → ℝ) (v : ℝ)
    (htsum : ∀ {ε : ℝ}, 0 < ε →
      (∑' n : ℕ, (sampleGraph W (n + 1)) {G | ε ≤ |g (n + 1) G - v|}) ≠ ⊤) :
    ∀ᵐ G ∂infiniteSampleLaw W, Tendsto (fun n ↦ g n (G.restrictFin n)) atTop (𝓝 v) := by
  have htol (m : ℕ) : ∀ᵐ G ∂infiniteSampleLaw W, ∀ᶠ n in atTop,
      |g (n + 1) (G.restrictFin (n + 1)) - v| < 1 / ((m : ℝ) + 1) := by
    have hsum := htsum (Nat.one_div_pos_of_nat (n := m))
    simp_rw [← infiniteSampleLaw_map_restrictFin W,
      Measure.map_apply (SimpleGraph.measurable_restrictFin _) MeasurableSet.of_discrete] at hsum
    filter_upwards [ae_eventually_notMem hsum] with G hG
    filter_upwards [hG] with n hn
    simpa using hn
  filter_upwards [ae_all_iff.2 htol] with G hG
  rw [← tendsto_add_atTop_iff_nat 1, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  filter_upwards [hG m] with n hn
  rw [Real.dist_eq]
  exact hn.trans hm

/-- **Almost-sure convergence of sampled injective homomorphism density** for a fixed finite
pattern `F`. -/
theorem tendsto_injHomDensity_infiniteSampleLaw_ae {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (W : Graphon Ω μ) {V : Type*} [Fintype V]
    (F : SimpleGraph V) [DecidableRel F.Adj] :
    ∀ᵐ G ∂infiniteSampleLaw W,
      Tendsto (fun n ↦ injHomDensity F (G.restrictFin n)) atTop (𝓝 (homDensity F W)) :=
  tendsto_density_infiniteSampleLaw_ae_of_tsum W (fun _ G ↦ injHomDensity F G) (homDensity F W)
    fun hε ↦ tsum_sampleGraph_injHomDensity_tail_ne_top F W hε

/-- **Simultaneous almost-sure convergence of all sampled injective homomorphism densities.** -/
theorem tendsto_injHomDensity_infiniteSampleLaw_ae_forall {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (W : Graphon Ω μ) :
    ∀ᵐ G ∂infiniteSampleLaw W, ∀ (k : ℕ) (F : SimpleGraph (Fin k)) [DecidableRel F.Adj],
      Tendsto (fun n ↦ injHomDensity F (G.restrictFin n)) atTop (𝓝 (homDensity F W)) := by
  classical
  have h : ∀ᵐ G ∂infiniteSampleLaw W, ∀ (k : ℕ) (F : SimpleGraph (Fin k)),
      Tendsto (fun n ↦ injHomDensity F (G.restrictFin n)) atTop (𝓝 (homDensity F W)) :=
    ae_all_iff.2 fun k ↦ ae_all_iff.2 fun F ↦ tendsto_injHomDensity_infiniteSampleLaw_ae W F
  filter_upwards [h] with G hG k F _
  convert hG k F

/-- **Almost-sure convergence of sampled finite induced homomorphism density** for a fixed
finite pattern `F`. -/
theorem tendsto_indHomDensityFin_infiniteSampleLaw_ae {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (W : Graphon Ω μ) {V : Type*} [Fintype V]
    (F : SimpleGraph V) :
    ∀ᵐ G ∂infiniteSampleLaw W,
      Tendsto (fun n ↦ indHomDensityFin F (G.restrictFin n)) atTop (𝓝 (indHomDensity F W)) :=
  tendsto_density_infiniteSampleLaw_ae_of_tsum W (fun _ G ↦ indHomDensityFin F G)
    (indHomDensity F W) fun hε ↦ tsum_sampleGraph_indHomDensityFin_tail_ne_top F W hε

/-- **Simultaneous almost-sure convergence of all sampled finite induced homomorphism
densities.** -/
theorem tendsto_indHomDensityFin_infiniteSampleLaw_ae_forall {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (W : Graphon Ω μ) :
    ∀ᵐ G ∂infiniteSampleLaw W, ∀ (k : ℕ) (F : SimpleGraph (Fin k)),
      Tendsto (fun n ↦ indHomDensityFin F (G.restrictFin n)) atTop (𝓝 (indHomDensity F W)) :=
  ae_all_iff.2 fun k ↦ ae_all_iff.2 fun F ↦
    tendsto_indHomDensityFin_infiniteSampleLaw_ae W (V := Fin k) F

/-- **Simultaneous almost-sure convergence of induced densities of sampled step graphons.** -/
theorem tendsto_indHomDensity_finiteGraphGraphon_infiniteSampleLaw_ae_forall
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (W : Graphon Ω μ) :
    ∀ᵐ G ∂infiniteSampleLaw W, ∀ (k : ℕ) (F : SimpleGraph (Fin k)),
      Tendsto (fun n ↦ indHomDensity F (finiteGraphGraphon (G.restrictFin (n + 1)))) atTop
        (𝓝 (indHomDensity F W)) := by
  filter_upwards [tendsto_indHomDensityFin_infiniteSampleLaw_ae_forall W] with G hG k F
  have hfin : Tendsto (fun n ↦ indHomDensityFin F (G.restrictFin (n + 1))) atTop
      (𝓝 (indHomDensity F W)) := (tendsto_add_atTop_iff_nat 1).2 (hG k F)
  have hdiff : Tendsto (fun n ↦
      indHomDensity F (finiteGraphGraphon (G.restrictFin (n + 1))) -
        indHomDensityFin F (G.restrictFin (n + 1))) atTop (𝓝 0) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have hzero : Tendsto (fun n : ℕ ↦ ((Fintype.card (Fin k)).choose 2 : ℝ) / ((n + 1 : ℕ) : ℝ))
        atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) hzero
    rw [Real.dist_eq, sub_zero]
    exact abs_indHomDensity_finiteGraphGraphon_sub_indHomDensityFin_le F (Nat.succ_pos n)
      (G.restrictFin (n + 1))
  simpa using hfin.add hdiff

/-- **Combined almost-sure sampling theorem.** Under `infiniteSampleLaw W`, almost every infinite
sampled graph `G` has windows `G.restrictFin n` converging simultaneously in `homDensityFin`,
`injHomDensity`, `indHomDensityFin`, step-graphon `homDensity` and `indHomDensity`, and in
`cutDist` to `W`. -/
theorem infiniteSampleLaw_ae_tendsto_all_densities_and_cutDist {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (W : Graphon Ω μ) :
    ∀ᵐ G ∂infiniteSampleLaw W,
      (∀ (k : ℕ) (F : SimpleGraph (Fin k)) [DecidableRel F.Adj],
        Tendsto (fun n ↦ homDensityFin F (G.restrictFin n)) atTop (𝓝 (homDensity F W))) ∧
      (∀ (k : ℕ) (F : SimpleGraph (Fin k)) [DecidableRel F.Adj],
        Tendsto (fun n ↦ injHomDensity F (G.restrictFin n)) atTop (𝓝 (homDensity F W))) ∧
      (∀ (k : ℕ) (F : SimpleGraph (Fin k)),
        Tendsto (fun n ↦ indHomDensityFin F (G.restrictFin n)) atTop (𝓝 (indHomDensity F W))) ∧
      (∀ (k : ℕ) (F : SimpleGraph (Fin k)) [DecidableRel F.Adj],
        Tendsto (fun n ↦ homDensity F (finiteGraphGraphon (G.restrictFin (n + 1)))) atTop
          (𝓝 (homDensity F W))) ∧
      (∀ (k : ℕ) (F : SimpleGraph (Fin k)),
        Tendsto (fun n ↦ indHomDensity F (finiteGraphGraphon (G.restrictFin (n + 1)))) atTop
          (𝓝 (indHomDensity F W))) ∧
      Tendsto (fun n ↦ cutDist (finiteGraphGraphon (G.restrictFin n)) W) atTop (𝓝 0) := by
  filter_upwards [tendsto_homDensityFin_infiniteSampleLaw_ae_forall W,
    tendsto_injHomDensity_infiniteSampleLaw_ae_forall W,
    tendsto_indHomDensityFin_infiniteSampleLaw_ae_forall W,
    tendsto_homDensity_finiteGraphGraphon_infiniteSampleLaw_ae_forall W,
    tendsto_indHomDensity_finiteGraphGraphon_infiniteSampleLaw_ae_forall W,
    infiniteSampleLaw_ae_tendsto_cutDist W] with G h1 h2 h3 h4 h5 h6
  exact ⟨h1, h2, h3, h4, h5, h6⟩

end DenseGraphLimits

/-! ### 7. Concrete examples and separating witnesses -/

namespace SimpleGraph
open TauCeti.DenseGraphLimits

/-- Finite induced edge density in `G`: `#G.edgeFinset / (|V(G)| choose 2)`. -/
theorem indHomDensityFin_top_fin_two {W : Type*} [Fintype W] (G : SimpleGraph W)
    [DecidableRel G.Adj] :
    indHomDensityFin (⊤ : SimpleGraph (Fin 2)) G =
      #G.edgeFinset / ((Fintype.card W).choose 2 : ℝ) := by
  rw [indHomDensityFin_top, injHomDensity_top_fin_two]

/-- Finite induced non-edge density in `G` on at least two vertices:
`1 - #G.edgeFinset / (|V(G)| choose 2)`. -/
theorem indHomDensityFin_bot_fin_two {W : Type*} [Fintype W] (G : SimpleGraph W)
    [DecidableRel G.Adj] (hW : 2 ≤ Fintype.card W) :
    indHomDensityFin (⊥ : SimpleGraph (Fin 2)) G =
      1 - #G.edgeFinset / ((Fintype.card W).choose 2 : ℝ) := by
  classical
  have hsum := sum_indHomDensityFin_eq_one (V := Fin 2) (by simpa using hW) G
  have hfin2 : (Finset.univ : Finset (SimpleGraph (Fin 2))) = {⊥, ⊤} := by
    ext F
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    by_cases h : F.Adj 0 1
    · right; ext a b; fin_cases a <;> fin_cases b <;> simp [h, F.adj_comm]
    · left; ext a b; fin_cases a <;> fin_cases b <;> simp [h, F.adj_comm]
  have hne : (⊥ : SimpleGraph (Fin 2)) ≠ ⊤ := fun h ↦ by
    simpa using congrFun (congrFun (SimpleGraph.ext_iff.mp h) 0) 1
  rw [hfin2, Finset.sum_pair hne, indHomDensityFin_top_fin_two] at hsum
  linarith

/-- Finite induced triangle density in `G`: `#(G.cliqueFinset 3) / (|V(G)| choose 3)`. -/
theorem indHomDensityFin_top_fin_three {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] :
    indHomDensityFin (⊤ : SimpleGraph (Fin 3)) G =
      #(G.cliqueFinset 3) / ((Fintype.card W).choose 3 : ℝ) := by
  rw [indHomDensityFin_top, injHomDensity_top_fin_three]

/-- Concrete computation: the edgeless graph on `Fin 2` has induced density `0` in `K₃`. -/
theorem indHomDensityFin_bot_fin_two_top_fin_three :
    indHomDensityFin (⊥ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 3)) = 0 :=
  indHomDensityFin_bot_top_eq_zero (by norm_num) (Fin 3)

/-- Separating witness: `indHomDensityFin` is strictly distinct from `homDensityFin`. -/
theorem exists_indHomDensityFin_ne_homDensityFin :
    ∃ (F : SimpleGraph (Fin 2)) (G : SimpleGraph (Fin 3)),
      indHomDensityFin F G ≠ homDensityFin F G := by
  refine ⟨⊥, ⊤, ?_⟩
  rw [indHomDensityFin_bot_fin_two_top_fin_three, homDensityFin_bot_left]
  norm_num

/-- Separating witness: `indHomDensityFin` is strictly distinct from `injHomDensity`. -/
theorem exists_indHomDensityFin_ne_injHomDensity :
    ∃ (F : SimpleGraph (Fin 2)) (G : SimpleGraph (Fin 3)),
      indHomDensityFin F G ≠ injHomDensity F G := by
  refine ⟨⊥, ⊤, ?_⟩
  rw [indHomDensityFin_bot_fin_two_top_fin_three, injHomDensity_top_right _ (by norm_num)]
  norm_num

end SimpleGraph

namespace DenseGraphLimits
open SimpleGraph TauCeti.DenseGraphLimits

/-- Expectation of `injHomDensity F` under the Erdős–Rényi random graph
`sampleGraph (Graphon.const μ p) n` when `|V(F)| ≤ n`. -/
theorem integral_injHomDensity_sampleGraph_const {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {V : Type*} [Fintype V] (F : SimpleGraph V) [DecidableRel F.Adj]
    (p : I) {n : ℕ} (hVn : Fintype.card V ≤ n) :
    ∫ G, injHomDensity F G ∂sampleGraph (Graphon.const μ p) n = (p : ℝ) ^ #F.edgeFinset := by
  rw [integral_injHomDensity_sampleGraph _ F hVn, homDensity_const]

/-- Expectation of `indHomDensityFin F` under the Erdős–Rényi random graph
`sampleGraph (Graphon.const μ p) n` when `|V(F)| ≤ n`. -/
theorem integral_indHomDensityFin_sampleGraph_const {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {V : Type*} [Fintype V] (F : SimpleGraph V) [DecidableRel F.Adj]
    (p : I) {n : ℕ} (hVn : Fintype.card V ≤ n) :
    ∫ G, indHomDensityFin F G ∂sampleGraph (Graphon.const μ p) n =
      (p : ℝ) ^ #F.edgeFinset * (1 - (p : ℝ)) ^ ((Fintype.card V).choose 2 - #F.edgeFinset) := by
  rw [integral_indHomDensityFin_sampleGraph _ F hVn, indHomDensity_const]

/-- Expected finite induced edge density under `sampleGraph (Graphon.const μ p) n` (`2 ≤ n`)
equals `p`. -/
theorem integral_indHomDensityFin_top_fin_two_const {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (p : I) {n : ℕ} (hn : 2 ≤ n) :
    ∫ G, indHomDensityFin (⊤ : SimpleGraph (Fin 2)) G ∂sampleGraph (Graphon.const μ p) n =
      (p : ℝ) := by
  rw [integral_indHomDensityFin_sampleGraph_const _ p (by simpa using hn)]
  have hedge : #(⊤ : SimpleGraph (Fin 2)).edgeFinset = 1 := by decide
  rw [hedge, Fintype.card_fin]; norm_num

/-- Expected finite induced non-edge density under `sampleGraph (Graphon.const μ p) n` (`2 ≤ n`)
equals `1 - p`. -/
theorem integral_indHomDensityFin_bot_fin_two_const {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (p : I) {n : ℕ} (hn : 2 ≤ n) :
    ∫ G, indHomDensityFin (⊥ : SimpleGraph (Fin 2)) G ∂sampleGraph (Graphon.const μ p) n =
      1 - (p : ℝ) := by
  rw [integral_indHomDensityFin_sampleGraph_const _ p (by simpa using hn)]
  have h0 {h : Fintype (⊥ : SimpleGraph (Fin 2)).edgeSet} :
      @Finset.card _ (@SimpleGraph.edgeFinset _ (⊥ : SimpleGraph (Fin 2)) h) = 0 :=
    Finset.card_eq_zero.mpr (by ext e; simp)
  rw [h0, Fintype.card_fin]; norm_num

/-- Expected finite induced triangle density under `sampleGraph (Graphon.const μ p) n` (`3 ≤ n`)
equals `p ^ 3`. -/
theorem integral_indHomDensityFin_top_fin_three_const {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (p : I) {n : ℕ} (hn : 3 ≤ n) :
    ∫ G, indHomDensityFin (⊤ : SimpleGraph (Fin 3)) G ∂sampleGraph (Graphon.const μ p) n =
      (p : ℝ) ^ 3 := by
  rw [integral_indHomDensityFin_sampleGraph_const _ p (by simpa using hn)]
  have hedge : #(⊤ : SimpleGraph (Fin 3)).edgeFinset = 3 := by decide
  rw [hedge, Fintype.card_fin]; norm_num

/-- Separating witness: `indHomDensity F (finiteGraphGraphon G)` can differ from
`indHomDensityFin F G` due to diagonal self-pairs (`1/2 ≠ 1` for `K₂` in `K₂`). -/
theorem exists_indHomDensity_finiteGraphGraphon_ne_indHomDensityFin :
    ∃ (F : SimpleGraph (Fin 2)) (G : SimpleGraph (Fin 2)),
      indHomDensity F (finiteGraphGraphon G) ≠ indHomDensityFin F G := by
  refine ⟨⊤, ⊤, ?_⟩
  rw [indHomDensity_top, homDensity_finiteGraphGraphon _ (by norm_num),
    homDensityFin_top_fin_two, indHomDensityFin_top, injHomDensity_top_right _ le_rfl]
  have hedge : #(⊤ : SimpleGraph (Fin 2)).edgeFinset = 1 := by decide
  rw [hedge, Fintype.card_fin]; norm_num

end DenseGraphLimits
