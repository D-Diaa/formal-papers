module

public import PaperLib.Combinatorics.Grid.IntLattice
public import PaperLib.Probability.StatisticalMechanics.IsingModel
public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Set.Finite.List
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Infinite-Volume Ising DLR Specifications, Finitary Coding Conditions, and Sign-Change Geodesics

This module establishes the foundational definitions and structural APIs for infinite-volume
ferromagnetic Ising Dobrushin–Lanford–Ruelle (DLR) Gibbs measures on locally finite simple graphs,
finitary factor-of-i.i.d. codings of site and bond random fields on $\mathbb{Z}^d$, and
$+$-cluster percolation together with planar sign-change first-passage geodesics:

1. **Infinite-volume Ising single-site DLR specifications and critical $\beta_c(G)$**:
   `PaperLib.ProbabilityTheory.isingGraphNeighborSum`,
   `PaperLib.ProbabilityTheory.isingGraphCondProb`,
   `PaperLib.ProbabilityTheory.spinComplementMeasurableSpace`,
   `PaperLib.ProbabilityTheory.IsIsingDLRMeasure`, and the `EReal`-valued DLR uniqueness critical
   inverse temperature `PaperLib.ProbabilityTheory.isingDLRBetaC`.
2. **Finitary factor-of-i.i.d. determination, cone disjointness, and translation invariance**:
   `PaperLib.ProbabilityTheory.DeterminesOnFinset`,
   `PaperLib.ProbabilityTheory.DeterminesOnFinset.eq_of_eqOn`,
   `PaperLib.ProbabilityTheory.exploredPrefix`,
   `PaperLib.ProbabilityTheory.SatisfiesStretchedExpLookback`,
   `PaperLib.ProbabilityTheory.intBondEndpointSum`,
   `PaperLib.ProbabilityTheory.intBondDist`,
   `PaperLib.ProbabilityTheory.SatisfiesSiteConeDisjoint`,
   `PaperLib.ProbabilityTheory.SatisfiesBondConeDisjoint`,
   `PaperLib.ProbabilityTheory.IsLatticeSiteTransInvariant`, and
   `PaperLib.ProbabilityTheory.IsLatticeBondTransInvariant`.
3. **Plus-cluster percolation, critical external field $h_c(d, \beta)$, and sign-change geodesics**:
   `PaperLib.ProbabilityTheory.intPlusCluster`,
   `PaperLib.ProbabilityTheory.mem_intPlusCluster_self`,
   `PaperLib.ProbabilityTheory.mem_intPlusCluster_of_walk`,
   `PaperLib.ProbabilityTheory.InInfiniteIntPlusCluster`,
   `PaperLib.ProbabilityTheory.intPlusPercolationProb`,
   `PaperLib.ProbabilityTheory.isingPlusCriticalField`,
   `PaperLib.ProbabilityTheory.isingSignChangeWeight`,
   `PaperLib.ProbabilityTheory.isingSignChangeEdgeWeight`,
   `PaperLib.ProbabilityTheory.intWalkBondPassageTime`,
   `PaperLib.ProbabilityTheory.intBondPassageTime`,
   `PaperLib.ProbabilityTheory.IsIntBondGeodesic`, and
   `PaperLib.ProbabilityTheory.SatisfiesIntBondGeodesicTail`.

## Main definitions

- `PaperLib.ProbabilityTheory.isingGraphNeighborSum`,
  `PaperLib.ProbabilityTheory.isingGraphCondProb`,
  `PaperLib.ProbabilityTheory.spinComplementMeasurableSpace`,
  `PaperLib.ProbabilityTheory.IsIsingDLRMeasure`,
  `PaperLib.ProbabilityTheory.isingDLRBetaC`.
- `PaperLib.ProbabilityTheory.DeterminesOnFinset`,
  `PaperLib.ProbabilityTheory.exploredPrefix`,
  `PaperLib.ProbabilityTheory.SatisfiesStretchedExpLookback`,
  `PaperLib.ProbabilityTheory.intBondEndpointSum`,
  `PaperLib.ProbabilityTheory.intBondDist`,
  `PaperLib.ProbabilityTheory.SatisfiesSiteConeDisjoint`,
  `PaperLib.ProbabilityTheory.SatisfiesBondConeDisjoint`,
  `PaperLib.ProbabilityTheory.IsLatticeSiteTransInvariant`,
  `PaperLib.ProbabilityTheory.IsLatticeBondTransInvariant`.
- `PaperLib.ProbabilityTheory.intPlusCluster`,
  `PaperLib.ProbabilityTheory.InInfiniteIntPlusCluster`,
  `PaperLib.ProbabilityTheory.intPlusPercolationProb`,
  `PaperLib.ProbabilityTheory.isingPlusCriticalField`,
  `PaperLib.ProbabilityTheory.isingSignChangeWeight`,
  `PaperLib.ProbabilityTheory.isingSignChangeEdgeWeight`,
  `PaperLib.ProbabilityTheory.intWalkBondPassageTime`,
  `PaperLib.ProbabilityTheory.intBondPassageTime`,
  `PaperLib.ProbabilityTheory.IsIntBondGeodesic`,
  `PaperLib.ProbabilityTheory.SatisfiesIntBondGeodesicTail`.

## Main results

- `PaperLib.ProbabilityTheory.instLocallyFiniteLineGraph`,
  `PaperLib.ProbabilityTheory.isingGraphCondProb_pos`,
  `PaperLib.ProbabilityTheory.isingGraphCondProb_true_add_false`,
  `PaperLib.ProbabilityTheory.isingGraphCondProb_zero_beta`,
  `PaperLib.ProbabilityTheory.isingGraphCondProb_congr`,
  `PaperLib.ProbabilityTheory.measurable_isingGraphCondProb`,
  `PaperLib.ProbabilityTheory.isIsingDLRMeasure_unique_of_lt_isingDLRBetaC`.
- `PaperLib.ProbabilityTheory.DeterminesOnFinset.eq_of_eqOn`,
  `PaperLib.ProbabilityTheory.measurableSet_determinesOnFinset`.
- `PaperLib.ProbabilityTheory.mem_intPlusCluster_self`,
  `PaperLib.ProbabilityTheory.mem_intPlusCluster_of_walk`,
  `PaperLib.ProbabilityTheory.inInfiniteIntPlusCluster_iff_forall_exists_intL1Dist_ge`,
  `PaperLib.ProbabilityTheory.measurableSet_inInfiniteIntPlusCluster`,
  `PaperLib.ProbabilityTheory.intPlusPercolationProb_eq_zero_of_lt_isingPlusCriticalField`.

## References

- J. van den Berg and J. E. Steif (1999), "On the existence and nonexistence of finitary codings
  for a class of random fields", *Ann. Probab.* **27**, no. 3, 1501–1522
  (DOI: `10.1214/aop/1022677456`).
- Y. Higuchi (1993), "Coexistence of infinite $(\ast)$-clusters II. Ising percolation in two
  dimensions", *Probab. Theory Related Fields* **97**, no. 1–2, 1–33
  (DOI: `10.1007/BF01199310`).
- H.-O. Georgii (2011), *Gibbs Measures and Phase Transitions*, 2nd ed., Walter de Gruyter
  (DOI: `10.1515/9783110250329`).
- S. Friedli and Y. Velenik (2017), *Statistical Mechanics of Lattice Systems*, Cambridge University
  Press (DOI: `10.1017/9781316882603`).
-/

public section

open Combinatorics.Grid MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace PaperLib.ProbabilityTheory

/-! ### Local finiteness of line graphs on $\mathbb{Z}^d$ -/

section LineGraphLocallyFinite

/-- For any locally finite simple graph $G$, its line graph `G.lineGraph` is locally finite. -/
noncomputable scoped instance instLocallyFiniteLineGraph {V : Type*} (G : SimpleGraph V)
    [G.LocallyFinite] : G.lineGraph.LocallyFinite := fun e ↦ by
  classical
  have hout : e.1 = s((Quot.out e.1).1, (Quot.out e.1).2) := (Quot.out_eq e.1).symm
  let u := (Quot.out e.1).1
  let v := (Quot.out e.1).2
  have hsub : Subtype.val '' (G.lineGraph.neighborSet e) ⊆
      (((G.incidenceFinset u ∪ G.incidenceFinset v).erase e.1 : Finset (Sym2 V)) :
        Set (Sym2 V)) := by
    rintro x ⟨e', he', rfl⟩
    rw [SimpleGraph.mem_neighborSet, SimpleGraph.lineGraph_adj_iff_exists] at he'
    rcases he' with ⟨hne, w, hw1, hw2⟩
    rw [hout, Sym2.mem_iff] at hw1
    simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_union,
      SimpleGraph.mem_incidenceFinset]
    refine ⟨fun h ↦ hne (Subtype.ext h.symm), ?_⟩
    rcases hw1 with rfl | rfl
    · exact Or.inl ⟨e'.2, hw2⟩
    · exact Or.inr ⟨e'.2, hw2⟩
  exact (Set.Finite.of_finite_image ((Finset.finite_toSet _).subset hsub)
    Subtype.val_injective.injOn).fintype

end LineGraphLocallyFinite

/-! ### Section 1: Single-Site Ising DLR Specification and Critical Inverse Temperature -/

section IsingDLR

variable {V : Type*}

/-- Sum $S_G(v, \omega) = \sum_{w \in N_G(v)} s(\omega_w)$ of neighbor Ising spins of vertex $v$
in a locally finite simple graph $G$. -/
def isingGraphNeighborSum (G : SimpleGraph V) [G.LocallyFinite] (v : V) (ω : V → Bool) : ℝ :=
  ∑ w ∈ G.neighborFinset v, isingSpin (ω w)

/-- Definitional unfolding of `isingGraphNeighborSum`. -/
lemma isingGraphNeighborSum_def (G : SimpleGraph V) [G.LocallyFinite] (v : V) (ω : V → Bool) :
    isingGraphNeighborSum G v ω = ∑ w ∈ G.neighborFinset v, isingSpin (ω w) := by rfl

/-- Locality of `isingGraphNeighborSum`: depends on $\omega$ only through `G.neighborSet v`. -/
lemma isingGraphNeighborSum_congr {G : SimpleGraph V} [G.LocallyFinite] {v : V}
    {ω₁ ω₂ : V → Bool} (hω : ∀ w ∈ G.neighborSet v, ω₁ w = ω₂ w) :
    isingGraphNeighborSum G v ω₁ = isingGraphNeighborSum G v ω₂ := by
  rw [isingGraphNeighborSum_def, isingGraphNeighborSum_def]
  exact Finset.sum_congr rfl fun w hw ↦ by rw [hω w ((G.mem_neighborFinset v w).mp hw)]

/-- Degree bound $|S_G(v, \omega)| \le \deg_G(v)$ on `isingGraphNeighborSum`. -/
lemma abs_isingGraphNeighborSum_le (G : SimpleGraph V) [G.LocallyFinite] (v : V)
    (ω : V → Bool) : |isingGraphNeighborSum G v ω| ≤ (G.degree v : ℝ) := by
  rw [isingGraphNeighborSum_def]
  calc |∑ w ∈ G.neighborFinset v, isingSpin (ω w)|
      ≤ ∑ w ∈ G.neighborFinset v, |isingSpin (ω w)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ _w ∈ G.neighborFinset v, (1 : ℝ) := by simp [abs_isingSpin]
    _ = (G.degree v : ℝ) := by simp

/-- Graph-isomorphism equivariance of `isingGraphNeighborSum`. -/
lemma isingGraphNeighborSum_map_iso {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [G₁.LocallyFinite] [G₂.LocallyFinite] (e : G₁ ≃g G₂) (v : V₁) (ω : V₂ → Bool) :
    isingGraphNeighborSum G₂ (e v) ω = isingGraphNeighborSum G₁ v (ω ∘ e) := by
  rw [isingGraphNeighborSum_def, isingGraphNeighborSum_def]
  have hfin : G₂.neighborFinset (e v) = (G₁.neighborFinset v).map e.toEquiv.toEmbedding := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_map, Equiv.coe_toEmbedding]
    refine ⟨fun hadj ↦ ⟨e.symm w, ?_, e.apply_symm_apply w⟩, ?_⟩
    · rwa [← e.map_rel_iff, e.apply_symm_apply]
    · rintro ⟨u, hu, rfl⟩; exact e.map_rel_iff.mpr hu
  rw [hfin, Finset.sum_map]; rfl

/-- Single-site Ising conditional probability kernel $q_{G, \beta, h}(v, \omega, b)$ on a locally
finite graph $G$ at inverse temperature $\beta$ and external field $h$. -/
noncomputable def isingGraphCondProb (G : SimpleGraph V) [G.LocallyFinite] (β h : ℝ) (v : V)
    (ω : V → Bool) (b : Bool) : ℝ :=
  Real.exp (isingSpin b * β * (h + isingGraphNeighborSum G v ω)) /
    (Real.exp (β * (h + isingGraphNeighborSum G v ω)) +
      Real.exp (-(β * (h + isingGraphNeighborSum G v ω))))

/-- Definitional unfolding of `isingGraphCondProb`. -/
lemma isingGraphCondProb_def (G : SimpleGraph V) [G.LocallyFinite] (β h : ℝ) (v : V)
    (ω : V → Bool) (b : Bool) :
    isingGraphCondProb G β h v ω b =
      Real.exp (isingSpin b * β * (h + isingGraphNeighborSum G v ω)) /
        (Real.exp (β * (h + isingGraphNeighborSum G v ω)) +
          Real.exp (-(β * (h + isingGraphNeighborSum G v ω)))) := by rfl

/-- Value of `isingGraphCondProb` at `true`. -/
lemma isingGraphCondProb_true (G : SimpleGraph V) [G.LocallyFinite] (β h : ℝ) (v : V)
    (ω : V → Bool) :
    isingGraphCondProb G β h v ω true =
      Real.exp (β * (h + isingGraphNeighborSum G v ω)) /
        (Real.exp (β * (h + isingGraphNeighborSum G v ω)) +
          Real.exp (-(β * (h + isingGraphNeighborSum G v ω)))) := by
  simp [isingGraphCondProb_def]

/-- Value of `isingGraphCondProb` at `false`. -/
lemma isingGraphCondProb_false (G : SimpleGraph V) [G.LocallyFinite] (β h : ℝ) (v : V)
    (ω : V → Bool) :
    isingGraphCondProb G β h v ω false =
      Real.exp (-(β * (h + isingGraphNeighborSum G v ω))) /
        (Real.exp (β * (h + isingGraphNeighborSum G v ω)) +
          Real.exp (-(β * (h + isingGraphNeighborSum G v ω)))) := by
  simp [isingGraphCondProb_def]

/-- Strict positivity of `isingGraphCondProb`. -/
lemma isingGraphCondProb_pos (G : SimpleGraph V) [G.LocallyFinite] (β h : ℝ) (v : V)
    (ω : V → Bool) (b : Bool) : 0 < isingGraphCondProb G β h v ω b := by
  rw [isingGraphCondProb_def]; positivity

/-- Nonnegativity of `isingGraphCondProb`. -/
lemma isingGraphCondProb_nonneg (G : SimpleGraph V) [G.LocallyFinite] (β h : ℝ) (v : V)
    (ω : V → Bool) (b : Bool) : 0 ≤ isingGraphCondProb G β h v ω b :=
  (isingGraphCondProb_pos G β h v ω b).le

/-- Binary normalization $q(v, \omega, \mathrm{true}) + q(v, \omega, \mathrm{false}) = 1$. -/
lemma isingGraphCondProb_true_add_false (G : SimpleGraph V) [G.LocallyFinite] (β h : ℝ) (v : V)
    (ω : V → Bool) :
    isingGraphCondProb G β h v ω true + isingGraphCondProb G β h v ω false = 1 := by
  rw [isingGraphCondProb_true, isingGraphCondProb_false, ← add_div]
  exact div_self (by positivity)

/-- Upper bound $q_{G, \beta, h}(v, \omega, b) \le 1$. -/
lemma isingGraphCondProb_le_one (G : SimpleGraph V) [G.LocallyFinite] (β h : ℝ) (v : V)
    (ω : V → Bool) (b : Bool) : isingGraphCondProb G β h v ω b ≤ 1 := by
  have hsum := isingGraphCondProb_true_add_false G β h v ω
  have ht := isingGraphCondProb_nonneg G β h v ω true
  have hf := isingGraphCondProb_nonneg G β h v ω false
  cases b <;> linarith

/-- At infinite temperature $\beta = 0$, `isingGraphCondProb` equals $1 / 2$ everywhere. -/
@[simp, grind =]
lemma isingGraphCondProb_zero_beta (G : SimpleGraph V) [G.LocallyFinite] (h : ℝ) (v : V)
    (ω : V → Bool) (b : Bool) : isingGraphCondProb G 0 h v ω b = 1 / 2 := by
  rw [isingGraphCondProb_def]; norm_num

/-- Locality of `isingGraphCondProb`: depends on $\omega$ only through `G.neighborSet v`. -/
lemma isingGraphCondProb_congr {G : SimpleGraph V} [G.LocallyFinite] {β h : ℝ} {v : V}
    {ω₁ ω₂ : V → Bool} (hω : ∀ w ∈ G.neighborSet v, ω₁ w = ω₂ w) (b : Bool) :
    isingGraphCondProb G β h v ω₁ b = isingGraphCondProb G β h v ω₂ b := by
  rw [isingGraphCondProb_def, isingGraphCondProb_def, isingGraphNeighborSum_congr hω]

/-- Graph-isomorphism equivariance of `isingGraphCondProb`. -/
lemma isingGraphCondProb_map_iso {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [G₁.LocallyFinite] [G₂.LocallyFinite] (e : G₁ ≃g G₂) (β h : ℝ) (v : V₁) (ω : V₂ → Bool)
    (b : Bool) :
    isingGraphCondProb G₂ β h (e v) ω b = isingGraphCondProb G₁ β h v (ω ∘ e) b := by
  rw [isingGraphCondProb_def, isingGraphCondProb_def, isingGraphNeighborSum_map_iso]

/-- The $\sigma$-algebra $\mathcal{F}_{V \setminus \{v\}}$ on $\Omega$ generated by all spin
coordinates $(\sigma_w)_{w \ne v}$ outside vertex $v \in V$. -/
@[instance_reducible]
def spinComplementMeasurableSpace {Ω W : Type*} [MeasurableSpace W] (σ : V → Ω → W) (v : V) :
    MeasurableSpace Ω :=
  ⨆ w ∈ ({v}ᶜ : Set V), MeasurableSpace.comap (σ w) inferInstance

/-- Definitional unfolding of `spinComplementMeasurableSpace`. -/
lemma spinComplementMeasurableSpace_def {Ω W : Type*} [MeasurableSpace W] (σ : V → Ω → W)
    (v : V) :
    spinComplementMeasurableSpace σ v =
      ⨆ w ∈ ({v}ᶜ : Set V), MeasurableSpace.comap (σ w) inferInstance := by rfl

/-- When every coordinate $\sigma_w$ is measurable, `spinComplementMeasurableSpace σ v` is a
sub-$\sigma$-algebra of the ambient measurable space on $\Omega$. -/
lemma spinComplementMeasurableSpace_le {Ω W : Type*} [MeasurableSpace W] [mΩ : MeasurableSpace Ω]
    {σ : V → Ω → W} (hσ : ∀ w : V, Measurable (σ w)) (v : V) :
    spinComplementMeasurableSpace σ v ≤ mΩ :=
  iSup₂_le fun w _ ↦ (hσ w).comap_le

/-- Every coordinate $\sigma_w$ with $w \ne v$ is measurable with respect to
`spinComplementMeasurableSpace σ v`. -/
lemma measurable_spinComplement_eval {Ω W : Type*} [MeasurableSpace W] (σ : V → Ω → W)
    {v w : V} (hw : w ≠ v) : Measurable[spinComplementMeasurableSpace σ v] (σ w) := by
  rw [spinComplementMeasurableSpace_def]
  exact Measurable.mono (Measurable.of_comap_le le_rfl)
    (le_iSup₂ (f := fun u (_ : u ∈ ({v}ᶜ : Set V)) ↦
      MeasurableSpace.comap (σ u) inferInstance) w hw) le_rfl

/-- `isingGraphCondProb G β h v` is measurable with respect to the complement $\sigma$-algebra
`spinComplementMeasurableSpace (fun u ω ↦ ω u) v` because $G$ is loopless. -/
lemma measurable_spinComplement_isingGraphCondProb (G : SimpleGraph V) [G.LocallyFinite]
    (β h : ℝ) (v : V) (b : Bool) :
    Measurable[spinComplementMeasurableSpace (fun u (ω : V → Bool) ↦ ω u) v]
      (fun ω : V → Bool ↦ isingGraphCondProb G β h v ω b) := by
  classical
  let proj : (V → Bool) → (G.neighborSet v → Bool) := fun ω u ↦ ω u.1
  have hproj :
      Measurable[spinComplementMeasurableSpace (fun u (ω : V → Bool) ↦ ω u) v] proj :=
    (@measurable_pi_iff (V → Bool) (G.neighborSet v) (fun _ ↦ Bool)
      (spinComplementMeasurableSpace (fun u (ω : V → Bool) ↦ ω u) v) _ proj).mpr fun u ↦
      measurable_spinComplement_eval (fun w (ω : V → Bool) ↦ ω w) (G.ne_of_adj u.2).symm
  let extCfg : (G.neighborSet v → Bool) → (V → Bool) :=
    fun η w ↦ if hw : w ∈ G.neighborSet v then η ⟨w, hw⟩ else false
  let g : (G.neighborSet v → Bool) → ℝ := fun η ↦ isingGraphCondProb G β h v (extCfg η) b
  have hext : ∀ (η : G.neighborSet v → Bool) {w : V} (hw : w ∈ G.neighborSet v),
      extCfg η w = η ⟨w, hw⟩ := fun η w hw ↦ by simp [extCfg, (G.mem_neighborSet v w).mp hw]
  have hfun : (fun ω : V → Bool ↦ isingGraphCondProb G β h v ω b) = g ∘ proj :=
    funext fun ω ↦ isingGraphCondProb_congr (fun w hw ↦ (hext (proj ω) hw).symm) b
  rw [hfun]
  exact @Measurable.comp (V → Bool) (G.neighborSet v → Bool) ℝ
    (spinComplementMeasurableSpace (fun u (ω : V → Bool) ↦ ω u) v) _ _ g proj
    (measurable_of_finite g) hproj

/-- Measurability of $\omega \mapsto q_{G, \beta, h}(v, \omega, b)$ on `V → Bool`. -/
lemma measurable_isingGraphCondProb (G : SimpleGraph V) [G.LocallyFinite] (β h : ℝ) (v : V)
    (b : Bool) : Measurable (fun ω : V → Bool ↦ isingGraphCondProb G β h v ω b) :=
  (measurable_spinComplement_isingGraphCondProb G β h v b).mono
    (spinComplementMeasurableSpace_le (fun u ↦ measurable_pi_apply u) v) le_rfl

/-- A Borel probability measure $\mu$ on `V → Bool` is an **infinite-volume Ising DLR measure**
on a locally finite simple graph $G$ at inverse temperature $\beta$ and external field $h$ if for
every vertex $v \in V$, spin $b \in \mathrm{Bool}$, and complement-measurable event $A$,
$\mu_{\mathbb{R}}(A \cap \{\omega_v = b\}) = \int_A q_{G, \beta, h}(v, \omega, b)\,\mathrm{d}\mu$.
-/
def IsIsingDLRMeasure (G : SimpleGraph V) [G.LocallyFinite] (β h : ℝ)
    (μ : Measure (V → Bool)) : Prop :=
  IsProbabilityMeasure μ ∧
    ∀ (v : V) (b : Bool) (A : Set (V → Bool)),
      MeasurableSet[spinComplementMeasurableSpace (fun u (ω : V → Bool) ↦ ω u) v] A →
      μ.real (A ∩ {ω : V → Bool | ω v = b}) = ∫ ω in A, isingGraphCondProb G β h v ω b ∂μ

/-- Definitional unfolding of `IsIsingDLRMeasure`. -/
lemma isIsingDLRMeasure_def (G : SimpleGraph V) [G.LocallyFinite] (β h : ℝ)
    (μ : Measure (V → Bool)) :
    IsIsingDLRMeasure G β h μ ↔
      IsProbabilityMeasure μ ∧
        ∀ (v : V) (b : Bool) (A : Set (V → Bool)),
          MeasurableSet[spinComplementMeasurableSpace (fun u (ω : V → Bool) ↦ ω u) v] A →
          μ.real (A ∩ {ω : V → Bool | ω v = b}) =
            ∫ ω in A, isingGraphCondProb G β h v ω b ∂μ := Iff.rfl

/-- Canonical `EReal`-valued DLR uniqueness critical inverse temperature $\beta_c(G)$ of the
Ising model on a locally finite graph $G$. -/
noncomputable def isingDLRBetaC (G : SimpleGraph V) [G.LocallyFinite] : EReal :=
  sSup {β : EReal | ∀ (β' : ℝ), 0 ≤ β' → (β' : EReal) ≤ β →
    ∀ (h : ℝ) (μ₁ μ₂ : Measure (V → Bool)),
      IsIsingDLRMeasure G β' h μ₁ → IsIsingDLRMeasure G β' h μ₂ → μ₁ = μ₂}

/-- Definitional unfolding of `isingDLRBetaC`. -/
lemma isingDLRBetaC_def (G : SimpleGraph V) [G.LocallyFinite] :
    isingDLRBetaC G =
      sSup {β : EReal | ∀ (β' : ℝ), 0 ≤ β' → (β' : EReal) ≤ β →
        ∀ (h : ℝ) (μ₁ μ₂ : Measure (V → Bool)),
          IsIsingDLRMeasure G β' h μ₁ → IsIsingDLRMeasure G β' h μ₂ → μ₁ = μ₂} := by rfl

/-- Subcritical uniqueness below `isingDLRBetaC G`: for every $0 \le \beta < \beta_c(G)$ and
every $h \in \mathbb{R}$, any two Ising DLR measures on $G$ coincide. -/
theorem isIsingDLRMeasure_unique_of_lt_isingDLRBetaC {G : SimpleGraph V} [G.LocallyFinite]
    {β h : ℝ} (hβ₀ : 0 ≤ β) (hβ : (β : EReal) < isingDLRBetaC G)
    {μ₁ μ₂ : Measure (V → Bool)}
    (h₁ : IsIsingDLRMeasure G β h μ₁) (h₂ : IsIsingDLRMeasure G β h μ₂) : μ₁ = μ₂ := by
  rw [isingDLRBetaC_def, lt_sSup_iff] at hβ
  rcases hβ with ⟨b, hb_mem, hlt⟩
  exact hb_mem β hβ₀ hlt.le h μ₁ μ₂ h₁ h₂

end IsingDLR

/-! ### Section 2: Finitary Factor-of-i.i.d. Coding Conditions on $\mathbb{Z}^d$ -/

section FinitaryCoding

/-- A finite subset $W \subseteq I$ determines $f : (I \to S) \to \alpha$ at $x : I \to S$ if
every configuration $x' : I \to S$ agreeing with $x$ on $W$ satisfies $f(x') = f(x)$. -/
def DeterminesOnFinset {I S α : Type*} (W : Finset I) (f : (I → S) → α) (x : I → S) : Prop :=
  ∀ x' : I → S, (∀ i ∈ W, x' i = x i) → f x' = f x

/-- Definitional unfolding of `DeterminesOnFinset`. -/
lemma determinesOnFinset_def {I S α : Type*} (W : Finset I) (f : (I → S) → α) (x : I → S) :
    DeterminesOnFinset W f x ↔ ∀ x' : I → S, (∀ i ∈ W, x' i = x i) → f x' = f x := Iff.rfl

/-- Characterization of `DeterminesOnFinset`. -/
lemma determinesOnFinset_iff {I S α : Type*} {W : Finset I} {f : (I → S) → α} {x : I → S} :
    DeterminesOnFinset W f x ↔ ∀ x' : I → S, (∀ i ∈ W, x' i = x i) → f x' = f x := Iff.rfl

/-- Agreement on a determining finset implies equality of outputs. -/
lemma DeterminesOnFinset.eq_of_eqOn {I S α : Type*} {W : Finset I} {f : (I → S) → α}
    {x x' : I → S} (hd : DeterminesOnFinset W f x) (hx' : ∀ i ∈ W, x' i = x i) :
    f x' = f x :=
  hd x' hx'

/-- Monotonicity of `DeterminesOnFinset` under finset inclusion. -/
lemma DeterminesOnFinset.mono {I S α : Type*} {W₁ W₂ : Finset I} {f : (I → S) → α} {x : I → S}
    (hW : W₁ ⊆ W₂) (hd : DeterminesOnFinset W₁ f x) : DeterminesOnFinset W₂ f x :=
  fun x' hx' ↦ hd x' fun i hi ↦ hx' i (hW hi)

/-- For a finite discrete alphabet $S$ and measurable coordinate maps $X_i$ ($i \in W$), the
event `{ω | DeterminesOnFinset W f (fun i ↦ X i ω)}` is measurable. -/
theorem measurableSet_determinesOnFinset {Ω I S α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] [MeasurableSingletonClass S] [Finite S] {W : Finset I}
    {f : (I → S) → α} {X : I → Ω → S} (hX : ∀ i ∈ W, Measurable (X i)) :
    MeasurableSet {ω : Ω | DeterminesOnFinset W f (fun i ↦ X i ω)} := by
  let DetY (y : W → S) : Prop :=
    ∀ x₁ x₂ : I → S, (∀ i : W, x₁ i.1 = y i) → (∀ i : W, x₂ i.1 = y i) → f x₁ = f x₂
  have heq : {ω : Ω | DeterminesOnFinset W f (fun i ↦ X i ω)} =
      ⋃ y ∈ {y : W → S | DetY y}, ⋂ i : W, X i.1 ⁻¹' {y i} := by
    ext ω
    simp only [Set.mem_ofPred_eq, determinesOnFinset_iff, Set.mem_iUnion, Set.mem_iInter,
      Set.mem_preimage, Set.mem_singleton_iff]
    refine ⟨fun hd ↦ ⟨fun i ↦ X i.1 ω, fun x₁ x₂ hx₁ hx₂ ↦ ?_, fun _ ↦ rfl⟩,
      fun ⟨y, hy, hω⟩ x' hx' ↦ hy x' (fun i ↦ X i ω) (fun i ↦ (hx' i.1 i.2).trans (hω i)) hω⟩
    rw [hd x₁ (fun i hi ↦ hx₁ ⟨i, hi⟩), hd x₂ (fun i hi ↦ hx₂ ⟨i, hi⟩)]
  rw [heq]
  exact (Set.toFinite _).measurableSet_biUnion fun y _ ↦
    MeasurableSet.iInter fun i ↦ hX i.1 i.2 (measurableSet_singleton (y i))

/-- The finite set $I_k^\tau(v) = \{\tau(v, m) : 0 \le m < k\}$ of the first $k$ explored
coordinates of `seq v : ℕ → I`. -/
def exploredPrefix {κ I : Type*} [DecidableEq I] (seq : κ → ℕ → I) (v : κ) (k : ℕ) : Finset I :=
  (Finset.range k).image (seq v)

/-- Definitional unfolding of `exploredPrefix`. -/
lemma exploredPrefix_def {κ I : Type*} [DecidableEq I] (seq : κ → ℕ → I) (v : κ) (k : ℕ) :
    exploredPrefix seq v k = (Finset.range k).image (seq v) := by rfl

/-- At $k = 0$, `exploredPrefix` is empty. -/
@[simp, grind =]
lemma exploredPrefix_zero {κ I : Type*} [DecidableEq I] (seq : κ → ℕ → I) (v : κ) :
    exploredPrefix seq v 0 = ∅ := by simp [exploredPrefix_def]

/-- Membership characterization for `exploredPrefix`. -/
@[grind =]
lemma mem_exploredPrefix {κ I : Type*} [DecidableEq I] {seq : κ → ℕ → I} {v : κ} {k : ℕ}
    {j : I} : j ∈ exploredPrefix seq v k ↔ ∃ m < k, seq v m = j := by simp [exploredPrefix_def]

/-- **Stretched-exponential lookback tail condition**: $c_0, \varepsilon_0, \varepsilon_1 > 0$,
and for all $v \in \kappa$ and $k \ge 1$, the probability that `exploredPrefix seq v k` fails to
determine `decode v` at `i ↦ X i ω` is at most $c_0 \exp(-\varepsilon_0 k^{\varepsilon_1})$. -/
def SatisfiesStretchedExpLookback {Ω κ I S α : Type*} [MeasurableSpace Ω] [DecidableEq I]
    (μ : Measure Ω) (X : I → Ω → S) (decode : κ → (I → S) → α) (seq : κ → ℕ → I)
    (c₀ ε₀ ε₁ : ℝ) : Prop :=
  0 < c₀ ∧ 0 < ε₀ ∧ 0 < ε₁ ∧ ∀ (v : κ) (k : ℕ), 1 ≤ k →
    μ.real {ω : Ω | ¬ DeterminesOnFinset (exploredPrefix seq v k) (decode v) (fun i ↦ X i ω)} ≤
      c₀ * Real.exp (-ε₀ * (k : ℝ) ^ ε₁)

/-- Definitional unfolding of `SatisfiesStretchedExpLookback`. -/
lemma satisfiesStretchedExpLookback_def {Ω κ I S α : Type*} [MeasurableSpace Ω] [DecidableEq I]
    (μ : Measure Ω) (X : I → Ω → S) (decode : κ → (I → S) → α) (seq : κ → ℕ → I)
    (c₀ ε₀ ε₁ : ℝ) :
    SatisfiesStretchedExpLookback μ X decode seq c₀ ε₀ ε₁ ↔
      0 < c₀ ∧ 0 < ε₀ ∧ 0 < ε₁ ∧ ∀ (v : κ) (k : ℕ), 1 ≤ k →
        μ.real {ω : Ω | ¬ DeterminesOnFinset (exploredPrefix seq v k) (decode v) (fun i ↦ X i ω)} ≤
          c₀ * Real.exp (-ε₀ * (k : ℝ) ^ ε₁) := Iff.rfl

/-- Sum $u + v \in \mathbb{Z}^d$ of the endpoints of an unordered pair
$e = s(u, v) \in \mathrm{Sym2}(\mathbb{Z}^d)$. -/
def intBondEndpointSum {d : ℕ} (e : Sym2 (Fin d → ℤ)) : Fin d → ℤ :=
  Sym2.lift ⟨fun u v ↦ u + v, add_comm⟩ e

/-- Definitional unfolding of `intBondEndpointSum`. -/
lemma intBondEndpointSum_def {d : ℕ} (e : Sym2 (Fin d → ℤ)) :
    intBondEndpointSum e = Sym2.lift ⟨fun u v ↦ u + v, add_comm⟩ e := by rfl

/-- Evaluation of `intBondEndpointSum` on `s(u, v)`. -/
@[simp, grind =]
lemma intBondEndpointSum_mk {d : ℕ} (u v : Fin d → ℤ) :
    intBondEndpointSum s(u, v) = u + v := by rfl

/-- Endpoint-sum $\ell_1$ distance $d_{\mathrm{bond}}(e_1, e_2) = \|(u_1 + v_1) - (u_2 + v_2)\|_1$
on $\mathrm{Sym2}(\mathbb{Z}^d)$. -/
def intBondDist {d : ℕ} (e₁ e₂ : Sym2 (Fin d → ℤ)) : ℕ :=
  intL1Dist (intBondEndpointSum e₁) (intBondEndpointSum e₂)

/-- Definitional unfolding of `intBondDist`. -/
lemma intBondDist_def {d : ℕ} (e₁ e₂ : Sym2 (Fin d → ℤ)) :
    intBondDist e₁ e₂ = intL1Dist (intBondEndpointSum e₁) (intBondEndpointSum e₂) := by rfl

/-- Reflexivity of `intBondDist`. -/
@[simp, grind =]
lemma intBondDist_self {d : ℕ} (e : Sym2 (Fin d → ℤ)) : intBondDist e e = 0 :=
  intL1Dist_self _

/-- Symmetry of `intBondDist`. -/
lemma intBondDist_comm {d : ℕ} (e₁ e₂ : Sym2 (Fin d → ℤ)) :
    intBondDist e₁ e₂ = intBondDist e₂ e₁ := intL1Dist_comm _ _

/-- **Site linear cone disjointness**: $c > 0$, and `exploredPrefix seq u k` is disjoint from
`exploredPrefix seq v k` whenever $k < c \cdot \|u - v\|_1$ on $\mathbb{Z}^d$. -/
def SatisfiesSiteConeDisjoint {d : ℕ} {I : Type*} [DecidableEq I]
    (seq : (Fin d → ℤ) → ℕ → I) (c : ℝ) : Prop :=
  0 < c ∧ ∀ (u v : Fin d → ℤ) (k : ℕ), (k : ℝ) < c * (intL1Dist u v : ℝ) →
    Disjoint (exploredPrefix seq u k) (exploredPrefix seq v k)

/-- Definitional unfolding of `SatisfiesSiteConeDisjoint`. -/
lemma satisfiesSiteConeDisjoint_def {d : ℕ} {I : Type*} [DecidableEq I]
    (seq : (Fin d → ℤ) → ℕ → I) (c : ℝ) :
    SatisfiesSiteConeDisjoint seq c ↔
      0 < c ∧ ∀ (u v : Fin d → ℤ) (k : ℕ), (k : ℝ) < c * (intL1Dist u v : ℝ) →
        Disjoint (exploredPrefix seq u k) (exploredPrefix seq v k) := Iff.rfl

/-- **Bond linear cone disjointness**: $c > 0$, and `exploredPrefix seq e₁ k` is disjoint from
`exploredPrefix seq e₂ k` whenever $e_1, e_2 \in E(\mathbb{G}_d)$ and
$k < c \cdot d_{\mathrm{bond}}(e_1, e_2)$. -/
def SatisfiesBondConeDisjoint {d : ℕ} {I : Type*} [DecidableEq I]
    (seq : Sym2 (Fin d → ℤ) → ℕ → I) (c : ℝ) : Prop :=
  0 < c ∧
    ∀ e₁ ∈ (SimpleGraph.intLatticeGraph d).edgeSet,
    ∀ e₂ ∈ (SimpleGraph.intLatticeGraph d).edgeSet,
    ∀ k : ℕ, (k : ℝ) < c * (intBondDist e₁ e₂ : ℝ) →
      Disjoint (exploredPrefix seq e₁ k) (exploredPrefix seq e₂ k)

/-- Definitional unfolding of `SatisfiesBondConeDisjoint`. -/
lemma satisfiesBondConeDisjoint_def {d : ℕ} {I : Type*} [DecidableEq I]
    (seq : Sym2 (Fin d → ℤ) → ℕ → I) (c : ℝ) :
    SatisfiesBondConeDisjoint seq c ↔
      0 < c ∧
        ∀ e₁ ∈ (SimpleGraph.intLatticeGraph d).edgeSet,
        ∀ e₂ ∈ (SimpleGraph.intLatticeGraph d).edgeSet,
        ∀ k : ℕ, (k : ℝ) < c * (intBondDist e₁ e₂ : ℝ) →
          Disjoint (exploredPrefix seq e₁ k) (exploredPrefix seq e₂ k) := Iff.rfl

/-- **Site translation invariance** of a random field $Y : \mathbb{Z}^d \to \Omega \to \alpha$
under a measure $\mu$. -/
def IsLatticeSiteTransInvariant {d : ℕ} {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (μ : Measure Ω) (Y : (Fin d → ℤ) → Ω → α) : Prop :=
  ∀ z : Fin d → ℤ,
    Measure.map (fun ω (v : Fin d → ℤ) ↦ Y (v + z) ω) μ =
      Measure.map (fun ω (v : Fin d → ℤ) ↦ Y v ω) μ

/-- Definitional unfolding of `IsLatticeSiteTransInvariant`. -/
lemma isLatticeSiteTransInvariant_def {d : ℕ} {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] (μ : Measure Ω) (Y : (Fin d → ℤ) → Ω → α) :
    IsLatticeSiteTransInvariant μ Y ↔
      ∀ z : Fin d → ℤ,
        Measure.map (fun ω (v : Fin d → ℤ) ↦ Y (v + z) ω) μ =
          Measure.map (fun ω (v : Fin d → ℤ) ↦ Y v ω) μ := Iff.rfl

/-- **Bond translation invariance** of a bond field
$Z : \mathrm{Sym2}(\mathbb{Z}^d) \to \Omega \to \alpha$ under a measure $\mu$. -/
def IsLatticeBondTransInvariant {d : ℕ} {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (μ : Measure Ω) (Z : Sym2 (Fin d → ℤ) → Ω → α) : Prop :=
  ∀ z : Fin d → ℤ,
    Measure.map (fun ω (e : Sym2 (Fin d → ℤ)) ↦ Z (Sym2.map (· + z) e) ω) μ =
      Measure.map (fun ω (e : Sym2 (Fin d → ℤ)) ↦ Z e ω) μ

/-- Definitional unfolding of `IsLatticeBondTransInvariant`. -/
lemma isLatticeBondTransInvariant_def {d : ℕ} {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] (μ : Measure Ω) (Z : Sym2 (Fin d → ℤ) → Ω → α) :
    IsLatticeBondTransInvariant μ Z ↔
      ∀ z : Fin d → ℤ,
        Measure.map (fun ω (e : Sym2 (Fin d → ℤ)) ↦ Z (Sym2.map (· + z) e) ω) μ =
          Measure.map (fun ω (e : Sym2 (Fin d → ℤ)) ↦ Z e ω) μ := Iff.rfl

end FinitaryCoding

/-! ### Section 3: Plus-Cluster Percolation, Critical Field, and Sign-Change Geodesics -/

section SignChangeGeodesics

/-- Countability of walks between any two vertices in `SimpleGraph.intLatticeGraph d`. -/
private instance instCountableIntLatticeWalk {d : ℕ} (v w : Fin d → ℤ) :
    Countable ((SimpleGraph.intLatticeGraph d).Walk v w) :=
  Function.Injective.countable SimpleGraph.Walk.support_injective

/-- The $+$-cluster $\mathcal{C}^+(\sigma, v) \subseteq \mathbb{Z}^d$ of vertex $v \in \mathbb{Z}^d$
in spin configuration $\sigma : \mathbb{Z}^d \to \mathrm{Bool}$. -/
def intPlusCluster (d : ℕ) (σ : (Fin d → ℤ) → Bool) (v : Fin d → ℤ) : Set (Fin d → ℤ) :=
  {w | ∃ p : (SimpleGraph.intLatticeGraph d).Walk v w, ∀ u ∈ p.support, σ u = true}

/-- Definitional unfolding of `intPlusCluster`. -/
lemma intPlusCluster_def (d : ℕ) (σ : (Fin d → ℤ) → Bool) (v : Fin d → ℤ) :
    intPlusCluster d σ v =
      {w | ∃ p : (SimpleGraph.intLatticeGraph d).Walk v w, ∀ u ∈ p.support, σ u = true} := by rfl

/-- Membership characterization for `intPlusCluster`. -/
lemma mem_intPlusCluster_iff {d : ℕ} {σ : (Fin d → ℤ) → Bool} {v w : Fin d → ℤ} :
    w ∈ intPlusCluster d σ v ↔
      ∃ p : (SimpleGraph.intLatticeGraph d).Walk v w, ∀ u ∈ p.support, σ u = true := Iff.rfl

/-- A vertex belongs to its own $+$-cluster if and only if its spin is `true`. -/
@[simp, grind =]
lemma mem_intPlusCluster_self {d : ℕ} {σ : (Fin d → ℤ) → Bool} {v : Fin d → ℤ} :
    v ∈ intPlusCluster d σ v ↔ σ v = true := by
  refine ⟨fun h ↦ ?_,
    fun hv ↦ mem_intPlusCluster_iff.mpr ⟨SimpleGraph.Walk.nil, fun u hu ↦ ?_⟩⟩
  · rcases mem_intPlusCluster_iff.mp h with ⟨p, hp⟩
    exact hp v (SimpleGraph.Walk.start_mem_support p)
  · simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hu
    rw [hu]
    exact hv

/-- A walk supported entirely on `+`-spins witnesses membership in `intPlusCluster`. -/
lemma mem_intPlusCluster_of_walk {d : ℕ} {σ : (Fin d → ℤ) → Bool} {v w : Fin d → ℤ}
    (p : (SimpleGraph.intLatticeGraph d).Walk v w) (hp : ∀ u ∈ p.support, σ u = true) :
    w ∈ intPlusCluster d σ v :=
  mem_intPlusCluster_iff.mpr ⟨p, hp⟩

/-- Vertex $v \in \mathbb{Z}^d$ belongs to an infinite $+$-cluster in configuration $\sigma$. -/
def InInfiniteIntPlusCluster (d : ℕ) (σ : (Fin d → ℤ) → Bool) (v : Fin d → ℤ) : Prop :=
  (intPlusCluster d σ v).Infinite

/-- Definitional unfolding of `InInfiniteIntPlusCluster`. -/
lemma inInfiniteIntPlusCluster_def (d : ℕ) (σ : (Fin d → ℤ) → Bool) (v : Fin d → ℤ) :
    InInfiniteIntPlusCluster d σ v ↔ (intPlusCluster d σ v).Infinite := Iff.rfl

/-- Countable $\ell_1$-radius characterization of `InInfiniteIntPlusCluster`. -/
theorem inInfiniteIntPlusCluster_iff_forall_exists_intL1Dist_ge {d : ℕ}
    {σ : (Fin d → ℤ) → Bool} {v : Fin d → ℤ} :
    InInfiniteIntPlusCluster d σ v ↔
      ∀ n : ℕ, ∃ w : Fin d → ℤ, n ≤ intL1Dist v w ∧ w ∈ intPlusCluster d σ v := by
  rw [inInfiniteIntPlusCluster_def]
  constructor
  · intro hinf n
    by_contra hno
    push Not at hno
    have hsub : intPlusCluster d σ v ⊆ (intL1Ball v n : Set (Fin d → ℤ)) := fun w hw ↦ by
      rw [Finset.mem_coe, mem_intL1Ball]
      exact Nat.le_of_not_ge fun hle ↦ hno w hle hw
    exact hinf ((intL1Ball v n).finite_toSet.subset hsub)
  · intro hex hfin
    obtain ⟨B, hB⟩ := (hfin.image (intL1Dist v)).bddAbove
    obtain ⟨w, hle, hw⟩ := hex (B + 1)
    have hleB : intL1Dist v w ≤ B := hB ⟨w, hw, rfl⟩
    omega

/-- Measurability of the infinite $+$-cluster event on `(Fin d → ℤ) → Bool`. -/
theorem measurableSet_inInfiniteIntPlusCluster (d : ℕ) (v : Fin d → ℤ) :
    MeasurableSet {σ : (Fin d → ℤ) → Bool | InInfiniteIntPlusCluster d σ v} := by
  have heq : {σ : (Fin d → ℤ) → Bool | InInfiniteIntPlusCluster d σ v} =
      ⋂ n : ℕ, ⋃ w : {w : Fin d → ℤ // n ≤ intL1Dist v w},
        ⋃ p : (SimpleGraph.intLatticeGraph d).Walk v w.1, ⋂ u : p.support.toFinset,
          (fun σ : (Fin d → ℤ) → Bool ↦ σ u.1) ⁻¹' {true} := by
    ext σ
    simp only [Set.mem_ofPred_eq, inInfiniteIntPlusCluster_iff_forall_exists_intL1Dist_ge,
      Set.mem_iInter, Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff, Subtype.exists,
      mem_intPlusCluster_iff]
    refine forall_congr' fun n ↦ exists_congr fun w ↦ ⟨?_, ?_⟩
    · rintro ⟨hw, p, hp⟩; exact ⟨hw, p, fun u ↦ hp u.1 (List.mem_toFinset.mp u.2)⟩
    · rintro ⟨hw, p, hp⟩; exact ⟨hw, p, fun u hu ↦ hp ⟨u, List.mem_toFinset.mpr hu⟩⟩
  rw [heq]
  refine MeasurableSet.iInter fun n ↦ MeasurableSet.iUnion fun w ↦
    MeasurableSet.iUnion fun p ↦ MeasurableSet.iInter fun u ↦ ?_
  exact measurable_pi_apply u.1 (measurableSet_singleton true)

/-- The $+$-cluster percolation probability $\theta^+(\mu) = \mu_{\mathbb{R}}(0 \leftrightarrow
\infty^+)$ of a measure $\mu$ on `(Fin d → ℤ) → Bool`. -/
noncomputable def intPlusPercolationProb {d : ℕ} (μ : Measure ((Fin d → ℤ) → Bool)) : ℝ :=
  μ.real {σ : (Fin d → ℤ) → Bool | InInfiniteIntPlusCluster d σ 0}

/-- Definitional unfolding of `intPlusPercolationProb`. -/
lemma intPlusPercolationProb_def {d : ℕ} (μ : Measure ((Fin d → ℤ) → Bool)) :
    intPlusPercolationProb μ =
      μ.real {σ : (Fin d → ℤ) → Bool | InInfiniteIntPlusCluster d σ 0} := by rfl

/-- Nonnegativity of `intPlusPercolationProb`. -/
lemma intPlusPercolationProb_nonneg {d : ℕ} (μ : Measure ((Fin d → ℤ) → Bool)) :
    0 ≤ intPlusPercolationProb μ := measureReal_nonneg

/-- Canonical `EReal`-valued critical external field $h_c(d, \beta)$ for $+$-cluster percolation
of the site Ising model on $\mathbb{Z}^d$. -/
noncomputable def isingPlusCriticalField (d : ℕ) (β : ℝ) : EReal :=
  sSup {h : EReal | ∀ (h' : ℝ), (h' : EReal) ≤ h →
    ∀ μ : Measure ((Fin d → ℤ) → Bool),
      IsIsingDLRMeasure (SimpleGraph.intLatticeGraph d) β h' μ →
      intPlusPercolationProb μ = 0}

/-- Definitional unfolding of `isingPlusCriticalField`. -/
lemma isingPlusCriticalField_def (d : ℕ) (β : ℝ) :
    isingPlusCriticalField d β =
      sSup {h : EReal | ∀ (h' : ℝ), (h' : EReal) ≤ h →
        ∀ μ : Measure ((Fin d → ℤ) → Bool),
          IsIsingDLRMeasure (SimpleGraph.intLatticeGraph d) β h' μ →
          intPlusPercolationProb μ = 0} := by rfl

/-- Every site Ising DLR measure at external field $h' < h_c(d, \beta)$ has zero $+$-cluster
percolation probability. -/
theorem intPlusPercolationProb_eq_zero_of_lt_isingPlusCriticalField {d : ℕ} {β h' : ℝ}
    (hh' : (h' : EReal) < isingPlusCriticalField d β) {μ : Measure ((Fin d → ℤ) → Bool)}
    (hμ : IsIsingDLRMeasure (SimpleGraph.intLatticeGraph d) β h' μ) :
    intPlusPercolationProb μ = 0 := by
  rw [isingPlusCriticalField_def, lt_sSup_iff] at hh'
  rcases hh' with ⟨h, hh_mem, hlt⟩
  exact hh_mem h' hlt.le μ hμ

/-- Sign-change indicator between two `Bool` spins: $0$ if $b_1 = b_2$ and $1$ if $b_1 \ne b_2$.
-/
def isingSignChangeWeight (b₁ b₂ : Bool) : ℝ :=
  if b₁ = b₂ then 0 else 1

/-- Definitional unfolding of `isingSignChangeWeight`. -/
lemma isingSignChangeWeight_def (b₁ b₂ : Bool) :
    isingSignChangeWeight b₁ b₂ = if b₁ = b₂ then 0 else 1 := by rfl

/-- Symmetry of `isingSignChangeWeight`. -/
lemma isingSignChangeWeight_comm (b₁ b₂ : Bool) :
    isingSignChangeWeight b₁ b₂ = isingSignChangeWeight b₂ b₁ := by
  cases b₁ <;> cases b₂ <;> simp [isingSignChangeWeight_def]

/-- Nonnegativity of `isingSignChangeWeight`. -/
lemma isingSignChangeWeight_nonneg (b₁ b₂ : Bool) : 0 ≤ isingSignChangeWeight b₁ b₂ := by
  cases b₁ <;> cases b₂ <;> norm_num [isingSignChangeWeight_def]

/-- Sign-change edge weight $w_{\mathrm{sc}}(\sigma, e) = \mathbf{1}_{\{\sigma_u \ne \sigma_v\}}$
on $\mathrm{Sym2}(\mathbb{Z}^d)$. -/
def isingSignChangeEdgeWeight {d : ℕ} (σ : (Fin d → ℤ) → Bool) (e : Sym2 (Fin d → ℤ)) : ℝ :=
  Sym2.lift ⟨fun u v ↦ isingSignChangeWeight (σ u) (σ v),
    fun u v ↦ isingSignChangeWeight_comm (σ u) (σ v)⟩ e

/-- Definitional unfolding of `isingSignChangeEdgeWeight`. -/
lemma isingSignChangeEdgeWeight_def {d : ℕ} (σ : (Fin d → ℤ) → Bool)
    (e : Sym2 (Fin d → ℤ)) :
    isingSignChangeEdgeWeight σ e =
      Sym2.lift ⟨fun u v ↦ isingSignChangeWeight (σ u) (σ v),
        fun u v ↦ isingSignChangeWeight_comm (σ u) (σ v)⟩ e := by rfl

/-- Evaluation of `isingSignChangeEdgeWeight` on `s(u, v)`. -/
@[simp, grind =]
lemma isingSignChangeEdgeWeight_mk {d : ℕ} (σ : (Fin d → ℤ) → Bool) (u v : Fin d → ℤ) :
    isingSignChangeEdgeWeight σ s(u, v) = isingSignChangeWeight (σ u) (σ v) := by rfl

/-- Nonnegativity of `isingSignChangeEdgeWeight`. -/
lemma isingSignChangeEdgeWeight_nonneg {d : ℕ} (σ : (Fin d → ℤ) → Bool)
    (e : Sym2 (Fin d → ℤ)) : 0 ≤ isingSignChangeEdgeWeight σ e := by
  induction e using Sym2.ind with
  | _ u v => exact isingSignChangeWeight_nonneg (σ u) (σ v)

/-- Bond passage time $T_t(\pi) = \sum_{e \in \pi} t(e)$ of a walk $\pi$ in
`SimpleGraph.intLatticeGraph d`. -/
def intWalkBondPassageTime {d : ℕ} (t : Sym2 (Fin d → ℤ) → ℝ) {u v : Fin d → ℤ}
    (p : (SimpleGraph.intLatticeGraph d).Walk u v) : ℝ :=
  (p.edges.map t).sum

/-- Definitional unfolding of `intWalkBondPassageTime`. -/
lemma intWalkBondPassageTime_def {d : ℕ} (t : Sym2 (Fin d → ℤ) → ℝ) {u v : Fin d → ℤ}
    (p : (SimpleGraph.intLatticeGraph d).Walk u v) :
    intWalkBondPassageTime t p = (p.edges.map t).sum := by rfl

/-- Vertex-to-vertex bond passage time $T_t(u, v) = \inf_{\pi : u \to v} T_t(\pi)$ on
`SimpleGraph.intLatticeGraph d`. -/
noncomputable def intBondPassageTime {d : ℕ} (t : Sym2 (Fin d → ℤ) → ℝ)
    (u v : Fin d → ℤ) : ℝ :=
  ⨅ p : (SimpleGraph.intLatticeGraph d).Walk u v, intWalkBondPassageTime t p

/-- Definitional unfolding of `intBondPassageTime`. -/
lemma intBondPassageTime_def {d : ℕ} (t : Sym2 (Fin d → ℤ) → ℝ) (u v : Fin d → ℤ) :
    intBondPassageTime t u v =
      ⨅ p : (SimpleGraph.intLatticeGraph d).Walk u v, intWalkBondPassageTime t p := by rfl

/-- A walk $\pi : u \to v$ in `SimpleGraph.intLatticeGraph d` is a **bond geodesic** for edge
weights $t$ if $T_t(\pi) \le T_t(\pi')$ for every walk $\pi' : u \to v$. -/
def IsIntBondGeodesic {d : ℕ} (t : Sym2 (Fin d → ℤ) → ℝ) {u v : Fin d → ℤ}
    (p : (SimpleGraph.intLatticeGraph d).Walk u v) : Prop :=
  ∀ q : (SimpleGraph.intLatticeGraph d).Walk u v,
    intWalkBondPassageTime t p ≤ intWalkBondPassageTime t q

/-- Definitional unfolding of `IsIntBondGeodesic`. -/
lemma isIntBondGeodesic_def {d : ℕ} (t : Sym2 (Fin d → ℤ) → ℝ) {u v : Fin d → ℤ}
    (p : (SimpleGraph.intLatticeGraph d).Walk u v) :
    IsIntBondGeodesic t p ↔
      ∀ q : (SimpleGraph.intLatticeGraph d).Walk u v,
        intWalkBondPassageTime t p ≤ intWalkBondPassageTime t q := Iff.rfl

/-- **Exponential linear-length bond geodesic tail bound** on `SimpleGraph.intLatticeGraph d`. -/
def SatisfiesIntBondGeodesicTail {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (t : Sym2 (Fin d → ℤ) → Ω → ℝ) (c₁ c₂ c₃ : ℝ) : Prop :=
  0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧ ∀ u v : Fin d → ℤ,
    μ.real {ω : Ω | ¬ ∃ p : (SimpleGraph.intLatticeGraph d).Walk u v,
        IsIntBondGeodesic (fun e ↦ t e ω) p ∧ (p.length : ℝ) ≤ c₁ * (intL1Dist u v : ℝ)} ≤
      c₂ * Real.exp (-c₃ * (intL1Dist u v : ℝ))

/-- Definitional unfolding of `SatisfiesIntBondGeodesicTail`. -/
lemma satisfiesIntBondGeodesicTail_def {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (t : Sym2 (Fin d → ℤ) → Ω → ℝ) (c₁ c₂ c₃ : ℝ) :
    SatisfiesIntBondGeodesicTail μ t c₁ c₂ c₃ ↔
      0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧ ∀ u v : Fin d → ℤ,
        μ.real {ω : Ω | ¬ ∃ p : (SimpleGraph.intLatticeGraph d).Walk u v,
            IsIntBondGeodesic (fun e ↦ t e ω) p ∧ (p.length : ℝ) ≤ c₁ * (intL1Dist u v : ℝ)} ≤
          c₂ * Real.exp (-c₃ * (intL1Dist u v : ℝ)) := Iff.rfl

end SignChangeGeodesics

end PaperLib.ProbabilityTheory
