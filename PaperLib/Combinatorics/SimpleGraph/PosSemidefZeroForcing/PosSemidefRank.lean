module

public import PaperLib.Combinatorics.SimpleGraph.EdgeCliqueCover
public import PaperLib.Combinatorics.SimpleGraph.LeakyForcing.NullityBound
public import PaperLib.Combinatorics.SimpleGraph.MinimumRank
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

import TauCeti.Analysis.Matrix.GramFactorization

/-!
# Positive Semidefinite Minimum Rank and Maximum Nullity

Reusable Layer-3 foundations (under standard Lean axioms) extending
`PaperLib.Combinatorics.SimpleGraph.MinimumRank`,
`PaperLib.Combinatorics.SimpleGraph.LeakyForcing.NullityBound`, and
`PaperLib.Combinatorics.SimpleGraph.EdgeCliqueCover` with Hermitian and real symmetric positive
semidefinite matrix patterns, minimum positive semidefinite rank and maximum positive semidefinite
nullity, real-to-complex scalar extension bounds, and edge clique cover bounds.

## Main declarations

- **Hermitian & real positive semidefinite matrix pattern**:
  - `PaperLib.SimpleGraph.posSemidefPattern`, `PaperLib.SimpleGraph.posSemidefPattern_def`,
    `PaperLib.SimpleGraph.mem_posSemidefPattern_iff`,
    `PaperLib.SimpleGraph.mem_posSemidefPattern_real_iff`,
    `PaperLib.SimpleGraph.nonempty_posSemidefPattern`,
    `PaperLib.SimpleGraph.Iso.reindex_mem_posSemidefPattern_iff`.
- **Minimum positive semidefinite rank and maximum positive semidefinite nullity**:
  - `PaperLib.SimpleGraph.posSemidefMinRank`, `PaperLib.SimpleGraph.posSemidefMinRank_def`,
    `PaperLib.SimpleGraph.posSemidefMaxNullity`, `PaperLib.SimpleGraph.posSemidefMaxNullity_def`,
    `PaperLib.SimpleGraph.posSemidefMinRank_le`,
    `PaperLib.SimpleGraph.le_posSemidefMinRank_iff`,
    `PaperLib.SimpleGraph.exists_mem_posSemidefPattern_rank_eq`,
    `PaperLib.SimpleGraph.le_posSemidefMaxNullity`,
    `PaperLib.SimpleGraph.posSemidefMaxNullity_le_iff`,
    `PaperLib.SimpleGraph.exists_mem_posSemidefPattern_nullity_eq`,
    `PaperLib.SimpleGraph.Iso.posSemidefMinRank_eq`,
    `PaperLib.SimpleGraph.posSemidefMinRank_add_posSemidefMaxNullity_eq_card`,
    `PaperLib.SimpleGraph.Iso.posSemidefMaxNullity_eq`.
- **Comparisons, scalar extension, edge clique cover bounds, and witness**:
  - `PaperLib.SimpleGraph.minRank_real_le_posSemidefMinRank_real`,
    `PaperLib.SimpleGraph.posSemidefMaxNullity_real_le_maxNullity_real`,
    `PaperLib.SimpleGraph.one_le_posSemidefMaxNullity`,
    `PaperLib.SimpleGraph.posSemidefMinRank_le_card_sub_one`,
    `PaperLib.SimpleGraph.posSemidefMinRank_complex_le_real`,
    `PaperLib.SimpleGraph.posSemidefMaxNullity_real_le_complex`,
    `PaperLib.SimpleGraph.posSemidefMinRank_real_le_edgeCliqueCoverNum`,
    `PaperLib.SimpleGraph.card_sub_edgeCliqueCoverNum_le_posSemidefMaxNullity_real`,
    `PaperLib.SimpleGraph.posSemidefMinRank_and_edgeCliqueCover_top_three`.

## References

- R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2012.
  DOI: `10.1017/cbo9781139020411`.
- F. Barioli, S. Fallat, and L. Hogben, *Computation of minimal rank and path cover number for
  certain graphs*, Linear Algebra and its Applications (2004).
  DOI: `10.1016/j.laa.2004.06.019`.
- S. M. Fallat and L. Hogben, *The minimum rank of symmetric matrices described by a graph:
  A survey*, Linear Algebra and its Applications (2007).
  DOI: `10.1016/j.laa.2007.05.036`.
- J. Ekstrand, C. Erickson, H. T. Hall, D. Hay, L. Hogben, R. Johnson, N. Kingsley, S. Osborne,
  T. Peters, J. Roat, A. Ross, D. D. Row, N. Warnberg, and M. Young, *Positive semidefinite zero
  forcing*, Linear Algebra and its Applications (2013).
  DOI: `10.1016/j.laa.2013.05.020`.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph _root_.Matrix
open scoped ComplexOrder

/-! ### Hermitian and Real Positive Semidefinite Minimum Rank & Nullity -/

section PosSemidefRank

variable {V : Type*}

/-- The **Hermitian positive semidefinite matrix pattern** `ℋ_+(G, R)` of `G` over a star-ordered
ring `R` (giving `𝒮_+(G)` at `R = ℝ` and `ℋ_+(G)` at `R = ℂ`). -/
@[expose] def posSemidefPattern (G : SimpleGraph V) (R : Type*) [Ring R] [PartialOrder R]
    [StarRing R] : Set (Matrix V V R) :=
  {A : Matrix V V R | A.PosSemidef ∧ ∀ i j, i ≠ j → (A i j ≠ 0 ↔ G.Adj i j)}

/-- Definitional unfolding of `PaperLib.SimpleGraph.posSemidefPattern`. -/
lemma posSemidefPattern_def (G : SimpleGraph V) (R : Type*) [Ring R] [PartialOrder R]
    [StarRing R] :
    posSemidefPattern G R =
      {A : Matrix V V R | A.PosSemidef ∧ ∀ i j, i ≠ j → (A i j ≠ 0 ↔ G.Adj i j)} := rfl

/-- Membership criterion for `PaperLib.SimpleGraph.posSemidefPattern`. -/
@[grind =]
lemma mem_posSemidefPattern_iff {G : SimpleGraph V} {R : Type*} [Ring R] [PartialOrder R]
    [StarRing R] {A : Matrix V V R} :
    A ∈ posSemidefPattern G R ↔ A.PosSemidef ∧ ∀ i j, i ≠ j → (A i j ≠ 0 ↔ G.Adj i j) := Iff.rfl

/-- Over `ℝ`, `posSemidefPattern G ℝ` coincides with `{A ∈ G.symmPattern ℝ | A.PosSemidef}`. -/
theorem mem_posSemidefPattern_real_iff {G : SimpleGraph V} {A : Matrix V V ℝ} :
    A ∈ posSemidefPattern G ℝ ↔ A ∈ G.symmPattern ℝ ∧ A.PosSemidef := by
  rw [mem_posSemidefPattern_iff, mem_symmPattern_iff]
  refine ⟨fun ⟨hpsd, hadj⟩ ↦ ⟨⟨?_, hadj⟩, hpsd⟩, fun ⟨⟨_, hadj⟩, hpsd⟩ ↦ ⟨hpsd, hadj⟩⟩
  exact Matrix.isHermitian_iff_isSymm.mp hpsd.isHermitian

private lemma exists_posSemidefPattern_of_isEdgeCliqueCover [Fintype V] {G : SimpleGraph V}
    (𝕜 : Type*) [RCLike 𝕜] {𝒞 : Set (Set V)} (h𝒞_fin : 𝒞.Finite)
    (h𝒞 : IsEdgeCliqueCover G 𝒞) :
    ∃ A ∈ posSemidefPattern G 𝕜, A.rank ≤ 𝒞.ncard := by
  classical
  have : Fintype 𝒞 := h𝒞_fin.fintype
  let F : Matrix 𝒞 V 𝕜 := fun c v ↦ if v ∈ c.1 then 1 else 0
  refine ⟨Fᴴ * F, ⟨Matrix.posSemidef_conjTranspose_mul_self F, fun u v huv ↦ ?_⟩, ?_⟩
  · have hentry : (Fᴴ * F) u v =
        ((Finset.univ.filter fun c : 𝒞 ↦ u ∈ c.1 ∧ v ∈ c.1).card : 𝕜) := by
      rw [Matrix.mul_apply]
      have hterm : ∀ c : 𝒞, Fᴴ u c * F c v = if u ∈ c.1 ∧ v ∈ c.1 then (1 : 𝕜) else 0 := by
        intro c
        rw [Matrix.conjTranspose_apply]
        dsimp only [F]
        by_cases hu : u ∈ c.1 <;> by_cases hv : v ∈ c.1 <;> simp [hu, hv]
      simp_rw [hterm]
      simp [Finset.sum_boole]
    rw [hentry, Nat.cast_ne_zero, ← pos_iff_ne_zero, Finset.card_pos]
    constructor
    · rintro ⟨c, hc_mem⟩
      obtain ⟨hu, hv⟩ := (Finset.mem_filter.mp hc_mem).2
      exact h𝒞.1 c.1 c.2 hu hv huv
    · intro hadj
      obtain ⟨C, hC_mem, hu, hv⟩ := h𝒞.2 hadj
      exact ⟨⟨C, hC_mem⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu, hv⟩⟩
  · have hcard_eq : Fintype.card 𝒞 = 𝒞.ncard :=
      Nat.card_eq_fintype_card.symm.trans (Set.ncard_def 𝒞).symm
    calc (Fᴴ * F).rank
      _ = F.rank := Matrix.rank_conjTranspose_mul_self F
      _ ≤ Fintype.card 𝒞 := F.rank_le_card_height
      _ = 𝒞.ncard := hcard_eq

/-- For every finite simple graph `G` and `RCLike` scalar field `𝕜`, `posSemidefPattern G 𝕜` is
nonempty. -/
theorem nonempty_posSemidefPattern [Finite V] (G : SimpleGraph V) (𝕜 : Type*) [RCLike 𝕜] :
    (posSemidefPattern G 𝕜).Nonempty := by
  have := Fintype.ofFinite V
  obtain ⟨C, _, hC⟩ := exists_finset_card_eq_edgeCliqueCoverNum G
  obtain ⟨A, hA, _⟩ := exists_posSemidefPattern_of_isEdgeCliqueCover 𝕜 C.finite_toSet hC
  exact ⟨A, hA⟩

/-- Reindexing along a graph isomorphism `e : G ≃g H` preserves `posSemidefPattern`. -/
theorem Iso.reindex_mem_posSemidefPattern_iff {W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} (𝕜 : Type*) [RCLike 𝕜] (e : G ≃g H)
    {A : Matrix V V 𝕜} :
    A.reindex e.toEquiv e.toEquiv ∈ posSemidefPattern H 𝕜 ↔ A ∈ posSemidefPattern G 𝕜 := by
  have hpsd_iff : (A.reindex e.toEquiv e.toEquiv).PosSemidef ↔ A.PosSemidef :=
    Matrix.posSemidef_submatrix_equiv e.toEquiv.symm
  rw [mem_posSemidefPattern_iff, mem_posSemidefPattern_iff, hpsd_iff]
  refine and_congr_right fun _ ↦ ⟨fun h i j hij ↦ ?_, fun h i j hij ↦ ?_⟩
  · have h1 := h (e i) (e j) (e.injective.ne hij)
    change A (e.symm (e i)) (e.symm (e j)) ≠ 0 ↔ H.Adj (e i) (e j) at h1
    rwa [e.symm_apply_apply, e.symm_apply_apply, e.map_adj_iff] at h1
  · have h1 := h (e.symm i) (e.symm j) (e.symm.injective.ne hij)
    change A (e.symm i) (e.symm j) ≠ 0 ↔ H.Adj i j
    rwa [e.symm.map_adj_iff] at h1

/-- The **minimum positive semidefinite rank** `mr_+^𝕜(G)` of a finite simple graph `G` over `𝕜`. -/
noncomputable def posSemidefMinRank (G : SimpleGraph V) (𝕜 : Type*) [Fintype V] [RCLike 𝕜] : ℕ :=
  sInf {r : ℕ | ∃ A ∈ posSemidefPattern G 𝕜, A.rank = r}

/-- Definitional unfolding of `PaperLib.SimpleGraph.posSemidefMinRank`. -/
lemma posSemidefMinRank_def (G : SimpleGraph V) (𝕜 : Type*) [Fintype V] [RCLike 𝕜] :
    posSemidefMinRank G 𝕜 = sInf {r : ℕ | ∃ A ∈ posSemidefPattern G 𝕜, A.rank = r} := by rfl

/-- The **maximum positive semidefinite nullity** `M_+^𝕜(G)` of a finite simple graph `G` over
`𝕜`. -/
noncomputable def posSemidefMaxNullity (G : SimpleGraph V) (𝕜 : Type*) [Fintype V] [RCLike 𝕜] :
    ℕ :=
  sSup {k : ℕ | ∃ A ∈ posSemidefPattern G 𝕜, Module.finrank 𝕜 (LinearMap.ker A.mulVecLin) = k}

/-- Definitional unfolding of `PaperLib.SimpleGraph.posSemidefMaxNullity`. -/
lemma posSemidefMaxNullity_def (G : SimpleGraph V) (𝕜 : Type*) [Fintype V] [RCLike 𝕜] :
    posSemidefMaxNullity G 𝕜 =
      sSup {k : ℕ | ∃ A ∈ posSemidefPattern G 𝕜,
        Module.finrank 𝕜 (LinearMap.ker A.mulVecLin) = k} := by rfl

private lemma bddAbove_posSemidef_nullities (G : SimpleGraph V) (𝕜 : Type*) [Fintype V]
    [RCLike 𝕜] :
    BddAbove {k : ℕ | ∃ A ∈ posSemidefPattern G 𝕜,
      Module.finrank 𝕜 (LinearMap.ker A.mulVecLin) = k} := by
  refine ⟨Fintype.card V, ?_⟩
  rintro _ ⟨A, _, rfl⟩
  have hrk := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [Module.finrank_pi 𝕜] at hrk
  omega

/-- Every `A ∈ posSemidefPattern G 𝕜` upper-bounds `posSemidefMinRank G 𝕜` by `A.rank`. -/
theorem posSemidefMinRank_le {G : SimpleGraph V} {𝕜 : Type*} [Fintype V] [RCLike 𝕜]
    {A : Matrix V V 𝕜} (hA : A ∈ posSemidefPattern G 𝕜) :
    posSemidefMinRank G 𝕜 ≤ A.rank :=
  Nat.sInf_le ⟨A, hA, rfl⟩

/-- Lower-bound characterization of `PaperLib.SimpleGraph.posSemidefMinRank`. -/
theorem le_posSemidefMinRank_iff {G : SimpleGraph V} {𝕜 : Type*} [Fintype V] [RCLike 𝕜] {k : ℕ} :
    k ≤ posSemidefMinRank G 𝕜 ↔ ∀ A ∈ posSemidefPattern G 𝕜, k ≤ A.rank := by
  obtain ⟨A₀, hA₀⟩ := nonempty_posSemidefPattern G 𝕜
  exact ⟨fun hk A hA ↦ hk.trans (posSemidefMinRank_le hA),
    fun hall ↦ le_csInf ⟨A₀.rank, A₀, hA₀, rfl⟩ fun _ ⟨A, hA, heq⟩ ↦ heq ▸ hall A hA⟩

/-- Attainment of `PaperLib.SimpleGraph.posSemidefMinRank`. -/
theorem exists_mem_posSemidefPattern_rank_eq (G : SimpleGraph V) (𝕜 : Type*) [Fintype V]
    [RCLike 𝕜] :
    ∃ A ∈ posSemidefPattern G 𝕜, A.rank = posSemidefMinRank G 𝕜 := by
  obtain ⟨A₀, hA₀⟩ := nonempty_posSemidefPattern G 𝕜
  exact Nat.sInf_mem (s := {r : ℕ | ∃ A ∈ posSemidefPattern G 𝕜, A.rank = r})
    ⟨A₀.rank, A₀, hA₀, rfl⟩

/-- Every `A ∈ posSemidefPattern G 𝕜` lower-bounds `posSemidefMaxNullity G 𝕜` by its nullity. -/
theorem le_posSemidefMaxNullity {G : SimpleGraph V} {𝕜 : Type*} [Fintype V] [RCLike 𝕜]
    {A : Matrix V V 𝕜} (hA : A ∈ posSemidefPattern G 𝕜) :
    Module.finrank 𝕜 (LinearMap.ker A.mulVecLin) ≤ posSemidefMaxNullity G 𝕜 :=
  le_csSup (bddAbove_posSemidef_nullities G 𝕜) ⟨A, hA, rfl⟩

/-- Upper-bound characterization of `PaperLib.SimpleGraph.posSemidefMaxNullity`. -/
theorem posSemidefMaxNullity_le_iff {G : SimpleGraph V} {𝕜 : Type*} [Fintype V] [RCLike 𝕜]
    {k : ℕ} :
    posSemidefMaxNullity G 𝕜 ≤ k ↔
      ∀ A ∈ posSemidefPattern G 𝕜, Module.finrank 𝕜 (LinearMap.ker A.mulVecLin) ≤ k := by
  obtain ⟨A₀, hA₀⟩ := nonempty_posSemidefPattern G 𝕜
  exact ⟨fun hk A hA ↦ (le_posSemidefMaxNullity hA).trans hk,
    fun hall ↦ csSup_le ⟨_, A₀, hA₀, rfl⟩ fun _ ⟨A, hA, heq⟩ ↦ heq ▸ hall A hA⟩

/-- Attainment of `PaperLib.SimpleGraph.posSemidefMaxNullity`. -/
theorem exists_mem_posSemidefPattern_nullity_eq (G : SimpleGraph V) (𝕜 : Type*) [Fintype V]
    [RCLike 𝕜] :
    ∃ A ∈ posSemidefPattern G 𝕜,
      Module.finrank 𝕜 (LinearMap.ker A.mulVecLin) = posSemidefMaxNullity G 𝕜 := by
  obtain ⟨A₀, hA₀⟩ := nonempty_posSemidefPattern G 𝕜
  exact Nat.sSup_mem
    (s := {k : ℕ | ∃ A ∈ posSemidefPattern G 𝕜, Module.finrank 𝕜 (LinearMap.ker A.mulVecLin) = k})
    ⟨_, A₀, hA₀, rfl⟩ (bddAbove_posSemidef_nullities G 𝕜)

/-- Graph isomorphisms preserve `posSemidefMinRank`. -/
theorem Iso.posSemidefMinRank_eq {W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (𝕜 : Type*) [RCLike 𝕜] (e : G ≃g H) :
    posSemidefMinRank G 𝕜 = posSemidefMinRank H 𝕜 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨B, hB, hrk⟩ := exists_mem_posSemidefPattern_rank_eq H 𝕜
    have hmem : B.reindex e.symm.toEquiv e.symm.toEquiv ∈ posSemidefPattern G 𝕜 :=
      (Iso.reindex_mem_posSemidefPattern_iff 𝕜 e.symm).mpr hB
    exact (posSemidefMinRank_le hmem).trans_eq ((Matrix.rank_reindex _ _ _).trans hrk)
  · obtain ⟨A, hA, hrk⟩ := exists_mem_posSemidefPattern_rank_eq G 𝕜
    have hmem : A.reindex e.toEquiv e.toEquiv ∈ posSemidefPattern H 𝕜 :=
      (Iso.reindex_mem_posSemidefPattern_iff 𝕜 e).mpr hA
    exact (posSemidefMinRank_le hmem).trans_eq ((Matrix.rank_reindex _ _ _).trans hrk)

/-- **Rank-nullity duality for positive semidefinite minimum rank and maximum nullity**:
`posSemidefMinRank G 𝕜 + posSemidefMaxNullity G 𝕜 = Fintype.card V`. -/
theorem posSemidefMinRank_add_posSemidefMaxNullity_eq_card (G : SimpleGraph V) (𝕜 : Type*)
    [Fintype V] [RCLike 𝕜] :
    posSemidefMinRank G 𝕜 + posSemidefMaxNullity G 𝕜 = Fintype.card V := by
  have hsum : ∀ A : Matrix V V 𝕜,
      A.rank + Module.finrank 𝕜 (LinearMap.ker A.mulVecLin) = Fintype.card V := by
    intro A
    have h := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    rwa [Module.finrank_pi 𝕜] at h
  obtain ⟨A₁, hA₁, hrk₁⟩ := exists_mem_posSemidefPattern_rank_eq G 𝕜
  obtain ⟨A₂, hA₂, hnul₂⟩ := exists_mem_posSemidefPattern_nullity_eq G 𝕜
  have h1 := le_posSemidefMaxNullity hA₁
  have h2 := posSemidefMinRank_le hA₂
  have hs1 := hsum A₁
  have hs2 := hsum A₂
  omega

/-- Graph isomorphisms preserve `posSemidefMaxNullity`. -/
theorem Iso.posSemidefMaxNullity_eq {W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (𝕜 : Type*) [RCLike 𝕜] (e : G ≃g H) :
    posSemidefMaxNullity G 𝕜 = posSemidefMaxNullity H 𝕜 := by
  have hG := posSemidefMinRank_add_posSemidefMaxNullity_eq_card G 𝕜
  have hH := posSemidefMinRank_add_posSemidefMaxNullity_eq_card H 𝕜
  have hcard : Fintype.card V = Fintype.card W := Fintype.card_congr e.toEquiv
  have hrk := Iso.posSemidefMinRank_eq 𝕜 e
  omega

/-- Symmetric minimum rank is bounded above by real positive semidefinite minimum rank:
`G.minRank ℝ ≤ posSemidefMinRank G ℝ`. -/
theorem minRank_real_le_posSemidefMinRank_real [Fintype V] (G : SimpleGraph V) :
    G.minRank ℝ ≤ posSemidefMinRank G ℝ := by
  obtain ⟨A, hA, hrk⟩ := exists_mem_posSemidefPattern_rank_eq G ℝ
  exact (minRank_le (mem_posSemidefPattern_real_iff.mp hA).1).trans_eq hrk

/-- Real positive semidefinite maximum nullity is bounded above by symmetric maximum nullity:
`posSemidefMaxNullity G ℝ ≤ maxNullity G ℝ`. -/
theorem posSemidefMaxNullity_real_le_maxNullity_real [Fintype V] (G : SimpleGraph V) :
    posSemidefMaxNullity G ℝ ≤ maxNullity G ℝ := by
  have h1 := minRank_add_maxNullity_eq_card G ℝ
  have h2 := posSemidefMinRank_add_posSemidefMaxNullity_eq_card G ℝ
  have h3 := minRank_real_le_posSemidefMinRank_real G
  omega

/-- Every nonempty finite simple graph `G` satisfies `1 ≤ posSemidefMaxNullity G 𝕜` over any
`RCLike` scalar field `𝕜` (witnessed by the directed-edge incidence Gram matrix). -/
theorem one_le_posSemidefMaxNullity [Fintype V] [Nonempty V] (G : SimpleGraph V)
    (𝕜 : Type*) [RCLike 𝕜] :
    1 ≤ posSemidefMaxNullity G 𝕜 := by
  classical
  let P := {p : V × V | G.Adj p.1 p.2}
  let F : Matrix P V 𝕜 := fun p x ↦ if x = p.1.1 then 1 else if x = p.1.2 then -1 else 0
  have hmem : Fᴴ * F ∈ posSemidefPattern G 𝕜 := by
    refine ⟨Matrix.posSemidef_conjTranspose_mul_self F, fun i j hij ↦ ?_⟩
    rw [Matrix.mul_apply]
    by_cases hadj : G.Adj i j
    · have hp1 : (i, j) ∈ P := hadj
      have hp2 : (j, i) ∈ P := hadj.symm
      have hp_ne : (⟨(i, j), hp1⟩ : P) ≠ ⟨(j, i), hp2⟩ := fun h ↦
        hij (Prod.mk.inj (Subtype.mk.inj h)).1
      have hsum : ∑ p : P, Fᴴ i p * F p j = (-2 : 𝕜) := by
        rw [← Finset.sum_subset (s₁ := {⟨(i, j), hp1⟩, ⟨(j, i), hp2⟩}) (Finset.subset_univ _)]
        · rw [Finset.sum_pair hp_ne, Matrix.conjTranspose_apply, Matrix.conjTranspose_apply]
          dsimp only [F]
          simp only [hij, hij.symm, ↓reduceIte, star_one, star_neg, mul_neg, mul_one]
          norm_num
        · intro p _ hp_not
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp_not
          rw [Matrix.conjTranspose_apply]
          dsimp only [F]
          by_cases hi1 : i = p.1.1
          · by_cases hj2 : j = p.1.2
            · exact False.elim (hp_not.1 (Subtype.ext (Prod.ext hi1.symm hj2.symm)))
            · have hj1 : j ≠ p.1.1 := fun h ↦ hij (hi1.trans h.symm)
              simp only [hj1, hj2, ↓reduceIte, mul_zero]
          · by_cases hi2 : i = p.1.2
            · by_cases hj1 : j = p.1.1
              · exact False.elim (hp_not.2 (Subtype.ext (Prod.ext hj1.symm hi2.symm)))
              · have hj2 : j ≠ p.1.2 := fun h ↦ hij (hi2.trans h.symm)
                simp only [hj1, hj2, ↓reduceIte, mul_zero]
            · simp only [hi1, hi2, ↓reduceIte, star_zero, zero_mul]
      rw [hsum]
      exact ⟨fun _ ↦ hadj, fun _ ↦ by norm_num⟩
    · have hsum : ∑ p : P, Fᴴ i p * F p j = 0 := by
        refine Finset.sum_eq_zero fun p _ ↦ ?_
        rw [Matrix.conjTranspose_apply]
        dsimp only [F]
        by_cases hi1 : i = p.1.1
        · have hj2 : j ≠ p.1.2 := fun hj2 ↦ hadj (hi1 ▸ hj2 ▸ p.2)
          have hj1 : j ≠ p.1.1 := fun h ↦ hij (hi1.trans h.symm)
          simp only [hj1, hj2, ↓reduceIte, mul_zero]
        · by_cases hi2 : i = p.1.2
          · have hj1 : j ≠ p.1.1 := fun hj1 ↦ hadj (hi2 ▸ hj1 ▸ p.2.symm)
            have hj2 : j ≠ p.1.2 := fun h ↦ hij (hi2.trans h.symm)
            simp only [hj1, hj2, ↓reduceIte, mul_zero]
          · simp only [hi1, hi2, ↓reduceIte, star_zero, zero_mul]
      rw [hsum]
      exact ⟨fun h ↦ False.elim (h rfl), fun h ↦ False.elim (hadj h)⟩
  have hker : (fun _ : V ↦ (1 : 𝕜)) ∈ LinearMap.ker (Fᴴ * F).mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec]
    have hF1 : F *ᵥ (fun _ : V ↦ (1 : 𝕜)) = 0 := by
      ext p
      rw [Matrix.mulVec, dotProduct]
      have hne : p.1.1 ≠ p.1.2 := G.ne_of_adj p.2
      rw [← Finset.sum_subset (s₁ := {p.1.1, p.1.2}) (Finset.subset_univ _)]
      · rw [Finset.sum_pair hne, Pi.zero_apply]
        simp only [F, hne.symm, ↓reduceIte, mul_one, add_neg_cancel]
      · intro x _ hx
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
        simp only [F, hx.1, hx.2, ↓reduceIte, zero_mul]
    rw [hF1, Matrix.mulVec_zero]
  have hne_zero : (⟨fun _ : V ↦ (1 : 𝕜), hker⟩ : LinearMap.ker (Fᴴ * F).mulVecLin) ≠ 0 := by
    obtain ⟨v₀⟩ := ‹Nonempty V›
    intro h0
    have hv := congrFun (congrArg Subtype.val h0) v₀
    exact one_ne_zero hv
  have hpos : 0 < Module.finrank 𝕜 (LinearMap.ker (Fᴴ * F).mulVecLin) :=
    Module.finrank_pos_iff.mpr ⟨⟨_, hker⟩, 0, hne_zero⟩
  exact Nat.succ_le_of_lt (hpos.trans_le (le_posSemidefMaxNullity hmem))

/-- Every nonempty finite simple graph `G` satisfies
`posSemidefMinRank G 𝕜 ≤ Fintype.card V - 1`. -/
theorem posSemidefMinRank_le_card_sub_one [Fintype V] [Nonempty V] (G : SimpleGraph V)
    (𝕜 : Type*) [RCLike 𝕜] :
    posSemidefMinRank G 𝕜 ≤ Fintype.card V - 1 := by
  have hsum := posSemidefMinRank_add_posSemidefMaxNullity_eq_card G 𝕜
  have h1 := one_le_posSemidefMaxNullity G 𝕜
  omega

private lemma map_ofReal_mem_posSemidefPattern_and_rank_eq [Fintype V] {G : SimpleGraph V}
    {A : Matrix V V ℝ} (hA : A ∈ posSemidefPattern G ℝ) :
    A.map (Complex.ofRealHom : ℝ →+* ℂ) ∈ posSemidefPattern G ℂ ∧
      (A.map (Complex.ofRealHom : ℝ →+* ℂ)).rank = A.rank := by
  classical
  obtain ⟨X, hX⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp hA.1
  let φ : ℝ →+* ℂ := Complex.ofRealHom
  have hgram : A.map φ = (X.map φ)ᴴ * (X.map φ) := by
    rw [hX]
    ext i j
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, φ]
  refine ⟨⟨hgram ▸ Matrix.posSemidef_conjTranspose_mul_self (X.map φ), fun i j hij ↦ ?_⟩,
    Matrix.rank_map A φ⟩
  simpa [φ] using hA.2 i j hij

/-- **Real-to-complex positive semidefinite minimum rank inequality**:
`posSemidefMinRank G ℂ ≤ posSemidefMinRank G ℝ`. -/
theorem posSemidefMinRank_complex_le_real [Fintype V] (G : SimpleGraph V) :
    posSemidefMinRank G ℂ ≤ posSemidefMinRank G ℝ := by
  obtain ⟨A, hA, hrk⟩ := exists_mem_posSemidefPattern_rank_eq G ℝ
  obtain ⟨hAℂ, heq⟩ := map_ofReal_mem_posSemidefPattern_and_rank_eq hA
  exact (posSemidefMinRank_le hAℂ).trans_eq (heq.trans hrk)

/-- **Real-to-complex positive semidefinite maximum nullity inequality**:
`posSemidefMaxNullity G ℝ ≤ posSemidefMaxNullity G ℂ`. -/
theorem posSemidefMaxNullity_real_le_complex [Fintype V] (G : SimpleGraph V) :
    posSemidefMaxNullity G ℝ ≤ posSemidefMaxNullity G ℂ := by
  have h1 := posSemidefMinRank_add_posSemidefMaxNullity_eq_card G ℝ
  have h2 := posSemidefMinRank_add_posSemidefMaxNullity_eq_card G ℂ
  have h3 := posSemidefMinRank_complex_le_real G
  omega

/-- **Edge clique cover upper bound on real positive semidefinite minimum rank**:
`posSemidefMinRank G ℝ ≤ edgeCliqueCoverNum G`. -/
theorem posSemidefMinRank_real_le_edgeCliqueCoverNum [Fintype V] (G : SimpleGraph V) :
    posSemidefMinRank G ℝ ≤ edgeCliqueCoverNum G := by
  obtain ⟨C, hcard, hC⟩ := exists_finset_card_eq_edgeCliqueCoverNum G
  obtain ⟨A, hA, hrk⟩ := exists_posSemidefPattern_of_isEdgeCliqueCover ℝ C.finite_toSet hC
  exact (posSemidefMinRank_le hA).trans (hrk.trans_eq ((Set.ncard_coe_finset C).trans hcard))

/-- **Edge clique cover lower bound on real positive semidefinite maximum nullity**:
`Fintype.card V - edgeCliqueCoverNum G ≤ posSemidefMaxNullity G ℝ`. -/
theorem card_sub_edgeCliqueCoverNum_le_posSemidefMaxNullity_real [Fintype V]
    (G : SimpleGraph V) :
    Fintype.card V - edgeCliqueCoverNum G ≤ posSemidefMaxNullity G ℝ := by
  have h1 := posSemidefMinRank_add_posSemidefMaxNullity_eq_card G ℝ
  have h2 := posSemidefMinRank_real_le_edgeCliqueCoverNum G
  omega

/-- Nontrivial witness on `(⊤ : SimpleGraph (Fin 3))`: edge clique cover number `1`, minimum
positive semidefinite rank `1`, and maximum positive semidefinite nullity `2`. -/
theorem posSemidefMinRank_and_edgeCliqueCover_top_three :
    edgeCliqueCoverNum (⊤ : SimpleGraph (Fin 3)) = 1 ∧
      posSemidefMinRank (⊤ : SimpleGraph (Fin 3)) ℝ = 1 ∧
      posSemidefMaxNullity (⊤ : SimpleGraph (Fin 3)) ℝ = 2 := by
  have hcc : edgeCliqueCoverNum (⊤ : SimpleGraph (Fin 3)) = 1 :=
    edgeCliqueCoverNum_top_of_nontrivial
  have hmr_ge : 1 ≤ posSemidefMinRank (⊤ : SimpleGraph (Fin 3)) ℝ := by
    have htop := minRank_top (V := Fin 3) ℝ (by decide)
    exact htop ▸ minRank_real_le_posSemidefMinRank_real (⊤ : SimpleGraph (Fin 3))
  have hmr_le := posSemidefMinRank_real_le_edgeCliqueCoverNum (⊤ : SimpleGraph (Fin 3))
  have hsum := posSemidefMinRank_add_posSemidefMaxNullity_eq_card (⊤ : SimpleGraph (Fin 3)) ℝ
  rw [Fintype.card_fin] at hsum
  omega

end PosSemidefRank

end PaperLib.SimpleGraph
