module

public import PaperLib.AlgebraicTopology.SimplicialComplex.StrongCollapse
public import PaperLib.AlgebraicTopology.SimplicialComplex.LocallyInjective
public import PaperLib.AlgebraicTopology.SimplicialComplex.SectionalCategory
public import PaperLib.Combinatorics.SimpleGraph.ForestArboricity.Basic

/-!
# Simplicial Geometric Category and Graph Arboricity Correspondence

This module defines the normalized simplicial geometric category
`PaperLib.PreAbstractSimplicialComplex.simplicialGscatENat` of a `PreAbstractSimplicialComplex`,
establishes its basic cover, monotonicity, finiteness, and simplicial-equivalence invariance
properties together with the lower bound `simplicialLSCatENat ≤ simplicialGscatENat`, and proves
the theorem of Fernández-Ternero, Macías-Virgós, Minuz, and Vilches identifying the simplicial
geometric category of the one-dimensional graph complex `PaperLib.SimpleGraph.graphComplex G` of
a finite connected simple graph `G` with its reduced arboricity
`PaperLib.SimpleGraph.reducedArboricity G`.

All invariants are normalized so that a cover by `n + 1` strongly collapsible subcomplexes
witnesses value `≤ n`, taking values in `ℕ∞` with `⊤` when no finite cover exists. In particular,
the empty complex `⊥` has no strongly collapsible subcomplexes and therefore satisfies
`simplicialGscatENat ⊥ = ⊤`, while `simplicialGscatENat K = 0` holds unconditionally if and only
if `K` is strongly collapsible.

## Main declarations

- `PaperLib.PreAbstractSimplicialComplex.HasGscatCover`,
  `PaperLib.PreAbstractSimplicialComplex.hasGscatCover_def`,
  `PaperLib.PreAbstractSimplicialComplex.hasGscatCover_iff`,
  `PaperLib.PreAbstractSimplicialComplex.hasGscatCover_iff_iSup`,
  `PaperLib.PreAbstractSimplicialComplex.HasGscatCover.mono`.
- `PaperLib.PreAbstractSimplicialComplex.simplicialGscatENat`,
  `PaperLib.PreAbstractSimplicialComplex.simplicialGscatENat_def`,
  `PaperLib.PreAbstractSimplicialComplex.simplicialGscatENat_le_iff`,
  `PaperLib.PreAbstractSimplicialComplex.simplicialGscatENat_eq_top_iff`,
  `PaperLib.PreAbstractSimplicialComplex.simplicialGscatENat_bot`,
  `PaperLib.PreAbstractSimplicialComplex.simplicialGscatENat_eq_zero_iff`,
  `PaperLib.PreAbstractSimplicialComplex.simplicialLSCatENat_le_simplicialGscatENat`,
  `PaperLib.PreAbstractSimplicialComplex.IsFinite.exists_hasGscatCover`,
  `PaperLib.PreAbstractSimplicialComplex.IsFinite.simplicialGscatENat_lt_top`,
  `PaperLib.PreAbstractSimplicialComplex.SimplicialEquiv.simplicialGscatENat_eq`.
- `PaperLib.SimpleGraph.simplicialGscatENat_graphComplex_eq_reducedArboricity`,
  `PaperLib.SimpleGraph.simplicialGscatENat_graphComplex_lt_top`,
  `PaperLib.SimpleGraph.simplicialGscatENat_graphComplex_eq_zero_iff`,
  `PaperLib.SimpleGraph.Iso.simplicialGscatENat_graphComplex_eq`.
- Concrete witnesses:
  `PaperLib.SimpleGraph.simplicialGscatENat_graphComplex_pathGraph_four`,
  `PaperLib.SimpleGraph.simplicialGscatENat_graphComplex_cycleGraph_three`,
  `PaperLib.SimpleGraph.simplicialGscatENat_graphComplex_completeGraph_four`,
  `PaperLib.SimpleGraph.simplicialGscatENat_graphComplex_completeGraph_five`,
  `PaperLib.PreAbstractSimplicialComplex.simplicialGscatENat_simplexBoundary_univ_fin_two`.

## References

- D. Fernández-Ternero, E. Macías-Virgós, and J. A. Vilches,
  *Lusternik--Schnirelmann category of simplicial complexes and finite spaces*,
  Topology Appl. **194** (2015), 37–50.
- D. Fernández-Ternero, E. Macías-Virgós, E. Minuz, and J. A. Vilches,
  *Simplicial Lusternik--Schnirelmann category*, Publ. Mat. **63** (2019), 265–293,
  doi:10.5565/publmat6311909.
- J. A. Barmak, *Algebraic Topology of Finite Topological Spaces and Applications*,
  Lecture Notes in Math., vol. 2032, Springer, 2011, doi:10.1007/978-3-642-22003-6.
- O. Cornea, G. Lupton, J. Oprea, and D. Tanré, *Lusternik--Schnirelmann Category*,
  Math. Surveys Monogr., vol. 103, Amer. Math. Soc., 2003, doi:10.1090/surv/103.
-/

public section

namespace PaperLib.PreAbstractSimplicialComplex

open _root_.PreAbstractSimplicialComplex

private theorem iInf_natCast_le_natCast_iff {P : ℕ → Prop} (hmono : ∀ ⦃m n⦄, m ≤ n → P m → P n)
    {n : ℕ} : (⨅ (k : ℕ) (_ : P k), (k : ℕ∞)) ≤ (n : ℕ∞) ↔ P n := by
  refine ⟨fun h ↦ ?_, fun hn ↦ iInf_le_of_le n (iInf_le _ hn)⟩
  have hlt : (⨅ (k : ℕ) (_ : P k), (k : ℕ∞)) < ((n + 1 : ℕ) : ℕ∞) :=
    lt_of_le_of_lt h (by exact_mod_cast Nat.lt_succ_self n)
  rw [iInf_lt_iff] at hlt
  obtain ⟨k, hk⟩ := hlt
  rw [iInf_lt_iff] at hk
  obtain ⟨hPk, hkn⟩ := hk
  exact hmono (Nat.lt_succ_iff.mp (by exact_mod_cast hkn)) hPk

private theorem iInf_natCast_eq_top_iff {P : ℕ → Prop} :
    (⨅ (k : ℕ) (_ : P k), (k : ℕ∞)) = ⊤ ↔ ∀ n, ¬ P n := by
  simp [iInf_eq_top]

private theorem mem_iSup_iff {α ι : Type*} {Ω : ι → PreAbstractSimplicialComplex α}
    {σ : Finset α} : σ ∈ ⨆ i, Ω i ↔ ∃ i, σ ∈ Ω i := by
  refine ⟨fun hσ ↦ ?_, fun ⟨i, hi⟩ ↦ le_iSup Ω i hi⟩
  obtain ⟨_, ⟨i, rfl⟩, hi⟩ := Set.mem_iUnion₂.mp hσ
  exact ⟨i, hi⟩

private theorem sameStrongHomotopyType_of_simplicialEquiv {α β : Type*}
    [DecidableEq α] [DecidableEq β]
    {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}
    (e : SimplicialEquiv K L) : SameStrongHomotopyType K L := by
  refine ⟨e.toSimplicialMap, e.symm.toSimplicialMap, ?_, ?_⟩
  · rw [show e.symm.toSimplicialMap.comp e.toSimplicialMap = SimplicialMap.id K from
      DFunLike.ext _ _ fun x ↦ by simp [e.symm_apply_apply x]]
    exact SameContiguityClass.refl _
  · rw [show e.toSimplicialMap.comp e.symm.toSimplicialMap = SimplicialMap.id L from
      DFunLike.ext _ _ fun y ↦ by simp [e.apply_symm_apply y]]
    exact SameContiguityClass.refl _

/-! ### Simplicial geometric category -/

section GeometricCategory

variable {α β : Type*}

/-- A pre-abstract simplicial complex `K` admits a **geometric category cover** of size `n + 1`
when `K` is covered by `n + 1` strongly collapsible subcomplexes. -/
@[expose] def HasGscatCover [DecidableEq α] (K : PreAbstractSimplicialComplex α) (n : ℕ) :
    Prop :=
  ∃ Ω : Fin (n + 1) → PreAbstractSimplicialComplex α,
    (∀ i, Ω i ≤ K) ∧ (∀ σ ∈ K, ∃ i, σ ∈ Ω i) ∧ ∀ i, (Ω i).IsStronglyCollapsible

/-- Definitional equation for `PaperLib.PreAbstractSimplicialComplex.HasGscatCover`. -/
theorem hasGscatCover_def [DecidableEq α] (K : PreAbstractSimplicialComplex α) (n : ℕ) :
    HasGscatCover K n =
      (∃ Ω : Fin (n + 1) → PreAbstractSimplicialComplex α,
        (∀ i, Ω i ≤ K) ∧ (∀ σ ∈ K, ∃ i, σ ∈ Ω i) ∧ ∀ i, (Ω i).IsStronglyCollapsible) :=
  rfl

/-- Characterization of `PaperLib.PreAbstractSimplicialComplex.HasGscatCover`. -/
theorem hasGscatCover_iff [DecidableEq α] {K : PreAbstractSimplicialComplex α} {n : ℕ} :
    HasGscatCover K n ↔
      ∃ Ω : Fin (n + 1) → PreAbstractSimplicialComplex α,
        (∀ i, Ω i ≤ K) ∧ (∀ σ ∈ K, ∃ i, σ ∈ Ω i) ∧ ∀ i, (Ω i).IsStronglyCollapsible :=
  Iff.rfl

/-- Characterization of `PaperLib.PreAbstractSimplicialComplex.HasGscatCover` in terms of
lattice suprema: `K` admits a geometric category cover of size `n + 1` if and only if `K` is the
supremum of `n + 1` strongly collapsible subcomplexes. -/
theorem hasGscatCover_iff_iSup [DecidableEq α] {K : PreAbstractSimplicialComplex α} {n : ℕ} :
    HasGscatCover K n ↔
      ∃ Ω : Fin (n + 1) → PreAbstractSimplicialComplex α,
        (⨆ i, Ω i = K) ∧ ∀ i, (Ω i).IsStronglyCollapsible := by
  rw [hasGscatCover_iff]
  refine ⟨fun ⟨Ω, hle, hcov, hsc⟩ ↦ ⟨Ω, ?_, hsc⟩, fun ⟨Ω, hsup, hsc⟩ ↦ ⟨Ω, ?_, ?_, hsc⟩⟩
  · exact le_antisymm (iSup_le hle) fun σ hσ ↦
      let ⟨i, hi⟩ := hcov σ hσ
      le_iSup Ω i hi
  · exact fun i ↦ (le_iSup Ω i).trans hsup.le
  · intro σ hσ
    rw [← hsup] at hσ
    exact mem_iSup_iff.mp hσ

/-- Geometric category covers are monotone in the cover bound. -/
theorem HasGscatCover.mono [DecidableEq α] {K : PreAbstractSimplicialComplex α} {m n : ℕ}
    (hmn : m ≤ n) (h : HasGscatCover K m) : HasGscatCover K n := by
  obtain ⟨Ω, hle, hcov, hsc⟩ := hasGscatCover_iff.mp h
  refine hasGscatCover_iff.mpr
    ⟨fun i ↦ Ω ⟨min i.val m, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩,
      fun i ↦ hle _, fun σ hσ ↦ ?_, fun i ↦ hsc _⟩
  obtain ⟨i, hi⟩ := hcov σ hσ
  refine ⟨Fin.castLE (Nat.succ_le_succ hmn) i, ?_⟩
  have hmin : min i.val m = i.val := Nat.min_eq_left (Nat.lt_succ_iff.mp i.isLt)
  simpa [Fin.castLE, hmin] using hi

/-- The normalized **simplicial geometric category** `gscat(K) ∈ ℕ∞`, defined as the smallest `n`
such that `K` can be covered by `n + 1` strongly collapsible subcomplexes (or `⊤` if no finite
cover exists). -/
@[expose] noncomputable def simplicialGscatENat [DecidableEq α]
    (K : PreAbstractSimplicialComplex α) : ℕ∞ :=
  ⨅ (n : ℕ) (_ : HasGscatCover K n), (n : ℕ∞)

/-- Definitional equation for `PaperLib.PreAbstractSimplicialComplex.simplicialGscatENat`. -/
theorem simplicialGscatENat_def [DecidableEq α] (K : PreAbstractSimplicialComplex α) :
    simplicialGscatENat K = ⨅ (n : ℕ) (_ : HasGscatCover K n), (n : ℕ∞) := rfl

/-- `simplicialGscatENat K ≤ n` if and only if `K` admits a geometric category cover of size
`n + 1`. -/
theorem simplicialGscatENat_le_iff [DecidableEq α] {K : PreAbstractSimplicialComplex α} {n : ℕ} :
    simplicialGscatENat K ≤ (n : ℕ∞) ↔ HasGscatCover K n :=
  iInf_natCast_le_natCast_iff fun _ _ hmn ↦ HasGscatCover.mono hmn

/-- `simplicialGscatENat K = ⊤` if and only if `K` admits no finite geometric category cover. -/
theorem simplicialGscatENat_eq_top_iff [DecidableEq α] {K : PreAbstractSimplicialComplex α} :
    simplicialGscatENat K = ⊤ ↔ ∀ n, ¬ HasGscatCover K n :=
  iInf_natCast_eq_top_iff

/-- The empty pre-abstract simplicial complex `⊥` has simplicial geometric category `⊤`, because
no subcomplex of `⊥` is strongly collapsible. -/
@[simp] theorem simplicialGscatENat_bot [DecidableEq α] :
    simplicialGscatENat (⊥ : PreAbstractSimplicialComplex α) = ⊤ := by
  rw [simplicialGscatENat_eq_top_iff]
  intro n hcov
  obtain ⟨Ω, hle, _, hsc⟩ := hasGscatCover_iff.mp hcov
  have hbot : Ω 0 = ⊥ := le_bot_iff.mp (hle 0)
  obtain ⟨v, hv, _⟩ := isStronglyCollapsible_iff.mp (hsc 0)
  rw [hbot, vertices_bot] at hv
  exact hv

/-- A pre-abstract simplicial complex has simplicial geometric category `0` if and only if it is
strongly collapsible (unconditionally, without requiring active vertices). -/
theorem simplicialGscatENat_eq_zero_iff [DecidableEq α] {K : PreAbstractSimplicialComplex α} :
    simplicialGscatENat K = 0 ↔ K.IsStronglyCollapsible := by
  rw [← nonpos_iff_eq_zero, ← Nat.cast_zero, simplicialGscatENat_le_iff]
  refine ⟨fun h ↦ ?_, fun hsc ↦ ?_⟩
  · obtain ⟨Ω, hle, hcov, hsc⟩ := hasGscatCover_iff.mp h
    have heq : Ω 0 = K := le_antisymm (hle 0) fun σ hσ ↦ by
      obtain ⟨i, hi⟩ := hcov σ hσ
      rwa [Fin.eq_zero i] at hi
    exact heq ▸ hsc 0
  · exact hasGscatCover_iff.mpr ⟨fun _ ↦ K, fun _ ↦ le_rfl, fun _ hσ ↦ ⟨0, hσ⟩, fun _ ↦ hsc⟩

/-- Simplicial Lusternik--Schnirelmann category is bounded above by simplicial geometric category:
`scat(K) ≤ gscat(K)`. -/
theorem simplicialLSCatENat_le_simplicialGscatENat [DecidableEq α]
    (K : PreAbstractSimplicialComplex α) :
    K.simplicialLSCatENat ≤ simplicialGscatENat K := by
  refine le_iInf₂ fun n hn ↦ simplicialLSCatENat_le_iff.mpr ?_
  obtain ⟨Ω, hle, hcov, hsc⟩ := hasGscatCover_iff.mp hn
  exact hasLSCatCover_iff.mpr
    ⟨Ω, hcov, fun i ↦ isCategoricalSubcomplex_of_isStronglyCollapsible (hle i) (hsc i)⟩

/-- Every finite pre-abstract simplicial complex with at least one active vertex admits a finite
geometric category cover. -/
theorem IsFinite.exists_hasGscatCover [DecidableEq α] {K : PreAbstractSimplicialComplex α}
    (hK : K.IsFinite) (hne : K.vertices.Nonempty) : ∃ n, HasGscatCover K n := by
  obtain ⟨v₀, hv₀⟩ := hne
  have hfin : K.faces.Finite := isFinite_iff_faces_finite.mp hK
  let F : Finset (Finset α) := hfin.toFinset
  have hpos : 0 < F.card :=
    Finset.card_pos.mpr ⟨{v₀}, hfin.mem_toFinset.mpr (mem_vertices.mp hv₀)⟩
  have hcard : F.card - 1 + 1 = F.card := Nat.sub_add_cancel hpos
  let e : Fin (F.card - 1 + 1) → F := fun i ↦ F.equivFin.symm (Fin.cast hcard i)
  refine ⟨F.card - 1, hasGscatCover_iff.mpr ⟨fun i ↦ simplex (e i).1, fun i ↦ ?_,
    fun σ hσ ↦ ?_, fun i ↦ ?_⟩⟩
  · exact simplex_le_iff.mpr fun _ ↦ hfin.mem_toFinset.mp (e i).2
  · refine ⟨Fin.cast hcard.symm (F.equivFin ⟨σ, hfin.mem_toFinset.mpr hσ⟩), ?_⟩
    simpa [e] using self_mem_simplex.mpr (K.isRelLowerSet_faces hσ).1
  · obtain ⟨w, hw⟩ := (K.isRelLowerSet_faces (hfin.mem_toFinset.mp (e i).2)).1
    exact (isCone_simplex hw).isStronglyCollapsible

/-- Every finite pre-abstract simplicial complex with at least one active vertex has finite
simplicial geometric category. -/
theorem IsFinite.simplicialGscatENat_lt_top [DecidableEq α] {K : PreAbstractSimplicialComplex α}
    (hK : K.IsFinite) (hne : K.vertices.Nonempty) : simplicialGscatENat K < ⊤ := by
  obtain ⟨n, hn⟩ := IsFinite.exists_hasGscatCover hK hne
  exact lt_of_le_of_lt (simplicialGscatENat_le_iff.mpr hn) (ENat.natCast_lt_top n)

private theorem simplicialGscatENat_le_of_simplicialEquiv [DecidableEq α] [DecidableEq β]
    {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}
    (e : SimplicialEquiv K L) : simplicialGscatENat L ≤ simplicialGscatENat K := by
  refine le_iInf₂ fun n hn ↦ simplicialGscatENat_le_iff.mpr ?_
  obtain ⟨Ω, hle, hcov, hsc⟩ := hasGscatCover_iff.mp hn
  refine hasGscatCover_iff.mpr ⟨fun i ↦ (Ω i).map e, fun i τ hτ ↦ ?_, fun τ hτ ↦ ?_, fun i ↦ ?_⟩
  · obtain ⟨σ, hσ, rfl⟩ := mem_map_iff.mp hτ
    exact (e.image_mem_iff σ).mpr (hle i hσ)
  · have hσK : τ.image e.symm ∈ K := (e.symm.image_mem_iff τ).mpr hτ
    obtain ⟨i, hi⟩ := hcov (τ.image e.symm) hσK
    refine ⟨i, mem_map_iff.mpr ⟨τ.image e.symm, hi, ?_⟩⟩
    ext y
    simp only [Finset.mem_image]
    refine ⟨?_, fun hy ↦ ⟨e.symm y, ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩⟩
    rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    simpa [e.apply_symm_apply z] using hz
  · let eqv : SimplicialEquiv (Ω i) ((Ω i).map e) :=
      { toEquiv := e.toEquiv
        map_mem_iff' := fun σ ↦ by
          rw [Finset.map_eq_image, mem_map_iff]
          have himg : σ.image e.toEquiv.toEmbedding = σ.image e :=
            Finset.image_congr fun _ _ ↦ rfl
          rw [himg]
          exact ⟨fun ⟨ρ, hρ, hreq⟩ ↦ Finset.image_injective (EquivLike.injective e) hreq ▸ hρ,
            fun hσ ↦ ⟨σ, hσ, rfl⟩⟩ }
    exact (hsc i).of_sameStrongHomotopyType (sameStrongHomotopyType_of_simplicialEquiv eqv)

/-- Simplicial geometric category is invariant under simplicial equivalences. -/
theorem SimplicialEquiv.simplicialGscatENat_eq [DecidableEq α] [DecidableEq β]
    {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}
    (e : SimplicialEquiv K L) :
    simplicialGscatENat K = simplicialGscatENat L :=
  le_antisymm (simplicialGscatENat_le_of_simplicialEquiv e.symm)
    (simplicialGscatENat_le_of_simplicialEquiv e)

end GeometricCategory

end PaperLib.PreAbstractSimplicialComplex

/-! ### Graph arboricity correspondence -/

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph PaperLib.SimpleGraph

section GraphGscat

variable {V W : Type*}

/-- **Fernández-Ternero--Macías-Virgós--Minuz--Vilches theorem**: for any finite connected simple
graph `G`, the simplicial geometric category of its one-dimensional graph complex `graphComplex G`
equals its reduced arboricity `reducedArboricity G`. -/
theorem simplicialGscatENat_graphComplex_eq_reducedArboricity [Finite V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) :
    PaperLib.PreAbstractSimplicialComplex.simplicialGscatENat
        (graphComplex G).toPreAbstractSimplicialComplex =
      (reducedArboricity G : ℕ∞) := by
  refine le_antisymm ?_ ?_
  · rw [PaperLib.PreAbstractSimplicialComplex.simplicialGscatENat_le_iff,
      PaperLib.PreAbstractSimplicialComplex.hasGscatCover_iff]
    obtain ⟨F, hAcyc, hLe, hSup, _⟩ :=
      reducedArboricity_le_iff.mp (le_rfl (a := reducedArboricity G))
    choose T hFT hTG hTtree using fun i ↦ hG.exists_isTree_le_of_le_of_isAcyclic (hLe i) (hAcyc i)
    refine ⟨fun i ↦ (graphComplex (T i)).toPreAbstractSimplicialComplex, fun i ↦ ?_,
      fun σ hσ ↦ ?_, fun i ↦ ?_⟩
    · exact AbstractSimplicialComplex.toPreAbstractSimplicialComplex_le_iff.mpr
        (graphComplex_mono (hTG i))
    · rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex, mem_graphComplex_iff] at hσ
      obtain ⟨hσne, hσcl, hσcard⟩ := hσ
      have hpos : 0 < σ.card := Finset.card_pos.mpr hσne
      rcases (by omega : σ.card = 1 ∨ σ.card = 2) with h1 | h2
      · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp h1
        exact ⟨0, (graphComplex (T 0)).singleton_mem v⟩
      · obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp h2
        have hadjG : G.Adj u v :=
          hσcl (Finset.mem_insert_self u {v})
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self v)) huv
        rw [← hSup, iSup_adj] at hadjG
        obtain ⟨i, hadjF⟩ := hadjG
        have hadjT : (T i).Adj u v := hFT i hadjF
        refine ⟨i, AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex.mpr ?_⟩
        rw [mem_graphComplex_iff, Finset.card_pair huv]
        refine ⟨Finset.insert_nonempty u {v}, ?_, le_rfl⟩
        rw [Finset.coe_insert, Finset.coe_singleton, isClique_pair]
        exact fun _ ↦ hadjT
    · exact (isStronglyCollapsible_graphComplex_iff_isTree (T i)).mpr (hTtree i)
  · rw [PaperLib.PreAbstractSimplicialComplex.simplicialGscatENat_def]
    refine le_iInf₂ fun m hm ↦ ?_
    obtain ⟨Ω, hle, hcov, hsc⟩ := PaperLib.PreAbstractSimplicialComplex.hasGscatCover_iff.mp hm
    let F : Fin (m + 1) → SimpleGraph V := fun i ↦ (Ω i).oneSkeleton
    have hAcyc : ∀ i, (F i).IsAcyclic := fun i ↦
      open PaperLib.PreAbstractSimplicialComplex in
      isAcyclic_oneSkeleton_of_isStronglyCollapsible_of_card_le_two
        ((graphComplex_isFinite G).mono (hle i))
        (fun σ hσ ↦ (mem_graphComplex_iff.mp (hle i hσ)).2.2) (hsc i)
    have hLe : ∀ i, F i ≤ G := fun i ↦ by
      have h1 := _root_.PreAbstractSimplicialComplex.oneSkeleton_mono (hle i)
      rwa [AbstractSimplicialComplex.toPreAbstractSimplicialComplex_oneSkeleton,
        oneSkeleton_graphComplex] at h1
    have hSup : ⨆ i, F i = G := by
      refine le_antisymm (iSup_le hLe) fun u v huv ↦ iSup_adj.mpr ?_
      have hpair : ({u, v} : Finset V) ∈ (graphComplex G).toPreAbstractSimplicialComplex := by
        rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex, mem_graphComplex_iff,
          Finset.card_pair huv.ne]
        refine ⟨Finset.insert_nonempty u {v}, ?_, le_rfl⟩
        rw [Finset.coe_insert, Finset.coe_singleton, isClique_pair]
        exact fun _ ↦ huv
      obtain ⟨i, hi⟩ := hcov {u, v} hpair
      exact ⟨i, _root_.PreAbstractSimplicialComplex.oneSkeleton_adj.mpr ⟨huv.ne, hi⟩⟩
    exact_mod_cast reducedArboricity_le_of_cover F hAcyc hLe hSup

/-- The graph complex of any finite simple graph on a nonempty vertex type has finite simplicial
geometric category. -/
theorem simplicialGscatENat_graphComplex_lt_top [Finite V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) :
    PaperLib.PreAbstractSimplicialComplex.simplicialGscatENat
      (graphComplex G).toPreAbstractSimplicialComplex < ⊤ :=
  PaperLib.PreAbstractSimplicialComplex.IsFinite.simplicialGscatENat_lt_top
    (graphComplex_isFinite G) (by rw [vertices_graphComplex_toPre]; exact Set.univ_nonempty)

/-- The graph complex of a finite simple graph `G` has simplicial geometric category `0` if and
only if `G` is a tree. -/
theorem simplicialGscatENat_graphComplex_eq_zero_iff [Finite V] [DecidableEq V]
    (G : SimpleGraph V) :
    PaperLib.PreAbstractSimplicialComplex.simplicialGscatENat
        (graphComplex G).toPreAbstractSimplicialComplex = 0 ↔ G.IsTree :=
  PaperLib.PreAbstractSimplicialComplex.simplicialGscatENat_eq_zero_iff.trans
    (isStronglyCollapsible_graphComplex_iff_isTree G)

/-- Graph isomorphisms preserve the simplicial geometric category of `graphComplex`. -/
theorem Iso.simplicialGscatENat_graphComplex_eq [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    PaperLib.PreAbstractSimplicialComplex.simplicialGscatENat
        (graphComplex G).toPreAbstractSimplicialComplex =
      PaperLib.PreAbstractSimplicialComplex.simplicialGscatENat
        (graphComplex H).toPreAbstractSimplicialComplex := by
  let eqv : _root_.PreAbstractSimplicialComplex.SimplicialEquiv
      (graphComplex G).toPreAbstractSimplicialComplex
      (graphComplex H).toPreAbstractSimplicialComplex :=
    { toEquiv := e.toEquiv
      map_mem_iff' := fun σ ↦ by
        rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
          AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
          mem_graphComplex_iff, mem_graphComplex_iff, Finset.map_nonempty,
          Finset.card_map, Finset.coe_map]
        refine and_congr_right fun _ ↦ and_congr_left fun _ ↦ ?_
        refine ⟨fun h u hu v hv huv ↦
          e.map_adj_iff.mp (h ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩ (e.injective.ne huv)), ?_⟩
        rintro h _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ huv
        exact e.map_adj_iff.mpr (h hu hv fun heq ↦ huv (congrArg e heq)) }
  exact PaperLib.PreAbstractSimplicialComplex.SimplicialEquiv.simplicialGscatENat_eq eqv

end GraphGscat

/-! ### Concrete `[Nontrivial]` witnesses -/

section Witnesses

/-- Concrete witness $P_4$: the graph complex of `pathGraph 4` has simplicial geometric category
`0`. -/
theorem simplicialGscatENat_graphComplex_pathGraph_four :
    PaperLib.PreAbstractSimplicialComplex.simplicialGscatENat
      (graphComplex (pathGraph 4)).toPreAbstractSimplicialComplex = 0 :=
  (simplicialGscatENat_graphComplex_eq_zero_iff _).mpr (isTree_pathGraph_add_one 3)

/-- Concrete witness $C_3$: the graph complex of `cycleGraph 3` has simplicial geometric category
`1`. -/
theorem simplicialGscatENat_graphComplex_cycleGraph_three :
    PaperLib.PreAbstractSimplicialComplex.simplicialGscatENat
      (graphComplex (cycleGraph 3)).toPreAbstractSimplicialComplex = 1 := by
  rw [simplicialGscatENat_graphComplex_eq_reducedArboricity (connected_cycleGraph_add_one (n := 2)),
    reducedArboricity_cycleGraph_three]
  norm_num

/-- Concrete witness $K_4$: the graph complex of `completeGraph (Fin 4)` has simplicial geometric
category `1`. -/
theorem simplicialGscatENat_graphComplex_completeGraph_four :
    PaperLib.PreAbstractSimplicialComplex.simplicialGscatENat
      (graphComplex (completeGraph (Fin 4))).toPreAbstractSimplicialComplex = 1 := by
  rw [simplicialGscatENat_graphComplex_eq_reducedArboricity connected_top,
    reducedArboricity_completeGraph_four]
  norm_num

/-- Concrete witness $K_5$: the graph complex of `completeGraph (Fin 5)` has simplicial geometric
category `2`. -/
theorem simplicialGscatENat_graphComplex_completeGraph_five :
    PaperLib.PreAbstractSimplicialComplex.simplicialGscatENat
      (graphComplex (completeGraph (Fin 5))).toPreAbstractSimplicialComplex = 2 := by
  rw [simplicialGscatENat_graphComplex_eq_reducedArboricity connected_top,
    reducedArboricity_completeGraph_five]
  norm_num

end Witnesses

end PaperLib.SimpleGraph

namespace PaperLib.PreAbstractSimplicialComplex

open _root_.PreAbstractSimplicialComplex

section Witnesses

/-- Concrete witness: the disconnected two-point complex `simplexBoundary Finset.univ` on `Fin 2`
satisfies `gscat = 1 = scat`. -/
theorem simplicialGscatENat_simplexBoundary_univ_fin_two :
    simplicialGscatENat (simplexBoundary (Finset.univ : Finset (Fin 2))) = 1 := by
  have hle : simplicialGscatENat (simplexBoundary (Finset.univ : Finset (Fin 2))) ≤ (1 : ℕ∞) := by
    refine simplicialGscatENat_le_iff.mpr (hasGscatCover_iff.mpr
      ⟨fun i : Fin 2 ↦ simplex ({i} : Finset (Fin 2)), fun i ↦ ?_, fun σ hσ ↦ ?_, fun i ↦ ?_⟩)
    · exact simplex_le_iff.mpr fun _ ↦ singleton_mem_simplexBoundary_univ_fin_two i
    · rw [simplexBoundary_univ_fin_two,
        AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
        TauCeti.AbstractSimplicialComplex.mem_bot] at hσ
      obtain ⟨v, rfl⟩ := hσ
      exact ⟨v, self_mem_simplex.mpr (Finset.singleton_nonempty v)⟩
    · exact (isCone_simplex (Finset.mem_singleton_self i)).isStronglyCollapsible
  have hge : (1 : ℕ∞) ≤ simplicialGscatENat (simplexBoundary (Finset.univ : Finset (Fin 2))) :=
    simplicialLSCatENat_simplexBoundary_univ_fin_two ▸ simplicialLSCatENat_le_simplicialGscatENat _
  exact le_antisymm hle hge

end Witnesses

end PaperLib.PreAbstractSimplicialComplex
