module

public import PaperLib.AlgebraicTopology.SimplicialComplex.EulerPoincare

/-!
# Simplotopal Complexes, Orientations, Incidence Numbers, and Homology

A simplotopal complex over a finite family of disjoint vertex types `V : Fin m → Type u` is a
downward-closed collection of nonempty finite product cells `τ : ∀ j : Fin m, Finset (V j)`.
Equipping each vertex type `V j` with a linear order induces a canonical blockwise orientation on
every simplotope, incidence numbers `⟨τ, σ⟩ ∈ {-1, 0, 1}` on codimension-one faces, and the
simplotopal chain complex `(ℂ_#(K; R), ∂_#)` satisfying `∂ ∘ ∂ = 0` (Meunier, 2014). When `m = 1`,
simplotopal complexes recover abstract simplicial complexes together with their ordered simplicial
homology.

## Main declarations

- `Simplotopal.Simplotope`: nonempty finite product cells over `V : Fin m → Type u`.
- `Simplotopal.Simplotope.dim`, `Simplotopal.Simplotope.IsFacet`,
  `Simplotopal.Simplotope.eraseVertex`: cell dimension, facets, and vertex-deletion facets.
- `Simplotopal.SimplotopalComplex`: downward-closed collections of simplotopes (`SetLike`,
  `CompleteLattice`).
- `Simplotopal.Simplotope.incidence`,
  `Simplotopal.Simplotope.incidence_two_left`,
  `Simplotopal.Simplotope.incidence_two_right`: blockwise incidence signs and `m = 2`
  factorization formulas.
- `Simplotopal.SimplotopalComplex.Chain`, `Simplotopal.SimplotopalComplex.boundary`,
  `Simplotopal.SimplotopalComplex.boundary_comp_boundary`,
  `Simplotopal.SimplotopalComplex.Homology`: simplotopal chain groups, boundary maps,
  `∂ ∘ ∂ = 0`, and concrete homology groups over an arbitrary ring `R`.
- `PreAbstractSimplicialComplex.toSimplotopalComplex`,
  `AbstractSimplicialComplex.simplotopalHomologyEquiv`: canonical embedding of simplicial
  complexes (`m = 1`) and isomorphism between simplotopal and ordered simplicial homology.

## References

- F. Meunier, *Simplotopal maps and necklace splitting*, Discrete Math. 323 (2014), 14–26.
-/

@[expose] public section

noncomputable section

universe u v

namespace Simplotopal

/-! ### 1. Simplotopes, faces, and facets -/

/-- A simplotope over a family `V : Fin m → Type u` of vertex types is a tuple of nonempty finite
subsets `cells j : Finset (V j)`. -/
@[ext]
structure Simplotope {m : ℕ} (V : Fin m → Type u) where
  /-- The nonempty finite vertex set in each block `j : Fin m`. -/
  cells : ∀ j : Fin m, Finset (V j)
  /-- Every block of a simplotope is nonempty. -/
  nonempty_cells : ∀ j : Fin m, (cells j).Nonempty

namespace Simplotope

section Order

variable {m : ℕ} {V : Fin m → Type u}

instance : LE (Simplotope V) where
  le σ τ := ∀ j : Fin m, σ.cells j ⊆ τ.cells j

instance : PartialOrder (Simplotope V) where
  le_refl _ _ := Finset.Subset.rfl
  le_trans _ _ _ h₁ h₂ j := (h₁ j).trans (h₂ j)
  le_antisymm _ _ h₁ h₂ := Simplotope.ext (funext fun j ↦ Finset.Subset.antisymm (h₁ j) (h₂ j))

/-- Definitional characterization of the face order on simplotopes. -/
theorem le_def {σ τ : Simplotope V} : σ ≤ τ ↔ ∀ j : Fin m, σ.cells j ⊆ τ.cells j :=
  Iff.rfl

/-- Dimension of a simplotope `τ`, equal to `∑ j, (|τ_j| - 1)`. -/
def dim (τ : Simplotope V) : ℕ :=
  ∑ j : Fin m, ((τ.cells j).card - 1)

/-- Definitional equation for `Simplotope.dim`. -/
theorem dim_def (τ : Simplotope V) : τ.dim = ∑ j : Fin m, ((τ.cells j).card - 1) :=
  rfl

/-- If `σ ≤ τ`, then `σ.dim ≤ τ.dim`. -/
theorem dim_le_of_le {σ τ : Simplotope V} (h : σ ≤ τ) : σ.dim ≤ τ.dim := by
  refine Finset.sum_le_sum fun j _ ↦ ?_
  exact Nat.sub_le_sub_right (Finset.card_le_card (h j)) 1

/-- If `σ ≤ τ` and `σ.dim = τ.dim`, then `σ = τ`. -/
theorem eq_of_le_of_dim_eq {σ τ : Simplotope V} (h : σ ≤ τ) (hdim : σ.dim = τ.dim) : σ = τ := by
  refine Simplotope.ext (funext fun j ↦ ?_)
  have hle : ∀ i ∈ Finset.univ, (σ.cells i).card - 1 ≤ (τ.cells i).card - 1 := fun i _ ↦
    Nat.sub_le_sub_right (Finset.card_le_card (h i)) 1
  have hcard_sub : (σ.cells j).card - 1 = (τ.cells j).card - 1 :=
    (Finset.sum_eq_sum_iff_of_le hle).mp hdim j (Finset.mem_univ j)
  have hpos : 1 ≤ (σ.cells j).card := (σ.nonempty_cells j).card_pos
  exact Finset.eq_of_subset_of_card_le (h j) (by omega)

/-- A simplotope `σ` is a facet of `τ` when `σ ≤ τ` and `τ.dim = σ.dim + 1`. -/
def IsFacet (σ τ : Simplotope V) : Prop :=
  σ ≤ τ ∧ τ.dim = σ.dim + 1

/-- Definitional characterization of `Simplotope.IsFacet`. -/
theorem isFacet_def {σ τ : Simplotope V} : σ.IsFacet τ ↔ σ ≤ τ ∧ τ.dim = σ.dim + 1 :=
  Iff.rfl

/-- A facet is strictly smaller than its parent simplotope. -/
theorem IsFacet.lt {σ τ : Simplotope V} (h : σ.IsFacet τ) : σ < τ := by
  refine lt_of_le_of_ne h.1 fun heq ↦ ?_
  have := h.2
  rw [heq] at this
  omega

/-- Delete the element `v` from block `j` of a simplotope `τ` when `2 ≤ (τ.cells j).card`. -/
def eraseVertex (τ : Simplotope V) (j : Fin m) [DecidableEq (V j)] (v : V j)
    (hv : v ∈ τ.cells j) (hcard : 2 ≤ (τ.cells j).card) : Simplotope V where
  cells i := if h : i = j then h ▸ (τ.cells j).erase v else τ.cells i
  nonempty_cells i := by
    by_cases h : i = j
    · subst h
      rw [dite_eq_left rfl]
      exact Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hv]; omega)
    · rw [dite_eq_right]
      · exact τ.nonempty_cells i
      · exact h

@[simp]
theorem eraseVertex_cells_self (τ : Simplotope V) (j : Fin m) [DecidableEq (V j)] (v : V j)
    (hv : v ∈ τ.cells j) (hcard : 2 ≤ (τ.cells j).card) :
    (τ.eraseVertex j v hv hcard).cells j = (τ.cells j).erase v := by
  simp [eraseVertex]

@[simp]
theorem eraseVertex_cells_of_ne (τ : Simplotope V) {i j : Fin m} [DecidableEq (V j)] (hij : i ≠ j)
    (v : V j) (hv : v ∈ τ.cells j) (hcard : 2 ≤ (τ.cells j).card) :
    (τ.eraseVertex j v hv hcard).cells i = τ.cells i := by
  simp [eraseVertex, hij]

/-- Deleting a vertex from a block of cardinality at least `2` produces a facet. -/
theorem eraseVertex_isFacet (τ : Simplotope V) (j : Fin m) [DecidableEq (V j)] (v : V j)
    (hv : v ∈ τ.cells j) (hcard : 2 ≤ (τ.cells j).card) :
    (τ.eraseVertex j v hv hcard).IsFacet τ := by
  refine ⟨fun i ↦ ?_, ?_⟩
  · by_cases hij : i = j
    · subst hij
      rw [eraseVertex_cells_self]
      exact Finset.erase_subset v _
    · rw [eraseVertex_cells_of_ne τ hij]
  · simp only [dim_def]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    have hsum : ∑ i ∈ Finset.univ.erase j, (((τ.eraseVertex j v hv hcard).cells i).card - 1) =
        ∑ i ∈ Finset.univ.erase j, ((τ.cells i).card - 1) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [eraseVertex_cells_of_ne τ (Finset.ne_of_mem_erase hi)]
    rw [hsum, eraseVertex_cells_self, Finset.card_erase_of_mem hv]
    omega

/-- Every facet `σ` of `τ` arises by deleting a single vertex `v ∈ τ.cells j` from a unique
block `j : Fin m`. -/
theorem isFacet_iff_exists_eraseVertex [∀ j, DecidableEq (V j)] {σ τ : Simplotope V} :
    σ.IsFacet τ ↔
      ∃ (j : Fin m) (v : V j) (hv : v ∈ τ.cells j) (hcard : 2 ≤ (τ.cells j).card),
        σ = τ.eraseVertex j v hv hcard := by
  constructor
  · rintro ⟨hle, hdim⟩
    have hex : ∃ j : Fin m, (σ.cells j).card < (τ.cells j).card := by
      by_contra hall
      push Not at hall
      have heq : σ = τ := eq_of_le_of_dim_eq hle (by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have h1 := hall j
        have h2 := Finset.card_le_card (hle j)
        omega)
      rw [heq] at hdim
      omega
    obtain ⟨j, hj⟩ := hex
    have hdiff : ((τ.cells j) \ (σ.cells j)).Nonempty :=
      Finset.sdiff_nonempty.mpr (fun hsub ↦ not_le_of_gt hj (Finset.card_le_card hsub))
    obtain ⟨v, hvdiff⟩ := hdiff
    obtain ⟨hvτ, hvσ⟩ := Finset.mem_sdiff.mp hvdiff
    have hsub_erase : σ.cells j ⊆ (τ.cells j).erase v :=
      Finset.subset_erase.mpr ⟨hle j, hvσ⟩
    have hcard_le : (σ.cells j).card + 1 ≤ (τ.cells j).card := by
      have := Finset.card_le_card hsub_erase
      rw [Finset.card_erase_of_mem hvτ] at this
      omega
    have hcard2 : 2 ≤ (τ.cells j).card := by
      have := (σ.nonempty_cells j).card_pos
      omega
    have hfac := eraseVertex_isFacet τ j v hvτ hcard2
    have hdim_fac := hfac.2
    have hle' : σ ≤ τ.eraseVertex j v hvτ hcard2 := by
      intro i
      by_cases hij : i = j
      · subst hij
        rw [eraseVertex_cells_self]
        exact hsub_erase
      · rw [eraseVertex_cells_of_ne τ hij]
        exact hle i
    exact ⟨j, v, hvτ, hcard2, eq_of_le_of_dim_eq hle' (by omega)⟩
  · rintro ⟨j, v, hv, hcard, rfl⟩
    exact eraseVertex_isFacet τ j v hv hcard

end Order

section Incidence

variable {m : ℕ} {V : Fin m → Type u} [∀ j, LinearOrder (V j)]

/-- Position of `v ∈ s` in the increasing enumeration of `s : Finset α`. -/
def rankIn {α : Type*} [LinearOrder α] (s : Finset α) (v : α) : ℕ :=
  (s.filter (· < v)).card

/-- Blockwise incidence number `⟨τ, σ⟩ ∈ {-1, 0, 1}` of a simplotope `σ` in `τ`, equipped with
the canonical increasing vertex ordering in each block. -/
def incidence (τ σ : Simplotope V) : ℤ := by
  classical
  exact if h : ∃ (j : Fin m) (v : V j) (hv : v ∈ τ.cells j) (hcard : 2 ≤ (τ.cells j).card),
      σ = τ.eraseVertex j v hv hcard then
    let j := Classical.choose h
    let hv_ex := Classical.choose_spec h
    let v := Classical.choose hv_ex
    (-1 : ℤ) ^ ((∑ r ∈ Finset.univ.filter (· < j), ((σ.cells r).card - 1)) + rankIn (τ.cells j) v)
  else
    0

/-- If `σ` is not a facet of `τ`, then `incidence τ σ = 0`. -/
theorem incidence_eq_zero_of_not_isFacet {τ σ : Simplotope V} (h : ¬ σ.IsFacet τ) :
    incidence τ σ = 0 := by
  classical
  rw [incidence, dite_eq_right]
  intro hex
  exfalso
  apply h
  rw [isFacet_iff_exists_eraseVertex]
  obtain ⟨j, v, hv, hcard, heq⟩ := hex
  exact ⟨j, v, hv, hcard, heq⟩

private theorem eraseVertex_eq_imp (τ : Simplotope V) {j j' : Fin m} {v : V j} {v' : V j'}
    {hv : v ∈ τ.cells j} {hcard : 2 ≤ (τ.cells j).card}
    {hv' : v' ∈ τ.cells j'} {hcard' : 2 ≤ (τ.cells j').card}
    (heq : τ.eraseVertex j' v' hv' hcard' = τ.eraseVertex j v hv hcard) :
    (⟨j', v'⟩ : Σ i : Fin m, V i) = ⟨j, v⟩ := by
  have hj_eq : j' = j := by
    by_contra hne
    have h1 := congrArg (fun x ↦ (x.cells j').card) heq
    rw [eraseVertex_cells_of_ne τ hne, eraseVertex_cells_self,
      Finset.card_erase_of_mem hv'] at h1
    omega
  subst hj_eq
  have h1 := congrArg (fun x ↦ x.cells j') heq
  rw [eraseVertex_cells_self, eraseVertex_cells_self] at h1
  have hv_eq := (Finset.erase_inj (τ.cells j') hv').mp h1
  subst hv_eq
  rfl

/-- Formula for `incidence τ (τ.eraseVertex j v hv hcard)`. -/
theorem incidence_eraseVertex (τ : Simplotope V) (j : Fin m) (v : V j)
    (hv : v ∈ τ.cells j) (hcard : 2 ≤ (τ.cells j).card) :
    incidence τ (τ.eraseVertex j v hv hcard) =
      (-1 : ℤ) ^ ((∑ r ∈ Finset.univ.filter (· < j),
        (((τ.eraseVertex j v hv hcard).cells r).card - 1)) + rankIn (τ.cells j) v) := by
  classical
  have hex : ∃ (j' : Fin m) (v' : V j') (hv' : v' ∈ τ.cells j') (hcard' : 2 ≤ (τ.cells j').card),
      τ.eraseVertex j v hv hcard = τ.eraseVertex j' v' hv' hcard' :=
    ⟨j, v, hv, hcard, rfl⟩
  rw [incidence, dite_eq_left hex]
  dsimp only
  obtain ⟨hv', hcard', heq⟩ := Classical.choose_spec (Classical.choose_spec hex)
  let f : (Σ i : Fin m, V i) → ℕ := fun p ↦
    (∑ r ∈ Finset.univ.filter (· < p.1), (((τ.eraseVertex j v hv hcard).cells r).card - 1)) +
      rankIn (τ.cells p.1) p.2
  change (-1 : ℤ) ^ f ⟨Classical.choose hex, Classical.choose (Classical.choose_spec hex)⟩ =
    (-1 : ℤ) ^ f ⟨j, v⟩
  rw [eraseVertex_eq_imp τ heq.symm]

/-- Every facet has incidence number `1` or `-1` (in particular, nonzero). -/
theorem incidence_ne_zero_of_isFacet {τ σ : Simplotope V} (h : σ.IsFacet τ) :
    incidence τ σ ≠ 0 := by
  obtain ⟨j, v, hv, hcard, rfl⟩ := isFacet_iff_exists_eraseVertex.mp h
  rw [incidence_eraseVertex]
  exact pow_ne_zero _ (by norm_num)

/-- Construct a `2`-block simplotope `(σ₀, σ₁)` from two nonempty finsets. -/
def pair {α β : Type u} (s₀ : Finset α) (hs₀ : s₀.Nonempty) (s₁ : Finset β) (hs₁ : s₁.Nonempty) :
    Simplotope (fun b : Fin 2 ↦ match b with | 0 => α | 1 => β) where
  cells
    | 0 => s₀
    | 1 => s₁
  nonempty_cells
    | 0 => hs₀
    | 1 => hs₁

/-- Left-block (`m = 2`) incidence factorization: when the second block is unchanged, the
simplotopal incidence agrees with the simplicial incidence in the first block. -/
theorem incidence_two_left {α β : Type u} [LinearOrder α] [LinearOrder β]
    (τ₀ σ₀ : Finset α) (hτ₀ : τ₀.Nonempty) (hσ₀ : σ₀.Nonempty)
    (s₁ : Finset β) (hs₁ : s₁.Nonempty)
    (v : α) (hv : v ∈ τ₀) (hcard : 2 ≤ τ₀.card) (hσ₀_eq : σ₀ = τ₀.erase v) :
    @incidence 2 (fun b : Fin 2 ↦ match b with | 0 => α | 1 => β)
      (fun b ↦ match b with | 0 => inferInstance | 1 => inferInstance)
      (pair τ₀ hτ₀ s₁ hs₁) (pair σ₀ hσ₀ s₁ hs₁) = (-1 : ℤ) ^ rankIn τ₀ v := by
  have hv0 : v ∈ (pair τ₀ hτ₀ s₁ hs₁).cells 0 := hv
  have hc0 : 2 ≤ ((pair τ₀ hτ₀ s₁ hs₁).cells 0).card := hcard
  have heq : pair σ₀ hσ₀ s₁ hs₁ = (pair τ₀ hτ₀ s₁ hs₁).eraseVertex 0 v hv0 hc0 := by
    refine Simplotope.ext (funext fun b ↦ ?_)
    fin_cases b
    · simpa [pair] using hσ₀_eq
    · rfl
  rw [heq, @incidence_eraseVertex 2 (fun b : Fin 2 ↦ match b with | 0 => α | 1 => β)
    (fun b ↦ match b with | 0 => inferInstance | 1 => inferInstance)
    (pair τ₀ hτ₀ s₁ hs₁) 0 v hv0 hc0]
  simp [pair]

/-- Right-block (`m = 2`) incidence factorization: when the first block `s₀` is unchanged, the
simplotopal incidence acquires the sign `(-1) ^ (|s₀| - 1)`. -/
theorem incidence_two_right {α β : Type u} [LinearOrder α] [LinearOrder β]
    (s₀ : Finset α) (hs₀ : s₀.Nonempty)
    (τ₁ σ₁ : Finset β) (hτ₁ : τ₁.Nonempty) (hσ₁ : σ₁.Nonempty)
    (v : β) (hv : v ∈ τ₁) (hcard : 2 ≤ τ₁.card) (hσ₁_eq : σ₁ = τ₁.erase v) :
    @incidence 2 (fun b : Fin 2 ↦ match b with | 0 => α | 1 => β)
      (fun b ↦ match b with | 0 => inferInstance | 1 => inferInstance)
      (pair s₀ hs₀ τ₁ hτ₁) (pair s₀ hs₀ σ₁ hσ₁) =
      (-1 : ℤ) ^ ((s₀.card - 1) + rankIn τ₁ v) := by
  have hv1 : v ∈ (pair s₀ hs₀ τ₁ hτ₁).cells 1 := hv
  have hc1 : 2 ≤ ((pair s₀ hs₀ τ₁ hτ₁).cells 1).card := hcard
  have heq : pair s₀ hs₀ σ₁ hσ₁ = (pair s₀ hs₀ τ₁ hτ₁).eraseVertex 1 v hv1 hc1 := by
    refine Simplotope.ext (funext fun b ↦ ?_)
    fin_cases b
    · rfl
    · simpa [pair] using hσ₁_eq
  rw [heq, @incidence_eraseVertex 2 (fun b : Fin 2 ↦ match b with | 0 => α | 1 => β)
    (fun b ↦ match b with | 0 => inferInstance | 1 => inferInstance)
    (pair s₀ hs₀ τ₁ hτ₁) 1 v hv1 hc1]
  have hfilt : Finset.univ.filter (· < (1 : Fin 2)) = {0} := by
    ext r; fin_cases r <;> simp
  rw [hfilt, Finset.sum_singleton]
  rfl

end Incidence

end Simplotope

/-! ### 2. Simplotopal complexes, chains, and homology -/

/-- A simplotopal complex over `V : Fin m → Type u` is a downward-closed set of simplotopes. -/
@[ext]
structure SimplotopalComplex {m : ℕ} (V : Fin m → Type u) where
  /-- The set of simplotopes belonging to the complex. -/
  faces : Set (Simplotope V)
  /-- Downward closure under the face relation on simplotopes. -/
  isRelLowerSet_faces : ∀ ⦃τ : Simplotope V⦄, τ ∈ faces → ∀ ⦃σ : Simplotope V⦄, σ ≤ τ → σ ∈ faces

namespace SimplotopalComplex

section ComplexAPI

variable {m : ℕ} {V : Fin m → Type u}

instance : SetLike (SimplotopalComplex V) (Simplotope V) where
  coe K := K.faces
  coe_injective _ _ h := SimplotopalComplex.ext h

/-- The `q`-dimensional cells (simplotopes) of a simplotopal complex `K`. -/
abbrev Cell (K : SimplotopalComplex V) (q : ℕ) : Type u :=
  {τ : Simplotope V // τ ∈ K ∧ τ.dim = q}

/-- Free `R`-module of `q`-dimensional simplotopal chains of `K`. -/
abbrev Chain (K : SimplotopalComplex V) (R : Type v) [Semiring R] (q : ℕ) : Type (max u v) :=
  K.Cell q →₀ R

/-- Cell index family for the outgoing boundary in degree `q`. -/
def PrevCell (K : SimplotopalComplex V) : ℕ → Type u
  | 0 => PEmpty.{u + 1}
  | q + 1 => K.Cell q

/-- Target module family for the outgoing boundary in degree `q`. -/
abbrev PrevChain (K : SimplotopalComplex V) (R : Type v) [Semiring R] (q : ℕ) : Type (max u v) :=
  K.PrevCell q →₀ R

section Boundary

variable [∀ j, LinearOrder (V j)]

private theorem rankIn_erase_of_lt {α : Type*} [LinearOrder α] (s : Finset α) {u v : α}
    (hu : u ∈ s) (huv : u < v) : Simplotope.rankIn (s.erase u) v = Simplotope.rankIn s v - 1 := by
  simp only [Simplotope.rankIn]
  have heq : (s.erase u).filter (· < v) = (s.filter (· < v)).erase u := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_erase, and_assoc]
  rw [heq, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hu, huv⟩)]

private theorem rankIn_erase_of_gt {α : Type*} [LinearOrder α] (s : Finset α) {u v : α}
    (hvu : v < u) : Simplotope.rankIn (s.erase u) v = Simplotope.rankIn s v := by
  simp only [Simplotope.rankIn]
  congr 1
  ext w
  simp only [Finset.mem_filter, Finset.mem_erase, and_assoc]
  exact ⟨fun ⟨_, hws, hwv⟩ ↦ ⟨hws, hwv⟩,
    fun ⟨hws, hwv⟩ ↦ ⟨ne_of_lt (lt_trans hwv hvu), hws, hwv⟩⟩

private theorem diamond_sum_eq_zero (τ ρ : Simplotope V) (hρτ : ρ ≤ τ)
    (hdim : τ.dim = ρ.dim + 2) (S : Finset (Simplotope V))
    (hS : ∀ σ : Simplotope V, σ.IsFacet τ → ρ.IsFacet σ → σ ∈ S) :
    ∑ σ ∈ S, Simplotope.incidence τ σ * Simplotope.incidence σ ρ = 0 := by
  classical
  have hterm : ∀ σ : Simplotope V,
      Simplotope.incidence τ σ * Simplotope.incidence σ ρ ≠ 0 →
      ∃ (j₁ : Fin m) (v₁ : V j₁) (hv₁ : v₁ ∈ τ.cells j₁) (hcard₁ : 2 ≤ (τ.cells j₁).card),
        σ = τ.eraseVertex j₁ v₁ hv₁ hcard₁ ∧
        ∃ (j₂ : Fin m) (v₂ : V j₂) (hv₂ : v₂ ∈ σ.cells j₂) (hcard₂ : 2 ≤ (σ.cells j₂).card),
          ρ = σ.eraseVertex j₂ v₂ hv₂ hcard₂ := by
    intro σ hne
    have h1 : σ.IsFacet τ := by
      by_contra hnf
      simp [Simplotope.incidence_eq_zero_of_not_isFacet hnf] at hne
    have h2 : ρ.IsFacet σ := by
      by_contra hnf
      simp [Simplotope.incidence_eq_zero_of_not_isFacet hnf] at hne
    obtain ⟨j₁, v₁, hv₁, hc₁, rfl⟩ := Simplotope.isFacet_iff_exists_eraseVertex.mp h1
    obtain ⟨j₂, v₂, hv₂, hc₂, rfl⟩ := Simplotope.isFacet_iff_exists_eraseVertex.mp h2
    exact ⟨j₁, v₁, hv₁, hc₁, rfl, j₂, v₂, hv₂, hc₂, rfl⟩
  have hdrop : ∑ j : Fin m, ((τ.cells j).card - (ρ.cells j).card) = 2 := by
    have h1 : ∑ j : Fin m, ((τ.cells j).card - 1) =
        (∑ j : Fin m, ((ρ.cells j).card - 1)) + 2 := hdim
    have h2 : ∀ j : Fin m, ((τ.cells j).card - 1) =
        ((ρ.cells j).card - 1) + ((τ.cells j).card - (ρ.cells j).card) := by
      intro j
      have hp1 := (ρ.nonempty_cells j).card_pos
      have hp2 := Finset.card_le_card (hρτ j)
      omega
    simp_rw [h2, Finset.sum_add_distrib] at h1
    omega
  by_cases hsame : ∃ j : Fin m, (τ.cells j).card - (ρ.cells j).card = 2
  · obtain ⟨j, hj2⟩ := hsame
    have hother : ∀ i : Fin m, i ≠ j → ρ.cells i = τ.cells i := by
      intro i hij
      have hle_sum : ((τ.cells j).card - (ρ.cells j).card) +
          ((τ.cells i).card - (ρ.cells i).card) ≤ 2 := by
        rw [← hdrop]
        have hsub : ({j, i} : Finset (Fin m)) ⊆ Finset.univ := Finset.subset_univ _
        have := Finset.sum_le_sum_of_subset_of_nonneg
          (f := fun r : Fin m ↦ (τ.cells r).card - (ρ.cells r).card)
          hsub (fun _ _ _ ↦ Nat.zero_le _)
        rwa [Finset.sum_pair hij.symm] at this
      have hp := Finset.card_le_card (hρτ i)
      exact Finset.eq_of_subset_of_card_le (hρτ i) (by omega)
    have hdiff_card : ((τ.cells j) \ (ρ.cells j)).card = 2 := by
      rw [Finset.card_sdiff_of_subset (hρτ j)]
      exact hj2
    obtain ⟨u, w, huw, hdiff_eq⟩ := Finset.card_eq_two.mp hdiff_card
    wlog hlt : u < w generalizing u w
    · exact this w u huw.symm (by rw [Finset.pair_comm]; exact hdiff_eq)
        (lt_of_le_of_ne (le_of_not_gt hlt) huw.symm)
    have huτ : u ∈ τ.cells j := (Finset.mem_sdiff.mp (hdiff_eq ▸ Finset.mem_insert_self u {w})).1
    have hwτ : w ∈ τ.cells j :=
      (Finset.mem_sdiff.mp (hdiff_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w))).1
    have hcard_τj : (τ.cells j).card = (ρ.cells j).card + 2 := by
      have := (ρ.nonempty_cells j).card_pos
      have := Finset.card_le_card (hρτ j)
      omega
    have hcτ : 2 ≤ (τ.cells j).card := by
      have := (ρ.nonempty_cells j).card_pos; omega
    let σu := τ.eraseVertex j u huτ hcτ
    let σw := τ.eraseVertex j w hwτ hcτ
    have hσuw : σu ≠ σw := by
      intro h
      have h1 : (τ.cells j).erase u = (τ.cells j).erase w := by
        have h0 := congrArg (fun x : Simplotope V ↦ x.cells j) h
        simpa only [σu, σw, Simplotope.eraseVertex_cells_self] using h0
      have hmem : u ∈ (τ.cells j).erase u := h1 ▸ Finset.mem_erase.mpr ⟨huw, huτ⟩
      exact Finset.notMem_erase u _ hmem
    have honly : ∀ σ : Simplotope V,
        Simplotope.incidence τ σ * Simplotope.incidence σ ρ ≠ 0 → σ = σu ∨ σ = σw := by
      intro σ hne
      obtain ⟨j₁, v₁, hv₁, hc₁, rfl, j₂, v₂, hv₂, hc₂, hρ_eq⟩ := hterm σ hne
      have hj1 : j₁ = j := by
        by_contra hne1
        have h1 := congrArg (fun x : Simplotope V ↦ (x.cells j₁).card) hρ_eq
        rw [hother j₁ hne1] at h1
        have hstep1 : ((τ.eraseVertex j₁ v₁ hv₁ hc₁).cells j₁).card = (τ.cells j₁).card - 1 := by
          rw [Simplotope.eraseVertex_cells_self, Finset.card_erase_of_mem hv₁]
        have hstep2 : (((τ.eraseVertex j₁ v₁ hv₁ hc₁).eraseVertex j₂ v₂ hv₂ hc₂).cells j₁).card ≤
            ((τ.eraseVertex j₁ v₁ hv₁ hc₁).cells j₁).card := by
          by_cases h12 : j₁ = j₂
          · subst h12; rw [Simplotope.eraseVertex_cells_self]; exact Finset.card_erase_le
          · rw [Simplotope.eraseVertex_cells_of_ne _ h12]
        omega
      subst hj1
      have hv1_diff : v₁ ∈ (τ.cells j₁) \ (ρ.cells j₁) := by
        refine Finset.mem_sdiff.mpr ⟨hv₁, fun hv₁ρ ↦ ?_⟩
        have h1 : v₁ ∈ (τ.eraseVertex j₁ v₁ hv₁ hc₁).cells j₁ := by
          have := hρ_eq ▸ hv₁ρ
          by_cases hj12 : j₁ = j₂
          · subst hj12; rw [Simplotope.eraseVertex_cells_self] at this
            exact Finset.mem_of_mem_erase this
          · rw [Simplotope.eraseVertex_cells_of_ne _ hj12] at this; exact this
        rw [Simplotope.eraseVertex_cells_self] at h1
        exact Finset.notMem_erase v₁ _ h1
      rw [hdiff_eq, Finset.mem_insert, Finset.mem_singleton] at hv1_diff
      rcases hv1_diff with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hw_in_u : w ∈ σu.cells j := by
      rw [Simplotope.eraseVertex_cells_self]; exact Finset.mem_erase.mpr ⟨huw.symm, hwτ⟩
    have hu_in_w : u ∈ σw.cells j := by
      rw [Simplotope.eraseVertex_cells_self]; exact Finset.mem_erase.mpr ⟨huw, huτ⟩
    have hcard_u : (σu.cells j).card = (τ.cells j).card - 1 := by
      rw [Simplotope.eraseVertex_cells_self, Finset.card_erase_of_mem huτ]
    have hcard_w : (σw.cells j).card = (τ.cells j).card - 1 := by
      rw [Simplotope.eraseVertex_cells_self, Finset.card_erase_of_mem hwτ]
    have hp_ρj : 1 ≤ (ρ.cells j).card := (ρ.nonempty_cells j).card_pos
    have hcu : 2 ≤ (σu.cells j).card := by omega
    have hcw : 2 ≤ (σw.cells j).card := by omega
    have hρu : ρ = σu.eraseVertex j w hw_in_u hcu := by
      refine Simplotope.ext (funext fun i ↦ ?_)
      by_cases hij : i = j
      · subst hij
        simp only [σu, Simplotope.eraseVertex_cells_self]
        refine Finset.ext fun x ↦ ?_
        simp only [Finset.mem_erase]
        have hdiff_mem : ∀ y, y ∈ τ.cells i \ ρ.cells i ↔ y = u ∨ y = w := by
          intro y; rw [hdiff_eq, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hx
          have hxτ : x ∈ τ.cells i := hρτ i hx
          have hnot : ¬ (x = u ∨ x = w) := fun h ↦
            (Finset.mem_sdiff.mp ((hdiff_mem x).mpr h)).2 hx
          tauto
        · rintro ⟨hxw, hxu, hxτ⟩
          by_contra hxρ
          rcases (hdiff_mem x).mp (Finset.mem_sdiff.mpr ⟨hxτ, hxρ⟩) with rfl | rfl <;> contradiction
      · rw [hother i hij, Simplotope.eraseVertex_cells_of_ne _ hij,
          Simplotope.eraseVertex_cells_of_ne _ hij]
    have hρw : ρ = σw.eraseVertex j u hu_in_w hcw := by
      refine Simplotope.ext (funext fun i ↦ ?_)
      by_cases hij : i = j
      · subst hij
        simp only [σw, Simplotope.eraseVertex_cells_self]
        refine Finset.ext fun x ↦ ?_
        simp only [Finset.mem_erase]
        have hdiff_mem : ∀ y, y ∈ τ.cells i \ ρ.cells i ↔ y = u ∨ y = w := by
          intro y; rw [hdiff_eq, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hx
          have hxτ : x ∈ τ.cells i := hρτ i hx
          have hnot : ¬ (x = u ∨ x = w) := fun h ↦
            (Finset.mem_sdiff.mp ((hdiff_mem x).mpr h)).2 hx
          tauto
        · rintro ⟨hxu, hxw, hxτ⟩
          by_contra hxρ
          rcases (hdiff_mem x).mp (Finset.mem_sdiff.mpr ⟨hxτ, hxρ⟩) with rfl | rfl <;> contradiction
      · rw [hother i hij, Simplotope.eraseVertex_cells_of_ne _ hij,
          Simplotope.eraseVertex_cells_of_ne _ hij]
    have hsub1 : ({σu, σw} : Finset (Simplotope V)) ⊆ S := by
      intro σ hσ
      simp only [Finset.mem_insert, Finset.mem_singleton] at hσ
      rcases hσ with rfl | rfl
      · exact hS _ (Simplotope.eraseVertex_isFacet _ _ _ _ _)
          (hρu ▸ Simplotope.eraseVertex_isFacet _ _ _ _ _)
      · exact hS _ (Simplotope.eraseVertex_isFacet _ _ _ _ _)
          (hρw ▸ Simplotope.eraseVertex_isFacet _ _ _ _ _)
    have hsum_eq : ∑ σ ∈ S, Simplotope.incidence τ σ * Simplotope.incidence σ ρ =
        Simplotope.incidence τ σu * Simplotope.incidence σu ρ +
          Simplotope.incidence τ σw * Simplotope.incidence σw ρ := by
      rw [← Finset.sum_subset hsub1]
      · rw [Finset.sum_pair hσuw]
      · intro σ _ hnot
        by_contra hne
        rcases honly σ hne with rfl | rfl <;> simp at hnot
    rw [hsum_eq]
    nth_rw 1 [hρu]
    nth_rw 1 [hρw]
    rw [Simplotope.incidence_eraseVertex τ j u huτ hcτ,
      Simplotope.incidence_eraseVertex σu j w hw_in_u hcu,
      Simplotope.incidence_eraseVertex τ j w hwτ hcτ,
      Simplotope.incidence_eraseVertex σw j u hu_in_w hcw]
    have hrank_w : Simplotope.rankIn (σu.cells j) w = Simplotope.rankIn (τ.cells j) w - 1 := by
      simp only [σu, Simplotope.eraseVertex_cells_self]
      exact rankIn_erase_of_lt (τ.cells j) huτ hlt
    have hrank_u : Simplotope.rankIn (σw.cells j) u = Simplotope.rankIn (τ.cells j) u := by
      simp only [σw, Simplotope.eraseVertex_cells_self]
      exact rankIn_erase_of_gt (τ.cells j) hlt
    have hrank_pos : 1 ≤ Simplotope.rankIn (τ.cells j) w := by
      refine Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨huτ, hlt⟩⟩
    have hprefix_u : ∑ r ∈ Finset.univ.filter (· < j), ((σu.cells r).card - 1) =
        ∑ r ∈ Finset.univ.filter (· < j), ((τ.cells r).card - 1) := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [Simplotope.eraseVertex_cells_of_ne τ (ne_of_lt (Finset.mem_filter.mp hr).2)]
    have hprefix_w : ∑ r ∈ Finset.univ.filter (· < j), ((σw.cells r).card - 1) =
        ∑ r ∈ Finset.univ.filter (· < j), ((τ.cells r).card - 1) := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [Simplotope.eraseVertex_cells_of_ne τ (ne_of_lt (Finset.mem_filter.mp hr).2)]
    have hprefix_ρu : ∑ r ∈ Finset.univ.filter (· < j),
        (((σu.eraseVertex j w hw_in_u hcu).cells r).card - 1) =
        ∑ r ∈ Finset.univ.filter (· < j), ((τ.cells r).card - 1) := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hrj := ne_of_lt (Finset.mem_filter.mp hr).2
      rw [Simplotope.eraseVertex_cells_of_ne _ hrj, Simplotope.eraseVertex_cells_of_ne _ hrj]
    have hprefix_ρw : ∑ r ∈ Finset.univ.filter (· < j),
        (((σw.eraseVertex j u hu_in_w hcw).cells r).card - 1) =
        ∑ r ∈ Finset.univ.filter (· < j), ((τ.cells r).card - 1) := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hrj := ne_of_lt (Finset.mem_filter.mp hr).2
      rw [Simplotope.eraseVertex_cells_of_ne _ hrj, Simplotope.eraseVertex_cells_of_ne _ hrj]
    rw [hprefix_u, hprefix_w, hprefix_ρu, hprefix_ρw, hrank_w, hrank_u, ← pow_add, ← pow_add]
    set S := ∑ r ∈ Finset.univ.filter (· < j), ((τ.cells r).card - 1)
    set ru := Simplotope.rankIn (τ.cells j) u
    set rw_ := Simplotope.rankIn (τ.cells j) w
    have hexp : (S + ru) + (S + (rw_ - 1)) + 1 = (S + rw_) + (S + ru) := by omega
    rw [← hexp, pow_succ]
    ring
  · push Not at hsame
    have hle1 : ∀ j : Fin m, (τ.cells j).card - (ρ.cells j).card ≤ 1 := by
      intro j
      have hne2 := hsame j
      have hle2 : (τ.cells j).card - (ρ.cells j).card ≤ 2 := by
        rw [← hdrop]
        exact Finset.single_le_sum (f := fun r : Fin m ↦ (τ.cells r).card - (ρ.cells r).card)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
      omega
    have hex1 : ∃ j₁ : Fin m, (τ.cells j₁).card - (ρ.cells j₁).card = 1 := by
      by_contra hall0
      push Not at hall0
      have : ∑ j : Fin m, ((τ.cells j).card - (ρ.cells j).card) = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have := hle1 j; have := hall0 j; omega
      omega
    obtain ⟨j₁, hj₁⟩ := hex1
    have hex2 : ∃ j₂ : Fin m, j₂ ≠ j₁ ∧ (τ.cells j₂).card - (ρ.cells j₂).card = 1 := by
      by_contra hall0
      push Not at hall0
      have : ∑ j : Fin m, ((τ.cells j).card - (ρ.cells j).card) = 1 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₁), hj₁]
        have hzero : ∑ j ∈ Finset.univ.erase j₁, ((τ.cells j).card - (ρ.cells j).card) = 0 := by
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          have hne := Finset.ne_of_mem_erase hj
          have := hle1 j; have := hall0 j hne; omega
        omega
      omega
    obtain ⟨j₂, hj₂_ne, hj₂⟩ := hex2
    wlog hlt : j₁ < j₂ generalizing j₁ j₂
    · exact this j₂ hj₂ j₁ hj₂_ne.symm hj₁ (lt_of_le_of_ne (le_of_not_gt hlt) hj₂_ne)
    have hother : ∀ i : Fin m, i ≠ j₁ → i ≠ j₂ → ρ.cells i = τ.cells i := by
      intro i hi1 hi2
      have hle_sum : ((τ.cells j₁).card - (ρ.cells j₁).card) +
          ((τ.cells j₂).card - (ρ.cells j₂).card) +
          ((τ.cells i).card - (ρ.cells i).card) ≤ 2 := by
        rw [← hdrop]
        have hsub : ({j₁, j₂, i} : Finset (Fin m)) ⊆ Finset.univ := Finset.subset_univ _
        have := Finset.sum_le_sum_of_subset_of_nonneg
          (f := fun r : Fin m ↦ (τ.cells r).card - (ρ.cells r).card)
          hsub (fun _ _ _ ↦ Nat.zero_le _)
        rw [Finset.sum_insert (by simp [hj₂_ne.symm, hi1.symm]),
          Finset.sum_insert (by simp [hi2.symm]), Finset.sum_singleton] at this
        omega
      have hp := Finset.card_le_card (hρτ i)
      exact Finset.eq_of_subset_of_card_le (hρτ i) (by omega)
    obtain ⟨v₁, hv₁_eq⟩ :=
      Finset.card_eq_one.mp (by rw [Finset.card_sdiff_of_subset (hρτ j₁)]; exact hj₁)
    obtain ⟨v₂, hv₂_eq⟩ :=
      Finset.card_eq_one.mp (by rw [Finset.card_sdiff_of_subset (hρτ j₂)]; exact hj₂)
    have hv₁τ : v₁ ∈ τ.cells j₁ := (Finset.mem_sdiff.mp (hv₁_eq ▸ Finset.mem_singleton_self v₁)).1
    have hv₂τ : v₂ ∈ τ.cells j₂ := (Finset.mem_sdiff.mp (hv₂_eq ▸ Finset.mem_singleton_self v₂)).1
    have hc₁ : 2 ≤ (τ.cells j₁).card := by have := (ρ.nonempty_cells j₁).card_pos; omega
    have hc₂ : 2 ≤ (τ.cells j₂).card := by have := (ρ.nonempty_cells j₂).card_pos; omega
    let σ₁ := τ.eraseVertex j₁ v₁ hv₁τ hc₁
    let σ₂ := τ.eraseVertex j₂ v₂ hv₂τ hc₂
    have hσ12 : σ₁ ≠ σ₂ := by
      intro h
      have := congrArg (fun x : Simplotope V ↦ (x.cells j₁).card) h
      rw [Simplotope.eraseVertex_cells_self, Simplotope.eraseVertex_cells_of_ne _ hj₂_ne.symm,
        Finset.card_erase_of_mem hv₁τ] at this
      omega
    have honly : ∀ σ : Simplotope V,
        Simplotope.incidence τ σ * Simplotope.incidence σ ρ ≠ 0 → σ = σ₁ ∨ σ = σ₂ := by
      intro σ hne
      obtain ⟨i₁, u₁, hu₁, hcu₁, rfl, i₂, u₂, hu₂, hcu₂, hρ_eq⟩ := hterm σ hne
      have hi1_cases : i₁ = j₁ ∨ i₁ = j₂ := by
        by_contra hneither
        push Not at hneither
        have := congrArg (fun x : Simplotope V ↦ (x.cells i₁).card) hρ_eq
        rw [hother i₁ hneither.1 hneither.2] at this
        have hstep1 : ((τ.eraseVertex i₁ u₁ hu₁ hcu₁).cells i₁).card = (τ.cells i₁).card - 1 := by
          rw [Simplotope.eraseVertex_cells_self, Finset.card_erase_of_mem hu₁]
        have hstep2 : (((τ.eraseVertex i₁ u₁ hu₁ hcu₁).eraseVertex i₂ u₂ hu₂ hcu₂).cells i₁).card ≤
            ((τ.eraseVertex i₁ u₁ hu₁ hcu₁).cells i₁).card := by
          by_cases h12 : i₁ = i₂
          · subst h12; rw [Simplotope.eraseVertex_cells_self]
            exact Finset.card_erase_le
          · rw [Simplotope.eraseVertex_cells_of_ne _ h12]
        omega
      rcases hi1_cases with rfl | rfl
      · have hu1_mem : u₁ ∈ τ.cells i₁ \ ρ.cells i₁ := by
          refine Finset.mem_sdiff.mpr ⟨hu₁, fun hu1ρ ↦ ?_⟩
          have h1 : u₁ ∈ (τ.eraseVertex i₁ u₁ hu₁ hcu₁).cells i₁ := by
            have := hρ_eq ▸ hu1ρ
            by_cases h12 : i₁ = i₂
            · subst h12; rw [Simplotope.eraseVertex_cells_self] at this
              exact Finset.mem_of_mem_erase this
            · rw [Simplotope.eraseVertex_cells_of_ne _ h12] at this; exact this
          rw [Simplotope.eraseVertex_cells_self] at h1
          exact Finset.notMem_erase u₁ _ h1
        rw [hv₁_eq, Finset.mem_singleton] at hu1_mem
        subst hu1_mem
        exact Or.inl rfl
      · have hu1_mem : u₁ ∈ τ.cells i₁ \ ρ.cells i₁ := by
          refine Finset.mem_sdiff.mpr ⟨hu₁, fun hu1ρ ↦ ?_⟩
          have h1 : u₁ ∈ (τ.eraseVertex i₁ u₁ hu₁ hcu₁).cells i₁ := by
            have := hρ_eq ▸ hu1ρ
            by_cases h12 : i₁ = i₂
            · subst h12; rw [Simplotope.eraseVertex_cells_self] at this
              exact Finset.mem_of_mem_erase this
            · rw [Simplotope.eraseVertex_cells_of_ne _ h12] at this; exact this
          rw [Simplotope.eraseVertex_cells_self] at h1
          exact Finset.notMem_erase u₁ _ h1
        rw [hv₂_eq, Finset.mem_singleton] at hu1_mem
        subst hu1_mem
        exact Or.inr rfl
    have hv₂_in_1 : v₂ ∈ σ₁.cells j₂ := by
      rw [Simplotope.eraseVertex_cells_of_ne _ hj₂_ne]; exact hv₂τ
    have hv₁_in_2 : v₁ ∈ σ₂.cells j₁ := by
      rw [Simplotope.eraseVertex_cells_of_ne _ hj₂_ne.symm]; exact hv₁τ
    have hc₂_in_1 : 2 ≤ (σ₁.cells j₂).card := by
      rw [Simplotope.eraseVertex_cells_of_ne _ hj₂_ne]; exact hc₂
    have hc₁_in_2 : 2 ≤ (σ₂.cells j₁).card := by
      rw [Simplotope.eraseVertex_cells_of_ne _ hj₂_ne.symm]; exact hc₁
    have hρ1 : ρ = σ₁.eraseVertex j₂ v₂ hv₂_in_1 hc₂_in_1 := by
      refine Simplotope.ext (funext fun i ↦ ?_)
      by_cases hi1 : i = j₁
      · subst hi1
        simp only [σ₁, Simplotope.eraseVertex_cells_of_ne _ hj₂_ne.symm,
          Simplotope.eraseVertex_cells_self]
        refine Finset.ext fun x ↦ ?_
        simp only [Finset.mem_erase]
        constructor
        · intro hx
          refine ⟨fun hxv ↦ ?_, hρτ i hx⟩
          subst hxv
          exact (Finset.mem_sdiff.mp (hv₁_eq ▸ Finset.mem_singleton_self x)).2 hx
        · rintro ⟨hxv, hxτ⟩
          by_contra hxρ
          exact hxv (Finset.mem_singleton.mp (hv₁_eq ▸ Finset.mem_sdiff.mpr ⟨hxτ, hxρ⟩))
      · by_cases hi2 : i = j₂
        · subst hi2
          simp only [σ₁, Simplotope.eraseVertex_cells_self,
            Simplotope.eraseVertex_cells_of_ne _ hj₂_ne]
          refine Finset.ext fun x ↦ ?_
          simp only [Finset.mem_erase]
          constructor
          · intro hx
            refine ⟨fun hxv ↦ ?_, hρτ i hx⟩
            subst hxv
            exact (Finset.mem_sdiff.mp (hv₂_eq ▸ Finset.mem_singleton_self x)).2 hx
          · rintro ⟨hxv, hxτ⟩
            by_contra hxρ
            exact hxv (Finset.mem_singleton.mp (hv₂_eq ▸ Finset.mem_sdiff.mpr ⟨hxτ, hxρ⟩))
        · rw [hother i hi1 hi2, Simplotope.eraseVertex_cells_of_ne _ hi2,
            Simplotope.eraseVertex_cells_of_ne _ hi1]
    have hρ2 : ρ = σ₂.eraseVertex j₁ v₁ hv₁_in_2 hc₁_in_2 := by
      refine Simplotope.ext (funext fun i ↦ ?_)
      by_cases hi1 : i = j₁
      · subst hi1
        simp only [σ₂, Simplotope.eraseVertex_cells_self,
          Simplotope.eraseVertex_cells_of_ne _ hj₂_ne.symm]
        refine Finset.ext fun x ↦ ?_
        simp only [Finset.mem_erase]
        constructor
        · intro hx
          refine ⟨fun hxv ↦ ?_, hρτ i hx⟩
          subst hxv
          exact (Finset.mem_sdiff.mp (hv₁_eq ▸ Finset.mem_singleton_self x)).2 hx
        · rintro ⟨hxv, hxτ⟩
          by_contra hxρ
          exact hxv (Finset.mem_singleton.mp (hv₁_eq ▸ Finset.mem_sdiff.mpr ⟨hxτ, hxρ⟩))
      · by_cases hi2 : i = j₂
        · subst hi2
          simp only [σ₂, Simplotope.eraseVertex_cells_of_ne _ hj₂_ne,
            Simplotope.eraseVertex_cells_self]
          refine Finset.ext fun x ↦ ?_
          simp only [Finset.mem_erase]
          constructor
          · intro hx
            refine ⟨fun hxv ↦ ?_, hρτ i hx⟩
            subst hxv
            exact (Finset.mem_sdiff.mp (hv₂_eq ▸ Finset.mem_singleton_self x)).2 hx
          · rintro ⟨hxv, hxτ⟩
            by_contra hxρ
            exact hxv (Finset.mem_singleton.mp (hv₂_eq ▸ Finset.mem_sdiff.mpr ⟨hxτ, hxρ⟩))
        · rw [hother i hi1 hi2, Simplotope.eraseVertex_cells_of_ne _ hi1,
            Simplotope.eraseVertex_cells_of_ne _ hi2]
    have hsub1 : ({σ₁, σ₂} : Finset (Simplotope V)) ⊆ S := by
      intro σ hσ
      simp only [Finset.mem_insert, Finset.mem_singleton] at hσ
      rcases hσ with rfl | rfl
      · exact hS _ (Simplotope.eraseVertex_isFacet _ _ _ _ _)
          (hρ1 ▸ Simplotope.eraseVertex_isFacet _ _ _ _ _)
      · exact hS _ (Simplotope.eraseVertex_isFacet _ _ _ _ _)
          (hρ2 ▸ Simplotope.eraseVertex_isFacet _ _ _ _ _)
    have hsum_eq : ∑ σ ∈ S, Simplotope.incidence τ σ * Simplotope.incidence σ ρ =
        Simplotope.incidence τ σ₁ * Simplotope.incidence σ₁ ρ +
          Simplotope.incidence τ σ₂ * Simplotope.incidence σ₂ ρ := by
      rw [← Finset.sum_subset hsub1]
      · rw [Finset.sum_pair hσ12]
      · intro σ _ hnot
        by_contra hne
        rcases honly σ hne with rfl | rfl <;> simp at hnot
    rw [hsum_eq]
    nth_rw 1 [hρ1]
    nth_rw 1 [hρ2]
    rw [Simplotope.incidence_eraseVertex τ j₁ v₁ hv₁τ hc₁,
      Simplotope.incidence_eraseVertex σ₁ j₂ v₂ hv₂_in_1 hc₂_in_1,
      Simplotope.incidence_eraseVertex τ j₂ v₂ hv₂τ hc₂,
      Simplotope.incidence_eraseVertex σ₂ j₁ v₁ hv₁_in_2 hc₁_in_2]
    have hpref_j₁_σ1 : ∑ r ∈ Finset.univ.filter (· < j₁), ((σ₁.cells r).card - 1) =
        ∑ r ∈ Finset.univ.filter (· < j₁), ((τ.cells r).card - 1) := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [Simplotope.eraseVertex_cells_of_ne τ (ne_of_lt (Finset.mem_filter.mp hr).2)]
    have hpref_j₂_σ2 : ∑ r ∈ Finset.univ.filter (· < j₂), ((σ₂.cells r).card - 1) =
        ∑ r ∈ Finset.univ.filter (· < j₂), ((τ.cells r).card - 1) := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [Simplotope.eraseVertex_cells_of_ne τ (ne_of_lt (Finset.mem_filter.mp hr).2)]
    have hpref_j₁_ρ2 : ∑ r ∈ Finset.univ.filter (· < j₁),
        (((σ₂.eraseVertex j₁ v₁ hv₁_in_2 hc₁_in_2).cells r).card - 1) =
        ∑ r ∈ Finset.univ.filter (· < j₁), ((τ.cells r).card - 1) := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hr1 := ne_of_lt (Finset.mem_filter.mp hr).2
      have hr2 := ne_of_lt ((Finset.mem_filter.mp hr).2.trans hlt)
      rw [Simplotope.eraseVertex_cells_of_ne _ hr1, Simplotope.eraseVertex_cells_of_ne _ hr2]
    have hpref_j₂_ρ1 : (∑ r ∈ Finset.univ.filter (· < j₂),
        (((σ₁.eraseVertex j₂ v₂ hv₂_in_1 hc₂_in_1).cells r).card - 1)) + 1 =
        ∑ r ∈ Finset.univ.filter (· < j₂), ((τ.cells r).card - 1) := by
      have hj₁_mem : j₁ ∈ Finset.univ.filter (· < j₂) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ j₁, hlt⟩
      rw [← Finset.add_sum_erase _ _ hj₁_mem, ← Finset.add_sum_erase _ _ hj₁_mem]
      rw [Simplotope.eraseVertex_cells_of_ne _ hj₂_ne.symm, Simplotope.eraseVertex_cells_self,
        Finset.card_erase_of_mem hv₁τ]
      have hrest : ∑ r ∈ (Finset.univ.filter (· < j₂)).erase j₁,
          (((σ₁.eraseVertex j₂ v₂ hv₂_in_1 hc₂_in_1).cells r).card - 1) =
          ∑ r ∈ (Finset.univ.filter (· < j₂)).erase j₁, ((τ.cells r).card - 1) := by
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        have hr1 := Finset.ne_of_mem_erase hr
        have hr2 := ne_of_lt (Finset.mem_filter.mp (Finset.mem_of_mem_erase hr)).2
        rw [Simplotope.eraseVertex_cells_of_ne _ hr2, Simplotope.eraseVertex_cells_of_ne _ hr1]
      rw [hrest]
      omega
    have hrk1 : Simplotope.rankIn (σ₂.cells j₁) v₁ = Simplotope.rankIn (τ.cells j₁) v₁ := by
      simp [σ₂, Simplotope.eraseVertex_cells_of_ne _ hj₂_ne.symm]
    have hrk2 : Simplotope.rankIn (σ₁.cells j₂) v₂ = Simplotope.rankIn (τ.cells j₂) v₂ := by
      simp [σ₁, Simplotope.eraseVertex_cells_of_ne _ hj₂_ne]
    rw [hpref_j₁_σ1, hpref_j₂_σ2, hpref_j₁_ρ2, hrk1, hrk2, ← pow_add, ← pow_add]
    set S₁ := ∑ r ∈ Finset.univ.filter (· < j₁), ((τ.cells r).card - 1)
    set S₂' := ∑ r ∈ Finset.univ.filter (· < j₂),
      (((σ₁.eraseVertex j₂ v₂ hv₂_in_1 hc₂_in_1).cells r).card - 1)
    set r₁ := Simplotope.rankIn (τ.cells j₁) v₁
    set r₂ := Simplotope.rankIn (τ.cells j₂) v₂
    have hS₂ : S₂' + 1 = ∑ r ∈ Finset.univ.filter (· < j₂), ((τ.cells r).card - 1) := hpref_j₂_ρ1
    rw [← hS₂]
    have hexp : (S₁ + r₁) + (S₂' + r₂) + 1 = (S₂' + 1 + r₂) + (S₁ + r₁) := by omega
    rw [← hexp, pow_succ]
    ring

/-- Finite support of codimension-one faces of a simplotopal cell `τ : K.Cell (q + 1)`. -/
def facetCells (K : SimplotopalComplex V) {q : ℕ} (τ : K.Cell (q + 1)) : Finset (K.Cell q) := by
  classical
  exact (Finset.univ.sigma fun j : Fin m ↦ (τ.1.cells j).attach).biUnion fun ⟨j, v⟩ ↦
    if hcard : 2 ≤ (τ.1.cells j).card then
      let σ := τ.1.eraseVertex j v.1 v.2 hcard
      have hfac : σ.IsFacet τ.1 := Simplotope.eraseVertex_isFacet τ.1 j v.1 v.2 hcard
      have hmem : σ ∈ K := K.isRelLowerSet_faces τ.2.1 hfac.1
      have hdim : σ.dim = q := by have := hfac.2; have := τ.2.2; omega
      {⟨σ, hmem, hdim⟩}
    else
      ∅

/-- Every `q`-cell `σ` with nonzero incidence in `τ` belongs to `K.facetCells τ`. -/
theorem mem_facetCells_of_incidence_ne_zero (K : SimplotopalComplex V) {q : ℕ}
    {τ : K.Cell (q + 1)} {σ : K.Cell q} (h : Simplotope.incidence τ.1 σ.1 ≠ 0) :
    σ ∈ K.facetCells τ := by
  classical
  have hfac : σ.1.IsFacet τ.1 := by
    by_contra hnf
    exact h (Simplotope.incidence_eq_zero_of_not_isFacet hnf)
  obtain ⟨j, v, hv, hcard, heq⟩ := Simplotope.isFacet_iff_exists_eraseVertex.mp hfac
  rw [facetCells, Finset.mem_biUnion]
  refine ⟨⟨j, ⟨v, hv⟩⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ j, Finset.mem_attach _ _⟩, ?_⟩
  dsimp only
  rw [dite_eq_left hcard, Finset.mem_singleton]
  exact Subtype.ext heq

/-- Membership in `K.facetCells τ` characterizes facets of `τ` in degree `q`. -/
theorem mem_facetCells_iff (K : SimplotopalComplex V) {q : ℕ}
    {τ : K.Cell (q + 1)} {σ : K.Cell q} :
    σ ∈ K.facetCells τ ↔ σ.1.IsFacet τ.1 := by
  constructor
  · intro hmem
    classical
    rw [facetCells, Finset.mem_biUnion] at hmem
    obtain ⟨⟨j, v⟩, _, hmem_d⟩ := hmem
    dsimp only at hmem_d
    split_ifs at hmem_d with hcard
    · have hσ_eq := Subtype.ext_iff.mp (Finset.mem_singleton.mp hmem_d)
      rw [hσ_eq]
      exact Simplotope.eraseVertex_isFacet τ.1 j v.1 v.2 hcard
    · simp at hmem_d
  · intro hfac
    exact K.mem_facetCells_of_incidence_ne_zero (Simplotope.incidence_ne_zero_of_isFacet hfac)

/-- Simplotopal boundary operator `∂_{q+1} : K.Chain R (q + 1) →ₗ[R] K.Chain R q`. -/
def boundary (K : SimplotopalComplex V) (R : Type v) [Ring R] (q : ℕ) :
    K.Chain R (q + 1) →ₗ[R] K.Chain R q :=
  Finsupp.linearCombination R fun τ : K.Cell (q + 1) ↦
    ∑ σ ∈ K.facetCells τ, (Simplotope.incidence τ.1 σ.1 : R) • Finsupp.single σ 1

/-- Evaluation of `K.boundary R q` on a single cell `τ`. -/
@[simp]
theorem boundary_single (K : SimplotopalComplex V) (R : Type v) [Ring R] (q : ℕ)
    (τ : K.Cell (q + 1)) (a : R) :
    K.boundary R q (Finsupp.single τ a) =
      ∑ σ ∈ K.facetCells τ, (a * (Simplotope.incidence τ.1 σ.1 : R)) • Finsupp.single σ 1 := by
  have hcomm : ∀ σ : K.Cell q,
      a * ((Simplotope.incidence τ.1 σ.1 : R)) = (Simplotope.incidence τ.1 σ.1 : R) * a := fun σ ↦
    (Int.cast_commute (Simplotope.incidence τ.1 σ.1) a).symm.eq
  simp only [boundary, Finsupp.linearCombination_single, Finset.smul_sum, smul_smul, hcomm]

/-- **Meunier's Chain Complex Property**: `∂_q ∘ ∂_{q+1} = 0` on every simplotopal complex. -/
theorem boundary_comp_boundary (K : SimplotopalComplex V) (R : Type v) [Ring R] (q : ℕ) :
    K.boundary R q ∘ₗ K.boundary R (q + 1) = 0 := by
  classical
  refine Finsupp.lhom_ext' fun τ ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply, LinearMap.zero_apply,
    boundary_single, one_mul, map_sum, map_smul, Finset.smul_sum, smul_smul]
  ext ρ
  simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finsupp.zero_apply]
  have hrewrite : ∑ σ ∈ K.facetCells τ,
      (if ρ ∈ K.facetCells σ then
        (Simplotope.incidence τ.1 σ.1 : R) * (Simplotope.incidence σ.1 ρ.1 : R) else 0) =
      ∑ σ ∈ K.facetCells τ,
        (Simplotope.incidence τ.1 σ.1 : R) * (Simplotope.incidence σ.1 ρ.1 : R) := by
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    split_ifs with hmem
    · rfl
    · have h0 : Simplotope.incidence σ.1 ρ.1 = 0 := by
        by_contra hne
        exact hmem (K.mem_facetCells_of_incidence_ne_zero hne)
      simp [h0]
  rw [hrewrite]
  by_cases hρτ : ρ.1 ≤ τ.1
  · have hdim : τ.1.dim = ρ.1.dim + 2 := by
      have := τ.2.2; have := ρ.2.2; omega
    let S : Finset (Simplotope V) := (K.facetCells τ).image Subtype.val
    have hdiam := diamond_sum_eq_zero τ.1 ρ.1 hρτ hdim S (fun s hfac1 _ ↦ by
      have hmemK : s ∈ K := K.isRelLowerSet_faces τ.2.1 hfac1.1
      have hdim_s : s.dim = q + 1 := by have := hfac1.2; have := τ.2.2; omega
      exact Finset.mem_image.mpr ⟨⟨s, hmemK, hdim_s⟩,
        K.mem_facetCells_of_incidence_ne_zero (Simplotope.incidence_ne_zero_of_isFacet hfac1), rfl⟩)
    have hcast : ((∑ σ ∈ S,
        Simplotope.incidence τ.1 σ * Simplotope.incidence σ ρ.1 : ℤ) : R) = 0 := by
      rw [hdiam, Int.cast_zero]
    rw [Int.cast_sum] at hcast
    have hinj : ∀ σ₁ ∈ K.facetCells τ, ∀ σ₂ ∈ K.facetCells τ, σ₁.1 = σ₂.1 → σ₁ = σ₂ :=
      fun _ _ _ _ h ↦ Subtype.ext h
    simpa [S, Finset.sum_image hinj] using hcast
  · refine Finset.sum_eq_zero fun σ _ ↦ ?_
    by_cases h1 : σ.1.IsFacet τ.1
    · have h2 : ¬ ρ.1.IsFacet σ.1 := fun h2 ↦ hρτ (h2.1.trans h1.1)
      simp [Simplotope.incidence_eq_zero_of_not_isFacet h2]
    · simp [Simplotope.incidence_eq_zero_of_not_isFacet h1]

/-- Outgoing simplotopal boundary map in degree `q`. -/
def outBoundary (K : SimplotopalComplex V) (R : Type v) [Ring R] :
    (q : ℕ) → K.Chain R q →ₗ[R] K.PrevChain R q
  | 0 => 0
  | q + 1 => K.boundary R q

/-- Outgoing simplotopal boundary in degree `0` vanishes. -/
@[simp]
theorem outBoundary_zero (K : SimplotopalComplex V) (R : Type v) [Ring R] :
    K.outBoundary R 0 = 0 := rfl

/-- Outgoing simplotopal boundary in degree `q + 1` is `K.boundary R q`. -/
@[simp]
theorem outBoundary_succ (K : SimplotopalComplex V) (R : Type v) [Ring R] (q : ℕ) :
    K.outBoundary R (q + 1) = K.boundary R q := rfl

/-- Concrete `q`-th simplotopal homology module
`ℍ_q(K; R) = \ker ∂_q^{\mathrm{out}} / \mathrm{im} ∂_q` over a ring `R`. -/
abbrev Homology (K : SimplotopalComplex V) (R : Type v) [Ring R] (q : ℕ) : Type (max u v) :=
  LinearMap.ker (K.outBoundary R q) ⧸
    (LinearMap.range (K.boundary R q)).comap (LinearMap.ker (K.outBoundary R q)).subtype

end Boundary

end ComplexAPI

end SimplotopalComplex

end Simplotopal

/-! ### 3. Embedding of simplicial complexes (`m = 1`) -/

namespace PreAbstractSimplicialComplex

/-- View a pre-abstract simplicial complex `K` on `ι` as a `1`-block simplotopal complex. -/
def toSimplotopalComplex {ι : Type u} (K : _root_.PreAbstractSimplicialComplex ι) :
    Simplotopal.SimplotopalComplex (fun _ : Fin 1 ↦ ι) where
  faces := {τ | τ.cells 0 ∈ K}
  isRelLowerSet_faces := by
    intro τ hτ σ hσ
    exact (K.isRelLowerSet_faces hτ).2 (hσ 0) (σ.nonempty_cells 0)

@[simp]
theorem mem_toSimplotopalComplex {ι : Type u} {K : _root_.PreAbstractSimplicialComplex ι}
    {τ : Simplotopal.Simplotope (fun _ : Fin 1 ↦ ι)} :
    τ ∈ K.toSimplotopalComplex ↔ τ.cells 0 ∈ K :=
  Iff.rfl

end PreAbstractSimplicialComplex

namespace AbstractSimplicialComplex

open Simplotopal Simplotopal.SimplotopalComplex

/-- Canonical equivalence between `q`-cells of
`K.toPreAbstractSimplicialComplex.toSimplotopalComplex` and `K.RealizationCell q`. -/
def simplotopalCellEquiv {ι : Type u} (K : AbstractSimplicialComplex ι) (q : ℕ) :
    K.toPreAbstractSimplicialComplex.toSimplotopalComplex.Cell q ≃ K.RealizationCell q where
  toFun τ := ⟨⟨τ.1.cells 0, τ.2.1⟩, by
    have hdim : (τ.1.cells 0).card - 1 = q := by
      have h0 := τ.2.2
      simp only [Simplotope.dim_def, Fin.sum_univ_one] at h0
      exact h0
    have hpos := (τ.1.nonempty_cells 0).card_pos
    dsimp only
    omega⟩
  invFun c := ⟨⟨fun _ ↦ c.1.1, fun _ ↦ Finset.card_pos.mp (by have := c.2; omega)⟩, c.1.2, by
    simp [Simplotope.dim_def, c.2]⟩
  left_inv τ := by
    ext j
    fin_cases j
    rfl
  right_inv c := Subtype.ext (Subtype.ext rfl)

/-- Canonical `R`-linear isomorphism between the `q`-th simplotopal homology of
`K.toPreAbstractSimplicialComplex.toSimplotopalComplex` and `K.SimplicialHomology R q`. -/
def simplotopalHomologyEquiv {ι : Type u} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) (R : Type v) [Ring R] (q : ℕ) :
    K.toPreAbstractSimplicialComplex.toSimplotopalComplex.Homology R q ≃ₗ[R]
      K.SimplicialHomology R q := by
  let e : (n : ℕ) → K.toPreAbstractSimplicialComplex.toSimplotopalComplex.Chain R n ≃ₗ[R]
      TauCeti.OrderedSimplicialChain K R n := fun n ↦
    Finsupp.domLCongr (K.simplotopalCellEquiv n)
  have hcomm_bnd : ∀ n : ℕ,
      (e n).toLinearMap ∘ₗ
        K.toPreAbstractSimplicialComplex.toSimplotopalComplex.boundary R n =
      TauCeti.OrderedSimplicialChain.boundary R n ∘ₗ (e (n + 1)).toLinearMap := by
    intro n
    refine Finsupp.lhom_ext' fun τ ↦ LinearMap.ext_ring ?_
    simp only [e, LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply,
      LinearEquiv.coe_coe, Finsupp.domLCongr_single, boundary_single, one_mul, map_sum,
      map_smul, TauCeti.OrderedSimplicialChain.boundary_single_one]
    let c := K.simplotopalCellEquiv (n + 1) τ
    have hc2 : (τ.1.cells 0).card = n + 2 := c.2
    have hcard : 2 ≤ (τ.1.cells 0).card := by omega
    ext d
    simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
    by_cases hd : d.1.1 ⊆ c.1.1
    · obtain ⟨j, rfl⟩ := (c.exists_face_eq_iff_subset d).mpr hd
      rw [TauCeti.OrderedSimplicialChain.boundaryCell_apply_face]
      let σj := (K.simplotopalCellEquiv n).symm (c.face j)
      have hmem_j : c.vertexEmbedding j ∈ τ.1.cells 0 := c.vertexEmbedding_mem j
      have hσj_eq :
          σj.1 = τ.1.eraseVertex 0 (c.vertexEmbedding j) hmem_j hcard := by
        refine Simplotope.ext (funext fun b ↦ ?_)
        fin_cases b
        simp [σj, simplotopalCellEquiv, c]
      have hσj_mem :
          σj ∈ K.toPreAbstractSimplicialComplex.toSimplotopalComplex.facetCells τ := by
        refine mem_facetCells_of_incidence_ne_zero _ ?_
        rw [hσj_eq, Simplotope.incidence_eraseVertex τ.1 0 (c.vertexEmbedding j) hmem_j hcard]
        exact pow_ne_zero _ (by norm_num)
      rw [Finset.sum_eq_single σj]
      · have heq_d : K.simplotopalCellEquiv n σj = c.face j :=
          (K.simplotopalCellEquiv n).apply_symm_apply (c.face j)
        rw [ite_eq_left heq_d, mul_one, hσj_eq,
          Simplotope.incidence_eraseVertex τ.1 0 (c.vertexEmbedding j) hmem_j hcard]
        have hempty : Finset.univ.filter (· < (0 : Fin 1)) = ∅ := by
          ext r; fin_cases r; simp
        simp only [hempty, Finset.sum_empty, zero_add]
        have hrk : Simplotope.rankIn (τ.1.cells 0) (c.vertexEmbedding j) = j := by
          have hc_eq : τ.1.cells 0 = c.1.1 := rfl
          rw [hc_eq]
          simp only [Simplotope.rankIn]
          have heq : c.1.1.filter (· < c.vertexEmbedding j) =
              (Finset.univ.filter (· < j)).image c.vertexEmbedding := by
            ext x
            simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨hx, hxlt⟩
              have hx' : x ∈ Finset.univ.image c.vertexEmbedding := by
                simpa only [AbstractSimplicialComplex.RealizationCell.image_vertexEmbedding]
                  using hx
              obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx'
              exact ⟨i, (c.strictMono_vertexEmbedding.lt_iff_lt).mp hxlt, rfl⟩
            · rintro ⟨i, hilt, rfl⟩
              exact ⟨c.vertexEmbedding_mem i, c.strictMono_vertexEmbedding hilt⟩
          have himg : (Finset.univ.filter (· < j)).image Fin.val = Finset.range (j : ℕ) := by
            ext k
            simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_range]
            exact ⟨fun ⟨i, hilt, hval⟩ ↦ hval ▸ hilt,
              fun hk ↦ ⟨⟨k, lt_trans hk j.2⟩, hk, rfl⟩⟩
          rw [heq, Finset.card_image_of_injective _ c.vertexEmbedding.injective,
            ← Finset.card_image_of_injective _ Fin.val_injective, himg, Finset.card_range]
        rw [hrk, Int.cast_pow, Int.cast_neg, Int.cast_one]
      · intro σ _ hne
        rw [ite_eq_right, mul_zero]
        intro heq
        exact hne ((K.simplotopalCellEquiv n).injective
          (heq.trans ((K.simplotopalCellEquiv n).apply_symm_apply (c.face j)).symm))
      · intro hnot; exact absurd hσj_mem hnot
    · rw [TauCeti.OrderedSimplicialChain.boundaryCell_apply_eq_zero_of_not_subset R c d hd]
      refine Finset.sum_eq_zero fun σ _ ↦ ?_
      split_ifs with heq
      · subst heq
        have hnot_fac : ¬ σ.1.IsFacet τ.1 := by
          rintro ⟨hle, _⟩
          exact hd (hle 0)
        simp [Simplotope.incidence_eq_zero_of_not_isFacet hnot_fac]
      · rw [mul_zero]
  let ePrev : (n : ℕ) → K.toPreAbstractSimplicialComplex.toSimplotopalComplex.PrevChain R n ≃ₗ[R]
      K.OrderedPrevChain R n
    | 0 => LinearEquiv.refl R (PEmpty.{u + 1} →₀ R)
    | n + 1 => e n
  have hcomm_out : ∀ x, K.orderedOutBoundary R q ((e q) x) =
      (ePrev q) (K.toPreAbstractSimplicialComplex.toSimplotopalComplex.outBoundary R q x) := by
    cases q with
    | zero =>
      intro x
      rw [outBoundary_zero, LinearMap.zero_apply, map_zero]
      rfl
    | succ n =>
      intro x
      exact DFunLike.congr_fun (hcomm_bnd n).symm x
  let fKer : LinearMap.ker
      (K.toPreAbstractSimplicialComplex.toSimplotopalComplex.outBoundary R q) →ₗ[R]
      LinearMap.ker (K.orderedOutBoundary R q) :=
    { toFun := fun x ↦ ⟨(e q) x.1, by
        rw [LinearMap.mem_ker, hcomm_out, LinearMap.mem_ker.mp x.2, map_zero]⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }
  let eKer : LinearMap.ker
      (K.toPreAbstractSimplicialComplex.toSimplotopalComplex.outBoundary R q) ≃ₗ[R]
      LinearMap.ker (K.orderedOutBoundary R q) :=
    LinearEquiv.ofBijective fKer
      ⟨fun x y h ↦ Subtype.ext ((e q).injective (congrArg Subtype.val h)),
       fun y ↦ ⟨⟨(e q).symm y.1, by
          rw [LinearMap.mem_ker]
          apply (ePrev q).injective
          rw [← hcomm_out, (e q).apply_symm_apply, LinearMap.mem_ker.mp y.2, map_zero]⟩,
        Subtype.ext ((e q).apply_symm_apply y.1)⟩⟩
  refine Submodule.Quotient.equiv _ _ eKer ?_
  ext ⟨y, hy⟩
  simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype, LinearMap.mem_range]
  constructor
  · rintro ⟨⟨x, hx⟩, ⟨z, hz⟩, hEq⟩
    have hx_val : (e q) x = y := congrArg Subtype.val hEq
    refine ⟨(e (q + 1)) z, ?_⟩
    have h1 := DFunLike.congr_fun (hcomm_bnd q) z
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe] at h1
    exact (h1.symm.trans (congrArg (e q) hz)).trans hx_val
  · rintro ⟨w, hw⟩
    refine ⟨⟨(e q).symm y, by
        rw [LinearMap.mem_ker]
        apply (ePrev q).injective
        rw [← hcomm_out, (e q).apply_symm_apply, LinearMap.mem_ker.mp hy, map_zero]⟩,
      ⟨(e (q + 1)).symm w, (e q).injective ?_⟩, Subtype.ext ((e q).apply_symm_apply y)⟩
    have h1 := DFunLike.congr_fun (hcomm_bnd q) ((e (q + 1)).symm w)
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
      (e (q + 1)).apply_symm_apply] at h1
    exact (h1.trans hw).trans ((e q).apply_symm_apply y).symm

end AbstractSimplicialComplex
