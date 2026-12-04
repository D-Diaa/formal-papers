module

public import PaperLib.Combinatorics.Digraph.Components
public import PaperLib.Combinatorics.Digraph.Copy
public import PaperLib.Combinatorics.Digraph.CycleFactor
public import PaperLib.Combinatorics.Digraph.ExpanderMixing
public import PaperLib.Combinatorics.Digraph.TensorProduct

/-!
# Digraph Sigma Disjoint Unions, Distributivity, Pi Tensors, and Cycle Factorizations

Structural API for sigma-indexed disjoint unions (`Digraph.sigma`, defined in
`PaperLib.Combinatorics.Digraph.CycleFactor`), unit and Kronecker matrix laws for binary tensor
products (`Digraph.tensorProd`), distributivity over disjoint unions and weak-component bounds,
indexed Pi tensor products (`Digraph.piTensor`), and the McAndrew--Weichsel decomposition of tensor
products of directed cycles (`Digraph.directedCycleTensorProdIso`).

## Main declarations

- `Digraph.sigma_adj`, `Digraph.instDecidableRelSigmaAdj`, `Digraph.reverse_sigma`,
  `Digraph.outNeighborSet_sigma_mk`, `Digraph.inNeighborSet_sigma_mk`, `Digraph.arcCount_sigma`,
  `Digraph.Embedding.sigmaMk`, `Digraph.sigmaCongrIso`, `Digraph.disjointCopiesIsoSigma`,
  `Digraph.wccSigmaIso`, `Digraph.Iso.toWCCEquiv`, `Digraph.sigmaWCCEquiv`,
  `Digraph.disjointCopiesWCCEquiv`
- `Digraph.tensorProdTopUniqueLeftIso`, `Digraph.tensorProdTopUniqueRightIso`,
  `Digraph.IsRegularOfDegree.tensorProd`, `Digraph.adjMatrix_tensorProd`
- `Digraph.sumTensorProdIso`, `Digraph.tensorProdSumIso`, `Digraph.disjointCopiesTensorProdIso`,
  `Digraph.tensorProdDisjointCopiesIso`, `Digraph.sigmaTensorProdIso`,
  `Digraph.tensorProdSigmaIso`, `Digraph.sigmaTensorProdSigmaIso`,
  `Digraph.tensorProdWCCSigmaIso`, `Digraph.tensorProdWCCProj`,
  `Digraph.card_wcc_mul_le_card_wcc_tensorProd`,
  `Digraph.card_wcc_mul_le_card_wcc_tensorProd_fintype`
- `Digraph.piTensor`, `Digraph.piTensorCongrIso`, `Digraph.piTensorOptionIso`,
  `Digraph.piTensorEmptyIsoTop`
- `Digraph.directedCycleTensorProdIso`, `Digraph.card_wcc_directedCycle`,
  `Digraph.card_wcc_directedCycle_tensorProd`, `Digraph.directedCycleTwoTensorProdIso`,
  `Digraph.card_wcc_directedCycle_two_tensorProd`,
  `Digraph.card_wcc_directedCycle_two_three_tensorProd`
-/

@[expose] public section

namespace Digraph

open Finset Function Relation

/-! ### Sigma-Indexed Disjoint Unions and Weakly Connected Component Decomposition -/

section Sigma
variable {ι κ U W : Type*} {V : ι → Type*}

/-- Adjacency characterization in `Digraph.sigma` for arbitrary sigma pairs. -/
theorem sigma_adj (G : ∀ i, Digraph (V i)) (x y : Σ i, V i) :
    (sigma G).Adj x y ↔ ∃ h : x.1 = y.1, (G y.1).Adj (h ▸ x.2) y.2 := .rfl

/-- Decidable adjacency instance for `Digraph.sigma` when index equality and fiberwise
adjacencies are decidable. -/
instance instDecidableRelSigmaAdj (G : ∀ i, Digraph (V i)) [DecidableEq ι]
    [∀ i, DecidableRel (G i).Adj] : DecidableRel (sigma G).Adj :=
  fun x y ↦
    if h : x.1 = y.1 then
      decidable_of_iff ((G y.1).Adj (h ▸ x.2) y.2) ⟨fun hadj ↦ ⟨h, hadj⟩, fun ⟨_, hadj⟩ ↦ hadj⟩
    else isFalse fun ⟨h', _⟩ ↦ h h'

/-- Arc reversal distributes fiberwise over `Digraph.sigma`. -/
@[simp] theorem reverse_sigma (G : ∀ i, Digraph (V i)) :
    (sigma G).reverse = sigma fun i ↦ (G i).reverse := by
  ext ⟨i, u⟩ ⟨j, v⟩
  by_cases hij : i = j
  · subst hij; simp
  · exact iff_of_false (not_sigma_adj_of_ne G (Ne.symm hij) v u)
      (not_sigma_adj_of_ne (fun k ↦ (G k).reverse) hij u v)

/-- The out-neighborhood of `⟨i, u⟩` in `sigma G` is `Sigma.mk i '' (G i).outNeighborSet u`. -/
theorem outNeighborSet_sigma_mk (G : ∀ i, Digraph (V i)) (i : ι) (u : V i) :
    (sigma G).outNeighborSet ⟨i, u⟩ = Sigma.mk i '' (G i).outNeighborSet u := by
  ext ⟨j, v⟩; by_cases hij : i = j <;> [subst hij; skip] <;> simp [*]

/-- The in-neighborhood of `⟨i, u⟩` in `sigma G` is `Sigma.mk i '' (G i).inNeighborSet u`. -/
theorem inNeighborSet_sigma_mk (G : ∀ i, Digraph (V i)) (i : ι) (u : V i) :
    (sigma G).inNeighborSet ⟨i, u⟩ = Sigma.mk i '' (G i).inNeighborSet u := by
  have h := outNeighborSet_sigma_mk (fun k ↦ (G k).reverse) i u
  rwa [← reverse_sigma, outNeighborSet_reverse] at h

/-- Total arc count of `sigma G` equals `∑ i, (G i).arcCount`. -/
@[simp] theorem arcCount_sigma [Fintype ι] [∀ i, Fintype (V i)] (G : ∀ i, Digraph (V i)) :
    (sigma G).arcCount = ∑ i, (G i).arcCount := by
  rw [← sum_outDegree_eq_arcCount, Fintype.sum_sigma]; simp [sum_outDegree_eq_arcCount]

/-- Canonical digraph embedding of the `i`-th fiber `G i` into `sigma G`. -/
def Embedding.sigmaMk (G : ∀ i, Digraph (V i)) (i : ι) : (G i).Embedding (sigma G) where
  toEmbedding := ⟨Sigma.mk i, sigma_mk_injective⟩; map_rel_iff' := sigma_adj_mk_mk G i _ _

@[simp] theorem Embedding.sigmaMk_apply (G : ∀ i, Digraph (V i)) (i : ι) (u : V i) :
    Embedding.sigmaMk G i u = ⟨i, u⟩ := rfl

/-- Congruence isomorphism between sigma-indexed disjoint unions along `e : ι ≃ κ` and fiberwise
isomorphisms `φ : ∀ i, (G i).Iso (H (e i))`. -/
def sigmaCongrIso {V' : κ → Type*} {G : ∀ i, Digraph (V i)} {H : ∀ k, Digraph (V' k)}
    (e : ι ≃ κ) (φ : ∀ i, (G i).Iso (H (e i))) : (sigma G).Iso (sigma H) where
  toEquiv := Equiv.sigmaCongr e fun i ↦ (φ i).toEquiv
  map_rel_iff' := by
    rintro ⟨i, u⟩ ⟨j, v⟩
    change (sigma H).Adj ⟨e i, φ i u⟩ ⟨e j, φ j v⟩ ↔ (sigma G).Adj ⟨i, u⟩ ⟨j, v⟩
    by_cases hij : i = j
    · subst hij; simp [(φ i).map_rel_iff]
    · exact iff_of_false (not_sigma_adj_of_ne H (e.injective.ne hij) _ _)
        (not_sigma_adj_of_ne G hij _ _)

@[simp] theorem sigmaCongrIso_apply {V' : κ → Type*} {G : ∀ i, Digraph (V i)}
    {H : ∀ k, Digraph (V' k)} (e : ι ≃ κ) (φ : ∀ i, (G i).Iso (H (e i))) (x : Σ i, V i) :
    sigmaCongrIso e φ x = ⟨e x.1, φ x.1 x.2⟩ := rfl

@[simp] theorem sigmaCongrIso_symm_apply {V' : κ → Type*} {G : ∀ i, Digraph (V i)}
    {H : ∀ k, Digraph (V' k)} (e : ι ≃ κ) (φ : ∀ i, (G i).Iso (H (e i))) (i : ι)
    (w : V' (e i)) :
    (sigmaCongrIso e φ).symm ⟨e i, w⟩ = ⟨i, (φ i).symm w⟩ := by
  apply (sigmaCongrIso e φ).injective; simp

/-- Canonical isomorphism identifying `disjointCopies ι D` on `ι × U` with
`sigma fun _ : ι ↦ D`. -/
def disjointCopiesIsoSigma (ι : Type*) (D : Digraph U) :
    (disjointCopies ι D).Iso (sigma fun _ : ι ↦ D) where
  toEquiv := (Equiv.sigmaEquivProd ι U).symm
  map_rel_iff' := by
    rintro ⟨i, u⟩ ⟨j, v⟩
    change (sigma fun _ : ι ↦ D).Adj ⟨i, u⟩ ⟨j, v⟩ ↔ (disjointCopies ι D).Adj (i, u) (j, v)
    by_cases hij : i = j
    · subst hij; simp
    · exact iff_of_false (not_sigma_adj_of_ne (fun _ : ι ↦ D) hij u v) (by simp [hij])

@[simp] theorem disjointCopiesIsoSigma_apply (ι : Type*) (D : Digraph U) (p : ι × U) :
    disjointCopiesIsoSigma ι D p = ⟨p.1, p.2⟩ := rfl

@[simp] theorem disjointCopiesIsoSigma_symm_apply (ι : Type*) (D : Digraph U) (x : Σ _ : ι, U) :
    (disjointCopiesIsoSigma ι D).symm x = (x.1, x.2) := rfl

private lemma wcc_cast_carrier_val {D : Digraph U} {C₁ C₂ : D.WCC} (h : C₁ = C₂)
    (x : C₁.carrier) : (h ▸ x : C₂.carrier).1 = x.1 := by subst h; rfl

/-- Canonical decomposition of any digraph `D` into the sigma disjoint union of the induced
subdigraphs on its weakly connected components `C : D.WCC`, sending `u ↦ ⟨D.toWCC u, ⟨u, rfl⟩⟩`. -/
noncomputable def wccSigmaIso (D : Digraph U) :
    D.Iso (sigma fun C : D.WCC ↦ D.induce C.carrier) where
  toEquiv :=
    { toFun := fun u ↦ ⟨D.toWCC u, ⟨u, rfl⟩⟩, invFun := fun x ↦ x.2.1
      left_inv := fun _ ↦ rfl, right_inv := fun ⟨_, ⟨_, hu⟩⟩ ↦ by subst hu; rfl }
  map_rel_iff' := by
    intro u v
    change (∃ h : D.toWCC u = D.toWCC v,
      (D.induce (D.toWCC v).carrier).Adj (h ▸ (⟨u, rfl⟩ : (D.toWCC u).carrier)) ⟨v, rfl⟩) ↔
      D.Adj u v
    constructor
    · rintro ⟨h, hadj⟩
      have h' : D.Adj (h ▸ (⟨u, rfl⟩ : (D.toWCC u).carrier) : (D.toWCC v).carrier).1 v :=
        induce_adj.mp hadj
      rwa [wcc_cast_carrier_val h] at h'
    · intro huv
      have h : D.toWCC u = D.toWCC v := toWCC_eq_of_adj huv
      refine ⟨h, induce_adj.mpr ?_⟩
      change D.Adj (h ▸ (⟨u, rfl⟩ : (D.toWCC u).carrier) : (D.toWCC v).carrier).1 v
      rwa [wcc_cast_carrier_val h]

@[simp] theorem wccSigmaIso_apply (D : Digraph U) (u : U) :
    wccSigmaIso D u = ⟨D.toWCC u, ⟨u, rfl⟩⟩ := rfl

@[simp] theorem wccSigmaIso_symm_apply (D : Digraph U) (x : Σ C : D.WCC, C.carrier) :
    (wccSigmaIso D).symm x = x.2.1 := rfl

private lemma copy_toWCC_eq_of_walk {D : Digraph U} {E : Digraph W} (f : D.Copy E)
    {u v : U} (p : D.toSimpleGraphInclusive.Walk u v) : E.toWCC (f u) = E.toWCC (f v) := by
  induction p with
  | nil => rfl
  | @cons a b c hab _ ih =>
    exact (hab.2.elim (fun h' ↦ toWCC_eq_of_adj (f.map_adj h'))
      (fun h' ↦ (toWCC_eq_of_adj (f.map_adj h')).symm)).trans ih

/-- Canonical bijection on weakly connected components induced by a digraph isomorphism. -/
def Iso.toWCCEquiv {D : Digraph U} {E : Digraph W} (φ : D.Iso E) : D.WCC ≃ E.WCC where
  toFun C := C.lift (fun u ↦ E.toWCC (φ u)) (by
    intro _ _ p _; exact copy_toWCC_eq_of_walk (Copy.ofIso φ) p)
  invFun C := C.lift (fun w ↦ D.toWCC (φ.symm w)) (by
    intro _ _ p _; exact copy_toWCC_eq_of_walk (Copy.ofIso φ.symm) p)
  left_inv C := C.ind fun u ↦ congrArg D.toWCC (φ.symm_apply_apply u)
  right_inv C := C.ind fun w ↦ congrArg E.toWCC (φ.apply_symm_apply w)

@[simp] theorem Iso.toWCCEquiv_toWCC {D : Digraph U} {E : Digraph W} (φ : D.Iso E) (u : U) :
    φ.toWCCEquiv (D.toWCC u) = E.toWCC (φ u) := rfl

@[simp] theorem Iso.toWCCEquiv_symm_toWCC {D : Digraph U} {E : Digraph W} (φ : D.Iso E) (w : W) :
    φ.toWCCEquiv.symm (E.toWCC w) = D.toWCC (φ.symm w) := rfl

private lemma sigma_toWCC_walk {G : ∀ i, Digraph (V i)} {x y : Σ i, V i}
    (p : (sigma G).toSimpleGraphInclusive.Walk x y) :
    (⟨x.1, (G x.1).toWCC x.2⟩ : Σ i, (G i).WCC) = ⟨y.1, (G y.1).toWCC y.2⟩ := by
  induction p with
  | nil => rfl
  | @cons a b c hab _ ih =>
    refine (?_ : (⟨a.1, (G a.1).toWCC a.2⟩ : Σ i, (G i).WCC) = ⟨b.1, (G b.1).toWCC b.2⟩).trans ih
    rcases a with ⟨i, u⟩; rcases b with ⟨j, v⟩
    rcases hab.2 with huv | hvu
    · by_cases hij : i = j
      · subst hij
        exact congrArg (Sigma.mk i) (toWCC_eq_of_adj ((sigma_adj_mk_mk G i u v).mp huv))
      · exact (not_sigma_adj_of_ne G hij u v huv).elim
    · by_cases hij : i = j
      · subst hij
        exact congrArg (Sigma.mk i) (toWCC_eq_of_adj ((sigma_adj_mk_mk G i v u).mp hvu)).symm
      · exact (not_sigma_adj_of_ne G (Ne.symm hij) v u hvu).elim

/-- Canonical equivalence between `(sigma G).WCC` and `Σ i, (G i).WCC`. -/
def sigmaWCCEquiv (G : ∀ i, Digraph (V i)) : (sigma G).WCC ≃ Σ i, (G i).WCC where
  toFun C := C.lift (fun (x : Σ i, V i) ↦ (⟨x.1, (G x.1).toWCC x.2⟩ : Σ i, (G i).WCC)) (by
    intro _ _ p _; exact sigma_toWCC_walk p)
  invFun p := p.2.lift (fun u ↦ (sigma G).toWCC ⟨p.1, u⟩) (by
    intro _ _ q _; exact copy_toWCC_eq_of_walk (Copy.ofEmbedding (Embedding.sigmaMk G p.1)) q)
  left_inv C := by obtain ⟨⟨_, _⟩, rfl⟩ := (sigma G).toWCC_surjective C; rfl
  right_inv := by rintro ⟨i, C⟩; obtain ⟨_, rfl⟩ := (G i).toWCC_surjective C; rfl

@[simp] theorem sigmaWCCEquiv_toWCC (G : ∀ i, Digraph (V i)) (i : ι) (u : V i) :
    sigmaWCCEquiv G ((sigma G).toWCC ⟨i, u⟩) = ⟨i, (G i).toWCC u⟩ := rfl

@[simp] theorem sigmaWCCEquiv_symm_mk_toWCC (G : ∀ i, Digraph (V i)) (i : ι) (u : V i) :
    (sigmaWCCEquiv G).symm ⟨i, (G i).toWCC u⟩ = (sigma G).toWCC ⟨i, u⟩ := rfl

/-- Canonical equivalence between `(disjointCopies ι D).WCC` and `ι × D.WCC`. -/
def disjointCopiesWCCEquiv (ι : Type*) (D : Digraph U) : (disjointCopies ι D).WCC ≃ ι × D.WCC :=
  ((disjointCopiesIsoSigma ι D).toWCCEquiv.trans
    (sigmaWCCEquiv fun _ : ι ↦ D)).trans (Equiv.sigmaEquivProd ι D.WCC)

@[simp] theorem disjointCopiesWCCEquiv_toWCC (ι : Type*) (D : Digraph U) (i : ι) (u : U) :
    disjointCopiesWCCEquiv ι D ((disjointCopies ι D).toWCC (i, u)) = (i, D.toWCC u) := rfl

@[simp] theorem disjointCopiesWCCEquiv_symm_apply (ι : Type*) (D : Digraph U) (i : ι) (u : U) :
    (disjointCopiesWCCEquiv ι D).symm (i, D.toWCC u) = (disjointCopies ι D).toWCC (i, u) := rfl

end Sigma

/-! ### Additional Binary Tensor Product Laws -/

section TensorProd
variable {U W : Type*}

/-- Left unit isomorphism `((⊤ : Digraph U).tensorProd G).Iso G` for `[Unique U]`. -/
def tensorProdTopUniqueLeftIso (U : Type*) [Unique U] (G : Digraph W) :
    ((⊤ : Digraph U).tensorProd G).Iso G where
  toEquiv := Equiv.uniqueProd W U; map_rel_iff' := by intro ⟨_, _⟩ ⟨_, _⟩; simp

@[simp] theorem tensorProdTopUniqueLeftIso_apply (U : Type*) [Unique U] (G : Digraph W)
    (p : U × W) : tensorProdTopUniqueLeftIso U G p = p.2 := rfl

@[simp] theorem tensorProdTopUniqueLeftIso_symm_apply (U : Type*) [Unique U] (G : Digraph W)
    (w : W) : (tensorProdTopUniqueLeftIso U G).symm w = (default, w) := rfl

/-- Right unit isomorphism `(G.tensorProd (⊤ : Digraph W)).Iso G` for `[Unique W]`. -/
def tensorProdTopUniqueRightIso (W : Type*) [Unique W] (G : Digraph U) :
    (G.tensorProd (⊤ : Digraph W)).Iso G where
  toEquiv := Equiv.prodUnique U W; map_rel_iff' := by intro ⟨_, _⟩ ⟨_, _⟩; simp

@[simp] theorem tensorProdTopUniqueRightIso_apply (W : Type*) [Unique W] (G : Digraph U)
    (p : U × W) : tensorProdTopUniqueRightIso W G p = p.1 := rfl

@[simp] theorem tensorProdTopUniqueRightIso_symm_apply (W : Type*) [Unique W] (G : Digraph U)
    (u : U) : (tensorProdTopUniqueRightIso W G).symm u = (u, default) := rfl

/-- The tensor product of a `d₁`-regular digraph and a `d₂`-regular digraph is `(d₁ * d₂)`-regular.
-/
theorem IsRegularOfDegree.tensorProd [Fintype U] [Fintype W] {G₁ : Digraph U} {G₂ : Digraph W}
    {d₁ d₂ : ℕ} (h₁ : G₁.IsRegularOfDegree d₁) (h₂ : G₂.IsRegularOfDegree d₂) :
    (G₁.tensorProd G₂).IsRegularOfDegree (d₁ * d₂) :=
  fun p ↦ ⟨by rw [outDegree_tensorProd, h₁.outDegree_eq, h₂.outDegree_eq],
    by rw [inDegree_tensorProd, h₁.inDegree_eq, h₂.inDegree_eq]⟩

/-- **Kronecker adjacency matrix identity**: the `(0, 1)`-adjacency matrix of `G₁.tensorProd G₂`
over any `MulZeroOneClass R` (in particular any `Semiring R`) is the Kronecker product of
`G₁.adjMatrix R` and `G₂.adjMatrix R`. -/
theorem adjMatrix_tensorProd (G₁ : Digraph U) (G₂ : Digraph W) (R : Type*) [MulZeroOneClass R] :
    (G₁.tensorProd G₂).adjMatrix R =
      Matrix.kroneckerMap (· * ·) (G₁.adjMatrix R) (G₂.adjMatrix R) := by
  classical
  ext ⟨u₁, w₁⟩ ⟨u₂, w₂⟩; simp only [adjMatrix_apply, Matrix.kroneckerMap_apply, tensorProd_adj]
  by_cases h₁ : G₁.Adj u₁ u₂ <;> by_cases h₂ : G₂.Adj w₁ w₂ <;> simp [h₁, h₂]

end TensorProd

/-! ### Walk Projection, Distributivity over Disjoint Unions, and WCC Lower Bound -/

section DistributivityAndWCC
variable {ι κ U W U₁ U₂ W₁ W₂ : Type*}

/-- Directed reachability in `G₁.tensorProd G₂` projects to directed reachability in both factors.
-/
theorem reflTransGen_tensorProd_imp {G₁ : Digraph U} {G₂ : Digraph W} {p q : U × W}
    (h : ReflTransGen (G₁.tensorProd G₂).Adj p q) :
    ReflTransGen G₁.Adj p.1 q.1 ∧ ReflTransGen G₂.Adj p.2 q.2 := by
  induction h with
  | refl => exact ⟨.refl, .refl⟩
  | tail _ hxy ih => exact ⟨ih.1.tail hxy.1, ih.2.tail hxy.2⟩

/-- Positive-length reachability (`TransGen`) in `G₁.tensorProd G₂` projects to both factors. -/
theorem transGen_tensorProd_imp {G₁ : Digraph U} {G₂ : Digraph W} {p q : U × W}
    (h : TransGen (G₁.tensorProd G₂).Adj p q) :
    TransGen G₁.Adj p.1 q.1 ∧ TransGen G₂.Adj p.2 q.2 := by
  induction h with
  | single hxy => exact ⟨.single hxy.1, .single hxy.2⟩
  | tail _ hxy ih => exact ⟨ih.1.tail hxy.1, ih.2.tail hxy.2⟩

private lemma tensorProd_toWCC_walk {G₁ : Digraph U} {G₂ : Digraph W} {p q : U × W}
    (w : (G₁.tensorProd G₂).toSimpleGraphInclusive.Walk p q) :
    G₁.toWCC p.1 = G₁.toWCC q.1 ∧ G₂.toWCC p.2 = G₂.toWCC q.2 := by
  induction w with
  | nil => exact ⟨rfl, rfl⟩
  | @cons a b c hab _ ih =>
    rcases hab.2 with hab' | hba'
    · exact ⟨(toWCC_eq_of_adj hab'.1).trans ih.1, (toWCC_eq_of_adj hab'.2).trans ih.2⟩
    · exact ⟨(toWCC_eq_of_adj hba'.1).symm.trans ih.1,
        (toWCC_eq_of_adj hba'.2).symm.trans ih.2⟩

/-- Vertices in the same weakly connected component of `G₁.tensorProd G₂` project to the same
weakly connected components of `G₁` and `G₂`. -/
theorem toWCC_eq_of_toWCC_tensorProd_eq {G₁ : Digraph U} {G₂ : Digraph W} {p q : U × W}
    (h : (G₁.tensorProd G₂).toWCC p = (G₁.tensorProd G₂).toWCC q) :
    G₁.toWCC p.1 = G₁.toWCC q.1 ∧ G₂.toWCC p.2 = G₂.toWCC q.2 := by
  obtain ⟨w⟩ := toWCC_eq_iff_reachable.mp h; exact tensorProd_toWCC_walk w

/-- Right distributivity of `Digraph.tensorProd` over `Digraph.sum`. -/
def sumTensorProdIso (G₁ : Digraph U₁) (G₂ : Digraph U₂) (H : Digraph W) :
    ((G₁.sum G₂).tensorProd H).Iso ((G₁.tensorProd H).sum (G₂.tensorProd H)) where
  toEquiv := Equiv.sumProdDistrib U₁ U₂ W
  map_rel_iff' := by rintro ⟨u₁ | u₂, w⟩ ⟨v₁ | v₂, w'⟩ <;> simp

@[simp] theorem sumTensorProdIso_apply (G₁ : Digraph U₁) (G₂ : Digraph U₂) (H : Digraph W)
    (p : (U₁ ⊕ U₂) × W) : sumTensorProdIso G₁ G₂ H p = Equiv.sumProdDistrib U₁ U₂ W p := rfl

@[simp] theorem sumTensorProdIso_symm_apply (G₁ : Digraph U₁) (G₂ : Digraph U₂) (H : Digraph W)
    (q : (U₁ × W) ⊕ (U₂ × W)) :
    (sumTensorProdIso G₁ G₂ H).symm q = (Equiv.sumProdDistrib U₁ U₂ W).symm q := rfl

/-- Left distributivity of `Digraph.tensorProd` over `Digraph.sum`. -/
def tensorProdSumIso (G : Digraph U) (H₁ : Digraph W₁) (H₂ : Digraph W₂) :
    (G.tensorProd (H₁.sum H₂)).Iso ((G.tensorProd H₁).sum (G.tensorProd H₂)) where
  toEquiv := Equiv.prodSumDistrib U W₁ W₂
  map_rel_iff' := by rintro ⟨u, w₁ | w₂⟩ ⟨u', w₁' | w₂'⟩ <;> simp

@[simp] theorem tensorProdSumIso_apply (G : Digraph U) (H₁ : Digraph W₁) (H₂ : Digraph W₂)
    (p : U × (W₁ ⊕ W₂)) : tensorProdSumIso G H₁ H₂ p = Equiv.prodSumDistrib U W₁ W₂ p := rfl

@[simp] theorem tensorProdSumIso_symm_apply (G : Digraph U) (H₁ : Digraph W₁) (H₂ : Digraph W₂)
    (q : (U × W₁) ⊕ (U × W₂)) :
    (tensorProdSumIso G H₁ H₂).symm q = (Equiv.prodSumDistrib U W₁ W₂).symm q := rfl

/-- Right distributivity of `Digraph.tensorProd` over `Digraph.disjointCopies`. -/
def disjointCopiesTensorProdIso (ι : Type*) (G : Digraph U) (H : Digraph W) :
    ((disjointCopies ι G).tensorProd H).Iso (disjointCopies ι (G.tensorProd H)) where
  toEquiv := Equiv.prodAssoc ι U W
  map_rel_iff' := by intro ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩; exact and_assoc.symm

@[simp] theorem disjointCopiesTensorProdIso_apply (ι : Type*) (G : Digraph U) (H : Digraph W)
    (p : (ι × U) × W) : disjointCopiesTensorProdIso ι G H p = (p.1.1, (p.1.2, p.2)) := rfl

@[simp] theorem disjointCopiesTensorProdIso_symm_apply (ι : Type*) (G : Digraph U) (H : Digraph W)
    (q : ι × (U × W)) : (disjointCopiesTensorProdIso ι G H).symm q = ((q.1, q.2.1), q.2.2) := rfl

/-- Left distributivity of `Digraph.tensorProd` over `Digraph.disjointCopies`. -/
def tensorProdDisjointCopiesIso (G : Digraph U) (ι : Type*) (H : Digraph W) :
    (G.tensorProd (disjointCopies ι H)).Iso (disjointCopies ι (G.tensorProd H)) where
  toEquiv :=
    { toFun := fun p ↦ (p.2.1, (p.1, p.2.2)), invFun := fun q ↦ (q.2.1, (q.1, q.2.2))
      left_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl, right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
  map_rel_iff' := by intro ⟨_, ⟨_, _⟩⟩ ⟨_, ⟨_, _⟩⟩; simp [and_left_comm]

@[simp] theorem tensorProdDisjointCopiesIso_apply (G : Digraph U) (ι : Type*) (H : Digraph W)
    (p : U × (ι × W)) : tensorProdDisjointCopiesIso G ι H p = (p.2.1, (p.1, p.2.2)) := rfl

@[simp] theorem tensorProdDisjointCopiesIso_symm_apply (G : Digraph U) (ι : Type*) (H : Digraph W)
    (q : ι × (U × W)) : (tensorProdDisjointCopiesIso G ι H).symm q = (q.2.1, (q.1, q.2.2)) := rfl

/-- Right distributivity of `Digraph.tensorProd` over `Digraph.sigma`. -/
def sigmaTensorProdIso {V : ι → Type*} (G : ∀ i, Digraph (V i)) (H : Digraph W) :
    ((sigma G).tensorProd H).Iso (sigma fun i ↦ (G i).tensorProd H) where
  toEquiv :=
    { toFun := fun p ↦ ⟨p.1.1, (p.1.2, p.2)⟩, invFun := fun q ↦ (⟨q.1, q.2.1⟩, q.2.2)
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl, right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
  map_rel_iff' := by
    rintro ⟨⟨i, u⟩, w₁⟩ ⟨⟨j, v⟩, w₂⟩
    change (sigma fun i ↦ (G i).tensorProd H).Adj ⟨i, (u, w₁)⟩ ⟨j, (v, w₂)⟩ ↔
      ((sigma G).tensorProd H).Adj (⟨i, u⟩, w₁) (⟨j, v⟩, w₂)
    by_cases hij : i = j
    · subst hij; simp
    · exact iff_of_false (not_sigma_adj_of_ne _ hij _ _)
        (fun h ↦ not_sigma_adj_of_ne G hij u v h.1)

@[simp] theorem sigmaTensorProdIso_apply {V : ι → Type*} (G : ∀ i, Digraph (V i))
    (H : Digraph W) (p : (Σ i, V i) × W) :
    sigmaTensorProdIso G H p = ⟨p.1.1, (p.1.2, p.2)⟩ := rfl

@[simp] theorem sigmaTensorProdIso_symm_apply {V : ι → Type*} (G : ∀ i, Digraph (V i))
    (H : Digraph W) (q : Σ i, V i × W) :
    (sigmaTensorProdIso G H).symm q = (⟨q.1, q.2.1⟩, q.2.2) := rfl

/-- Left distributivity of `Digraph.tensorProd` over `Digraph.sigma`. -/
def tensorProdSigmaIso (G : Digraph U) {V : ι → Type*} (H : ∀ i, Digraph (V i)) :
    (G.tensorProd (sigma H)).Iso (sigma fun i ↦ G.tensorProd (H i)) where
  toEquiv :=
    { toFun := fun p ↦ ⟨p.2.1, (p.1, p.2.2)⟩, invFun := fun q ↦ (q.2.1, ⟨q.1, q.2.2⟩)
      left_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl, right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
  map_rel_iff' := by
    rintro ⟨u₁, ⟨i, v₁⟩⟩ ⟨u₂, ⟨j, v₂⟩⟩
    change (sigma fun i ↦ G.tensorProd (H i)).Adj ⟨i, (u₁, v₁)⟩ ⟨j, (u₂, v₂)⟩ ↔
      (G.tensorProd (sigma H)).Adj (u₁, ⟨i, v₁⟩) (u₂, ⟨j, v₂⟩)
    by_cases hij : i = j
    · subst hij; simp
    · exact iff_of_false (not_sigma_adj_of_ne _ hij _ _)
        (fun h ↦ not_sigma_adj_of_ne H hij v₁ v₂ h.2)

@[simp] theorem tensorProdSigmaIso_apply (G : Digraph U) {V : ι → Type*}
    (H : ∀ i, Digraph (V i)) (p : U × (Σ i, V i)) :
    tensorProdSigmaIso G H p = ⟨p.2.1, (p.1, p.2.2)⟩ := rfl

@[simp] theorem tensorProdSigmaIso_symm_apply (G : Digraph U) {V : ι → Type*}
    (H : ∀ i, Digraph (V i)) (q : Σ i, U × V i) :
    (tensorProdSigmaIso G H).symm q = (q.2.1, ⟨q.1, q.2.2⟩) := rfl

/-- Double distributivity of `Digraph.tensorProd` over two sigma-indexed disjoint unions. -/
def sigmaTensorProdSigmaIso {V : ι → Type*} {V' : κ → Type*} (G : ∀ i, Digraph (V i))
    (H : ∀ k, Digraph (V' k)) :
    ((sigma G).tensorProd (sigma H)).Iso
      (sigma fun p : ι × κ ↦ (G p.1).tensorProd (H p.2)) where
  toEquiv :=
    { toFun := fun p ↦ ⟨(p.1.1, p.2.1), (p.1.2, p.2.2)⟩
      invFun := fun q ↦ (⟨q.1.1, q.2.1⟩, ⟨q.1.2, q.2.2⟩)
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl, right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }
  map_rel_iff' := by
    rintro ⟨⟨i, u⟩, ⟨k, w⟩⟩ ⟨⟨i', u'⟩, ⟨k', w'⟩⟩
    change (sigma fun p : ι × κ ↦ (G p.1).tensorProd (H p.2)).Adj ⟨(i, k), (u, w)⟩
      ⟨(i', k'), (u', w')⟩ ↔ ((sigma G).tensorProd (sigma H)).Adj (⟨i, u⟩, ⟨k, w⟩)
      (⟨i', u'⟩, ⟨k', w'⟩)
    by_cases hi : i = i'
    · subst hi; by_cases hk : k = k'
      · subst hk; simp
      · exact iff_of_false (not_sigma_adj_of_ne _ (fun h ↦ hk (congrArg Prod.snd h)) _ _)
          (fun h ↦ not_sigma_adj_of_ne H hk w w' h.2)
    · exact iff_of_false (not_sigma_adj_of_ne _ (fun h ↦ hi (congrArg Prod.fst h)) _ _)
        (fun h ↦ not_sigma_adj_of_ne G hi u u' h.1)

@[simp] theorem sigmaTensorProdSigmaIso_apply {V : ι → Type*} {V' : κ → Type*}
    (G : ∀ i, Digraph (V i)) (H : ∀ k, Digraph (V' k)) (p : (Σ i, V i) × (Σ k, V' k)) :
    sigmaTensorProdSigmaIso G H p = ⟨(p.1.1, p.2.1), (p.1.2, p.2.2)⟩ := rfl

@[simp] theorem sigmaTensorProdSigmaIso_symm_apply {V : ι → Type*} {V' : κ → Type*}
    (G : ∀ i, Digraph (V i)) (H : ∀ k, Digraph (V' k)) (q : Σ p : ι × κ, V p.1 × V' p.2) :
    (sigmaTensorProdSigmaIso G H).symm q = (⟨q.1.1, q.2.1⟩, ⟨q.1.2, q.2.2⟩) := rfl

/-- Canonical decomposition of `G₁.tensorProd G₂` as the sigma disjoint union over pairs of weakly
connected components `(C₁, C₂) : G₁.WCC × G₂.WCC` of `(G₁.induce C₁.carrier).tensorProd
(G₂.induce C₂.carrier)`. -/
noncomputable def tensorProdWCCSigmaIso (G₁ : Digraph U) (G₂ : Digraph W) :
    (G₁.tensorProd G₂).Iso
      (sigma fun p : G₁.WCC × G₂.WCC ↦
        (G₁.induce p.1.carrier).tensorProd (G₂.induce p.2.carrier)) :=
  ((wccSigmaIso G₁).tensorProdMap (wccSigmaIso G₂)).trans
    (sigmaTensorProdSigmaIso (fun C₁ : G₁.WCC ↦ G₁.induce C₁.carrier)
      (fun C₂ : G₂.WCC ↦ G₂.induce C₂.carrier))

@[simp] theorem tensorProdWCCSigmaIso_apply (G₁ : Digraph U) (G₂ : Digraph W) (p : U × W) :
    tensorProdWCCSigmaIso G₁ G₂ p =
      ⟨(G₁.toWCC p.1, G₂.toWCC p.2), (⟨p.1, rfl⟩, ⟨p.2, rfl⟩)⟩ := rfl

@[simp] theorem tensorProdWCCSigmaIso_symm_apply (G₁ : Digraph U) (G₂ : Digraph W)
    (q : Σ p : G₁.WCC × G₂.WCC, p.1.carrier × p.2.carrier) :
    (tensorProdWCCSigmaIso G₁ G₂).symm q = (q.2.1.1, q.2.2.1) := rfl

/-- Canonical projection `(G₁.tensorProd G₂).WCC → G₁.WCC × G₂.WCC` sending the weak component of
`(u, w)` to `(G₁.toWCC u, G₂.toWCC w)`. -/
def tensorProdWCCProj (G₁ : Digraph U) (G₂ : Digraph W) (C : (G₁.tensorProd G₂).WCC) :
    G₁.WCC × G₂.WCC :=
  C.lift (fun p ↦ (G₁.toWCC p.1, G₂.toWCC p.2)) fun _ _ hpq _ ↦
    let h := toWCC_eq_of_toWCC_tensorProd_eq (SimpleGraph.ConnectedComponent.sound hpq.reachable)
    Prod.ext h.1 h.2

/-- Definitional characterization of `Digraph.tensorProdWCCProj` on quotient representatives. -/
lemma tensorProdWCCProj_def (G₁ : Digraph U) (G₂ : Digraph W) (p : U × W) :
    tensorProdWCCProj G₁ G₂ ((G₁.tensorProd G₂).toWCC p) = (G₁.toWCC p.1, G₂.toWCC p.2) := rfl

@[simp, grind =] theorem tensorProdWCCProj_toWCC (G₁ : Digraph U) (G₂ : Digraph W) (p : U × W) :
    tensorProdWCCProj G₁ G₂ ((G₁.tensorProd G₂).toWCC p) = (G₁.toWCC p.1, G₂.toWCC p.2) := rfl

/-- The weak-component projection `(G₁.tensorProd G₂).WCC → G₁.WCC × G₂.WCC` is surjective. -/
theorem tensorProdWCCProj_surjective (G₁ : Digraph U) (G₂ : Digraph W) :
    Surjective (tensorProdWCCProj G₁ G₂) := by
  rintro ⟨C₁, C₂⟩; obtain ⟨u, rfl⟩ := G₁.toWCC_surjective C₁
  obtain ⟨w, rfl⟩ := G₂.toWCC_surjective C₂; exact ⟨(G₁.tensorProd G₂).toWCC (u, w), rfl⟩

/-- **Weakly connected component product lower bound (`Nat.card` form)**: whenever
`(G₁.tensorProd G₂).WCC` is finite, `Nat.card G₁.WCC * Nat.card G₂.WCC ≤
Nat.card (G₁.tensorProd G₂).WCC`. -/
theorem card_wcc_mul_le_card_wcc_tensorProd (G₁ : Digraph U) (G₂ : Digraph W)
    [Finite (G₁.tensorProd G₂).WCC] :
    Nat.card G₁.WCC * Nat.card G₂.WCC ≤ Nat.card (G₁.tensorProd G₂).WCC :=
  (Nat.card_prod G₁.WCC G₂.WCC).symm.trans_le
    (Nat.card_le_card_of_surjective (tensorProdWCCProj G₁ G₂)
      (tensorProdWCCProj_surjective G₁ G₂))

/-- **Weakly connected component product lower bound (`Fintype.card` form)**:
`Fintype.card G₁.WCC * Fintype.card G₂.WCC ≤ Fintype.card (G₁.tensorProd G₂).WCC`. -/
theorem card_wcc_mul_le_card_wcc_tensorProd_fintype (G₁ : Digraph U) (G₂ : Digraph W)
    [Fintype G₁.WCC] [Fintype G₂.WCC] [Fintype (G₁.tensorProd G₂).WCC] :
    Fintype.card G₁.WCC * Fintype.card G₂.WCC ≤ Fintype.card (G₁.tensorProd G₂).WCC :=
  (Fintype.card_prod G₁.WCC G₂.WCC).symm.trans_le
    (Fintype.card_le_of_surjective (tensorProdWCCProj G₁ G₂) (tensorProdWCCProj_surjective G₁ G₂))

end DistributivityAndWCC

/-! ### Indexed Pi Tensor Product -/

section PiTensor
variable {ι κ : Type*} {V : ι → Type*}

/-- Indexed Pi tensor (direct) product `piTensor G` of a family `G : ∀ i, Digraph (V i)` on vertex
type `∀ i, V i`, with `Adj x y := ∀ i, (G i).Adj (x i) (y i)`. -/
def piTensor (G : ∀ i, Digraph (V i)) : Digraph (∀ i, V i) where
  Adj x y := ∀ i, (G i).Adj (x i) (y i)

/-- Definitional unfolding of `Digraph.piTensor`. -/
lemma piTensor_def (G : ∀ i, Digraph (V i)) :
    piTensor G = ⟨fun x y ↦ ∀ i, (G i).Adj (x i) (y i)⟩ := rfl

@[simp, grind =] theorem piTensor_adj (G : ∀ i, Digraph (V i)) (x y : ∀ i, V i) :
    (piTensor G).Adj x y ↔ ∀ i, (G i).Adj (x i) (y i) := .rfl

/-- Decidable adjacency instance for `Digraph.piTensor` over a finite index type. -/
instance instDecidableRelPiTensorAdj [Fintype ι] (G : ∀ i, Digraph (V i))
    [∀ i, DecidableRel (G i).Adj] : DecidableRel (piTensor G).Adj :=
  fun x y ↦ inferInstanceAs (Decidable (∀ i, (G i).Adj (x i) (y i)))

/-- Arc reversal distributes coordinatewise over `Digraph.piTensor`. -/
@[simp] theorem reverse_piTensor (G : ∀ i, Digraph (V i)) :
    (piTensor G).reverse = piTensor fun i ↦ (G i).reverse := rfl

/-- Congruence isomorphism between indexed Pi tensor products along `e : ι ≃ κ` and fiberwise
digraph isomorphisms `φ : ∀ i, (G i).Iso (H (e i))`. -/
def piTensorCongrIso {W : κ → Type*} {G : ∀ i, Digraph (V i)} {H : ∀ k, Digraph (W k)}
    (e : ι ≃ κ) (φ : ∀ i, (G i).Iso (H (e i))) : (piTensor G).Iso (piTensor H) where
  toEquiv := Equiv.piCongr e fun i ↦ (φ i).toEquiv
  map_rel_iff' := by
    intro x y; refine ⟨fun h i ↦ ?_, fun h k ↦ ?_⟩
    · have hk := h (e i)
      change (H (e i)).Adj (Equiv.piCongr e (fun j ↦ (φ j).toEquiv) x (e i))
        (Equiv.piCongr e (fun j ↦ (φ j).toEquiv) y (e i)) at hk
      rw [Equiv.piCongr_apply_apply, Equiv.piCongr_apply_apply] at hk
      exact (φ i).map_rel_iff.mp hk
    · obtain ⟨i, rfl⟩ := e.surjective k
      change (H (e i)).Adj (Equiv.piCongr e (fun j ↦ (φ j).toEquiv) x (e i))
        (Equiv.piCongr e (fun j ↦ (φ j).toEquiv) y (e i))
      rw [Equiv.piCongr_apply_apply, Equiv.piCongr_apply_apply]
      exact (φ i).map_rel_iff.mpr (h i)

@[simp] theorem piTensorCongrIso_apply_apply {W : κ → Type*} {G : ∀ i, Digraph (V i)}
    {H : ∀ k, Digraph (W k)} (e : ι ≃ κ) (φ : ∀ i, (G i).Iso (H (e i))) (x : ∀ i, V i) (i : ι) :
    piTensorCongrIso e φ x (e i) = φ i (x i) :=
  Equiv.piCongr_apply_apply e (fun j ↦ (φ j).toEquiv) x i

@[simp] theorem piTensorCongrIso_symm_apply {W : κ → Type*} {G : ∀ i, Digraph (V i)}
    {H : ∀ k, Digraph (W k)} (e : ι ≃ κ) (φ : ∀ i, (G i).Iso (H (e i))) (y : ∀ k, W k) :
    (piTensorCongrIso e φ).symm y = fun i ↦ (φ i).symm (y (e i)) := rfl

/-- Splitting isomorphism for an `Option ι`-indexed Pi tensor product into `G none` tensored with
the remaining `ι`-indexed Pi tensor product. -/
def piTensorOptionIso {W : Option ι → Type*} (G : ∀ o, Digraph (W o)) :
    (piTensor G).Iso ((G none).tensorProd (piTensor fun i : ι ↦ G (some i))) where
  toEquiv := Equiv.piOptionEquivProd
  map_rel_iff' := by
    intro _ _
    exact ⟨fun ⟨hn, hs⟩ o ↦ Option.casesOn o hn hs, fun h ↦ ⟨h none, fun i ↦ h (some i)⟩⟩

@[simp] theorem piTensorOptionIso_apply {W : Option ι → Type*} (G : ∀ o, Digraph (W o))
    (x : ∀ o, W o) : piTensorOptionIso G x = (x none, fun i ↦ x (some i)) := rfl

@[simp] theorem piTensorOptionIso_symm_apply_none {W : Option ι → Type*} (G : ∀ o, Digraph (W o))
    (p : W none × (∀ i, W (some i))) : (piTensorOptionIso G).symm p none = p.1 := rfl

@[simp] theorem piTensorOptionIso_symm_apply_some {W : Option ι → Type*} (G : ∀ o, Digraph (W o))
    (p : W none × (∀ i, W (some i))) (i : ι) :
    (piTensorOptionIso G).symm p (some i) = p.2 i := rfl

/-- Empty-index unit isomorphism: over `[IsEmpty ι]`, `piTensor G` is isomorphic to
`(⊤ : Digraph Unit)`. -/
def piTensorEmptyIsoTop [IsEmpty ι] (G : ∀ i, Digraph (V i)) :
    (piTensor G).Iso (⊤ : Digraph Unit) where
  toEquiv :=
    { toFun := fun _ ↦ (), invFun := fun _ i ↦ isEmptyElim i
      left_inv := fun _ ↦ funext fun i ↦ isEmptyElim i, right_inv := fun () ↦ rfl }
  map_rel_iff' := by intro _ _; simp

@[simp] theorem piTensorEmptyIsoTop_symm_apply [IsEmpty ι] (G : ∀ i, Digraph (V i)) (u : Unit) :
    (piTensorEmptyIsoTop G).symm u = fun i ↦ isEmptyElim i := rfl

/-- Outdegree in `piTensor G` equals the product of coordinate outdegrees. -/
@[simp] theorem outDegree_piTensor [DecidableEq ι] [Fintype ι] [∀ i, Fintype (V i)]
    (G : ∀ i, Digraph (V i)) (x : ∀ i, V i) :
    (piTensor G).outDegree x = ∏ i, (G i).outDegree (x i) := by
  let S : ∀ i, Finset (V i) := fun i ↦ (Set.toFinite ((G i).outNeighborSet (x i))).toFinset
  have hset : (piTensor G).outNeighborSet x = (Fintype.piFinset S : Set (∀ i, V i)) := by
    ext y; simp [S]
  have hcard : ∀ i, #(S i) = (G i).outDegree (x i) := fun i ↦ by
    rw [outDegree_def, ← Set.ncard_coe_finset]; congr 1; ext; simp [S]
  rw [outDegree_def, hset, Set.ncard_coe_finset, Fintype.card_piFinset]
  exact Finset.prod_congr rfl fun i _ ↦ hcard i

/-- Indegree in `piTensor G` equals the product of coordinate indegrees. -/
@[simp] theorem inDegree_piTensor [DecidableEq ι] [Fintype ι] [∀ i, Fintype (V i)]
    (G : ∀ i, Digraph (V i)) (x : ∀ i, V i) :
    (piTensor G).inDegree x = ∏ i, (G i).inDegree (x i) := by
  have h := outDegree_piTensor (fun i ↦ (G i).reverse) x
  rwa [← reverse_piTensor, outDegree_reverse] at h

/-- Total arc count of `piTensor G` equals `∏ i, (G i).arcCount`. -/
@[simp] theorem arcCount_piTensor [DecidableEq ι] [Fintype ι] [∀ i, Fintype (V i)]
    (G : ∀ i, Digraph (V i)) : (piTensor G).arcCount = ∏ i, (G i).arcCount := by
  simp_rw [← sum_outDegree_eq_arcCount, outDegree_piTensor, Fintype.prod_sum]

end PiTensor

/-! ### Tensor Product of Directed Cycles and Sharpness Witnesses -/

section DirectedCycles
private def cycleTensorInvMap {α β : ℕ} (hα : 0 < α) (hβ : 0 < β)
    (p : Fin (Nat.gcd α β) × Fin (Nat.lcm α β)) : Fin α × Fin β :=
  (⟨p.2.val % α, Nat.mod_lt _ hα⟩, ⟨(p.1.val + p.2.val) % β, Nat.mod_lt _ hβ⟩)

private lemma modEq_lcm {α β a b : ℕ} (hα : a ≡ b [MOD α]) (hβ : a ≡ b [MOD β]) :
    a ≡ b [MOD Nat.lcm α β] := by
  rcases le_total a b with hab | hba
  · exact (Nat.modEq_iff_dvd' hab).mpr
      (Nat.lcm_dvd ((Nat.modEq_iff_dvd' hab).mp hα) ((Nat.modEq_iff_dvd' hab).mp hβ))
  · exact ((Nat.modEq_iff_dvd' hba).mpr
      (Nat.lcm_dvd ((Nat.modEq_iff_dvd' hba).mp hα.symm)
        ((Nat.modEq_iff_dvd' hba).mp hβ.symm))).symm

private lemma cycleTensorInvMap_injective {α β : ℕ} (hα : 0 < α) (hβ : 0 < β) :
    Injective (cycleTensorInvMap hα hβ) := by
  rintro ⟨r₁, t₁⟩ ⟨r₂, t₂⟩ h
  have htα : t₁.val ≡ t₂.val [MOD α] := Fin.mk.inj (congrArg Prod.fst h)
  have hrtβ : r₁.val + t₁.val ≡ r₂.val + t₂.val [MOD β] := Fin.mk.inj (congrArg Prod.snd h)
  have htg : t₁.val ≡ t₂.val [MOD Nat.gcd α β] := htα.of_dvd (Nat.gcd_dvd_left α β)
  have hrtg : r₁.val + t₁.val ≡ r₂.val + t₂.val [MOD Nat.gcd α β] :=
    hrtβ.of_dvd (Nat.gcd_dvd_right α β)
  have hrg : r₁.val ≡ r₂.val [MOD Nat.gcd α β] :=
    Nat.ModEq.add_right_cancel' t₁.val (hrtg.trans (htg.symm.add_left r₂.val))
  have hr_val : r₁.val = r₂.val := by
    have hmod : r₁.val % Nat.gcd α β = r₂.val % Nat.gcd α β := hrg
    rwa [Nat.mod_eq_of_lt r₁.isLt, Nat.mod_eq_of_lt r₂.isLt] at hmod
  obtain rfl : r₁ = r₂ := Fin.ext hr_val
  have htβ : t₁.val ≡ t₂.val [MOD β] := Nat.ModEq.add_left_cancel' r₁.val hrtβ
  have htL : t₁.val ≡ t₂.val [MOD Nat.lcm α β] := modEq_lcm htα htβ
  have ht_val : t₁.val = t₂.val := by
    have hmod : t₁.val % Nat.lcm α β = t₂.val % Nat.lcm α β := htL
    rwa [Nat.mod_eq_of_lt t₁.isLt, Nat.mod_eq_of_lt t₂.isLt] at hmod
  exact Prod.ext rfl (Fin.ext ht_val)

private lemma cycleTensorInvMap_bijective {α β : ℕ} (hα : 0 < α) (hβ : 0 < β) :
    Bijective (cycleTensorInvMap hα hβ) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨cycleTensorInvMap_injective hα hβ, ?_⟩
  simp only [Fintype.card_prod, Fintype.card_fin]; exact Nat.gcd_mul_lcm α β

private lemma cycleTensorInvMap_map_adj_iff {α β : ℕ} (hα : 0 < α) (hβ : 0 < β)
    (p q : Fin (Nat.gcd α β) × Fin (Nat.lcm α β)) :
    ((directedCycle α).tensorProd (directedCycle β)).Adj
      (cycleTensorInvMap hα hβ p) (cycleTensorInvMap hα hβ q) ↔
      (disjointCopies (Fin (Nat.gcd α β)) (directedCycle (Nat.lcm α β))).Adj p q := by
  rcases p with ⟨r₁, t₁⟩; rcases q with ⟨r₂, t₂⟩
  have hL : 0 < Nat.lcm α β := Nat.lcm_pos hα hβ
  have hstep : ∀ (r : Fin (Nat.gcd α β)) (t : Fin (Nat.lcm α β)),
      let t' : Fin (Nat.lcm α β) := ⟨(t.val + 1) % Nat.lcm α β, Nat.mod_lt _ hL⟩
      ((directedCycle α).tensorProd (directedCycle β)).Adj
        (cycleTensorInvMap hα hβ (r, t)) (cycleTensorInvMap hα hβ (r, t')) := by
    intro r t t'; simp only [tensorProd_adj, directedCycle_adj, cycleTensorInvMap, t']
    refine ⟨by rw [Nat.mod_add_mod, Nat.mod_mod_of_dvd _ (Nat.dvd_lcm_left α β)], ?_⟩
    have hmod : (t.val + 1) % Nat.lcm α β ≡ t.val + 1 [MOD β] :=
      (Nat.mod_modEq (t.val + 1) (Nat.lcm α β)).of_dvd (Nat.dvd_lcm_right α β)
    have hadd_eq : (r.val + (t.val + 1) % Nat.lcm α β) % β = (r.val + (t.val + 1)) % β :=
      hmod.add_left r.val
    rw [Nat.mod_add_mod, Nat.add_assoc, hadd_eq]
  constructor
  · intro hadj
    let t' : Fin (Nat.lcm α β) := ⟨(t₁.val + 1) % Nat.lcm α β, Nat.mod_lt _ hL⟩
    have hadj' := hstep r₁ t₁; simp only [tensorProd_adj, directedCycle_adj] at hadj hadj'
    have heq : cycleTensorInvMap hα hβ (r₁, t') = cycleTensorInvMap hα hβ (r₂, t₂) :=
      Prod.ext (Fin.ext (hadj'.1.symm.trans hadj.1)) (Fin.ext (hadj'.2.symm.trans hadj.2))
    have hpq := cycleTensorInvMap_injective hα hβ heq
    have hr : r₁ = r₂ := congrArg Prod.fst hpq
    have ht : t' = t₂ := congrArg Prod.snd hpq
    exact (disjointCopies_adj _ _ _ _).mpr ⟨hr, (directedCycle_adj t₁ t₂).mpr (congrArg Fin.val ht)⟩
  · intro hadj; obtain ⟨rfl, ht⟩ := (disjointCopies_adj _ _ _ _).mp hadj
    have hq : t₂ = ⟨(t₁.val + 1) % Nat.lcm α β, Nat.mod_lt _ hL⟩ :=
      Fin.ext ((directedCycle_adj t₁ t₂).mp ht).symm
    rw [hq]; exact hstep r₁ t₁

/-- **McAndrew--Weichsel theorem for directed cycles**: for positive lengths `α, β > 0`, the tensor
product `(directedCycle α).tensorProd (directedCycle β)` is isomorphic to `gcd(α, β)` disjoint
copies of `directedCycle (lcm(α, β))`. -/
noncomputable def directedCycleTensorProdIso {α β : ℕ} (hα : 0 < α) (hβ : 0 < β) :
    ((directedCycle α).tensorProd (directedCycle β)).Iso
      (disjointCopies (Fin (Nat.gcd α β)) (directedCycle (Nat.lcm α β))) :=
  (RelIso.mk
    (Equiv.ofBijective
      (fun p : Fin (Nat.gcd α β) × Fin (Nat.lcm α β) ↦
        ((⟨p.2.val % α, Nat.mod_lt _ hα⟩, ⟨(p.1.val + p.2.val) % β, Nat.mod_lt _ hβ⟩) :
          Fin α × Fin β))
      (by exact cycleTensorInvMap_bijective hα hβ))
    (by intro p q; exact cycleTensorInvMap_map_adj_iff hα hβ p q)).symm

@[simp] theorem directedCycleTensorProdIso_symm_apply {α β : ℕ} (hα : 0 < α) (hβ : 0 < β)
    (p : Fin (Nat.gcd α β) × Fin (Nat.lcm α β)) :
    (directedCycleTensorProdIso hα hβ).symm p =
      (⟨p.2.val % α, Nat.mod_lt _ hα⟩, ⟨(p.1.val + p.2.val) % β, Nat.mod_lt _ hβ⟩) := rfl

/-- Every positive-length directed cycle `directedCycle n` (`0 < n`) has `1` weakly connected
component. -/
theorem card_wcc_directedCycle {n : ℕ} (hn : 0 < n) : Nat.card (directedCycle n).WCC = 1 := by
  have hall : ∀ (k : ℕ) (hk : k < n),
      (directedCycle n).toWCC ⟨0, hn⟩ = (directedCycle n).toWCC ⟨k, hk⟩ := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      have hadj : (directedCycle n).Adj ⟨k, by omega⟩ ⟨k + 1, hk⟩ := by
        simp [directedCycle_adj, Nat.mod_eq_of_lt hk]
      exact (ih (by omega)).trans (toWCC_eq_of_adj hadj)
  have _ : Unique (directedCycle n).WCC :=
    { default := (directedCycle n).toWCC ⟨0, hn⟩
      uniq := fun C ↦ by
        obtain ⟨u, rfl⟩ := (directedCycle n).toWCC_surjective C; exact (hall u.val u.isLt).symm }
  exact Nat.card_unique

/-- For `0 < α` and `0 < β`, `(directedCycle α).tensorProd (directedCycle β)` has `Nat.gcd α β`
weakly connected components. -/
theorem card_wcc_directedCycle_tensorProd {α β : ℕ} (hα : 0 < α) (hβ : 0 < β) :
    Nat.card ((directedCycle α).tensorProd (directedCycle β)).WCC = Nat.gcd α β := by
  have heqv := ((directedCycleTensorProdIso hα hβ).toWCCEquiv).trans
    (disjointCopiesWCCEquiv (Fin (Nat.gcd α β)) (directedCycle (Nat.lcm α β)))
  rw [Nat.card_congr heqv, Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_fin,
    card_wcc_directedCycle (Nat.lcm_pos hα hβ), mul_one]

/-- Explicit isomorphism `((directedCycle 2).tensorProd (directedCycle 2)).Iso (disjointCopies
(Fin 2) (directedCycle 2))`. -/
noncomputable def directedCycleTwoTensorProdIso :
    ((directedCycle 2).tensorProd (directedCycle 2)).Iso
      (disjointCopies (Fin 2) (directedCycle 2)) :=
  directedCycleTensorProdIso (by decide : 0 < 2) (by decide : 0 < 2)

/-- Non-vacuity and strictness witness on `Fin 2 × Fin 2`: `directedCycle 2` has `1` weakly
connected component, whereas `(directedCycle 2).tensorProd (directedCycle 2)` has `2 > 1 * 1`
weakly connected components, showing that `card_wcc_mul_le_card_wcc_tensorProd` can be strict. -/
theorem card_wcc_directedCycle_two_tensorProd :
    Nat.card (directedCycle 2).WCC = 1 ∧
      Nat.card ((directedCycle 2).tensorProd (directedCycle 2)).WCC = 2 ∧
      Nat.card (directedCycle 2).WCC * Nat.card (directedCycle 2).WCC <
        Nat.card ((directedCycle 2).tensorProd (directedCycle 2)).WCC := by
  have h1 : Nat.card (directedCycle 2).WCC = 1 := card_wcc_directedCycle (by decide)
  have h2 : Nat.card ((directedCycle 2).tensorProd (directedCycle 2)).WCC = 2 :=
    card_wcc_directedCycle_tensorProd (by decide) (by decide)
  refine ⟨h1, h2, ?_⟩; rw [h1, h2]; decide

/-- Attainment witness on `Fin 2 × Fin 3`: for coprime cycle lengths `2` and `3`,
`(directedCycle 2).tensorProd (directedCycle 3)` has `1 = 1 * 1` weakly connected component,
attaining equality in `card_wcc_mul_le_card_wcc_tensorProd`. -/
theorem card_wcc_directedCycle_two_three_tensorProd :
    Nat.card ((directedCycle 2).tensorProd (directedCycle 3)).WCC =
      Nat.card (directedCycle 2).WCC * Nat.card (directedCycle 3).WCC := by
  rw [card_wcc_directedCycle_tensorProd (by decide) (by decide),
    card_wcc_directedCycle (by decide), card_wcc_directedCycle (by decide)]
  rfl

end DirectedCycles
end Digraph
