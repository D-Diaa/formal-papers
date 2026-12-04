module

public import PaperLib.AlgebraicGeometry.Toric.QuiverToric
public import PaperLib.Combinatorics.Graph.CycleMatroid
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-!
# Lawrence Toric Varieties, Hypertoric Quiver Varieties, and Cographic Matroids

Doubled quivers $Q^\pm$, orientation independence, affine and semiprojective Lawrence toric
varieties $M(Q, 0)$ and $M(Q, \theta)$, circuit ideal $\mathrm{Circ}(\mathscr{B})$ and affine
hypertoric quiver variety $Y(Q, 0)$, Cartesian fiber-product square
$Y(Q, 0) \cong M(Q, 0) \times_{\mathbb{A}^E} \mathbb{A}^{b_1}$, vertex-partition contractions
$Q_{\underline{V}}$ and smallness/semismallness bounds, cographic matroid bridge $\mathscr{C}_Q$,
and the $A_1$ surface singularity witness over any commutative ring $R$.

## Main definitions

- `PaperLib.AlgebraicGeometry.doubleSrc`, `PaperLib.AlgebraicGeometry.doubleTgt`,
  `PaperLib.AlgebraicGeometry.reorientSrc`, `PaperLib.AlgebraicGeometry.reorientTgt`,
  `PaperLib.AlgebraicGeometry.lawrenceReorientEdgeEquiv`,
  `PaperLib.AlgebraicGeometry.lawrenceReorientAlgEquiv`: doubled quiver $Q^\pm$, edge
  reorientation, and orientation-independence algebra isomorphism.
- `PaperLib.AlgebraicGeometry.affineLawrenceRing`,
  `PaperLib.AlgebraicGeometry.affineLawrenceScheme`,
  `PaperLib.AlgebraicGeometry.lawrenceScheme`,
  `PaperLib.AlgebraicGeometry.lawrenceToAffine`: affine and semiprojective Lawrence toric
  varieties $M(Q, 0)$ and $M(Q, \theta)$.
- `PaperLib.AlgebraicGeometry.zwBaseAlgHom`, `PaperLib.AlgebraicGeometry.circuitGen`,
  `PaperLib.AlgebraicGeometry.circuitBaseIdeal`,
  `PaperLib.AlgebraicGeometry.circuitLawrenceIdeal`,
  `PaperLib.AlgebraicGeometry.hypertoricBaseRing`,
  `PaperLib.AlgebraicGeometry.hypertoricQuiverRing`,
  `PaperLib.AlgebraicGeometry.hypertoricProjectionAlgHom`,
  `PaperLib.AlgebraicGeometry.hypertoricLawrenceTensorAlgEquiv`,
  `PaperLib.AlgebraicGeometry.lawrenceProjection`,
  `PaperLib.AlgebraicGeometry.hypertoricBaseScheme`,
  `PaperLib.AlgebraicGeometry.hypertoricQuiverScheme`,
  `PaperLib.AlgebraicGeometry.hypertoricBaseImmersion`,
  `PaperLib.AlgebraicGeometry.hypertoricToLawrence`,
  `PaperLib.AlgebraicGeometry.hypertoricProjection`: invariant product map, circuit ideals,
  hypertoric rings, and schemes.
- `PaperLib.AlgebraicGeometry.ContractedEdge`, `PaperLib.AlgebraicGeometry.contractedSrc`,
  `PaperLib.AlgebraicGeometry.contractedTgt`, `PaperLib.AlgebraicGeometry.quiverFirstBetti`,
  `PaperLib.AlgebraicGeometry.lawrenceDim`, `PaperLib.AlgebraicGeometry.hypertoricDim`:
  vertex-partition contractions $Q_{\underline{V}}$ and Betti/dimension invariants.
- `PaperLib.AlgebraicGeometry.quiverToGraph`,
  `PaperLib.AlgebraicGeometry.quiverCographicMatroid`: underlying undirected multigraph and
  cographic bond matroid $\mathscr{C}_Q$.
- `PaperLib.AlgebraicGeometry.parallelTwoSrc`, `PaperLib.AlgebraicGeometry.parallelTwoTgt`,
  `PaperLib.AlgebraicGeometry.hypertoricParallelTwoToVeroneseAlgHom`,
  `PaperLib.AlgebraicGeometry.aOneToHypertoricParallelTwoAlgHom`: $2$-vertex $2$-parallel-edge
  quiver, Veronese map, and $A_1$ surface singularity homomorphism.

## Main results

- `PaperLib.AlgebraicGeometry.quiverBoundaryMap_double_inl`,
  `PaperLib.AlgebraicGeometry.quiverBoundaryMap_double_inr`,
  `PaperLib.AlgebraicGeometry.isConnectedQuiver_double_iff`: boundary map and connectedness of
  the doubled quiver $Q^\pm$.
- `PaperLib.AlgebraicGeometry.zwProd_mem_affineLawrenceRing`,
  `PaperLib.AlgebraicGeometry.zwBaseAlgHom_injective`,
  `PaperLib.AlgebraicGeometry.sum_circuitGen_eq_zero`,
  `PaperLib.AlgebraicGeometry.circuitBaseIdeal_eq_span_ne`: injectivity of $T_e \mapsto z_e w_e$
  and circuit generator redundancy.
- `PaperLib.AlgebraicGeometry.hypertoricToLawrence_comp_lawrenceProjection`,
  `PaperLib.AlgebraicGeometry.isClosedImmersion_hypertoricToLawrence`,
  `PaperLib.AlgebraicGeometry.isClosedImmersion_hypertoricBaseImmersion`,
  `PaperLib.AlgebraicGeometry.isPullback_hypertoric_lawrence_square`: closed immersions and
  Cartesian fiber-product square $Y(Q, 0) \cong M(Q, 0) \times_{\mathbb{A}^E_R} B(Q)$.
- `PaperLib.AlgebraicGeometry.isConnectedQuiver_contracted`,
  `PaperLib.AlgebraicGeometry.two_mul_firstBetti_lt_lawrenceDim`,
  `PaperLib.AlgebraicGeometry.two_mul_firstBetti_eq_hypertoricDim`: connectedness preservation
  and smallness/semismallness dimension bounds.
- `PaperLib.AlgebraicGeometry.quiverToGraph_connected_iff`,
  `PaperLib.AlgebraicGeometry.quiverCographicMatroid_indep_iff`,
  `PaperLib.AlgebraicGeometry.quiverCographicMatroid_indep_iff_isConnectedQuiver`,
  `PaperLib.AlgebraicGeometry.quiverCographicMatroid_rank_eq`,
  `PaperLib.AlgebraicGeometry.quiverCographicMatroid_rank_eq_finrank_quiverCycleLattice`,
  `PaperLib.AlgebraicGeometry.quiverCographicMatroid_rank_sub_one_lt`: cographic matroid
  independence, rank formula $\mathrm{rank}(\mathscr{C}_Q) = |E| + 1 - |V|$, and simplicial bound.
- `PaperLib.AlgebraicGeometry.quiverCographicMatroid_rank_parallelTwo`,
  `PaperLib.AlgebraicGeometry.quiverCographicMatroid_indep_singleton_parallelTwo`,
  `PaperLib.AlgebraicGeometry.not_quiverCographicMatroid_indep_univ_parallelTwo`,
  `PaperLib.AlgebraicGeometry.two_mul_firstBetti_lt_lawrenceDim_parallelTwo`,
  `PaperLib.AlgebraicGeometry.nontrivial_hypertoricQuiverRing_parallelTwo`,
  `PaperLib.AlgebraicGeometry.aOneToHypertoricParallelTwoAlgHom_mk_X`,
  `PaperLib.AlgebraicGeometry.veronese_comp_aOneToHypertoricParallelTwo_mk_X`: concrete cographic,
  smallness, `[Nontrivial]`, and $A_1$ surface singularity witnesses.

## References

- D. A. Cox, J. B. Little, and H. K. Schenck, *Toric Varieties*, American Mathematical Society,
  Providence, RI (2011), DOI `10.1090/gsm/124`.
- T. Hausel and B. Sturmfels, *Toric hyperkähler varieties*, Documenta Mathematica (2002),
  DOI `10.4171/dm/130`.
- R. Bielawski and A. S. Dancer, *The geometry and topology of toric hyperkähler manifolds*,
  Communications in Analysis and Geometry (2000), DOI `10.4310/cag.2000.v8.n4.a2`.
- N. J. Proudfoot, *A survey of hypertoric geometry and topology*, Contemporary Mathematics (2008),
  DOI `10.1090/conm/460/09027`.
- J. Oxley, *Matroid Theory*, Oxford University Press (2011),
  DOI `10.1093/acprof:oso/9780198566946.001.0001`.
-/

public section

open _root_.AlgebraicGeometry CategoryTheory
open scoped Graph TensorProduct

namespace PaperLib

namespace AlgebraicGeometry

universe u

/-! ### 1. Doubled Quiver $Q^\pm$ and Orientation Independence -/

section DoubledQuiver

variable {V E : Type*} (src tgt : E → V)

/-- Source map of the doubled quiver $Q^\pm$ on edge set $E \oplus E$. -/
def doubleSrc : E ⊕ E → V := Sum.elim src tgt

/-- Target map of the doubled quiver $Q^\pm$ on edge set $E \oplus E$. -/
def doubleTgt : E ⊕ E → V := Sum.elim tgt src

lemma doubleSrc_def : doubleSrc src tgt = Sum.elim src tgt := by rfl
lemma doubleTgt_def : doubleTgt src tgt = Sum.elim tgt src := by rfl
@[simp, grind =] lemma doubleSrc_inl (e : E) : doubleSrc src tgt (Sum.inl e) = src e := by rfl
@[simp, grind =] lemma doubleSrc_inr (e : E) : doubleSrc src tgt (Sum.inr e) = tgt e := by rfl
@[simp, grind =] lemma doubleTgt_inl (e : E) : doubleTgt src tgt (Sum.inl e) = tgt e := by rfl
@[simp, grind =] lemma doubleTgt_inr (e : E) : doubleTgt src tgt (Sum.inr e) = src e := by rfl

@[simp, grind =]
lemma edgeQuiverWeight_double_inl (e : E) :
    edgeQuiverWeight (doubleSrc src tgt) (doubleTgt src tgt) (Sum.inl e) =
      edgeQuiverWeight src tgt e := by classical simp [edgeQuiverWeight_eq_single_sub]

@[simp, grind =]
lemma edgeQuiverWeight_double_inr (e : E) :
    edgeQuiverWeight (doubleSrc src tgt) (doubleTgt src tgt) (Sum.inr e) =
      -edgeQuiverWeight src tgt e := by classical simp [edgeQuiverWeight_eq_single_sub, neg_sub]

/-- On forward edges `Sum.inl e`, the boundary map of $Q^\pm$ agrees with that of $Q$. -/
@[simp, grind =]
theorem quiverBoundaryMap_double_inl [Fintype E] [DecidableEq E] (e : E) :
    quiverBoundaryMap (doubleSrc src tgt) (doubleTgt src tgt) (Pi.single (Sum.inl e) (1 : ℤ)) =
      quiverBoundaryMap src tgt (Pi.single e (1 : ℤ)) := by
  classical simp [quiverBoundaryMap_single]

/-- On reversed edges `Sum.inr e`, the boundary map of $Q^\pm$ negates that of $Q$. -/
@[simp, grind =]
theorem quiverBoundaryMap_double_inr [Fintype E] [DecidableEq E] (e : E) :
    quiverBoundaryMap (doubleSrc src tgt) (doubleTgt src tgt) (Pi.single (Sum.inr e) (1 : ℤ)) =
      -quiverBoundaryMap src tgt (Pi.single e (1 : ℤ)) := by
  classical simp [quiverBoundaryMap_single, neg_sub]

/-- Doubling every edge with its opposite orientation preserves quiver connectedness. -/
theorem isConnectedQuiver_double_iff :
    IsConnectedQuiver (doubleSrc src tgt) (doubleTgt src tgt) ↔ IsConnectedQuiver src tgt := by
  have hrel :
      (fun a b : V ↦ ∃ e : E ⊕ E,
        (doubleSrc src tgt e = a ∧ doubleTgt src tgt e = b) ∨
        (doubleSrc src tgt e = b ∧ doubleTgt src tgt e = a)) =
      (fun a b : V ↦ ∃ e : E, (src e = a ∧ tgt e = b) ∨ (src e = b ∧ tgt e = a)) := by
    funext a b; apply propext; constructor
    · rintro ⟨e | e, h⟩
      · exact ⟨e, h⟩
      · exact ⟨e, h.symm.imp And.symm And.symm⟩
    · rintro ⟨e, h⟩; exact ⟨Sum.inl e, h⟩
  rw [isConnectedQuiver_def, isConnectedQuiver_def, hrel]

/-- Source map obtained by reversing every edge $e$ with `flip e = true`. -/
def reorientSrc (flip : E → Bool) (e : E) : V := if flip e then tgt e else src e

/-- Target map obtained by reversing every edge $e$ with `flip e = true`. -/
def reorientTgt (flip : E → Bool) (e : E) : V := if flip e then src e else tgt e

lemma reorientSrc_def (flip : E → Bool) :
    reorientSrc src tgt flip = fun e ↦ if flip e then tgt e else src e := by rfl
lemma reorientTgt_def (flip : E → Bool) :
    reorientTgt src tgt flip = fun e ↦ if flip e then src e else tgt e := by rfl
@[simp, grind =] lemma reorientSrc_eq_tgt {flip : E → Bool} {e : E} (h : flip e = true) :
    reorientSrc src tgt flip e = tgt e := by simp [reorientSrc_def, h]
@[simp, grind =] lemma reorientSrc_eq_src {flip : E → Bool} {e : E} (h : flip e = false) :
    reorientSrc src tgt flip e = src e := by simp [reorientSrc_def, h]
@[simp, grind =] lemma reorientTgt_eq_src {flip : E → Bool} {e : E} (h : flip e = true) :
    reorientTgt src tgt flip e = src e := by simp [reorientTgt_def, h]
@[simp, grind =] lemma reorientTgt_eq_tgt {flip : E → Bool} {e : E} (h : flip e = false) :
    reorientTgt src tgt flip e = tgt e := by simp [reorientTgt_def, h]

/-- Involution on $E \oplus E$ swapping `Sum.inl e` and `Sum.inr e` whenever `flip e = true`. -/
def lawrenceReorientEdgeEquiv (flip : E → Bool) : E ⊕ E ≃ E ⊕ E where
  toFun
    | Sum.inl e => if flip e then Sum.inr e else Sum.inl e
    | Sum.inr e => if flip e then Sum.inl e else Sum.inr e
  invFun
    | Sum.inl e => if flip e then Sum.inr e else Sum.inl e
    | Sum.inr e => if flip e then Sum.inl e else Sum.inr e
  left_inv := by rintro (e | e) <;> cases h : flip e <;> simp [h]
  right_inv := by rintro (e | e) <;> cases h : flip e <;> simp [h]

@[simp, grind =] lemma lawrenceReorientEdgeEquiv_symm (flip : E → Bool) :
    (lawrenceReorientEdgeEquiv flip).symm = lawrenceReorientEdgeEquiv flip := by rfl
@[simp, grind =] lemma lawrenceReorientEdgeEquiv_inl (flip : E → Bool) (e : E) :
    lawrenceReorientEdgeEquiv flip (Sum.inl e) = if flip e then Sum.inr e else Sum.inl e := by rfl
@[simp, grind =] lemma lawrenceReorientEdgeEquiv_inr (flip : E → Bool) (e : E) :
    lawrenceReorientEdgeEquiv flip (Sum.inr e) = if flip e then Sum.inl e else Sum.inr e := by rfl

/-- Renaming variables by `lawrenceReorientEdgeEquiv flip` preserves monomial torus weights. -/
theorem monomialQuiverWeight_reorient_mapDomain (flip : E → Bool) (m : (E ⊕ E) →₀ ℕ) :
    monomialQuiverWeight (doubleSrc (reorientSrc src tgt flip) (reorientTgt src tgt flip))
        (doubleTgt (reorientSrc src tgt flip) (reorientTgt src tgt flip))
        (Finsupp.mapDomain (lawrenceReorientEdgeEquiv flip) m) =
      monomialQuiverWeight (doubleSrc src tgt) (doubleTgt src tgt) m := by
  classical
  rw [monomialQuiverWeight_def, monomialQuiverWeight_def, Finsupp.weight_apply,
    Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index_inj (lawrenceReorientEdgeEquiv flip).injective]
  refine Finsupp.sum_congr fun e' _ ↦ ?_
  rw [edgeQuiverWeight_eq_single_sub, edgeQuiverWeight_eq_single_sub]
  rcases e' with e | e <;> cases h : flip e <;> simp [h]

/-- **Orientation independence of the Lawrence ring**: reversing any subset of edges of $Q$ induces
an explicit $R$-algebra isomorphism on torus-invariant subalgebras of $Q^\pm$. -/
noncomputable def lawrenceReorientAlgEquiv (R : Type*) [CommSemiring R] (flip : E → Bool) :
    quiverInvariantSubalgebra R (doubleSrc src tgt) (doubleTgt src tgt) ≃ₐ[R]
      quiverInvariantSubalgebra R
        (doubleSrc (reorientSrc src tgt flip) (reorientTgt src tgt flip))
        (doubleTgt (reorientSrc src tgt flip) (reorientTgt src tgt flip)) where
  toFun p := ⟨MvPolynomial.rename (lawrenceReorientEdgeEquiv flip) p.1, by
    rw [p.1.as_sum, map_sum]; refine sum_mem fun m hm ↦ ?_
    rw [MvPolynomial.rename_monomial]
    refine monomial_mem_quiverInvariantSubalgebra R _ _ ?_ _
    rw [monomialQuiverWeight_reorient_mapDomain]
    exact (mem_quiverInvariantSubalgebra_iff R _ _).mp p.2 m hm⟩
  invFun p := ⟨MvPolynomial.rename (lawrenceReorientEdgeEquiv flip) p.1, by
    rw [p.1.as_sum, map_sum]; refine sum_mem fun m hm ↦ ?_
    rw [MvPolynomial.rename_monomial]
    refine monomial_mem_quiverInvariantSubalgebra R _ _ ?_ _
    rw [← monomialQuiverWeight_reorient_mapDomain src tgt flip, ← Finsupp.mapDomain_comp,
      show (lawrenceReorientEdgeEquiv flip ∘ lawrenceReorientEdgeEquiv flip) = id from
        funext (lawrenceReorientEdgeEquiv flip).left_inv, Finsupp.mapDomain_id]
    exact (mem_quiverInvariantSubalgebra_iff R _ _).mp p.2 m hm⟩
  left_inv p := Subtype.ext <| by
    change MvPolynomial.rename _ (MvPolynomial.rename _ p.1) = p.1
    rw [MvPolynomial.rename_rename, show (lawrenceReorientEdgeEquiv flip ∘
        lawrenceReorientEdgeEquiv flip) = id from funext (lawrenceReorientEdgeEquiv flip).left_inv,
      MvPolynomial.rename_id, AlgHom.id_apply]
  right_inv p := Subtype.ext <| by
    change MvPolynomial.rename _ (MvPolynomial.rename _ p.1) = p.1
    rw [MvPolynomial.rename_rename, show (lawrenceReorientEdgeEquiv flip ∘
        lawrenceReorientEdgeEquiv flip) = id from funext (lawrenceReorientEdgeEquiv flip).right_inv,
      MvPolynomial.rename_id, AlgHom.id_apply]
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  commutes' _ := Subtype.ext (AlgHom.commutes _ _)

@[simp, grind =]
lemma coe_lawrenceReorientAlgEquiv_apply (R : Type*) [CommSemiring R] (flip : E → Bool)
    (p : quiverInvariantSubalgebra R (doubleSrc src tgt) (doubleTgt src tgt)) :
    (lawrenceReorientAlgEquiv src tgt R flip p : MvPolynomial (E ⊕ E) R) =
      MvPolynomial.rename (lawrenceReorientEdgeEquiv flip) p.1 := by rfl

@[simp, grind =]
lemma coe_lawrenceReorientAlgEquiv_symm_apply (R : Type*) [CommSemiring R] (flip : E → Bool)
    (p : quiverInvariantSubalgebra R
      (doubleSrc (reorientSrc src tgt flip) (reorientTgt src tgt flip))
      (doubleTgt (reorientSrc src tgt flip) (reorientTgt src tgt flip))) :
    ((lawrenceReorientAlgEquiv src tgt R flip).symm p : MvPolynomial (E ⊕ E) R) =
      MvPolynomial.rename (lawrenceReorientEdgeEquiv flip) p.1 := by rfl

end DoubledQuiver

/-! ### 2. Affine and Semiprojective Lawrence Toric Varieties -/

section LawrenceVarieties

/-- The affine Lawrence coordinate ring $R[z_e, w_e : e \in E]^T$ of the doubled quiver $Q^\pm$. -/
noncomputable abbrev affineLawrenceRing (R : Type*) [CommSemiring R] {V E : Type*}
    (src tgt : E → V) : Subalgebra R (MvPolynomial (E ⊕ E) R) :=
  quiverInvariantSubalgebra R (doubleSrc src tgt) (doubleTgt src tgt)

/-- The affine Lawrence toric variety $M(Q, 0) = X(Q^\pm, 0)$ over a commutative ring $R$. -/
@[expose] noncomputable def affineLawrenceScheme (R : Type u) [CommRing R] {V : Type*}
    {E : Type u} (src tgt : E → V) : Scheme :=
  affineToricQuiverScheme R (doubleSrc src tgt) (doubleTgt src tgt)

/-- The semiprojective Lawrence toric variety $M(Q, \theta) = X(Q^\pm, \theta)$ over $R$. -/
@[expose] noncomputable def lawrenceScheme (R : Type u) [CommRing R] {V : Type*} {E : Type u}
    (src tgt : E → V) (θ : V → ℤ) : Scheme :=
  semiprojectiveToricQuiverScheme R (doubleSrc src tgt) (doubleTgt src tgt) θ

/-- The canonical projective-over-affine morphism $M(Q, \theta) \to M(Q, 0)$. -/
noncomputable def lawrenceToAffine (R : Type u) [CommRing R] {V : Type*} {E : Type u}
    (src tgt : E → V) (θ : V → ℤ) :
    lawrenceScheme R src tgt θ ⟶ affineLawrenceScheme R src tgt :=
  semiprojectiveToricQuiverToAffine R (doubleSrc src tgt) (doubleTgt src tgt) θ

lemma affineLawrenceScheme_def (R : Type u) [CommRing R] {V : Type*} {E : Type u}
    (src tgt : E → V) :
    affineLawrenceScheme R src tgt =
      affineToricQuiverScheme R (doubleSrc src tgt) (doubleTgt src tgt) := by rfl
lemma lawrenceScheme_def (R : Type u) [CommRing R] {V : Type*} {E : Type u}
    (src tgt : E → V) (θ : V → ℤ) :
    lawrenceScheme R src tgt θ =
      semiprojectiveToricQuiverScheme R (doubleSrc src tgt) (doubleTgt src tgt) θ := by rfl
lemma lawrenceToAffine_def (R : Type u) [CommRing R] {V : Type*} {E : Type u}
    (src tgt : E → V) (θ : V → ℤ) :
    lawrenceToAffine R src tgt θ =
      semiprojectiveToricQuiverToAffine R (doubleSrc src tgt) (doubleTgt src tgt) θ := by rfl

end LawrenceVarieties

/-! ### 3. Invariant Product Map, Circuit Ideal, and Hypertoric Quiver Variety -/

section ZWBaseMap

variable (R : Type*) [CommSemiring R] {V E : Type*} (src tgt : E → V)

/-- For every edge $e \in E$, the product $z_e w_e$ lies in `affineLawrenceRing R src tgt`. -/
theorem zwProd_mem_affineLawrenceRing (e : E) :
    MvPolynomial.X (Sum.inl e) * MvPolynomial.X (Sum.inr e) ∈ affineLawrenceRing R src tgt := by
  have hmul := mul_mem_quiverWeightSubmodule R (doubleSrc src tgt) (doubleTgt src tgt)
    (X_mem_quiverWeightSubmodule R (doubleSrc src tgt) (doubleTgt src tgt) (Sum.inl e))
    (X_mem_quiverWeightSubmodule R (doubleSrc src tgt) (doubleTgt src tgt) (Sum.inr e))
  rwa [edgeQuiverWeight_double_inl, edgeQuiverWeight_double_inr, add_neg_cancel] at hmul

/-- The canonical $R$-algebra homomorphism $R[T_e : e \in E] \to R[z_e, w_e]^T$ sending
$T_e \mapsto z_e w_e$. -/
noncomputable def zwBaseAlgHom : MvPolynomial E R →ₐ[R] affineLawrenceRing R src tgt :=
  MvPolynomial.aeval fun e ↦
    (⟨MvPolynomial.X (Sum.inl e) * MvPolynomial.X (Sum.inr e),
      zwProd_mem_affineLawrenceRing R src tgt e⟩ : affineLawrenceRing R src tgt)

lemma zwBaseAlgHom_def :
    zwBaseAlgHom R src tgt = MvPolynomial.aeval (fun e ↦
      (⟨MvPolynomial.X (Sum.inl e) * MvPolynomial.X (Sum.inr e),
        zwProd_mem_affineLawrenceRing R src tgt e⟩ : affineLawrenceRing R src tgt)) := by rfl

@[simp, grind =]
lemma zwBaseAlgHom_X (e : E) :
    zwBaseAlgHom R src tgt (MvPolynomial.X e) =
      ⟨MvPolynomial.X (Sum.inl e) * MvPolynomial.X (Sum.inr e),
        zwProd_mem_affineLawrenceRing R src tgt e⟩ := by simp [zwBaseAlgHom_def]

/-- Action of `zwBaseAlgHom` on monomials: $r \cdot T^d$ maps to $r \cdot z^d w^d$. -/
theorem coe_zwBaseAlgHom_monomial (d : E →₀ ℕ) (r : R) :
    (zwBaseAlgHom R src tgt (MvPolynomial.monomial d r) : MvPolynomial (E ⊕ E) R) =
      MvPolynomial.monomial (Finsupp.mapDomain Sum.inl d + Finsupp.mapDomain Sum.inr d) r := by
  classical
  have hmon : ∀ s : E →₀ ℕ,
      (zwBaseAlgHom R src tgt (MvPolynomial.monomial s (1 : R)) : MvPolynomial (E ⊕ E) R) =
        MvPolynomial.monomial (Finsupp.mapDomain Sum.inl s + Finsupp.mapDomain Sum.inr s) 1 := by
    intro s; induction s using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb =>
      rw [← mul_one (1 : R), ← MvPolynomial.monomial_mul_monomial, map_mul, Subalgebra.coe_mul,
        ha, hb, MvPolynomial.monomial_mul_monomial, mul_one, Finsupp.mapDomain_add,
        Finsupp.mapDomain_add, add_add_add_comm]
    | single e n =>
      induction n with
      | zero => simp
      | succ k hk =>
        rw [show Finsupp.single e (k + 1) = Finsupp.single e k + Finsupp.single e 1 from by
          rw [← Finsupp.single_add], ← mul_one (1 : R), ← MvPolynomial.monomial_mul_monomial,
          map_mul, Subalgebra.coe_mul, hk]
        change _ * (zwBaseAlgHom R src tgt (MvPolynomial.X e) : MvPolynomial (E ⊕ E) R) = _
        rw [zwBaseAlgHom_X, Finsupp.mapDomain_add, Finsupp.mapDomain_add]
        simp only [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one,
          Finsupp.mapDomain_single, add_add_add_comm]
  rw [show MvPolynomial.monomial d r = MvPolynomial.C r * MvPolynomial.monomial d 1 by
      rw [MvPolynomial.C_mul_monomial, mul_one],
    map_mul, Subalgebra.coe_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, hmon d]
  change MvPolynomial.C r * _ = _; rw [MvPolynomial.C_mul_monomial, mul_one]

/-- The invariant product map $R[T_e : e \in E] \to R[z_e, w_e]^T$ is injective over every
commutative semiring $R$. -/
theorem zwBaseAlgHom_injective : Function.Injective (zwBaseAlgHom R src tgt) := by
  classical
  let ι : (E →₀ ℕ) → ((E ⊕ E) →₀ ℕ) :=
    fun d ↦ Finsupp.mapDomain Sum.inl d + Finsupp.mapDomain Sum.inr d
  have hι : Function.Injective ι := fun d₁ d₂ h ↦ Finsupp.ext fun e ↦ by
    have he := DFunLike.congr_fun h (Sum.inl e)
    have h0 : ∀ d : E →₀ ℕ, Finsupp.mapDomain Sum.inr d (Sum.inl e) = 0 := fun d ↦ by
      rw [Finsupp.mapDomain_of_notMem_range]; rintro ⟨e', he'⟩; exact Sum.inr_ne_inl he'
    simpa [ι, Finsupp.mapDomain_apply_of_injective Sum.inl_injective, h0] using he
  have hcoeff : ∀ (p : MvPolynomial E R) (d : E →₀ ℕ),
      (zwBaseAlgHom R src tgt p : MvPolynomial (E ⊕ E) R).coeff (ι d) = p.coeff d := by
    intro p d
    conv_lhs => rw [p.as_sum, map_sum, AddSubmonoidClass.coe_finsetSum, MvPolynomial.coeff_sum]
    simp_rw [coe_zwBaseAlgHom_monomial, MvPolynomial.coeff_monomial]
    by_cases hd : d ∈ p.support
    · rw [Finset.sum_eq_single d]
      · simp [ι]
      · intro m _ hmd; exact ite_eq_right (fun h ↦ absurd (hι h) hmd)
      · exact fun h ↦ absurd hd h
    · rw [MvPolynomial.notMem_support_iff.mp hd]
      exact Finset.sum_eq_zero fun m hm ↦ ite_eq_right fun h ↦ absurd (by rwa [← hι h]) hd
  intro p q hpq; apply MvPolynomial.ext; intro d; rw [← hcoeff p d, ← hcoeff q d, hpq]

end ZWBaseMap

section HypertoricAlgebra

variable (R : Type*) [CommRing R] {V E : Type*} [Fintype E] (src tgt : E → V)

/-- Vertex circuit generator $\sum_{e \in E} \partial(e)_v \, T_e \in R[T_e : e \in E]$ attached to
a vertex $v \in V$. -/
noncomputable def circuitGen (v : V) : MvPolynomial E R :=
  ∑ e : E, (edgeQuiverWeight src tgt e v : R) • MvPolynomial.X e

lemma circuitGen_def (v : V) :
    circuitGen R src tgt v =
      ∑ e : E, (edgeQuiverWeight src tgt e v : R) • MvPolynomial.X e := by rfl

/-- Explicit boundary-map expression for `circuitGen`. -/
theorem circuitGen_eq_sum_boundary [DecidableEq E] (v : V) :
    circuitGen R src tgt v =
      ∑ e : E, (quiverBoundaryMap src tgt (Pi.single e (1 : ℤ)) v : R) • MvPolynomial.X e := by
  classical
  exact Finset.sum_congr rfl fun e _ ↦ by
    rw [quiverBoundaryMap_single, edgeQuiverWeight_eq_single_sub]

/-- The sum of all vertex circuit generators vanishes identically. -/
theorem sum_circuitGen_eq_zero [Fintype V] : ∑ v : V, circuitGen R src tgt v = 0 := by
  classical
  simp_rw [circuitGen_def]; rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun e _ ↦ ?_
  rw [← Finset.sum_smul]
  have hZ : ∑ v : V, edgeQuiverWeight src tgt e v = 0 := by
    simp_rw [edgeQuiverWeight_eq_single_sub, Pi.sub_apply, Finset.sum_sub_distrib, Pi.single_apply]
    simp
  rw [show ∑ v : V, (edgeQuiverWeight src tgt e v : R) = 0 by rw [← Int.cast_sum, hZ]; simp,
    zero_smul]

/-- The circuit ideal $\mathrm{Circ}(\mathscr{B}) \subset R[T_e : e \in E]$. -/
noncomputable def circuitBaseIdeal : Ideal (MvPolynomial E R) :=
  Ideal.span (Set.range (circuitGen R src tgt))

lemma circuitBaseIdeal_def :
    circuitBaseIdeal R src tgt = Ideal.span (Set.range (circuitGen R src tgt)) := by rfl

/-- Dropping any single vertex $v_0 \in V$ spans the exact same circuit ideal. -/
theorem circuitBaseIdeal_eq_span_ne [Finite V] (v₀ : V) :
    circuitBaseIdeal R src tgt = Ideal.span (circuitGen R src tgt '' {v : V | v ≠ v₀}) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  apply le_antisymm
  · rw [circuitBaseIdeal_def, Ideal.span_le]; rintro _ ⟨v, rfl⟩
    by_cases hv : v = v₀
    · subst hv
      have hsum := sum_circuitGen_eq_zero R src tgt
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)] at hsum
      rw [eq_neg_of_add_eq_zero_left hsum]
      exact neg_mem (Ideal.sum_mem _ fun w hw ↦
        Ideal.subset_span ⟨w, Finset.ne_of_mem_erase hw, rfl⟩)
    · exact Ideal.subset_span ⟨v, hv, rfl⟩
  · rw [circuitBaseIdeal_def]; exact Ideal.span_mono (Set.image_subset_range _ _)

/-- The extended circuit ideal $\mathrm{Circ}(\mathscr{B}) \cdot R[z_e, w_e]^T$ inside the affine
Lawrence ring. -/
noncomputable def circuitLawrenceIdeal : Ideal (affineLawrenceRing R src tgt) :=
  Ideal.map (zwBaseAlgHom R src tgt) (circuitBaseIdeal R src tgt)

lemma circuitLawrenceIdeal_def :
    circuitLawrenceIdeal R src tgt =
      Ideal.map (zwBaseAlgHom R src tgt) (circuitBaseIdeal R src tgt) := by rfl

/-- Coordinate ring $R[T_e : e \in E] / \mathrm{Circ}(\mathscr{B})$ of the hypertoric base. -/
abbrev hypertoricBaseRing : Type _ := MvPolynomial E R ⧸ circuitBaseIdeal R src tgt

/-- Coordinate ring $R[z_e, w_e]^T / (\mathrm{Circ}(\mathscr{B}) \cdot R[z_e, w_e]^T)$ of
$Y(Q, 0)$. -/
abbrev hypertoricQuiverRing : Type _ :=
  affineLawrenceRing R src tgt ⧸ circuitLawrenceIdeal R src tgt

/-- The $R$-algebra homomorphism $\chi_Q^*$ induced by `zwBaseAlgHom`. -/
noncomputable def hypertoricProjectionAlgHom :
    hypertoricBaseRing R src tgt →ₐ[R] hypertoricQuiverRing R src tgt :=
  Ideal.Quotient.liftₐ (circuitBaseIdeal R src tgt)
    ((Ideal.Quotient.mkₐ R (circuitLawrenceIdeal R src tgt)).comp (zwBaseAlgHom R src tgt))
    (fun _ ha ↦ by
      rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_map_of_mem _ ha)

@[simp, grind =]
lemma hypertoricProjectionAlgHom_mk (p : MvPolynomial E R) :
    hypertoricProjectionAlgHom R src tgt (Ideal.Quotient.mk (circuitBaseIdeal R src tgt) p) =
      Ideal.Quotient.mk (circuitLawrenceIdeal R src tgt) (zwBaseAlgHom R src tgt p) := by rfl

/-- **Exact Ring Pushout Theorem**: the hypertoric coordinate ring is canonically isomorphic as an
$R$-algebra to $R[z_e, w_e]^T \otimes_{R[T_e]} (R[T_e]/\mathrm{Circ}(\mathscr{B}))$. -/
noncomputable def hypertoricLawrenceTensorAlgEquiv :
    let _ : Algebra (MvPolynomial E R) (affineLawrenceRing R src tgt) :=
      (zwBaseAlgHom R src tgt).toRingHom.toAlgebra
    TensorProduct (MvPolynomial E R)
        (affineLawrenceRing R src tgt) (hypertoricBaseRing R src tgt) ≃ₐ[R]
      hypertoricQuiverRing R src tgt :=
  let _ : Algebra (MvPolynomial E R) (affineLawrenceRing R src tgt) :=
    (zwBaseAlgHom R src tgt).toRingHom.toAlgebra
  have _ : IsScalarTower R (MvPolynomial E R) (affineLawrenceRing R src tgt) :=
    IsScalarTower.of_algebraMap_eq fun r ↦ ((zwBaseAlgHom R src tgt).commutes r).symm
  have _ : IsScalarTower R (affineLawrenceRing R src tgt) (hypertoricQuiverRing R src tgt) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower R (affineLawrenceRing R src tgt)
      (TensorProduct (MvPolynomial E R)
        (affineLawrenceRing R src tgt) (hypertoricBaseRing R src tgt)) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  (Algebra.TensorProduct.quotIdealMapEquivTensorQuot
      (affineLawrenceRing R src tgt) (circuitBaseIdeal R src tgt)).symm.restrictScalars R

/-- Forward action of `hypertoricLawrenceTensorAlgEquiv` on pure tensors. -/
lemma hypertoricLawrenceTensorAlgEquiv_tmul (a : affineLawrenceRing R src tgt)
    (b : MvPolynomial E R) :
    let _ : Algebra (MvPolynomial E R) (affineLawrenceRing R src tgt) :=
      (zwBaseAlgHom R src tgt).toRingHom.toAlgebra
    hypertoricLawrenceTensorAlgEquiv R src tgt
        (a ⊗ₜ[MvPolynomial E R] Ideal.Quotient.mk (circuitBaseIdeal R src tgt) b) =
      Ideal.Quotient.mk (circuitLawrenceIdeal R src tgt) (zwBaseAlgHom R src tgt b * a) := by rfl

/-- Inverse action of `hypertoricLawrenceTensorAlgEquiv` on quotient classes. -/
lemma hypertoricLawrenceTensorAlgEquiv_symm_mk (a : affineLawrenceRing R src tgt) :
    let _ : Algebra (MvPolynomial E R) (affineLawrenceRing R src tgt) :=
      (zwBaseAlgHom R src tgt).toRingHom.toAlgebra
    (hypertoricLawrenceTensorAlgEquiv R src tgt).symm
        (Ideal.Quotient.mk (circuitLawrenceIdeal R src tgt) a) =
      a ⊗ₜ[MvPolynomial E R] (1 : hypertoricBaseRing R src tgt) := by rfl

end HypertoricAlgebra

section HypertoricSchemes

variable (R : Type u) [CommRing R] {V : Type*} {E : Type u} (src tgt : E → V)

/-- The canonical projection $\pi_Q : M(Q, 0) \to \mathbb{A}^E_R$ induced by `zwBaseAlgHom`. -/
noncomputable def lawrenceProjection :
    affineLawrenceScheme R src tgt ⟶ Spec (.of (MvPolynomial E R)) :=
  Spec.map (CommRingCat.ofHom (zwBaseAlgHom R src tgt).toRingHom)

variable [Fintype E]

/-- The affine hypertoric base scheme $\mathrm{Spec}(R[T_e]/\mathrm{Circ}(\mathscr{B}))$. -/
@[expose] noncomputable def hypertoricBaseScheme : Scheme :=
  Spec (.of (hypertoricBaseRing R src tgt))

/-- The affine hypertoric quiver variety $Y(Q, 0)$. -/
@[expose] noncomputable def hypertoricQuiverScheme : Scheme :=
  Spec (.of (hypertoricQuiverRing R src tgt))

/-- The closed immersion $\iota_A : \mathrm{Spec}(R[T_e]/\mathrm{Circ}(\mathscr{B}))
\hookrightarrow \mathbb{A}^E_R$. -/
noncomputable def hypertoricBaseImmersion :
    hypertoricBaseScheme R src tgt ⟶ Spec (.of (MvPolynomial E R)) :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (circuitBaseIdeal R src tgt)))

/-- The closed immersion $\iota_M : Y(Q, 0) \hookrightarrow M(Q, 0)$. -/
noncomputable def hypertoricToLawrence :
    hypertoricQuiverScheme R src tgt ⟶ affineLawrenceScheme R src tgt :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (circuitLawrenceIdeal R src tgt)))

/-- The canonical projection $\chi_Q : Y(Q, 0) \to \mathrm{Spec}(R[T_e]/\mathrm{Circ}(\mathscr{B}))$
induced by `hypertoricProjectionAlgHom`. -/
noncomputable def hypertoricProjection :
    hypertoricQuiverScheme R src tgt ⟶ hypertoricBaseScheme R src tgt :=
  Spec.map (CommRingCat.ofHom (hypertoricProjectionAlgHom R src tgt).toRingHom)

/-- Commutativity of the hypertoric-Lawrence square: `ι_M ≫ π_Q = χ_Q ≫ ι_A`. -/
theorem hypertoricToLawrence_comp_lawrenceProjection :
    hypertoricToLawrence R src tgt ≫ lawrenceProjection R src tgt =
      hypertoricProjection R src tgt ≫ hypertoricBaseImmersion R src tgt := by
  change Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (circuitLawrenceIdeal R src tgt))) ≫
      Spec.map (CommRingCat.ofHom (zwBaseAlgHom R src tgt).toRingHom) =
    Spec.map (CommRingCat.ofHom (hypertoricProjectionAlgHom R src tgt).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (circuitBaseIdeal R src tgt)))
  rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]; rfl

/-- The inclusion $\iota_M : Y(Q, 0) \hookrightarrow M(Q, 0)$ is a closed immersion. -/
theorem isClosedImmersion_hypertoricToLawrence :
    IsClosedImmersion (hypertoricToLawrence R src tgt) :=
  IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective

/-- The base inclusion $\iota_A : \mathrm{Spec}(R[T_e]/\mathrm{Circ}(\mathscr{B}))
\hookrightarrow \mathbb{A}^E_R$ is a closed immersion. -/
theorem isClosedImmersion_hypertoricBaseImmersion :
    IsClosedImmersion (hypertoricBaseImmersion R src tgt) :=
  IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective

/-- **Cartesian Fiber-Product Square for Hypertoric Quiver Varieties**: the commutative square
formed by $\iota_M : Y(Q, 0) \hookrightarrow M(Q, 0)$, $\chi_Q$, $\pi_Q$, and $\iota_A$ is a
pullback square in `AlgebraicGeometry.Scheme`. -/
theorem isPullback_hypertoric_lawrence_square :
    IsPullback (hypertoricToLawrence R src tgt) (hypertoricProjection R src tgt)
      (lawrenceProjection R src tgt) (hypertoricBaseImmersion R src tgt) := by
  let _ : Algebra (MvPolynomial E R) (affineLawrenceRing R src tgt) :=
    (zwBaseAlgHom R src tgt).toRingHom.toAlgebra
  have hpush : IsPushout
      (CommRingCat.ofHom (zwBaseAlgHom R src tgt).toRingHom)
      (CommRingCat.ofHom (Ideal.Quotient.mk (circuitBaseIdeal R src tgt)))
      (CommRingCat.ofHom (Ideal.Quotient.mk (circuitLawrenceIdeal R src tgt)))
      (CommRingCat.ofHom (hypertoricProjectionAlgHom R src tgt).toRingHom) := by
    refine (CommRingCat.isPushout_tensorProduct (MvPolynomial E R)
        (affineLawrenceRing R src tgt) (hypertoricBaseRing R src tgt)).of_iso
      (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (hypertoricLawrenceTensorAlgEquiv R src tgt).toRingEquiv.toCommRingCatIso
      rfl rfl ?_ ?_
    · apply CommRingCat.hom_ext; apply RingHom.ext; intro a
      change (hypertoricLawrenceTensorAlgEquiv R src tgt) (a ⊗ₜ[MvPolynomial E R] 1) =
        Ideal.Quotient.mk (circuitLawrenceIdeal R src tgt) a
      simpa using hypertoricLawrenceTensorAlgEquiv_tmul R src tgt a 1
    · apply CommRingCat.hom_ext; apply Ideal.Quotient.ringHom_ext; apply RingHom.ext; intro p
      change (hypertoricLawrenceTensorAlgEquiv R src tgt)
          (1 ⊗ₜ[MvPolynomial E R] Ideal.Quotient.mk (circuitBaseIdeal R src tgt) p) =
        hypertoricProjectionAlgHom R src tgt (Ideal.Quotient.mk (circuitBaseIdeal R src tgt) p)
      simpa using hypertoricLawrenceTensorAlgEquiv_tmul R src tgt 1 p
  exact isPullback_SpecMap_of_isPushout _ _ _ _ hpush

end HypertoricSchemes

/-! ### 4. Vertex-Partition Contraction and Smallness / Semismallness Bounds -/

section ContractionSmallness

variable {V W E : Type*} (src tgt : E → V) (q : V → W)

/-- Loopless edge subtype $\{e \in E \mid q(\mathrm{src}(e)) \ne q(\mathrm{tgt}(e))\}$ of the
vertex-partition contraction $Q_{\underline{V}}$. -/
abbrev ContractedEdge : Type _ := {e : E // q (src e) ≠ q (tgt e)}

/-- Source map of the contracted quiver $Q_{\underline{V}}$. -/
def contractedSrc (e : ContractedEdge src tgt q) : W := q (src e.1)

/-- Target map of the contracted quiver $Q_{\underline{V}}$. -/
def contractedTgt (e : ContractedEdge src tgt q) : W := q (tgt e.1)

lemma contractedSrc_def : contractedSrc src tgt q = q ∘ src ∘ Subtype.val := by rfl
lemma contractedTgt_def : contractedTgt src tgt q = q ∘ tgt ∘ Subtype.val := by rfl
@[simp, grind =] lemma contractedSrc_apply (e : ContractedEdge src tgt q) :
    contractedSrc src tgt q e = q (src e.1) := by rfl
@[simp, grind =] lemma contractedTgt_apply (e : ContractedEdge src tgt q) :
    contractedTgt src tgt q e = q (tgt e.1) := by rfl

/-- Every edge of the contracted quiver $Q_{\underline{V}}$ is non-loop. -/
theorem contractedSrc_ne_contractedTgt (e : ContractedEdge src tgt q) :
    contractedSrc src tgt q e ≠ contractedTgt src tgt q e := by exact e.2

/-- Surjective vertex-partition contraction preserves quiver connectedness. -/
theorem isConnectedQuiver_contracted {src tgt : E → V} {q : V → W}
    (hq : Function.Surjective q) (hconn : IsConnectedQuiver src tgt) :
    IsConnectedQuiver (contractedSrc src tgt q) (contractedTgt src tgt q) := by
  rw [isConnectedQuiver_def]
  intro w₁ w₂; obtain ⟨v₁, rfl⟩ := hq w₁; obtain ⟨v₂, rfl⟩ := hq w₂
  induction (isConnectedQuiver_def src tgt).mp hconn v₁ v₂ with
  | refl => exact .refl
  | @tail b c _ hbc ih =>
    by_cases hqeq : q b = q c
    · rwa [← hqeq]
    · refine ih.tail ?_
      rcases hbc with ⟨e, ⟨hs, ht⟩ | ⟨hs, ht⟩⟩
      · exact ⟨⟨e, by rw [hs, ht]; exact hqeq⟩, Or.inl ⟨by simp [hs], by simp [ht]⟩⟩
      · exact ⟨⟨e, by rw [hs, ht]; exact Ne.symm hqeq⟩, Or.inr ⟨by simp [hs], by simp [ht]⟩⟩

/-- First Betti number $b_1(r, s) = s + 1 - r$ (non-truncating when $r \le s + 1$). -/
def quiverFirstBetti (r s : ℕ) : ℕ := s + 1 - r

/-- Dimension $\dim M(Q, 0) = b_1(r, s) + s$ of the affine Lawrence toric variety. -/
def lawrenceDim (r s : ℕ) : ℕ := quiverFirstBetti r s + s

/-- Dimension $\dim Y(Q, 0) = 2 b_1(r, s)$ of the affine hypertoric quiver variety. -/
def hypertoricDim (r s : ℕ) : ℕ := 2 * quiverFirstBetti r s

lemma quiverFirstBetti_def (r s : ℕ) : quiverFirstBetti r s = s + 1 - r := by rfl
lemma lawrenceDim_def (r s : ℕ) : lawrenceDim r s = quiverFirstBetti r s + s := by rfl
lemma hypertoricDim_def (r s : ℕ) : hypertoricDim r s = 2 * quiverFirstBetti r s := by rfl

/-- Non-truncating additive identity $b_1(r, s) + r = s + 1$ whenever $r \le s + 1$. -/
theorem quiverFirstBetti_add_eq {r s : ℕ} (hrs : r ≤ s + 1) :
    quiverFirstBetti r s + r = s + 1 := by rw [quiverFirstBetti_def]; omega

/-- For any nonempty connected finite quiver, `Module.finrank ℤ (quiverCycleLattice src tgt)`
equals `quiverFirstBetti (Fintype.card V) (Fintype.card E)`. -/
theorem finrank_quiverCycleLattice_eq_quiverFirstBetti [Fintype V] [Fintype E] [Nonempty V]
    {src tgt : E → V} (hconn : IsConnectedQuiver src tgt) :
    Module.finrank ℤ (quiverCycleLattice src tgt) =
      quiverFirstBetti (Fintype.card V) (Fintype.card E) := by
  exact finrank_quiverCycleLattice hconn

/-- **Smallness dimension inequality**: for every nontrivial connected contraction ($r \ge 2$ and
$r \le s + 1$), $2 b_1(r, s) < \dim M(Q, 0)$. -/
theorem two_mul_firstBetti_lt_lawrenceDim {r s : ℕ} (hr : 2 ≤ r) (hrs : r ≤ s + 1) :
    2 * quiverFirstBetti r s < lawrenceDim r s := by
  rw [lawrenceDim_def, quiverFirstBetti_def]; omega

/-- **Semismallness dimension equality**: $2 b_1(r, s) = \dim Y(Q, 0)$. -/
theorem two_mul_firstBetti_eq_hypertoricDim (r s : ℕ) :
    2 * quiverFirstBetti r s = hypertoricDim r s := by rfl

end ContractionSmallness

/-! ### 5. Bridge to `Graph.bondMatroid` (Cographic Matroid $\mathscr{C}_Q$) -/

section CographicMatroid

variable {V E : Type*} (src tgt : E → V)

/-- Underlying undirected multigraph `Graph V E` of $(V, E, \mathrm{src}, \mathrm{tgt})$. -/
def quiverToGraph : Graph V E where
  vertexSet := Set.univ
  IsLink e u v := (src e = u ∧ tgt e = v) ∨ (src e = v ∧ tgt e = u)
  edgeSet := Set.univ
  isLink_symm _ _ := ⟨fun _ _ h ↦ h.symm⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h1 h2 := by
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  edge_mem_iff_exists_isLink e := ⟨fun _ ↦ ⟨src e, tgt e, Or.inl ⟨rfl, rfl⟩⟩, fun _ ↦ trivial⟩
  left_mem_of_isLink _ _ _ _ := trivial

@[simp, grind =] lemma vertexSet_quiverToGraph : V(quiverToGraph src tgt) = Set.univ := by rfl
@[simp, grind =] lemma edgeSet_quiverToGraph : E(quiverToGraph src tgt) = Set.univ := by rfl
@[simp, grind =] lemma isLink_quiverToGraph_iff (e : E) (u v : V) :
    (quiverToGraph src tgt).IsLink e u v ↔
      (src e = u ∧ tgt e = v) ∨ (src e = v ∧ tgt e = u) := by rfl

private lemma quiverToGraph_deleteEdges_reachable_iff (I : Set E) {u v : V} :
    ((quiverToGraph src tgt).deleteEdges I).Reachable u v ↔
      Relation.ReflTransGen
        (fun a b : V ↦ ∃ e : {e : E // e ∉ I},
          (src e.1 = a ∧ tgt e.1 = b) ∨ (src e.1 = b ∧ tgt e.1 = a)) u v := by
  constructor
  · intro hr; obtain ⟨-, ⟨p⟩⟩ := Graph.reachable_def.mp hr; clear hr
    induction p with
    | nil => exact .refl
    | cons e he _ ih =>
      rw [Graph.deleteEdges_isLink, isLink_quiverToGraph_iff] at he
      exact .head ⟨⟨e, he.2⟩, he.1⟩ ih
  · intro hr
    induction hr with
    | refl => exact Graph.Reachable.refl (by simp)
    | tail _ hstep ih =>
      obtain ⟨⟨e, heI⟩, he⟩ := hstep
      exact ih.trans (Graph.IsLink.reachable (e := e) (by
        rw [Graph.deleteEdges_isLink, isLink_quiverToGraph_iff]; exact ⟨he, heI⟩))

/-- Reachability in `quiverToGraph src tgt` coincides with undirected quiver path-connectivity. -/
theorem quiverToGraph_reachable_iff {u v : V} :
    (quiverToGraph src tgt).Reachable u v ↔
      Relation.ReflTransGen
        (fun a b : V ↦ ∃ e : E, (src e = a ∧ tgt e = b) ∨ (src e = b ∧ tgt e = a)) u v := by
  have h := quiverToGraph_deleteEdges_reachable_iff src tgt (∅ : Set E) (u := u) (v := v)
  rw [Graph.deleteEdges_empty] at h; rw [h]
  have hrel :
      (fun a b : V ↦ ∃ e : {e : E // e ∉ (∅ : Set E)},
        (src e.1 = a ∧ tgt e.1 = b) ∨ (src e.1 = b ∧ tgt e.1 = a)) =
      (fun a b : V ↦ ∃ e : E, (src e = a ∧ tgt e = b) ∨ (src e = b ∧ tgt e = a)) := by
    funext a b; apply propext
    exact ⟨fun ⟨e, he⟩ ↦ ⟨e.1, he⟩, fun ⟨e, he⟩ ↦ ⟨⟨e, Set.notMem_empty e⟩, he⟩⟩
  rw [hrel]

/-- `quiverToGraph src tgt` is connected iff $V$ is nonempty and the quiver is connected. -/
theorem quiverToGraph_connected_iff :
    (quiverToGraph src tgt).Connected ↔ Nonempty V ∧ IsConnectedQuiver src tgt := by
  rw [Graph.connected_iff_forall_reachable, vertexSet_quiverToGraph, isConnectedQuiver_def]
  simp only [Set.mem_univ, forall_const, quiverToGraph_reachable_iff]
  exact and_congr ⟨fun ⟨x, _⟩ ↦ ⟨x⟩, fun ⟨x⟩ ↦ ⟨x, trivial⟩⟩ Iff.rfl

/-- The cographic (bond) matroid $\mathscr{C}_Q = M^*(Q)$ of a quiver on ground set $E$. -/
noncomputable def quiverCographicMatroid : Matroid E := (quiverToGraph src tgt).bondMatroid

lemma quiverCographicMatroid_def :
    quiverCographicMatroid src tgt = (quiverToGraph src tgt).bondMatroid := by rfl

@[simp, grind =]
lemma quiverCographicMatroid_ground : (quiverCographicMatroid src tgt).E = Set.univ := by
  rw [quiverCographicMatroid_def, Graph.bondMatroid_ground, edgeSet_quiverToGraph]

/-- Independence in `quiverCographicMatroid`: deleting $I$ preserves all reachability pairs. -/
theorem quiverCographicMatroid_indep_iff {I : Set E} :
    (quiverCographicMatroid src tgt).Indep I ↔
      ∀ ⦃x y : V⦄, ((quiverToGraph src tgt).deleteEdges I).Reachable x y ↔
        (quiverToGraph src tgt).Reachable x y := by
  rw [quiverCographicMatroid_def, Graph.bondMatroid_indep_iff, edgeSet_quiverToGraph]; simp

/-- For a connected quiver, $I \subseteq E$ is independent in `quiverCographicMatroid` iff
removing $I$ leaves the quiver connected. -/
theorem quiverCographicMatroid_indep_iff_isConnectedQuiver {I : Set E}
    (hconn : IsConnectedQuiver src tgt) :
    (quiverCographicMatroid src tgt).Indep I ↔
      IsConnectedQuiver (src ∘ Subtype.val : {e : E // e ∉ I} → V) (tgt ∘ Subtype.val) := by
  rw [quiverCographicMatroid_indep_iff, isConnectedQuiver_def]
  refine ⟨fun hind u v ↦ (quiverToGraph_deleteEdges_reachable_iff src tgt I).mp
      (hind.mpr ((quiverToGraph_reachable_iff src tgt).mpr
        ((isConnectedQuiver_def src tgt).mp hconn u v))),
    fun hconnI x y ↦
      ⟨fun _ ↦ (quiverToGraph_reachable_iff src tgt).mpr
          ((isConnectedQuiver_def src tgt).mp hconn x y),
       fun _ ↦ (quiverToGraph_deleteEdges_reachable_iff src tgt I).mpr (hconnI x y)⟩⟩

/-- **Cographic Matroid Rank Formula**: for any nonempty connected finite quiver,
$\mathrm{rank}(\mathscr{C}_Q) = |E| + 1 - |V|$. -/
theorem quiverCographicMatroid_rank_eq [Fintype V] [Fintype E] [Nonempty V]
    {src tgt : E → V} (hconn : IsConnectedQuiver src tgt) :
    (quiverCographicMatroid src tgt).rank = Fintype.card E + 1 - Fintype.card V := by
  have hcomp : (quiverToGraph src tgt).componentCount = 1 :=
    Graph.componentCount_eq_one_iff.mpr
      ((quiverToGraph_connected_iff src tgt).mpr ⟨inferInstance, hconn⟩)
  rw [quiverCographicMatroid_def, Graph.bondMatroid_rank_eq, Graph.cyclomaticNumber_def,
    edgeSet_quiverToGraph, vertexSet_quiverToGraph, hcomp, Set.ncard_univ, Set.ncard_univ,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]

/-- The rank of `quiverCographicMatroid` equals the rank of `quiverCycleLattice`. -/
theorem quiverCographicMatroid_rank_eq_finrank_quiverCycleLattice [Fintype V] [Fintype E]
    [Nonempty V] {src tgt : E → V} (hconn : IsConnectedQuiver src tgt) :
    (quiverCographicMatroid src tgt).rank = Module.finrank ℤ (quiverCycleLattice src tgt) := by
  rw [quiverCographicMatroid_rank_eq hconn, finrank_quiverCycleLattice hconn]

/-- Simplicial dimension inequality: whenever $b_1(Q) \ge 1$,
$\mathrm{rank}(\mathscr{C}_Q) - 1 < 2 b_1(Q) - 1$. -/
theorem quiverCographicMatroid_rank_sub_one_lt [Fintype V] [Fintype E] [Nonempty V]
    {src tgt : E → V} (hconn : IsConnectedQuiver src tgt)
    (hb : 1 ≤ quiverFirstBetti (Fintype.card V) (Fintype.card E)) :
    (quiverCographicMatroid src tgt).rank - 1 <
      2 * quiverFirstBetti (Fintype.card V) (Fintype.card E) - 1 := by
  rw [quiverCographicMatroid_rank_eq hconn, ← quiverFirstBetti_def]; omega

end CographicMatroid

/-! ### 6. Concrete `[Nontrivial]` Geometric Witness: The $A_1$ Surface Singularity -/

section Witnesses

/-- Source map of the 2-vertex 2-parallel-edge quiver ($b_1 = 1$). -/
abbrev parallelTwoSrc : Fin 2 → Fin 2 := fun _ ↦ 0

/-- Target map of the 2-vertex 2-parallel-edge quiver ($b_1 = 1$). -/
abbrev parallelTwoTgt : Fin 2 → Fin 2 := fun _ ↦ 1

/-- The cographic matroid of the 2-vertex 2-parallel-edge quiver has rank $1$. -/
theorem quiverCographicMatroid_rank_parallelTwo :
    (quiverCographicMatroid parallelTwoSrc parallelTwoTgt).rank = 1 := by
  rw [quiverCographicMatroid_rank_eq isConnectedQuiver_twoVertexTwoEdge]; simp

/-- Positive cographic independence witness: `{0}` is independent in `quiverCographicMatroid`. -/
theorem quiverCographicMatroid_indep_singleton_parallelTwo :
    (quiverCographicMatroid parallelTwoSrc parallelTwoTgt).Indep ({0} : Set (Fin 2)) := by
  rw [quiverCographicMatroid_indep_iff_isConnectedQuiver _ _ isConnectedQuiver_twoVertexTwoEdge,
    isConnectedQuiver_def]
  intro u v; fin_cases u <;> fin_cases v
  · exact .refl
  · exact .single ⟨⟨1, by decide⟩, Or.inl ⟨rfl, rfl⟩⟩
  · exact .single ⟨⟨1, by decide⟩, Or.inr ⟨rfl, rfl⟩⟩
  · exact .refl

/-- Negative cographic independence witness: `Set.univ` is not independent. -/
theorem not_quiverCographicMatroid_indep_univ_parallelTwo :
    ¬ (quiverCographicMatroid parallelTwoSrc parallelTwoTgt).Indep (Set.univ : Set (Fin 2)) := by
  rw [quiverCographicMatroid_indep_iff_isConnectedQuiver _ _ isConnectedQuiver_twoVertexTwoEdge]
  intro hconn
  rw [isConnectedQuiver_def] at hconn
  have heq : ∀ {a b : Fin 2}, Relation.ReflTransGen
      (fun x y : Fin 2 ↦ ∃ e : {e : Fin 2 // e ∉ (Set.univ : Set (Fin 2))},
        (parallelTwoSrc e.1 = x ∧ parallelTwoTgt e.1 = y) ∨
        (parallelTwoSrc e.1 = y ∧ parallelTwoTgt e.1 = x)) a b → a = b := fun hab ↦ by
    induction hab with
    | refl => rfl
    | tail _ h _ => obtain ⟨⟨e, he⟩, _⟩ := h; exact absurd (Set.mem_univ e) he
  exact absurd (heq (hconn (0 : Fin 2) (1 : Fin 2))) (by decide)

/-- Concrete smallness witness: $2 b_1(2, 2) = 2 < 3 = \dim M(Q, 0)$. -/
theorem two_mul_firstBetti_lt_lawrenceDim_parallelTwo :
    2 * quiverFirstBetti 2 2 < lawrenceDim 2 2 ∧ lawrenceDim 2 2 = 3 := by
  exact ⟨two_mul_firstBetti_lt_lawrenceDim le_rfl (by omega), rfl⟩

section AOneWitness

variable (R : Type*) [CommRing R]

/-- Every quadratic monomial $z_i w_j$ on the 2-parallel-edge quiver is torus-invariant. -/
theorem zwCross_mem_affineLawrenceRing (i j : Fin 2) :
    MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr j) ∈
      affineLawrenceRing R parallelTwoSrc parallelTwoTgt := by
  have hmul := mul_mem_quiverWeightSubmodule R
    (doubleSrc parallelTwoSrc parallelTwoTgt) (doubleTgt parallelTwoSrc parallelTwoTgt)
    (X_mem_quiverWeightSubmodule R _ _ (Sum.inl i))
    (X_mem_quiverWeightSubmodule R _ _ (Sum.inr j))
  have hw : edgeQuiverWeight (doubleSrc parallelTwoSrc parallelTwoTgt)
        (doubleTgt parallelTwoSrc parallelTwoTgt) (Sum.inl i) +
      edgeQuiverWeight (doubleSrc parallelTwoSrc parallelTwoTgt)
        (doubleTgt parallelTwoSrc parallelTwoTgt) (Sum.inr j) = 0 := by simp
  rwa [hw] at hmul

private lemma circuitGen_parallelTwo (v : Fin 2) :
    circuitGen R parallelTwoSrc parallelTwoTgt v =
      if v = 0 then MvPolynomial.X (0 : Fin 2) + MvPolynomial.X 1
      else -(MvPolynomial.X (0 : Fin 2) + MvPolynomial.X 1) := by
  fin_cases v
  · rw [circuitGen_def, Fin.sum_univ_two]; simp [edgeQuiverWeight_eq_single_sub]
  · rw [circuitGen_def, Fin.sum_univ_two]; simp [edgeQuiverWeight_eq_single_sub]; ring

/-- Veronese homomorphism $Y(Q, 0)^* \to R[p, q]$ sending $z_0, w_1 \mapsto p$, $w_0 \mapsto q$,
and $z_1 \mapsto -q$. -/
noncomputable def hypertoricParallelTwoToVeroneseAlgHom :
    hypertoricQuiverRing R parallelTwoSrc parallelTwoTgt →ₐ[R] MvPolynomial (Fin 2) R :=
  let evalAmb : MvPolynomial (Fin 2 ⊕ Fin 2) R →ₐ[R] MvPolynomial (Fin 2) R :=
    MvPolynomial.aeval fun e ↦ match e with
      | Sum.inl 0 => MvPolynomial.X 0 | Sum.inl 1 => -MvPolynomial.X 1
      | Sum.inr 0 => MvPolynomial.X 1 | Sum.inr 1 => MvPolynomial.X 0
  Ideal.Quotient.liftₐ (circuitLawrenceIdeal R parallelTwoSrc parallelTwoTgt)
    (evalAmb.comp (affineLawrenceRing R parallelTwoSrc parallelTwoTgt).val)
    (fun a ha ↦ by
      rw [circuitLawrenceIdeal_def, circuitBaseIdeal_def, Ideal.map_span] at ha
      refine Submodule.span_induction ?_ (by simp)
        (fun x y _ _ hx hy ↦ by rw [map_add, hx, hy, add_zero])
        (fun r x _ hx ↦ by rw [smul_eq_mul, map_mul, hx, mul_zero]) ha
      rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
      fin_cases v <;> (simp [circuitGen_parallelTwo, evalAmb]; ring))

@[simp, grind =]
lemma hypertoricParallelTwoToVeroneseAlgHom_mk
    (p : affineLawrenceRing R parallelTwoSrc parallelTwoTgt) :
    hypertoricParallelTwoToVeroneseAlgHom R
        (Ideal.Quotient.mk (circuitLawrenceIdeal R parallelTwoSrc parallelTwoTgt) p) =
      MvPolynomial.aeval (fun e : Fin 2 ⊕ Fin 2 ↦ match e with
        | Sum.inl 0 => MvPolynomial.X 0 | Sum.inl 1 => -MvPolynomial.X 1
        | Sum.inr 0 => MvPolynomial.X 1 | Sum.inr 1 => MvPolynomial.X 0) p.1 := by rfl

/-- Non-vacuity witness: for any nontrivial commutative ring $R$, the affine hypertoric coordinate
ring of the 2-vertex 2-parallel-edge quiver is nontrivial. -/
theorem nontrivial_hypertoricQuiverRing_parallelTwo [Nontrivial R] :
    Nontrivial (hypertoricQuiverRing R parallelTwoSrc parallelTwoTgt) :=
  (hypertoricParallelTwoToVeroneseAlgHom R).toRingHom.domain_nontrivial

/-- Explicit $R$-algebra homomorphism from the $A_1$ surface singularity coordinate ring
$R[u, v, t] / (uv - t^2)$ into the hypertoric coordinate ring of the 2-vertex 2-parallel-edge
quiver, sending $u \mapsto z_0 w_1$, $v \mapsto -w_0 z_1$, and $t \mapsto z_0 w_0$. -/
noncomputable def aOneToHypertoricParallelTwoAlgHom :
    (MvPolynomial (Fin 3) R ⧸
        Ideal.span {(MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) R) *
          MvPolynomial.X 1 - MvPolynomial.X 2 ^ 2}) →ₐ[R]
      hypertoricQuiverRing R parallelTwoSrc parallelTwoTgt :=
  let mkL := Ideal.Quotient.mkₐ R (circuitLawrenceIdeal R parallelTwoSrc parallelTwoTgt)
  let u : affineLawrenceRing R parallelTwoSrc parallelTwoTgt :=
    ⟨MvPolynomial.X (Sum.inl 0) * MvPolynomial.X (Sum.inr 1), zwCross_mem_affineLawrenceRing R 0 1⟩
  let v : affineLawrenceRing R parallelTwoSrc parallelTwoTgt :=
    ⟨MvPolynomial.X (Sum.inl 1) * MvPolynomial.X (Sum.inr 0), zwCross_mem_affineLawrenceRing R 1 0⟩
  let t0 : affineLawrenceRing R parallelTwoSrc parallelTwoTgt :=
    ⟨MvPolynomial.X (Sum.inl 0) * MvPolynomial.X (Sum.inr 0), zwCross_mem_affineLawrenceRing R 0 0⟩
  let f : MvPolynomial (Fin 3) R →ₐ[R] hypertoricQuiverRing R parallelTwoSrc parallelTwoTgt :=
    MvPolynomial.aeval fun i : Fin 3 ↦ match i with
      | 0 => mkL u | 1 => -mkL v | 2 => mkL t0
  Ideal.Quotient.liftₐ _ f fun p hp ↦ by
    refine Submodule.span_induction ?_ (by simp)
      (fun x y _ _ hx hy ↦ by rw [map_add, hx, hy, add_zero])
      (fun r x _ hx ↦ by rw [smul_eq_mul, map_mul, hx, mul_zero]) hp
    rintro _ rfl
    have hcirc : zwBaseAlgHom R parallelTwoSrc parallelTwoTgt
        (circuitGen R parallelTwoSrc parallelTwoTgt (0 : Fin 2)) ∈
        circuitLawrenceIdeal R parallelTwoSrc parallelTwoTgt :=
      Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨0, rfl⟩)
    have hrel : u * (-v) - t0 ^ 2 =
        (-t0) * zwBaseAlgHom R parallelTwoSrc parallelTwoTgt
          (circuitGen R parallelTwoSrc parallelTwoTgt (0 : Fin 2)) := by
      apply Subtype.ext
      simp only [u, v, t0, circuitGen_parallelTwo, ↓reduceIte, map_add, zwBaseAlgHom_X,
        Subalgebra.coe_sub, Subalgebra.coe_mul, Subalgebra.coe_neg, Subalgebra.coe_add,
        Subalgebra.coe_pow]
      ring
    have hmk : mkL (u * (-v) - t0 ^ 2) = 0 := by
      rw [hrel, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mul_mem_left _ _ hcirc
    simpa [f, map_sub, map_mul, map_neg, map_pow] using hmk

/-- Action of `aOneToHypertoricParallelTwoAlgHom` on the three $A_1$ generators $u, v, t$. -/
theorem aOneToHypertoricParallelTwoAlgHom_mk_X (i : Fin 3) :
    aOneToHypertoricParallelTwoAlgHom R
        (Ideal.Quotient.mk
          (Ideal.span {(MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) R) *
            MvPolynomial.X 1 - MvPolynomial.X 2 ^ 2})
          (MvPolynomial.X i)) =
      match i with
      | 0 => Ideal.Quotient.mk _ ⟨MvPolynomial.X (Sum.inl 0) * MvPolynomial.X (Sum.inr 1),
          zwCross_mem_affineLawrenceRing R 0 1⟩
      | 1 => -Ideal.Quotient.mk _ ⟨MvPolynomial.X (Sum.inl 1) * MvPolynomial.X (Sum.inr 0),
          zwCross_mem_affineLawrenceRing R 1 0⟩
      | 2 => Ideal.Quotient.mk _ ⟨MvPolynomial.X (Sum.inl 0) * MvPolynomial.X (Sum.inr 0),
          zwCross_mem_affineLawrenceRing R 0 0⟩ := by
  fin_cases i <;>
    (change MvPolynomial.aeval _ (MvPolynomial.X _) = _; rw [MvPolynomial.aeval_X]; rfl)

/-- Composing `aOneToHypertoricParallelTwoAlgHom` with the Veronese map sends the $A_1$ generators
$u, v, t$ to $p^2, q^2, pq \in R[p, q]$. -/
theorem veronese_comp_aOneToHypertoricParallelTwo_mk_X (i : Fin 3) :
    hypertoricParallelTwoToVeroneseAlgHom R
        (aOneToHypertoricParallelTwoAlgHom R
          (Ideal.Quotient.mk
            (Ideal.span {(MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) R) *
              MvPolynomial.X 1 - MvPolynomial.X 2 ^ 2})
            (MvPolynomial.X i))) =
      match i with
      | 0 => MvPolynomial.X 0 ^ 2
      | 1 => MvPolynomial.X 1 ^ 2
      | 2 => MvPolynomial.X 0 * MvPolynomial.X 1 := by
  rw [aOneToHypertoricParallelTwoAlgHom_mk_X]
  fin_cases i <;> simp [sq]

end AOneWitness

end Witnesses

end AlgebraicGeometry

end PaperLib
