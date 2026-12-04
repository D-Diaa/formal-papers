module

public import PaperLib.AlgebraicTopology.SimplicialComplex.HypergraphHomology.ChainComplex

/-!
# First $\Gamma$- and $\times$-Homology of Linear Hypergraphs

Exact algebraic characterization of the first boundary subgroup $B_1^\Gamma(G)$ and first homology
group $H_1^\Gamma(G)$ for linear hypergraphs, comparison maps across cubical test hypergraphs,
identification of $H_1^\times(G)$ for linear hypergraphs with triangle-free primal graph, and
computations of the linear edge-cycle group under ear additions and on $3$- and $4$-cycles.

## Main definitions

- **Linear `B_1^Γ(G)` and `H_1^Γ(G)`**: `PaperLib.Hypergraph.edgeCubeOne`,
  `PaperLib.Hypergraph.edgeCubeTwo`, `PaperLib.Hypergraph.edgeOfCube`,
  `PaperLib.Hypergraph.edgeDiffMapOn`, `PaperLib.Hypergraph.edgeDiffMap`,
  `PaperLib.Hypergraph.linearEdgeCycles`,
  `PaperLib.Hypergraph.linearHomologyOneEquivOfCubeTwo`, and
  `PaperLib.Hypergraph.linearHomologyOneGammaEquiv`.
- **Cube-kind comparisons and triangle-free `H_1^×(G)`**: `PaperLib.Hypergraph.cubeZeroIso`,
  `PaperLib.Hypergraph.cubeOneIso`, `PaperLib.Hypergraph.singularCubeEquivOfIso`,
  `PaperLib.Hypergraph.chainEquivOfCubeIso`, `PaperLib.Hypergraph.chainZeroEquiv`,
  `PaperLib.Hypergraph.chainOneEquiv`, `PaperLib.Hypergraph.cubeTwoBoxToTimes`,
  `PaperLib.Hypergraph.cubeTwoTimesToGamma`, `PaperLib.Hypergraph.homologyOneCompareOfHom`,
  `PaperLib.Hypergraph.homologyOneGammaToTimes`, `PaperLib.Hypergraph.homologyOneTimesToBox`,
  `PaperLib.Hypergraph.homologyOneGammaToBox`,
  `PaperLib.Hypergraph.linearHomologyOneTimesEquiv`, and
  `PaperLib.Hypergraph.homologyOneTimesEquivGamma`.

## Main results

- `PaperLib.Hypergraph.gammaCubeTwo_rangeVertices_subset_edge_of_isLinear`,
  `PaperLib.Hypergraph.ker_edgeDiffMap_eq_boundaries`,
  `PaperLib.Hypergraph.homologyOneGammaToTimes_surjective`,
  `PaperLib.Hypergraph.homologyOneTimesToBox_surjective`,
  `PaperLib.Hypergraph.homologyOneGammaToBox_surjective`, and
  `PaperLib.Hypergraph.timesCubeTwo_rangeVertices_subset_edge_of_isLinear_cliqueFree`.

## References

- H. Barcelo, V. Capraro, J. A. White, *Discrete homology theory for metric spaces*,
  Bull. Lond. Math. Soc. **46** (2014), no. 5, 889–905, `doi:10.1112/blms/bdu043`.
- S. Bressan, J. Li, S. Ren, J. Wu, *The embedded homology of hypergraphs and applications*,
  Asian J. Math. **23** (2019), no. 3, 479–500, `doi:10.4310/ajm.2019.v23.n3.a6`.
- A. Hatcher, *Algebraic Topology*, Cambridge University Press (2002), ISBN `0-521-79540-0`.
- W. S. Massey, *A Basic Course in Algebraic Topology*, GTM 127, Springer (1991),
  `doi:10.1007/978-1-4939-9063-4`.
-/

public section

namespace PaperLib.Hypergraph

open _root_.Hypergraph
open scoped Finset

section LinearCubeContainment

variable {V : Type*}

private def pt2 (a b : Fin 2) : Fin 2 → Fin 2 := Fin.cons a (Fin.cons b Fin.elim0)

private lemma eq_pt2 (x : Fin 2 → Fin 2) : x = pt2 (x 0) (x 1) := by
  ext i; fin_cases i <;> rfl

private lemma hammingDist_pt2_le_one (a b c d : Fin 2) (h : a = c ∨ b = d) :
    hammingDist (pt2 a b) (pt2 c d) ≤ 1 := by
  rcases h with rfl | rfl <;> fin_cases a <;> fin_cases b <;> first
    | (fin_cases c <;> decide) | (fin_cases d <;> decide)

/-- In a linear hypergraph `G`, two distinct vertices in two hyperedges force the hyperedges to
coincide. -/
theorem IsLinear.eq_of_mem_of_mem {G : _root_.Hypergraph V} (hG : G.IsLinear)
    {e₁ e₂ : Set V} (he₁ : e₁ ∈ E(G)) (he₂ : e₂ ∈ E(G))
    {x y : V} (hxy : x ≠ y) (hx₁ : x ∈ e₁) (hx₂ : x ∈ e₂) (hy₁ : y ∈ e₁) (hy₂ : y ∈ e₂) :
    e₁ = e₂ := by
  by_contra hne
  exact hxy (hG.inter_subsingleton he₁ he₂ hne ⟨hx₁, hx₂⟩ ⟨hy₁, hy₂⟩)

/-- **Image containment for singular `(2, Γ)`-cubes in linear hypergraphs.**
If `G.IsLinear` and `σ : SingularCube .gamma 2 G`, then `∃ e ∈ E(G), σ.rangeVertices ⊆ e`. -/
theorem gammaCubeTwo_rangeVertices_subset_edge_of_isLinear {G : _root_.Hypergraph V}
    (hG : G.IsLinear)
    (σ : SingularCube .gamma 2 G) : ∃ e ∈ E(G), σ.rangeVertices ⊆ e := by
  let v (a b : Fin 2) : V(cube .gamma 2) := ⟨pt2 a b, Set.mem_univ _⟩
  have hmem : ∀ a b c d : Fin 2, (a = c ∨ b = d) →
      ∀ e : Set V, mapVertexSet σ {w | hammingDist w (pt2 c d) ≤ 1} ⊆ e → (σ (v a b) : V) ∈ e :=
    fun a b c d hab _ hsub ↦
      hsub (mem_mapVertexSet_iff.mpr ⟨v a b, hammingDist_pt2_le_one a b c d hab, rfl⟩)
  obtain ⟨e00, he00, h00⟩ := σ.map_edge ⟨pt2 0 0, rfl⟩
  obtain ⟨e10, he10, h10⟩ := σ.map_edge ⟨pt2 1 0, rfl⟩
  obtain ⟨e01, he01, h01⟩ := σ.map_edge ⟨pt2 0 1, rfl⟩
  obtain ⟨e11, he11, h11⟩ := σ.map_edge ⟨pt2 1 1, rfl⟩
  have hcover : ∀ e ∈ E(G), (σ (v 0 0) : V) ∈ e → (σ (v 1 0) : V) ∈ e →
      (σ (v 0 1) : V) ∈ e → (σ (v 1 1) : V) ∈ e → ∃ e' ∈ E(G), σ.rangeVertices ⊆ e' := by
    intro e he hA hB hC hD
    refine ⟨e, he, fun w hw ↦ ?_⟩
    obtain ⟨x, rfl⟩ := Hom.mem_rangeVertices_iff.mp hw
    have hx : x = v (x.1 0) (x.1 1) := Subtype.ext (eq_pt2 x.1)
    rw [hx]
    generalize x.1 0 = a; generalize x.1 1 = b
    fin_cases a <;> fin_cases b <;> assumption
  by_cases h1 : (σ (v 0 0) : V) ≠ (σ (v 1 0) : V)
  · have heq := IsLinear.eq_of_mem_of_mem hG he00 he10 h1 (hmem 0 0 0 0 (Or.inl rfl) _ h00)
      (hmem 0 0 1 0 (Or.inr rfl) _ h10) (hmem 1 0 0 0 (Or.inr rfl) _ h00)
      (hmem 1 0 1 0 (Or.inl rfl) _ h10)
    exact hcover e00 he00 (hmem 0 0 0 0 (Or.inl rfl) _ h00) (hmem 1 0 0 0 (Or.inr rfl) _ h00)
      (hmem 0 1 0 0 (Or.inl rfl) _ h00) (heq ▸ hmem 1 1 1 0 (Or.inl rfl) _ h10)
  · push Not at h1
    by_cases h2 : (σ (v 0 0) : V) ≠ (σ (v 0 1) : V)
    · have heq := IsLinear.eq_of_mem_of_mem hG he00 he01 h2 (hmem 0 0 0 0 (Or.inl rfl) _ h00)
        (hmem 0 0 0 1 (Or.inl rfl) _ h01) (hmem 0 1 0 0 (Or.inl rfl) _ h00)
        (hmem 0 1 0 1 (Or.inl rfl) _ h01)
      exact hcover e00 he00 (hmem 0 0 0 0 (Or.inl rfl) _ h00) (hmem 1 0 0 0 (Or.inr rfl) _ h00)
        (hmem 0 1 0 0 (Or.inl rfl) _ h00) (heq ▸ hmem 1 1 0 1 (Or.inr rfl) _ h01)
    · push Not at h2
      exact hcover e11 he11 (h1.symm ▸ hmem 1 0 1 1 (Or.inl rfl) _ h11)
        (hmem 1 0 1 1 (Or.inl rfl) _ h11) (hmem 0 1 1 1 (Or.inr rfl) _ h11)
        (hmem 1 1 1 1 (Or.inl rfl) _ h11)

end LinearCubeContainment

section LinearEdgeCharacterization

variable {V : Type*}

private lemma nondeg_one_ne {k : CubeKind} {G : _root_.Hypergraph V} (σ : NondegCube k 1 G) :
    (σ.1 ⟨fun _ ↦ 0, by simp⟩ : V) ≠ (σ.1 ⟨fun _ ↦ 1, by simp⟩ : V) := by
  intro heq; apply σ.2; refine ⟨0, fun v ↦ Subtype.ext ?_⟩
  have h0 : (⟨Function.update v 0 0, cube_vertexSet k 1 ▸ Set.mem_univ _⟩ : V(cube k 1)) =
      ⟨fun _ ↦ 0, by simp⟩ := Subtype.ext (funext fun i ↦ by rw [Fin.eq_zero i]; simp)
  have h1 : (⟨Function.update v 0 1, cube_vertexSet k 1 ▸ Set.mem_univ _⟩ : V(cube k 1)) =
      ⟨fun _ ↦ 1, by simp⟩ := Subtype.ext (funext fun i ↦ by rw [Fin.eq_zero i]; simp)
  rw [h0, h1, heq]

/-- Every singular `(1, k)`-hypercube has both endpoints contained in a common hyperedge of `G`. -/
theorem exists_edge_of_cubeOne {k : CubeKind} {G : _root_.Hypergraph V} (σ : SingularCube k 1 G) :
    ∃ e ∈ E(G), (σ ⟨fun _ ↦ 0, by simp⟩ : V) ∈ e ∧ (σ ⟨fun _ ↦ 1, by simp⟩ : V) ∈ e := by
  have huniv : (Set.univ : Set (Fin 1 → Fin 2)) ∈ E(cube k 1) := by
    rw [cube_one_edgeSet]; exact Set.mem_singleton _
  obtain ⟨e, he, hsub⟩ := σ.map_edge huniv
  exact ⟨e, he,
    hsub (mem_mapVertexSet_iff.mpr ⟨⟨fun _ ↦ 0, by simp⟩, Set.mem_univ _, rfl⟩),
    hsub (mem_mapVertexSet_iff.mpr ⟨⟨fun _ ↦ 1, by simp⟩, Set.mem_univ _, rfl⟩)⟩

/-- Construct a singular `(1, k)`-cube with endpoints `u, v ∈ e` for a hyperedge `e ∈ E(G)`. -/
@[expose] def edgeCubeOne (k : CubeKind) {G : _root_.Hypergraph V} {e : Set V} (he : e ∈ E(G))
    {u v : V} (hu : u ∈ e) (hv : v ∈ e) : SingularCube k 1 G where
  toFun x := if x.1 0 = 0 then ⟨u, G.mem_vertexSet_of_mem_edgeSet he hu⟩
    else ⟨v, G.mem_vertexSet_of_mem_edgeSet he hv⟩
  map_edge' _ _ := ⟨e, he, fun _ hw ↦ by
    obtain ⟨x, -, rfl⟩ := mem_mapVertexSet_iff.mp hw
    by_cases hx : x.1 0 = 0 <;> simp [hx, hu, hv]⟩

@[simp] theorem edgeCubeOne_zero (k : CubeKind) {G : _root_.Hypergraph V} {e : Set V}
  (he : e ∈ E(G))
    {u v : V} (hu : u ∈ e) (hv : v ∈ e) :
    (edgeCubeOne k he hu hv ⟨fun _ ↦ 0, by simp⟩ : V) = u := by simp [edgeCubeOne]

@[simp] theorem edgeCubeOne_one (k : CubeKind) {G : _root_.Hypergraph V} {e : Set V} (he : e ∈ E(G))
    {u v : V} (hu : u ∈ e) (hv : v ∈ e) :
    (edgeCubeOne k he hu hv ⟨fun _ ↦ 1, by simp⟩ : V) = v := by simp [edgeCubeOne]

/-- A singular `(1, k)`-cube is uniquely determined by its values at `0` and `1`. -/
theorem singularCubeOne_ext {k : CubeKind} {G : _root_.Hypergraph V} {σ τ : SingularCube k 1 G}
    (h0 : (σ ⟨fun _ ↦ 0, by simp⟩ : V) = τ ⟨fun _ ↦ 0, by simp⟩)
    (h1 : (σ ⟨fun _ ↦ 1, by simp⟩ : V) = τ ⟨fun _ ↦ 1, by simp⟩) : σ = τ := by
  ext x
  have hval : x = ⟨fun _ ↦ x.1 0, by simp⟩ :=
    Subtype.ext (funext fun i ↦ by rw [Fin.eq_zero i])
  rw [hval]
  generalize x.1 0 = b
  fin_cases b
  · exact h0
  · exact h1

/-- Construct a singular `(2, k)`-cube with all four vertices in a single hyperedge `e ∈ E(G)`. -/
@[expose] def edgeCubeTwo (k : CubeKind) {G : _root_.Hypergraph V} {e : Set V} (he : e ∈ E(G))
    {a b c d : V} (ha : a ∈ e) (hb : b ∈ e) (hc : c ∈ e) (hd : d ∈ e) :
    SingularCube k 2 G where
  toFun x :=
    if x.1 0 = 0 then
      if x.1 1 = 0 then ⟨a, G.mem_vertexSet_of_mem_edgeSet he ha⟩
      else ⟨c, G.mem_vertexSet_of_mem_edgeSet he hc⟩
    else
      if x.1 1 = 0 then ⟨b, G.mem_vertexSet_of_mem_edgeSet he hb⟩
      else ⟨d, G.mem_vertexSet_of_mem_edgeSet he hd⟩
  map_edge' _ _ := ⟨e, he, fun _ hw ↦ by
    obtain ⟨x, -, rfl⟩ := mem_mapVertexSet_iff.mp hw
    by_cases h0 : x.1 0 = 0 <;> by_cases h1 : x.1 1 = 0 <;> simp [h0, h1, ha, hb, hc, hd]⟩

private lemma boundaryAt_two_single {k : CubeKind} {G : _root_.Hypergraph V}
    (σ : SingularCube k 2 G) :
    boundaryAt k 1 G (QuotientAddGroup.mk (Finsupp.single σ 1)) =
      QuotientAddGroup.mk (Finsupp.single (σ.faceB 0) 1 - Finsupp.single (σ.faceA 0) 1 +
        (Finsupp.single (σ.faceA 1) 1 - Finsupp.single (σ.faceB 1) 1)) := by
  rw [boundaryAt_mk, rawBoundary_single_one, Fin.sum_univ_two]
  simp only [Fin.val_zero, zero_add, pow_one, neg_one_zsmul, neg_sub, Fin.val_one, Nat.reduceAdd,
    even_two, Even.neg_pow, one_pow, one_zsmul]

private lemma mk_edgeCubeOne_sub_mem_boundaries {k : CubeKind} {G : _root_.Hypergraph V} {e : Set V}
    (he : e ∈ E(G)) {p u v : V} (hp : p ∈ e) (hu : u ∈ e) (hv : v ∈ e) :
    QuotientAddGroup.mk (Finsupp.single (edgeCubeOne k he hu hv) (1 : ℤ)) -
      (QuotientAddGroup.mk (Finsupp.single (edgeCubeOne k he hp hv) (1 : ℤ)) -
        QuotientAddGroup.mk (Finsupp.single (edgeCubeOne k he hp hu) (1 : ℤ))) ∈
      boundaries k 1 G := by
  let τ := edgeCubeTwo k he hp hu hv hv
  have hA0 : τ.faceA 0 = edgeCubeOne k he hp hv := by
    refine singularCubeOne_ext ?_ ?_ <;> simp [τ, edgeCubeTwo, edgeCubeOne]
  have hB0 : τ.faceB 0 = edgeCubeOne k he hu hv := by
    refine singularCubeOne_ext ?_ ?_ <;> simp [τ, edgeCubeTwo, edgeCubeOne]
  have hA1 : τ.faceA 1 = edgeCubeOne k he hp hu := by
    refine singularCubeOne_ext ?_ ?_ <;>
      simp [τ, edgeCubeTwo, edgeCubeOne, Fin.insertNth, Fin.succAboveCases]
  have hB1 : τ.faceB 1 = edgeCubeOne k he hv hv := by
    refine singularCubeOne_ext ?_ ?_ <;>
      simp [τ, edgeCubeTwo, edgeCubeOne, Fin.insertNth, Fin.succAboveCases]
  have hdeg : (QuotientAddGroup.mk (Finsupp.single (edgeCubeOne k he hv hv) (1 : ℤ)) :
      Chain k 1 G) = 0 :=
    mk_single_eq_zero_of_isDegenerate ⟨0, fun _ ↦ Subtype.ext (by simp [edgeCubeOne])⟩ 1
  refine ⟨QuotientAddGroup.mk (Finsupp.single τ 1), ?_⟩
  rw [boundaryAt_two_single, hA0, hB0, hA1, hB1]
  simp only [QuotientAddGroup.mk_add, QuotientAddGroup.mk_sub, hdeg, sub_zero]
  abel

/-- In a linear hypergraph `G`, the unique hyperedge in `E(G)` containing both endpoints of a
nondegenerate singular `(1, k)`-cube `σ`. -/
@[expose] noncomputable def edgeOfCube {k : CubeKind} {G : _root_.Hypergraph V} (_hG : G.IsLinear)
    (σ : NondegCube k 1 G) : E(G) :=
  ⟨(exists_edge_of_cubeOne σ.1).choose, (exists_edge_of_cubeOne σ.1).choose_spec.1⟩

/-- The `0`-endpoint of a nondegenerate singular `1`-cube `σ` lies in `edgeOfCube hG σ`. -/
theorem mem_edgeOfCube_zero {k : CubeKind} {G : _root_.Hypergraph V} (hG : G.IsLinear)
    (σ : NondegCube k 1 G) :
    (σ.1 ⟨fun _ ↦ 0, by simp⟩ : V) ∈ (edgeOfCube hG σ).1 :=
  (exists_edge_of_cubeOne σ.1).choose_spec.2.1

/-- The `1`-endpoint of a nondegenerate singular `1`-cube `σ` lies in `edgeOfCube hG σ`. -/
theorem mem_edgeOfCube_one {k : CubeKind} {G : _root_.Hypergraph V} (hG : G.IsLinear)
    (σ : NondegCube k 1 G) :
    (σ.1 ⟨fun _ ↦ 1, by simp⟩ : V) ∈ (edgeOfCube hG σ).1 :=
  (exists_edge_of_cubeOne σ.1).choose_spec.2.2

/-- Uniqueness of `edgeOfCube hG σ`: any hyperedge `e ∈ E(G)` containing both endpoints of `σ`
equals `edgeOfCube hG σ`. -/
theorem edgeOfCube_unique {k : CubeKind} {G : _root_.Hypergraph V} (hG : G.IsLinear)
    (σ : NondegCube k 1 G) {e : E(G)}
    (h0 : (σ.1 ⟨fun _ ↦ 0, by simp⟩ : V) ∈ e.1) (h1 : (σ.1 ⟨fun _ ↦ 1, by simp⟩ : V) ∈ e.1) :
    e = edgeOfCube hG σ :=
  Subtype.ext (IsLinear.eq_of_mem_of_mem hG e.2 (edgeOfCube hG σ).2 (nondeg_one_ne σ)
    h0 (mem_edgeOfCube_zero hG σ) h1 (mem_edgeOfCube_one hG σ))

/-- The edge-resolved difference homomorphism on normalized `1`-chains of a linear hypergraph,
sending each nondegenerate `1`-cube `σ` with unique supporting hyperedge `e = edgeOfCube hG σ`
to `e ↦ [σ(1)] - [σ(0)]`. -/
@[expose] noncomputable def edgeDiffMapOn {k : CubeKind} {G : _root_.Hypergraph V} (hG : G.IsLinear)
  :
    Chain k 1 G →+ (E(G) →₀ (V →₀ ℤ)) :=
  (Finsupp.liftAddHom fun σ : NondegCube k 1 G ↦
    zsmulHom (Finsupp.single (edgeOfCube hG σ)
      (Finsupp.single (σ.1 ⟨fun _ ↦ 1, by simp⟩ : V) (1 : ℤ) -
        Finsupp.single (σ.1 ⟨fun _ ↦ 0, by simp⟩ : V) (1 : ℤ)))).comp
    (chainEquivNondeg k 1 G).toAddMonoidHom

/-- The edge-resolved difference homomorphism `Chain .gamma 1 G →+ (E(G) →₀ (V →₀ ℤ))` for a linear
hypergraph `G`. -/
@[expose] noncomputable def edgeDiffMap {G : _root_.Hypergraph V} (hG : G.IsLinear) :
    Chain .gamma 1 G →+ (E(G) →₀ (V →₀ ℤ)) :=
  edgeDiffMapOn hG

lemma edgeDiffMap_def {G : _root_.Hypergraph V} (hG : G.IsLinear) :
    edgeDiffMap hG = edgeDiffMapOn hG := rfl

private lemma edgeDiffMapOn_mk_single_nondeg {k : CubeKind} {G : _root_.Hypergraph V}
    (hG : G.IsLinear)
    (σ : NondegCube k 1 G) (m : ℤ) :
    edgeDiffMapOn hG (QuotientAddGroup.mk (Finsupp.single σ.1 m)) =
      m • Finsupp.single (edgeOfCube hG σ)
        (Finsupp.single (σ.1 ⟨fun _ ↦ 1, by simp⟩ : V) (1 : ℤ) -
          Finsupp.single (σ.1 ⟨fun _ ↦ 0, by simp⟩ : V) (1 : ℤ)) := by
  have h1 : (QuotientAddGroup.mk (Finsupp.single σ.1 m) : Chain k 1 G) =
      (chainEquivNondeg k 1 G).symm (Finsupp.single σ m) := (chainEquivNondeg_symm_single σ m).symm
  rw [h1, edgeDiffMapOn, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
    AddEquiv.apply_symm_apply, Finsupp.liftAddHom_apply_single]
  rfl

private lemma edgeDiffMapOn_mk_single_of_mem_edge {k : CubeKind} {G : _root_.Hypergraph V}
    (hG : G.IsLinear) (σ : SingularCube k 1 G) {e : E(G)}
    (h0 : (σ ⟨fun _ ↦ 0, by simp⟩ : V) ∈ e.1) (h1 : (σ ⟨fun _ ↦ 1, by simp⟩ : V) ∈ e.1) :
    edgeDiffMapOn hG (QuotientAddGroup.mk (Finsupp.single σ (1 : ℤ))) =
      Finsupp.single e
        (Finsupp.single (σ ⟨fun _ ↦ 1, by simp⟩ : V) (1 : ℤ) -
          Finsupp.single (σ ⟨fun _ ↦ 0, by simp⟩ : V) (1 : ℤ)) := by
  by_cases hdeg : σ.IsDegenerate
  · rw [mk_single_eq_zero_of_isDegenerate hdeg, map_zero]
    obtain ⟨i, hi⟩ := hdeg
    have hi0 : i = 0 := Fin.eq_zero i
    subst hi0
    have h := congrArg Subtype.val (hi (fun _ ↦ 0))
    have ha : Function.update (fun _ : Fin 1 ↦ (0 : Fin 2)) 0 0 = fun _ ↦ 0 := by
      ext j; rw [Fin.eq_zero j]; simp
    have hb : Function.update (fun _ : Fin 1 ↦ (0 : Fin 2)) 0 1 = fun _ ↦ 1 := by
      ext j; rw [Fin.eq_zero j]; simp
    have heq : (σ ⟨fun _ ↦ 0, by simp⟩ : V) = σ ⟨fun _ ↦ 1, by simp⟩ := by simpa [ha, hb] using h
    rw [heq, sub_self, Finsupp.single_zero]
  · let τ : NondegCube k 1 G := ⟨σ, hdeg⟩
    rw [edgeDiffMapOn_mk_single_nondeg hG τ 1, one_zsmul, edgeOfCube_unique hG τ h0 h1]

/-- Evaluation of `edgeDiffMap hG` on the coset of a nondegenerate `(1, Γ)`-cube. -/
theorem edgeDiffMap_apply_nondeg {G : _root_.Hypergraph V} (hG : G.IsLinear)
    (σ : NondegCube .gamma 1 G) (m : ℤ) :
    edgeDiffMap hG ((chainEquivNondeg .gamma 1 G).symm (Finsupp.single σ m)) =
      m • Finsupp.single (edgeOfCube hG σ)
        (Finsupp.single (σ.1 ⟨fun _ ↦ 1, by simp⟩ : V) (1 : ℤ) -
          Finsupp.single (σ.1 ⟨fun _ ↦ 0, by simp⟩ : V) (1 : ℤ)) := by
  rw [chainEquivNondeg_symm_single, edgeDiffMap_def, edgeDiffMapOn_mk_single_nondeg]

private lemma edgeDiffMapOn_boundaryAt_eq_zero {k : CubeKind} {G : _root_.Hypergraph V}
    (hG : G.IsLinear)
    (hcub : ∀ σ : SingularCube k 2 G, ∃ e ∈ E(G), σ.rangeVertices ⊆ e) :
    (edgeDiffMapOn (k := k) hG).comp (boundaryAt k 1 G) = 0 := by
  refine AddMonoidHom.ext fun x ↦ QuotientAddGroup.induction_on x fun c ↦ ?_
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add _ _ ha hb =>
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.zero_apply] at ha hb ⊢
    rw [QuotientAddGroup.mk_add, map_add, map_add, ha, hb, add_zero]
  | single σ m =>
    have hs : (QuotientAddGroup.mk (Finsupp.single σ m) : Chain k 2 G) =
        m • QuotientAddGroup.mk (Finsupp.single σ (1 : ℤ)) := by
      rw [show Finsupp.single σ m = m • Finsupp.single σ (1 : ℤ) by simp, QuotientAddGroup.mk_zsmul]
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.zero_apply]
    rw [hs, map_zsmul, map_zsmul]
    suffices h1 : edgeDiffMapOn hG
        (boundaryAt k 1 G (QuotientAddGroup.mk (Finsupp.single σ (1 : ℤ)))) = 0 by
      rw [h1, zsmul_zero]
    obtain ⟨e, he, hsub⟩ := hcub σ
    let e' : E(G) := ⟨e, he⟩
    have hmem (v : V(cube k 2)) : (σ v : V) ∈ e'.1 :=
      hsub (Hom.mem_rangeVertices_iff.mpr ⟨v, rfl⟩)
    rw [boundaryAt_two_single]
    simp only [QuotientAddGroup.mk_add, QuotientAddGroup.mk_sub, map_add, map_sub]
    rw [edgeDiffMapOn_mk_single_of_mem_edge hG (σ.faceB 0) (e := e') (hmem _) (hmem _),
      edgeDiffMapOn_mk_single_of_mem_edge hG (σ.faceA 0) (e := e') (hmem _) (hmem _),
      edgeDiffMapOn_mk_single_of_mem_edge hG (σ.faceA 1) (e := e') (hmem _) (hmem _),
      edgeDiffMapOn_mk_single_of_mem_edge hG (σ.faceB 1) (e := e') (hmem _) (hmem _)]
    have hp00 : ((σ.faceA 0) ⟨fun _ ↦ 0, by simp⟩ : V) = (σ.faceA 1) ⟨fun _ ↦ 0, by simp⟩ :=
      congrArg (fun x ↦ (σ x : V)) (Subtype.ext (funext fun i ↦ by fin_cases i <;> rfl))
    have hp01 : ((σ.faceA 0) ⟨fun _ ↦ 1, by simp⟩ : V) = (σ.faceB 1) ⟨fun _ ↦ 0, by simp⟩ :=
      congrArg (fun x ↦ (σ x : V)) (Subtype.ext (funext fun i ↦ by fin_cases i <;> rfl))
    have hp10 : ((σ.faceB 0) ⟨fun _ ↦ 0, by simp⟩ : V) = (σ.faceA 1) ⟨fun _ ↦ 1, by simp⟩ :=
      congrArg (fun x ↦ (σ x : V)) (Subtype.ext (funext fun i ↦ by fin_cases i <;> rfl))
    have hp11 : ((σ.faceB 0) ⟨fun _ ↦ 1, by simp⟩ : V) = (σ.faceB 1) ⟨fun _ ↦ 1, by simp⟩ :=
      congrArg (fun x ↦ (σ x : V)) (Subtype.ext (funext fun i ↦ by fin_cases i <;> rfl))
    rw [hp00, hp01, hp10, hp11, ← Finsupp.single_sub, ← Finsupp.single_sub, ← Finsupp.single_add]
    convert Finsupp.single_zero e'; abel

/-- Kernel of `edgeDiffMapOn` equals `boundaries k 1 G` when `2`-cubes land in single edges. -/
theorem ker_edgeDiffMapOn_eq_boundaries {k : CubeKind} {G : _root_.Hypergraph V} (hG : G.IsLinear)
    (hcub : ∀ σ : SingularCube k 2 G, ∃ e ∈ E(G), σ.rangeVertices ⊆ e) :
    (edgeDiffMapOn (k := k) hG).ker = boundaries k 1 G := by
  classical
  apply le_antisymm
  · intro c hc
    rw [AddMonoidHom.mem_ker] at hc
    set f : NondegCube k 1 G →₀ ℤ := chainEquivNondeg k 1 G c
    have hc_eq : c = ∑ σ ∈ f.support, (f σ) •
        QuotientAddGroup.mk (Finsupp.single σ.1 (1 : ℤ)) := by
      apply (chainEquivNondeg k 1 G).injective
      change f = _
      rw [map_sum]
      conv_lhs => rw [← Finsupp.sum_single f, Finsupp.sum]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [map_zsmul, show (QuotientAddGroup.mk (Finsupp.single σ.1 (1 : ℤ)) : Chain k 1 G) =
        (chainEquivNondeg k 1 G).symm (Finsupp.single σ 1) from
          (chainEquivNondeg_symm_single σ 1).symm,
        AddEquiv.apply_symm_apply, Finsupp.smul_single, smul_eq_mul, mul_one]
    let suppE : Finset E(G) := f.support.image (edgeOfCube hG)
    have hneE : ∀ e ∈ suppE, e.1.Nonempty := fun e he ↦ by
      obtain ⟨σ, -, rfl⟩ := Finset.mem_image.mp he; exact ⟨_, mem_edgeOfCube_zero hG σ⟩
    let star (e : E(G)) (he : e.1.Nonempty) (v : V) (hv : v ∈ e.1) : Chain k 1 G :=
      QuotientAddGroup.mk (Finsupp.single (edgeCubeOne k e.2 he.choose_spec hv) 1)
    let diffTerm (σ : NondegCube k 1 G) : Chain k 1 G :=
      let e := edgeOfCube hG σ
      have he : e.1.Nonempty := ⟨_, mem_edgeOfCube_zero hG σ⟩
      star e he (σ.1 ⟨fun _ ↦ 1, by simp⟩ : V) (mem_edgeOfCube_one hG σ) -
        star e he (σ.1 ⟨fun _ ↦ 0, by simp⟩ : V) (mem_edgeOfCube_zero hG σ)
    have hmod : c - ∑ σ ∈ f.support, (f σ) • diffTerm σ ∈ boundaries k 1 G := by
      rw [hc_eq, ← Finset.sum_sub_distrib]
      refine sum_mem fun σ _ ↦ ?_
      have hsub := (zsmul_sub (QuotientAddGroup.mk (Finsupp.single σ.1 (1 : ℤ)) : Chain k 1 G)
        (diffTerm σ) (f σ)).symm
      rw [hsub]
      refine AddSubgroup.zsmul_mem _ ?_ _
      let e := edgeOfCube hG σ
      have he : e.1.Nonempty := ⟨_, mem_edgeOfCube_zero hG σ⟩
      have hσ_eq : σ.1 = edgeCubeOne k e.2 (mem_edgeOfCube_zero hG σ)
          (mem_edgeOfCube_one hG σ) := singularCubeOne_ext (by simp) (by simp)
      have hmem := mk_edgeCubeOne_sub_mem_boundaries (k := k) e.2 he.choose_spec
        (mem_edgeOfCube_zero hG σ) (mem_edgeOfCube_one hG σ)
      rwa [← hσ_eq] at hmem
    suffices hsum : ∑ σ ∈ f.support, (f σ) • diffTerm σ = 0 by simpa [hsum] using hmod
    rw [← Finset.sum_fiberwise_of_maps_to (g := edgeOfCube hG)
      (fun σ hσ ↦ Finset.mem_image_of_mem _ hσ)]
    refine Finset.sum_eq_zero fun e heE ↦ ?_
    have hne : e.1.Nonempty := hneE e heE
    let liftE : (V →₀ ℤ) →+ Chain k 1 G :=
      Finsupp.liftAddHom fun v ↦ if hv : v ∈ e.1 then zsmulHom (star e hne v hv) else 0
    have hlift_eq : ∀ σ ∈ f.support.filter (fun τ ↦ edgeOfCube hG τ = e),
        (f σ) • diffTerm σ =
          liftE (edgeDiffMapOn hG ((f σ) • QuotientAddGroup.mk (Finsupp.single σ.1 1)) e) := by
      intro σ hσ
      have heσ : edgeOfCube hG σ = e := (Finset.mem_filter.mp hσ).2
      have h0 : (σ.1 ⟨fun _ ↦ 0, by simp⟩ : V) ∈ e.1 := heσ ▸ mem_edgeOfCube_zero hG σ
      have h1 : (σ.1 ⟨fun _ ↦ 1, by simp⟩ : V) ∈ e.1 := heσ ▸ mem_edgeOfCube_one hG σ
      rw [map_zsmul, edgeDiffMapOn_mk_single_nondeg, one_zsmul, Finsupp.coe_smul, Pi.smul_apply,
        heσ, Finsupp.single_eq_same, map_zsmul]
      congr 1
      simp only [liftE, map_sub, Finsupp.liftAddHom_apply_single, dite_eq_left h1, dite_eq_left h0]
      change diffTerm σ = (1 : ℤ) • star e hne _ h1 - (1 : ℤ) • star e hne _ h0
      simp only [one_zsmul, diffTerm, heσ]
    rw [Finset.sum_congr rfl hlift_eq, ← map_sum]
    suffices hinner : (∑ σ ∈ f.support.filter (fun τ ↦ edgeOfCube hG τ = e),
        edgeDiffMapOn hG ((f σ) • QuotientAddGroup.mk (Finsupp.single σ.1 1)) e) = 0 by
      rw [hinner, map_zero]
    have htotal : (∑ σ ∈ f.support,
        edgeDiffMapOn hG ((f σ) • QuotientAddGroup.mk (Finsupp.single σ.1 1)) e) = 0 := by
      have : (∑ σ ∈ f.support,
          edgeDiffMapOn hG ((f σ) • QuotientAddGroup.mk (Finsupp.single σ.1 1))) e =
          (edgeDiffMapOn hG c) e := by conv_rhs => rw [hc_eq, map_sum]
      change (Finsupp.applyAddHom e) (∑ σ ∈ f.support,
          edgeDiffMapOn hG ((f σ) • QuotientAddGroup.mk (Finsupp.single σ.1 1))) = _ at this
      rw [map_sum] at this
      exact this.trans (by rw [hc]; rfl)
    rw [← htotal]
    refine Finset.sum_subset (Finset.filter_subset _ _) (fun σ hσ hnot ↦ ?_)
    have hne_e : edgeOfCube hG σ ≠ e := fun h ↦ hnot (Finset.mem_filter.mpr ⟨hσ, h⟩)
    rw [map_zsmul, edgeDiffMapOn_mk_single_nondeg, one_zsmul, Finsupp.coe_smul, Pi.smul_apply,
      Finsupp.single_eq_of_ne hne_e.symm, smul_zero]
  · rintro _ ⟨x, rfl⟩
    exact DFunLike.congr_fun (edgeDiffMapOn_boundaryAt_eq_zero hG hcub) x

/-- **Characterization of `B_1^Γ(G)` for linear hypergraphs.**
If `G.IsLinear`, then `(edgeDiffMap hG).ker = boundaries .gamma 1 G`. -/
theorem ker_edgeDiffMap_eq_boundaries {G : _root_.Hypergraph V} (hG : G.IsLinear) :
    (edgeDiffMap hG).ker = boundaries .gamma 1 G :=
  ker_edgeDiffMapOn_eq_boundaries hG (gammaCubeTwo_rangeVertices_subset_edge_of_isLinear hG)

/-- The additive subgroup of *linear edge-cycles* on `G`: finitely supported maps
`φ : E(G) →₀ (V →₀ ℤ)` supported inside each hyperedge, having zero vertex-weight sum on every
hyperedge, and summing to zero across all hyperedges. -/
@[expose] def linearEdgeCycles (G : _root_.Hypergraph V) : AddSubgroup (E(G) →₀ (V →₀ ℤ)) where
  carrier := {φ | (∀ e v, φ e v ≠ 0 → v ∈ e.1) ∧
    (∀ e, (φ e).sum (fun _ k ↦ k) = 0) ∧ φ.sum (fun _ g ↦ g) = 0}
  zero_mem' := ⟨fun _ _ h ↦ (h rfl).elim, fun _ ↦ by simp, by simp⟩
  add_mem' := by
    rintro φ ψ ⟨h1φ, h2φ, h3φ⟩ ⟨h1ψ, h2ψ, h3ψ⟩
    refine ⟨fun e v h ↦ ?_, fun e ↦ ?_, ?_⟩
    · by_cases hφ : φ e v = 0
      · exact h1ψ e v (by simpa [hφ] using h)
      · exact h1φ e v hφ
    · rw [Finsupp.add_apply, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
        h2φ e, h2ψ e, add_zero]
    · rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), h3φ, h3ψ, add_zero]
  neg_mem' := by
    rintro φ ⟨h1φ, h2φ, h3φ⟩
    refine ⟨fun e v h ↦ h1φ e v (by simpa using h), fun e ↦ ?_, ?_⟩
    · rw [Finsupp.neg_apply, Finsupp.sum_neg_index (fun _ ↦ rfl)]
      simp only [Finsupp.sum, Finset.sum_neg_distrib]
      rw [show ∑ x ∈ (φ e).support, φ e x = (φ e).sum (fun _ k ↦ k) from rfl, h2φ e, neg_zero]
    · rw [Finsupp.sum_neg_index (fun _ ↦ rfl)]
      simp only [Finsupp.sum, Finset.sum_neg_distrib]
      rw [show ∑ x ∈ φ.support, φ x = φ.sum (fun _ g ↦ g) from rfl, h3φ, neg_zero]

lemma linearEdgeCycles_def (G : _root_.Hypergraph V) :
    (linearEdgeCycles G : Set (E(G) →₀ (V →₀ ℤ))) =
      {φ | (∀ e v, φ e v ≠ 0 → v ∈ e.1) ∧
        (∀ e, (φ e).sum (fun _ k ↦ k) = 0) ∧ φ.sum (fun _ g ↦ g) = 0} := rfl

@[grind =] theorem mem_linearEdgeCycles_iff {G : _root_.Hypergraph V} {φ : E(G) →₀ (V →₀ ℤ)} :
    φ ∈ linearEdgeCycles G ↔
      (∀ e v, φ e v ≠ 0 → v ∈ e.1) ∧
      (∀ e, (φ e).sum (fun _ k ↦ k) = 0) ∧ φ.sum (fun _ g ↦ g) = 0 := Iff.rfl

private noncomputable def evalZero {k : CubeKind} (G : _root_.Hypergraph V) :
    Chain k 0 G →+ (V →₀ ℤ) :=
  QuotientAddGroup.lift (degenSubgroup k 0 G)
    (Finsupp.liftAddHom fun σ : SingularCube k 0 G ↦
      zsmulHom (Finsupp.single (σ ⟨Fin.elim0, by simp⟩ : V) (1 : ℤ)))
    fun c hc ↦ by
      rw [degenSubgroup_zero, AddSubgroup.mem_bot] at hc; subst hc; exact map_zero _

private lemma evalZero_injective {k : CubeKind} (G : _root_.Hypergraph V) :
    Function.Injective (evalZero (k := k) G) := by
  classical
  refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
  induction x using QuotientAddGroup.induction_on with | _ c =>
  rw [QuotientAddGroup.eq_zero_iff, degenSubgroup_zero, AddSubgroup.mem_bot]
  ext σ
  have huniq : ∀ τ : SingularCube k 0 G,
      (τ ⟨Fin.elim0, by simp⟩ : V) = (σ ⟨Fin.elim0, by simp⟩ : V) ↔ τ = σ := fun τ ↦
    ⟨fun h ↦ by
      ext v
      have hv : v = ⟨Fin.elim0, by simp⟩ := Subtype.ext (Subsingleton.elim _ _)
      subst hv; exact h, fun h ↦ h ▸ rfl⟩
  have hval := DFunLike.congr_fun hx (σ ⟨Fin.elim0, by simp⟩ : V)
  have hsum : ∀ r : RawChain k 0 G,
      (evalZero (k := k) G (QuotientAddGroup.mk r)) (σ ⟨Fin.elim0, by simp⟩ : V) = r σ := by
    intro r
    induction r using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => rw [QuotientAddGroup.mk_add, map_add, Finsupp.add_apply, ha, hb]; rfl
    | single τ m =>
      have hev : evalZero (k := k) G (QuotientAddGroup.mk (Finsupp.single τ m)) =
          m • Finsupp.single (τ ⟨Fin.elim0, by simp⟩ : V) (1 : ℤ) := by
        simp [evalZero]
      rw [hev, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply,
        Finsupp.single_apply]
      by_cases h : τ = σ
      · subst h; simp
      · simp [h, (huniq τ).not.mpr h]
  rwa [hsum c] at hval

private noncomputable def sumEdgesHom (G : _root_.Hypergraph V) : (E(G) →₀ (V →₀ ℤ)) →+ (V →₀ ℤ) :=
  Finsupp.liftAddHom fun _ ↦ AddMonoidHom.id (V →₀ ℤ)

private lemma sumEdgesHom_apply (G : _root_.Hypergraph V) (φ : E(G) →₀ (V →₀ ℤ)) :
    sumEdgesHom G φ = φ.sum (fun _ g ↦ g) := by
  induction φ using Finsupp.induction_linear with
  | zero => simp
  | add _ _ ha hb => rw [map_add, ha, hb, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
  | single e g => simp [sumEdgesHom]

private lemma sumEdgesHom_comp_edgeDiffMapOn {k : CubeKind} {G : _root_.Hypergraph V}
    (hG : G.IsLinear) :
    (sumEdgesHom G).comp (edgeDiffMapOn (k := k) hG) = (evalZero G).comp (boundaryAt k 0 G) := by
  refine AddMonoidHom.ext fun x ↦ QuotientAddGroup.induction_on x fun c ↦ ?_
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add _ _ ha hb =>
    simp only [AddMonoidHom.comp_apply] at ha hb ⊢
    rw [QuotientAddGroup.mk_add, map_add, map_add, map_add, map_add, ha, hb]
  | single σ m =>
    have hs : (QuotientAddGroup.mk (Finsupp.single σ m) : Chain k 1 G) =
        m • QuotientAddGroup.mk (Finsupp.single σ (1 : ℤ)) := by
      rw [show Finsupp.single σ m = m • Finsupp.single σ (1 : ℤ) by simp, QuotientAddGroup.mk_zsmul]
    simp only [AddMonoidHom.comp_apply]
    rw [hs, map_zsmul, map_zsmul, map_zsmul, map_zsmul]
    congr 1
    obtain ⟨e, he, h0, h1⟩ := exists_edge_of_cubeOne σ
    rw [edgeDiffMapOn_mk_single_of_mem_edge hG σ (e := ⟨e, he⟩) h0 h1,
      sumEdgesHom_apply, Finsupp.sum_single_index rfl, boundaryAt_mk, rawBoundary_single_one,
      Fin.sum_univ_one]
    simp only [Fin.val_zero, zero_add, pow_one, neg_one_zsmul, neg_sub]
    rw [QuotientAddGroup.mk_sub, map_sub]
    have hev0 (τ : SingularCube k 0 G) :
        evalZero G (QuotientAddGroup.mk (Finsupp.single τ (1 : ℤ))) =
          Finsupp.single (τ ⟨Fin.elim0, by simp⟩ : V) (1 : ℤ) := by
      simp [evalZero]
    rw [hev0, hev0, SingularCube.faceA_apply, SingularCube.faceB_apply]
    have hb : (⟨Fin.insertNth (α := fun _ ↦ Fin 2) 0 1 Fin.elim0,
        cube_vertexSet k 1 ▸ Set.mem_univ _⟩ : V(cube k 1)) = ⟨fun _ ↦ 1, by simp⟩ :=
      Subtype.ext (funext fun i ↦ by rw [Fin.eq_zero i]; rfl)
    have ha : (⟨Fin.insertNth (α := fun _ ↦ Fin 2) 0 0 Fin.elim0,
        cube_vertexSet k 1 ▸ Set.mem_univ _⟩ : V(cube k 1)) = ⟨fun _ ↦ 0, by simp⟩ :=
      Subtype.ext (funext fun i ↦ by rw [Fin.eq_zero i]; rfl)
    rw [hb, ha]

/-- `edgeDiffMapOn hG` maps `1`-cycles into `linearEdgeCycles G`. -/
theorem edgeDiffMapOn_mem_linearEdgeCycles {k : CubeKind} {G : _root_.Hypergraph V}
    (hG : G.IsLinear) {z : Chain k 1 G} (hz : z ∈ cycles k 1 G) :
    edgeDiffMapOn hG z ∈ linearEdgeCycles G := by
  classical
  have h12 : ∀ r : RawChain k 1 G,
      (∀ e v, edgeDiffMapOn hG (QuotientAddGroup.mk r) e v ≠ 0 → v ∈ e.1) ∧
      (∀ e, (edgeDiffMapOn hG (QuotientAddGroup.mk r) e).sum (fun _ m ↦ m) = 0) := by
    intro r
    induction r using Finsupp.induction_linear with
    | zero => exact ⟨fun _ _ h ↦ (by simp at h), fun _ ↦ by simp⟩
    | add a b ha hb =>
      rw [QuotientAddGroup.mk_add, map_add]
      refine ⟨fun e v hv ↦ ?_, fun e ↦ ?_⟩
      · by_cases hA : edgeDiffMapOn hG (QuotientAddGroup.mk a) e v = 0
        · exact hb.1 e v (by simpa [hA] using hv)
        · exact ha.1 e v hA
      · rw [Finsupp.add_apply, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
          ha.2 e, hb.2 e, add_zero]
    | single σ m =>
      have hs : (QuotientAddGroup.mk (Finsupp.single σ m) : Chain k 1 G) =
          m • QuotientAddGroup.mk (Finsupp.single σ (1 : ℤ)) := by
        rw [show Finsupp.single σ m = m • Finsupp.single σ (1 : ℤ) by simp,
          QuotientAddGroup.mk_zsmul]
      rw [hs, map_zsmul]
      obtain ⟨e₀, he₀, h0, h1⟩ := exists_edge_of_cubeOne σ
      let e' : E(G) := ⟨e₀, he₀⟩
      rw [edgeDiffMapOn_mk_single_of_mem_edge hG σ (e := e') h0 h1]
      refine ⟨fun e v hv ↦ ?_, fun e ↦ ?_⟩
      · rw [Finsupp.coe_smul, Pi.smul_apply, Finsupp.single_apply] at hv
        by_cases hee : e' = e
        · subst hee
          simp only [↓reduceIte, Finsupp.coe_smul, Pi.smul_apply, Finsupp.sub_apply,
            Finsupp.single_apply, smul_eq_mul] at hv
          by_cases hv1 : (σ ⟨fun _ ↦ 1, by simp⟩ : V) = v
          · exact hv1 ▸ h1
          · by_cases hv0 : (σ ⟨fun _ ↦ 0, by simp⟩ : V) = v
            · exact hv0 ▸ h0
            · simp [hv1, hv0] at hv
        · simp [hee] at hv
      · rw [Finsupp.coe_smul, Pi.smul_apply, Finsupp.single_apply]
        by_cases hee : e' = e
        · subst hee
          simp only [↓reduceIte]
          have hsub : (m • (Finsupp.single (σ ⟨fun _ ↦ 1, by simp⟩ : V) (1 : ℤ) -
              Finsupp.single (σ ⟨fun _ ↦ 0, by simp⟩ : V) (1 : ℤ))) =
              Finsupp.single (σ ⟨fun _ ↦ 1, by simp⟩ : V) m +
                Finsupp.single (σ ⟨fun _ ↦ 0, by simp⟩ : V) (-m) := by
            ext v; simp [sub_eq_add_neg]
          rw [hsub, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
            Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl, add_neg_cancel]
        · simp [hee]
  have h12z : (∀ e v, edgeDiffMapOn hG z e v ≠ 0 → v ∈ e.1) ∧
      (∀ e, (edgeDiffMapOn hG z e).sum (fun _ m ↦ m) = 0) :=
    QuotientAddGroup.induction_on z h12
  refine ⟨h12z.1, h12z.2, ?_⟩
  rw [← sumEdgesHom_apply, ← AddMonoidHom.comp_apply, sumEdgesHom_comp_edgeDiffMapOn,
    AddMonoidHom.comp_apply]
  have hz0 : boundaryAt k 0 G z = 0 := hz
  rw [hz0, map_zero]

private lemma edgeDiffMapOn_surj_linearEdgeCycles {k : CubeKind} {G : _root_.Hypergraph V}
    (hG : G.IsLinear) (φ : linearEdgeCycles G) :
    ∃ z : cycles k 1 G, edgeDiffMapOn hG z.1 = φ.1 := by
  classical
  obtain ⟨h1, h2, h3⟩ := mem_linearEdgeCycles_iff.mp φ.2
  have hbuild : ∀ e : E(G), e ∈ φ.1.support →
      ∃ c : Chain k 1 G, edgeDiffMapOn hG c = Finsupp.single e (φ.1 e) := by
    intro e he
    have hne : (φ.1 e).support.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty, Finsupp.support_eq_empty] at h
      exact (Finsupp.mem_support_iff.mp he) h
    obtain ⟨p, hp⟩ := hne
    have hp_mem : p ∈ e.1 := h1 e p (Finsupp.mem_support_iff.mp hp)
    refine ⟨∑ v : (φ.1 e).support,
        (φ.1 e v.1) • QuotientAddGroup.mk
          (Finsupp.single (edgeCubeOne k e.2 hp_mem
            (h1 e v.1 (Finsupp.mem_support_iff.mp v.2))) (1 : ℤ)), ?_⟩
    rw [map_sum]
    have hterm : ∀ v : (φ.1 e).support,
        edgeDiffMapOn hG ((φ.1 e v.1) • QuotientAddGroup.mk
          (Finsupp.single (edgeCubeOne k e.2 hp_mem
            (h1 e v.1 (Finsupp.mem_support_iff.mp v.2))) (1 : ℤ))) =
        Finsupp.single e (Finsupp.single v.1 (φ.1 e v.1) - Finsupp.single p (φ.1 e v.1)) := by
      intro v
      rw [map_zsmul, edgeDiffMapOn_mk_single_of_mem_edge hG _ (e := e)
        (by simp [hp_mem]) (by simp [h1 e v.1 (Finsupp.mem_support_iff.mp v.2)])]
      simp only [edgeCubeOne_one, edgeCubeOne_zero, Finsupp.smul_single, smul_sub, smul_eq_mul,
        mul_one]
    simp only [hterm]
    have hsum_single :
        (∑ v : (φ.1 e).support, Finsupp.single e
          (Finsupp.single v.1 (φ.1 e v.1) - Finsupp.single p (φ.1 e v.1))) =
        Finsupp.single e (∑ v : (φ.1 e).support,
          (Finsupp.single v.1 (φ.1 e v.1) - Finsupp.single p (φ.1 e v.1))) :=
      (map_sum (Finsupp.singleAddHom e) _ _).symm
    rw [hsum_single, Finset.sum_sub_distrib]
    have hfirst : (∑ v : (φ.1 e).support, Finsupp.single v.1 (φ.1 e v.1)) = φ.1 e := by
      rw [Finset.sum_coe_sort (φ.1 e).support (fun v ↦ Finsupp.single v (φ.1 e v))]
      exact Finsupp.sum_single (φ.1 e)
    have hsecond : (∑ v : (φ.1 e).support, Finsupp.single p (φ.1 e v.1)) = 0 := by
      rw [Finset.sum_coe_sort (φ.1 e).support (fun v ↦ Finsupp.single p (φ.1 e v))]
      have hmap : (∑ v ∈ (φ.1 e).support, Finsupp.single p (φ.1 e v)) =
          Finsupp.singleAddHom p (∑ v ∈ (φ.1 e).support, φ.1 e v) :=
        (map_sum (Finsupp.singleAddHom p) (fun v ↦ φ.1 e v) (φ.1 e).support).symm
      rw [hmap, show ∑ v ∈ (φ.1 e).support, φ.1 e v = (φ.1 e).sum (fun _ m ↦ m) from rfl,
        h2 e, map_zero]
    rw [hfirst, hsecond, sub_zero]
  let c : Chain k 1 G := ∑ e : φ.1.support, (hbuild e.1 e.2).choose
  have hc_map : edgeDiffMapOn hG c = φ.1 := by
    simp only [c, map_sum]
    have hspec (e : φ.1.support) := (hbuild e.1 e.2).choose_spec
    simp only [hspec]
    rw [Finset.sum_coe_sort φ.1.support (fun e ↦ Finsupp.single e (φ.1 e))]
    exact Finsupp.sum_single φ.1
  have hcyc : c ∈ cycles k 1 G := by
    change boundaryAt k 0 G c = 0
    refine evalZero_injective G ?_
    rw [map_zero, ← AddMonoidHom.comp_apply, ← sumEdgesHom_comp_edgeDiffMapOn hG,
      AddMonoidHom.comp_apply, hc_map, sumEdgesHom_apply, h3]
  exact ⟨⟨c, hcyc⟩, hc_map⟩

/-- Exact characterization `Homology k 1 G ≃+ linearEdgeCycles G` when singular `2`-cubes land in
single hyperedges. -/
@[expose] noncomputable def linearHomologyOneEquivOfCubeTwo {k : CubeKind} {G : _root_.Hypergraph V}
    (hG : G.IsLinear) (hcub : ∀ σ : SingularCube k 2 G, ∃ e ∈ E(G), σ.rangeVertices ⊆ e) :
    Homology k 1 G ≃+ linearEdgeCycles G := by
  let ψ : cycles k 1 G →+ linearEdgeCycles G :=
    { toFun := fun z ↦ ⟨edgeDiffMapOn hG z.1, edgeDiffMapOn_mem_linearEdgeCycles hG z.2⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _) }
  have hker : ψ.ker = (boundaries k 1 G).addSubgroupOf (cycles k 1 G) := by
    ext z
    simp only [AddMonoidHom.mem_ker, AddSubgroup.mem_addSubgroupOf, ψ, AddMonoidHom.coe_mk,
      ZeroHom.coe_mk, Subtype.ext_iff, ZeroMemClass.coe_zero]
    rw [← ker_edgeDiffMapOn_eq_boundaries hG hcub, AddMonoidHom.mem_ker]
  have hsurj : Function.Surjective ψ := fun φ ↦ by
    obtain ⟨z, hz⟩ := edgeDiffMapOn_surj_linearEdgeCycles (k := k) hG φ
    exact ⟨z, Subtype.ext hz⟩
  exact (QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective ψ hsurj)

/-- **Exact characterization of `H_1^Γ(G)` for linear hypergraphs.**
If `G.IsLinear`, then `Homology .gamma 1 G ≃+ linearEdgeCycles G`. -/
@[expose] noncomputable def linearHomologyOneGammaEquiv {G : _root_.Hypergraph V} (hG : G.IsLinear)
  :
    Homology .gamma 1 G ≃+ linearEdgeCycles G :=
  linearHomologyOneEquivOfCubeTwo hG (gammaCubeTwo_rangeVertices_subset_edge_of_isLinear hG)

/-- Applying `linearHomologyOneGammaEquiv hG` to `[z]` yields `edgeDiffMap hG z`. -/
theorem linearHomologyOneGammaEquiv_apply_mk {G : _root_.Hypergraph V} (hG : G.IsLinear)
    (z : cycles .gamma 1 G) :
    (linearHomologyOneGammaEquiv hG (QuotientAddGroup.mk z) : E(G) →₀ (V →₀ ℤ)) =
      edgeDiffMap hG z.1 := rfl

end LinearEdgeCharacterization

section CubeComparisonsAndTriangleFreeTimes

variable {V : Type*}

/-- Canonical isomorphism between `0`-dimensional test hypercubes `cube k₁ 0` and `cube k₂ 0`. -/
@[expose] def cubeZeroIso (k₁ k₂ : CubeKind) : (cube k₁ 0).Iso (cube k₂ 0) where
  toEquiv := Equiv.subtypeEquivRight fun _ ↦ by simp
  map_edgeSet' := by
    ext e
    simp only [Set.mem_image, cube_zero_edgeSet, Set.mem_singleton_iff]
    have hmap : mapSet (Equiv.subtypeEquivRight (p := fun _ : Fin 0 → Fin 2 ↦ _ ∈ V(cube k₁ 0))
        (q := fun _ ↦ _ ∈ V(cube k₂ 0)) (fun _ ↦ by simp)) Set.univ = Set.univ := by
      ext x; simp only [Set.mem_univ, iff_true]
      exact (val_mem_mapSet_iff _ ⟨x, by simp⟩).mpr (Set.mem_univ _)
    exact ⟨fun ⟨_, rfl, h⟩ ↦ h.symm.trans hmap, fun h ↦ ⟨Set.univ, rfl, hmap.trans h.symm⟩⟩

/-- Canonical isomorphism between `1`-dimensional test hypercubes `cube k₁ 1` and `cube k₂ 1`. -/
@[expose] def cubeOneIso (k₁ k₂ : CubeKind) : (cube k₁ 1).Iso (cube k₂ 1) where
  toEquiv := Equiv.subtypeEquivRight fun _ ↦ by simp
  map_edgeSet' := by
    ext e
    simp only [Set.mem_image, cube_one_edgeSet, Set.mem_singleton_iff]
    have hmap : mapSet (Equiv.subtypeEquivRight (p := fun _ : Fin 1 → Fin 2 ↦ _ ∈ V(cube k₁ 1))
        (q := fun _ ↦ _ ∈ V(cube k₂ 1)) (fun _ ↦ by simp)) Set.univ = Set.univ := by
      ext x; simp only [Set.mem_univ, iff_true]
      exact (val_mem_mapSet_iff _ ⟨x, by simp⟩).mpr (Set.mem_univ _)
    exact ⟨fun ⟨_, rfl, h⟩ ↦ h.symm.trans hmap, fun h ↦ ⟨Set.univ, rfl, hmap.trans h.symm⟩⟩

/-- Equivalence of singular cubes induced by an isomorphism of test hypercubes. -/
@[expose] def singularCubeEquivOfIso {k₁ k₂ : CubeKind} {n : ℕ} {G : _root_.Hypergraph V}
    (φ : (cube k₁ n).Iso (cube k₂ n)) : SingularCube k₁ n G ≃ SingularCube k₂ n G where
  toFun σ := σ.comp (Hom.ofIso φ.symm)
  invFun τ := τ.comp (Hom.ofIso φ)
  left_inv σ := by ext v; simp
  right_inv τ := by ext v; simp

/-- Canonical chain isomorphism `Chain k₁ n G ≃+ Chain k₂ n G` induced by a coordinate-preserving
isomorphism `(cube k₁ n).Iso (cube k₂ n)`. -/
@[expose] noncomputable def chainEquivOfCubeIso {k₁ k₂ : CubeKind} {n : ℕ} (G : _root_.Hypergraph V)
    (φ : (cube k₁ n).Iso (cube k₂ n))
    (hφ : ∀ v : V(cube k₁ n), (φ.toEquiv v : Fin n → Fin 2) = v.1) :
    Chain k₁ n G ≃+ Chain k₂ n G := by
  have hφ_symm : ∀ v : V(cube k₂ n), (φ.symm.toEquiv v : Fin n → Fin 2) = v.1 := fun v ↦ by
    simpa using (hφ (φ.symm.toEquiv v)).symm
  have hdeg_iff : ∀ σ : SingularCube k₁ n G,
      (singularCubeEquivOfIso φ σ).IsDegenerate ↔ σ.IsDegenerate := fun σ ↦
    exists_congr fun i ↦ forall_congr' fun v ↦ by
      simp only [singularCubeEquivOfIso, Equiv.coe_fn_mk, Hom.comp_apply, Hom.ofIso_apply]
      rw [show φ.symm.toEquiv ⟨Function.update v i 0, cube_vertexSet k₂ n ▸ Set.mem_univ _⟩ =
            ⟨Function.update v i 0, cube_vertexSet k₁ n ▸ Set.mem_univ _⟩ from
          Subtype.ext (hφ_symm _),
        show φ.symm.toEquiv ⟨Function.update v i 1, cube_vertexSet k₂ n ▸ Set.mem_univ _⟩ =
            ⟨Function.update v i 1, cube_vertexSet k₁ n ▸ Set.mem_univ _⟩ from
          Subtype.ext (hφ_symm _)]
  let eRaw : RawChain k₁ n G ≃+ RawChain k₂ n G := Finsupp.domCongr (singularCubeEquivOfIso φ)
  have hsub : ∀ c : RawChain k₁ n G, c ∈ degenSubgroup k₁ n G ↔ eRaw c ∈ degenSubgroup k₂ n G := by
    intro c; simp only [mem_degenSubgroup_iff_forall]
    refine ⟨fun h τ hτ ↦ ?_, fun h σ hσ ↦ ?_⟩
    · have hτ' : ¬ ((singularCubeEquivOfIso φ).symm τ).IsDegenerate := fun hd ↦ hτ <| by
        simpa using (hdeg_iff ((singularCubeEquivOfIso φ).symm τ)).mpr hd
      simpa [eRaw] using h ((singularCubeEquivOfIso φ).symm τ) hτ'
    · simpa [eRaw] using h (singularCubeEquivOfIso φ σ) (fun hd ↦ hσ ((hdeg_iff σ).mp hd))
  exact QuotientAddGroup.congr (degenSubgroup k₁ n G) (degenSubgroup k₂ n G) eRaw (by
    ext c; simp only [AddSubgroup.mem_map]
    exact ⟨fun ⟨a, ha, h⟩ ↦ h ▸ (hsub a).mp ha,
      fun hc ↦ ⟨eRaw.symm c, (hsub (eRaw.symm c)).mpr (by simpa using hc), by simp⟩⟩)

/-- Canonical isomorphism `Chain k₁ 0 G ≃+ Chain k₂ 0 G` on normalized `0`-chains. -/
@[expose] noncomputable def chainZeroEquiv (k₁ k₂ : CubeKind) (G : _root_.Hypergraph V) :
    Chain k₁ 0 G ≃+ Chain k₂ 0 G :=
  chainEquivOfCubeIso G (cubeZeroIso k₁ k₂) fun _ ↦ rfl

/-- Canonical isomorphism `Chain k₁ 1 G ≃+ Chain k₂ 1 G` on normalized `1`-chains. -/
@[expose] noncomputable def chainOneEquiv (k₁ k₂ : CubeKind) (G : _root_.Hypergraph V) :
    Chain k₁ 1 G ≃+ Chain k₂ 1 G :=
  chainEquivOfCubeIso G (cubeOneIso k₁ k₂) fun _ ↦ rfl

/-- Identity-on-vertices morphism `Hom (cube .box 2) (cube .times 2)`. -/
@[expose] def cubeTwoBoxToTimes : Hom (cube .box 2) (cube .times 2) where
  toFun v := ⟨v.1, Set.mem_univ _⟩
  map_edge' e he := by
    obtain ⟨u, v, hdist, rfl⟩ := (mem_boxCube_edgeSet_iff_hammingDist (by decide)).mp he
    have huv : u ≠ v := fun h ↦ by subst h; simp at hdist
    refine ⟨{u, v}, mem_timesCube_edgeSet_iff.mpr (Or.inr ⟨by decide, u, v, huv, rfl⟩),
      fun _ hw ↦ by obtain ⟨_, hx, rfl⟩ := mem_mapVertexSet_iff.mp hw; exact hx⟩

/-- Evaluating `cubeTwoBoxToTimes` returns the underlying binary tuple. -/
theorem cubeTwoBoxToTimes_apply (v : V(cube .box 2)) :
    (cubeTwoBoxToTimes v : Fin 2 → Fin 2) = v.1 := rfl

/-- Identity-on-vertices morphism `Hom (cube .times 2) (cube .gamma 2)`. -/
@[expose] def cubeTwoTimesToGamma : Hom (cube .times 2) (cube .gamma 2) where
  toFun v := ⟨v.1, Set.mem_univ _⟩
  map_edge' e he := by
    rcases mem_timesCube_edgeSet_iff.mp he with ⟨h0, -⟩ | ⟨-, u, v, -, rfl⟩
    · exact ((by decide : (2 : ℕ) ≠ 0) h0).elim
    · obtain ⟨e', he', hu', hv'⟩ := gammaCube_adj_iff_hammingDist.mpr
        (by simpa using hammingDist_le_card_fintype (x := u) (y := v))
      refine ⟨e', he', fun _ hw ↦ by
        obtain ⟨_, hx, rfl⟩ := mem_mapVertexSet_iff.mp hw
        rcases hx with rfl | rfl <;> assumption⟩

/-- Evaluating `cubeTwoTimesToGamma` returns the underlying binary tuple. -/
theorem cubeTwoTimesToGamma_apply (v : V(cube .times 2)) :
    (cubeTwoTimesToGamma v : Fin 2 → Fin 2) = v.1 := rfl

private lemma chainZeroEquiv_boundaryAt_one (k₁ k₂ : CubeKind) (G : _root_.Hypergraph V)
    (x : Chain k₁ 1 G) :
    chainZeroEquiv k₁ k₂ G (boundaryAt k₁ 0 G x) =
      boundaryAt k₂ 0 G (chainOneEquiv k₁ k₂ G x) := by
  induction x using QuotientAddGroup.induction_on with | _ c =>
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add _ _ ha hb =>
    rw [QuotientAddGroup.mk_add, map_add, map_add, map_add, map_add, ha, hb]
  | single σ m =>
    have hs : (QuotientAddGroup.mk (Finsupp.single σ m) : Chain k₁ 1 G) =
        m • QuotientAddGroup.mk (Finsupp.single σ (1 : ℤ)) := by
      rw [show Finsupp.single σ m = m • Finsupp.single σ (1 : ℤ) by simp, QuotientAddGroup.mk_zsmul]
    rw [hs, map_zsmul, map_zsmul, map_zsmul, map_zsmul]
    congr 1
    rw [boundaryAt_mk]
    change QuotientAddGroup.mk
        (Finsupp.domCongr (singularCubeEquivOfIso (cubeZeroIso k₁ k₂))
          (rawBoundary k₁ 0 G (Finsupp.single σ 1))) =
      boundaryAt k₂ 0 G (QuotientAddGroup.mk
        (Finsupp.domCongr (singularCubeEquivOfIso (cubeOneIso k₁ k₂)) (Finsupp.single σ 1)))
    rw [boundaryAt_mk]
    apply congrArg QuotientAddGroup.mk
    rw [Finsupp.domCongr_apply, Finsupp.domCongr_apply, Finsupp.equivMapDomain_single,
      rawBoundary_single_one, rawBoundary_single_one,
      Fin.sum_univ_one, Fin.sum_univ_one]
    simp only [Fin.val_zero, zero_add, pow_one, neg_one_zsmul, neg_sub]
    have hB : singularCubeEquivOfIso (cubeZeroIso k₁ k₂) (σ.faceB 0) =
        (singularCubeEquivOfIso (cubeOneIso k₁ k₂) σ).faceB 0 := by ext x; rfl
    have hA : singularCubeEquivOfIso (cubeZeroIso k₁ k₂) (σ.faceA 0) =
        (singularCubeEquivOfIso (cubeOneIso k₁ k₂) σ).faceA 0 := by ext x; rfl
    classical
    ext v
    simp only [Finsupp.sub_apply, Finsupp.equivMapDomain_apply, Finsupp.single_apply,
      Equiv.eq_symm_apply, hB, hA]

/-- Image of `1`-boundaries under `chainOneEquiv k₁ k₂ G` lies in `boundaries k₂ 1 G` when
there is a coordinate-preserving morphism `Hom (cube k₂ 2) (cube k₁ 2)`. -/
theorem chainOneEquiv_boundaries_le {k₁ k₂ : CubeKind} (G : _root_.Hypergraph V)
    (ι : Hom (cube k₂ 2) (cube k₁ 2))
    (hι : ∀ v : V(cube k₂ 2), (ι v : Fin 2 → Fin 2) = v.1) :
    (boundaries k₁ 1 G).map (chainOneEquiv k₁ k₂ G).toAddMonoidHom ≤ boundaries k₂ 1 G := by
  rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
  induction x using QuotientAddGroup.induction_on with | _ c =>
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add _ _ ha hb => rw [QuotientAddGroup.mk_add, map_add, map_add]; exact add_mem ha hb
  | single σ m =>
    have hs : (QuotientAddGroup.mk (Finsupp.single σ m) : Chain k₁ 2 G) =
        m • QuotientAddGroup.mk (Finsupp.single σ (1 : ℤ)) := by
      rw [show Finsupp.single σ m = m • Finsupp.single σ (1 : ℤ) by simp, QuotientAddGroup.mk_zsmul]
    rw [hs, map_zsmul, map_zsmul]
    refine AddSubgroup.zsmul_mem _ ?_ _
    refine ⟨QuotientAddGroup.mk (Finsupp.single (σ.comp ι) (1 : ℤ)), ?_⟩
    symm
    rw [AddEquiv.coe_toAddMonoidHom, boundaryAt_mk, boundaryAt_mk]
    change QuotientAddGroup.mk
        (Finsupp.domCongr (singularCubeEquivOfIso (cubeOneIso k₁ k₂))
          (rawBoundary k₁ 1 G (Finsupp.single σ 1))) =
      QuotientAddGroup.mk (rawBoundary k₂ 1 G (Finsupp.single (σ.comp ι) 1))
    apply congrArg QuotientAddGroup.mk
    rw [rawBoundary_single_one, rawBoundary_single_one, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Fin.val_zero, zero_add, pow_one, neg_one_zsmul, neg_sub, Fin.val_one, Nat.reduceAdd,
      even_two, Even.neg_pow, one_pow, one_zsmul, map_add, map_sub, Finsupp.domCongr_apply,
      Finsupp.equivMapDomain_single]
    have hfaceA (i : Fin 2) :
        singularCubeEquivOfIso (cubeOneIso k₁ k₂) (σ.faceA i) =
          SingularCube.faceA i (σ.comp ι) := by
      ext v
      exact congrArg (fun x ↦ (σ x : V)) (Subtype.ext (hι (faceInclusion k₂ 1 i 0 v)).symm)
    have hfaceB (i : Fin 2) :
        singularCubeEquivOfIso (cubeOneIso k₁ k₂) (σ.faceB i) =
          SingularCube.faceB i (σ.comp ι) := by
      ext v
      exact congrArg (fun x ↦ (σ x : V)) (Subtype.ext (hι (faceInclusion k₂ 1 i 1 v)).symm)
    rw [hfaceA 0, hfaceB 0, hfaceA 1, hfaceB 1]

/-- Comparison homomorphism `Homology k₁ 1 G →+ Homology k₂ 1 G` induced by a coordinate-preserving
morphism `Hom (cube k₂ 2) (cube k₁ 2)`. -/
@[expose] noncomputable def homologyOneCompareOfHom {k₁ k₂ : CubeKind} (G : _root_.Hypergraph V)
    (ι : Hom (cube k₂ 2) (cube k₁ 2))
    (hι : ∀ v : V(cube k₂ 2), (ι v : Fin 2 → Fin 2) = v.1) :
    Homology k₁ 1 G →+ Homology k₂ 1 G :=
  let cycMap : cycles k₁ 1 G →+ cycles k₂ 1 G :=
    { toFun := fun z ↦ ⟨chainOneEquiv k₁ k₂ G z.1, by
        change boundaryAt k₂ 0 G (chainOneEquiv k₁ k₂ G z.1) = 0
        rw [← chainZeroEquiv_boundaryAt_one, show boundaryAt k₁ 0 G z.1 = 0 from z.2, map_zero]⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _) }
  QuotientAddGroup.map ((boundaries k₁ 1 G).addSubgroupOf (cycles k₁ 1 G))
    ((boundaries k₂ 1 G).addSubgroupOf (cycles k₂ 1 G)) cycMap fun z hz ↦
      chainOneEquiv_boundaries_le G ι hι ⟨z.1, hz, rfl⟩

private lemma homologyOneCompareOfHom_surjective {k₁ k₂ : CubeKind} (G : _root_.Hypergraph V)
    (ι : Hom (cube k₂ 2) (cube k₁ 2))
    (hι : ∀ v : V(cube k₂ 2), (ι v : Fin 2 → Fin 2) = v.1) :
    Function.Surjective (homologyOneCompareOfHom G ι hι) := by
  intro q; induction q using QuotientAddGroup.induction_on with | _ z =>
  have hcyc : (chainOneEquiv k₁ k₂ G).symm z.1 ∈ cycles k₁ 1 G := by
    change boundaryAt k₁ 0 G ((chainOneEquiv k₁ k₂ G).symm z.1) = 0
    apply (chainZeroEquiv k₁ k₂ G).injective
    rw [chainZeroEquiv_boundaryAt_one, AddEquiv.apply_symm_apply, map_zero]; exact z.2
  exact ⟨QuotientAddGroup.mk ⟨(chainOneEquiv k₁ k₂ G).symm z.1, hcyc⟩,
    congrArg QuotientAddGroup.mk (Subtype.ext (AddEquiv.apply_symm_apply _ _))⟩

/-- Canonical comparison homomorphism `H_1^Γ(G) →+ H_1^×(G)`. -/
@[expose] noncomputable def homologyOneGammaToTimes (G : _root_.Hypergraph V) :
    Homology .gamma 1 G →+ Homology .times 1 G :=
  homologyOneCompareOfHom G cubeTwoTimesToGamma cubeTwoTimesToGamma_apply

/-- The canonical comparison map `homologyOneGammaToTimes G : H_1^Γ(G) →+ H_1^×(G)` is
surjective. -/
theorem homologyOneGammaToTimes_surjective (G : _root_.Hypergraph V) :
    Function.Surjective (homologyOneGammaToTimes G) :=
  homologyOneCompareOfHom_surjective G cubeTwoTimesToGamma cubeTwoTimesToGamma_apply

/-- Canonical comparison homomorphism `H_1^×(G) →+ H_1^□(G)`. -/
@[expose] noncomputable def homologyOneTimesToBox (G : _root_.Hypergraph V) :
    Homology .times 1 G →+ Homology .box 1 G :=
  homologyOneCompareOfHom G cubeTwoBoxToTimes cubeTwoBoxToTimes_apply

/-- The canonical comparison map `homologyOneTimesToBox G : H_1^×(G) →+ H_1^□(G)` is
surjective. -/
theorem homologyOneTimesToBox_surjective (G : _root_.Hypergraph V) :
    Function.Surjective (homologyOneTimesToBox G) :=
  homologyOneCompareOfHom_surjective G cubeTwoBoxToTimes cubeTwoBoxToTimes_apply

/-- Canonical comparison homomorphism `H_1^Γ(G) →+ H_1^□(G)`. -/
@[expose] noncomputable def homologyOneGammaToBox (G : _root_.Hypergraph V) :
    Homology .gamma 1 G →+ Homology .box 1 G :=
  homologyOneCompareOfHom G (cubeTwoTimesToGamma.comp cubeTwoBoxToTimes) fun _ ↦ rfl

/-- The canonical comparison map `homologyOneGammaToBox G : H_1^Γ(G) →+ H_1^□(G)` is
surjective. -/
theorem homologyOneGammaToBox_surjective (G : _root_.Hypergraph V) :
    Function.Surjective (homologyOneGammaToBox G) :=
  homologyOneCompareOfHom_surjective G (cubeTwoTimesToGamma.comp cubeTwoBoxToTimes) fun _ ↦ rfl

private lemma timesCubeTwo_not_three_distinct {G : _root_.Hypergraph V}
    (htri : G.primalGraph.CliqueFree 3) (σ : SingularCube .times 2 G)
    {x y z : V(cube .times 2)}
    (hxy : (σ x : V) ≠ (σ y : V)) (hyz : (σ y : V) ≠ (σ z : V)) (hxz : (σ x : V) ≠ (σ z : V)) :
    False := by
  classical
  have hadj : ∀ u w : V(cube .times 2), (σ u : V) ≠ (σ w : V) →
      G.primalGraph.Adj (σ u : V) (σ w : V) := fun u w hne ↦
    primalGraph_adj.mpr ⟨hne, σ.map_adj (timesCube_adj 2 u.1 w.1) u.2 w.2⟩
  let s : Finset V := {(σ x : V), (σ y : V), (σ z : V)}
  have hs_card : s.card = 3 := by
    rw [Finset.card_insert_of_notMem (by aesop),
      Finset.card_insert_of_notMem (by aesop), Finset.card_singleton]
  have hs_clique : G.primalGraph.IsClique (s : Set V) := by
    intro a ha b hb hab
    simp only [s, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    · exact (hab rfl).elim
    · exact hadj x y hxy
    · exact hadj x z hxz
    · exact (hadj x y hxy).symm
    · exact (hab rfl).elim
    · exact hadj y z hyz
    · exact (hadj x z hxz).symm
    · exact (hadj y z hyz).symm
    · exact (hab rfl).elim
  exact htri s ⟨hs_clique, hs_card⟩

/-- If `G` is linear and `G.primalGraph` is triangle-free (`CliqueFree 3`), then every singular
`(2, ×)`-cube `σ : SingularCube .times 2 G` has its vertex range contained in a single hyperedge
of `G`. -/
theorem timesCubeTwo_rangeVertices_subset_edge_of_isLinear_cliqueFree {G : _root_.Hypergraph V}
    (_hG : G.IsLinear) (htri : G.primalGraph.CliqueFree 3) (σ : SingularCube .times 2 G) :
    ∃ e ∈ E(G), σ.rangeVertices ⊆ e := by
  let v0 : V(cube .times 2) := ⟨pt2 0 0, Set.mem_univ _⟩
  by_cases hconst : ∀ w : V(cube .times 2), (σ w : V) = σ v0
  · obtain ⟨e, he, hsub⟩ := σ.map_edge (mem_timesCube_edgeSet_iff.mpr
      (Or.inr ⟨by decide, pt2 0 0, pt2 1 0, by decide, rfl⟩))
    have hv0 : (σ v0 : V) ∈ e := hsub (mem_mapVertexSet_iff.mpr ⟨v0, Or.inl rfl, rfl⟩)
    exact ⟨e, he, fun _ hu ↦ by
      obtain ⟨w, rfl⟩ := Hom.mem_rangeVertices_iff.mp hu; rw [hconst w]; exact hv0⟩
  · push Not at hconst
    obtain ⟨v1, hv1⟩ := hconst
    obtain ⟨e, he, h0e, h1e⟩ := σ.map_adj (timesCube_adj 2 v0.1 v1.1) v0.2 v1.2
    refine ⟨e, he, fun _ hu ↦ ?_⟩
    obtain ⟨w, rfl⟩ := Hom.mem_rangeVertices_iff.mp hu
    by_cases hw0 : (σ w : V) = σ v0
    · exact hw0 ▸ h0e
    · by_cases hw1 : (σ w : V) = σ v1
      · exact hw1 ▸ h1e
      · exact (timesCubeTwo_not_three_distinct htri σ hv1.symm (Ne.symm hw1) (Ne.symm hw0)).elim

/-- Exact characterization `H_1^×(G) ≃+ linearEdgeCycles G` when `G` is linear and `G.primalGraph`
is triangle-free. -/
@[expose] noncomputable def linearHomologyOneTimesEquiv {G : _root_.Hypergraph V}
    (hG : G.IsLinear) (htri : G.primalGraph.CliqueFree 3) :
    Homology .times 1 G ≃+ linearEdgeCycles G :=
  linearHomologyOneEquivOfCubeTwo hG
    (timesCubeTwo_rangeVertices_subset_edge_of_isLinear_cliqueFree hG htri)

/-- Isomorphism `H_1^×(G) ≃+ H_1^Γ(G)` when `G` is linear and `G.primalGraph` is triangle-free. -/
@[expose] noncomputable def homologyOneTimesEquivGamma {G : _root_.Hypergraph V}
    (hG : G.IsLinear) (htri : G.primalGraph.CliqueFree 3) :
    Homology .times 1 G ≃+ Homology .gamma 1 G :=
  (linearHomologyOneTimesEquiv hG htri).trans (linearHomologyOneGammaEquiv hG).symm

end CubeComparisonsAndTriangleFreeTimes

end PaperLib.Hypergraph
