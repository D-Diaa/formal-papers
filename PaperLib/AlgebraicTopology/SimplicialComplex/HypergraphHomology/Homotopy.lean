module

public import PaperLib.AlgebraicTopology.SimplicialComplex.HypergraphHomology.ChainComplex

/-!
# Dimension, Connectivity, Additivity, and Box-Homotopy Invariance for Hypergraph Homology

Establishes the basic Eilenberg--Steenrod-style axioms for cubical singular hypergraph homology
(empty, edgeless, and single-edge hypergraphs; degree-zero connectivity via `s`-connectedness;
disjoint-union additivity) together with the prism chain homotopy proving homotopy invariance of
$\Box$-homology.

## Main definitions

- **Augmentation and cones**: `PaperLib.Hypergraph.rawAugmentation`,
  `PaperLib.Hypergraph.augmentation`, `PaperLib.Hypergraph.homologyZeroEquivOfKer`,
  `PaperLib.Hypergraph.homCubeOfMemEdge`, `PaperLib.Hypergraph.constCube`,
  `PaperLib.Hypergraph.coneCube`, `PaperLib.Hypergraph.zeroCubeOfMem`.
- **Connectivity and additivity equivalences**:
  `PaperLib.Hypergraph.homologyZeroEquivOfMemEdgeSetUniv`,
  `PaperLib.Hypergraph.homologyZeroEquivOfEdgeSetSingleton`,
  `PaperLib.Hypergraph.homologyZeroEquivOfReachable`,
  `PaperLib.Hypergraph.homologyZeroEquivOfIsSConnectedOne`,
  `PaperLib.Hypergraph.homologyZeroEquivOfIsSConnected`,
  `PaperLib.Hypergraph.homologyZeroEquivOfIsConnected`,
  `PaperLib.Hypergraph.homologyAdditivityOfChainEquiv`,
  `PaperLib.Hypergraph.chainAdditivityInv`, `PaperLib.Hypergraph.chainAdditivityEquiv`,
  `PaperLib.Hypergraph.homologyAdditivityEquiv`,
  `PaperLib.Hypergraph.homologyAdditivityEquivOfSubhypergraphs`.
- **Prism homotopy operators**: `PaperLib.Hypergraph.sliceHom`, `PaperLib.Hypergraph.prismCube`,
  `PaperLib.Hypergraph.prismRawHom`, `PaperLib.Hypergraph.prismChainHom`, and
  `PaperLib.Hypergraph.HomotopyEquiv.homologyBoxEquiv`.

## Main results

- `PaperLib.Hypergraph.subsingleton_homology_of_vertexSet_empty`,
  `PaperLib.Hypergraph.subsingleton_homology_of_edgeSet_empty`,
  `PaperLib.Hypergraph.subsingleton_homology_bot`, `PaperLib.Hypergraph.cone_contractible`,
  `PaperLib.Hypergraph.subsingleton_homology_succ_of_edgeSet_singleton`,
  `PaperLib.Hypergraph.chainAdditivityInv_bijective`,
  `PaperLib.Hypergraph.boundaryAt_comp_prismChainHom_zero`,
  `PaperLib.Hypergraph.boundaryAt_comp_prismChainHom_succ`,
  `PaperLib.Hypergraph.homologyMap_eq_of_isHomotopicSteps`,
  `PaperLib.Hypergraph.homologyMap_eq_of_isHomotopic`, and
  `PaperLib.Hypergraph.IsHomotopyEquiv.nonempty_homologyBoxEquiv`.

## References

- H. Barcelo, V. Capraro, J. A. White, *Discrete homology theory for metric spaces*,
  Bull. Lond. Math. Soc. **46** (2014), no. 5, 889–905, `doi:10.1112/blms/bdu043`.
- S. Eilenberg, N. E. Steenrod, *Foundations of Algebraic Topology*,
  Princeton University Press (1952), `doi:10.1515/9781400877492`.
- A. Hatcher, *Algebraic Topology*, Cambridge University Press (2002), ISBN `0-521-79540-0`.
- W. S. Massey, *A Basic Course in Algebraic Topology*, GTM 127, Springer (1991),
  `doi:10.1007/978-1-4939-9063-4`.
-/

public section

namespace PaperLib.Hypergraph

open _root_.Hypergraph
open scoped Finset

section DimensionConnectivityAndAdditivity

variable {V : Type*}

private lemma edgeSet_cube_nonempty (k : CubeKind) (n : ℕ) : E(cube k n).Nonempty := by
  obtain ⟨e, he, -⟩ :=
    (noIsolatedVertices_iff_exists_mem_edgeSet.mp (noIsolatedVertices_cube k n))
      (fun _ ↦ 0) (by simp)
  exact ⟨e, he⟩

/-- If `V(G) = ∅`, then `G` admits no singular `(n, k)`-hypercubes. -/
theorem isEmpty_singularCube_of_vertexSet_empty {k : CubeKind} {n : ℕ} {G : _root_.Hypergraph V}
    (hV : V(G) = ∅) : IsEmpty (SingularCube k n G) :=
  ⟨fun σ ↦ Set.eq_empty_iff_forall_notMem.mp hV _ (σ ⟨fun _ ↦ 0, by simp⟩).2⟩

/-- If `E(G) = ∅`, then `G` admits no singular `(n, k)`-hypercubes. -/
theorem isEmpty_singularCube_of_edgeSet_empty {k : CubeKind} {n : ℕ} {G : _root_.Hypergraph V}
    (hE : E(G) = ∅) : IsEmpty (SingularCube k n G) :=
  ⟨fun σ ↦ by
    obtain ⟨e, he⟩ := edgeSet_cube_nonempty k n
    obtain ⟨e', he', -⟩ := σ.map_edge he
    rw [hE] at he'; exact he'⟩

private theorem subsingleton_chain_of_isEmpty {k : CubeKind} {n : ℕ} {G : _root_.Hypergraph V}
    (h : IsEmpty (SingularCube k n G)) : Subsingleton (Chain k n G) := by
  refine ⟨fun x y ↦ ?_⟩
  induction x using QuotientAddGroup.induction_on with | _ a =>
  induction y using QuotientAddGroup.induction_on with | _ b =>
  exact congrArg QuotientAddGroup.mk (Finsupp.ext fun σ ↦ (h.false σ).elim)

private theorem subsingleton_homology_of_subsingleton_chain {k : CubeKind} {n : ℕ}
    {G : _root_.Hypergraph V} (h : Subsingleton (Chain k n G)) : Subsingleton (Homology k n G) := by
  refine ⟨fun x y ↦ ?_⟩
  induction x using QuotientAddGroup.induction_on with | _ a =>
  induction y using QuotientAddGroup.induction_on with | _ b =>
  exact congrArg QuotientAddGroup.mk (Subtype.ext (h.elim _ _))

/-- If `V(G) = ∅`, then `Chain k n G` is subsingleton. -/
theorem subsingleton_chain_of_vertexSet_empty {k : CubeKind} {n : ℕ} {G : _root_.Hypergraph V}
    (hV : V(G) = ∅) : Subsingleton (Chain k n G) :=
  subsingleton_chain_of_isEmpty (isEmpty_singularCube_of_vertexSet_empty hV)

/-- If `V(G) = ∅`, then `Homology k n G` is subsingleton. -/
theorem subsingleton_homology_of_vertexSet_empty {k : CubeKind} {n : ℕ} {G : _root_.Hypergraph V}
    (hV : V(G) = ∅) : Subsingleton (Homology k n G) :=
  subsingleton_homology_of_subsingleton_chain (subsingleton_chain_of_vertexSet_empty hV)

/-- If `E(G) = ∅`, then `Chain k n G` is subsingleton. -/
theorem subsingleton_chain_of_edgeSet_empty {k : CubeKind} {n : ℕ} {G : _root_.Hypergraph V}
    (hE : E(G) = ∅) : Subsingleton (Chain k n G) :=
  subsingleton_chain_of_isEmpty (isEmpty_singularCube_of_edgeSet_empty hE)

/-- If `E(G) = ∅`, then `Homology k n G` is subsingleton. -/
theorem subsingleton_homology_of_edgeSet_empty {k : CubeKind} {n : ℕ} {G : _root_.Hypergraph V}
    (hE : E(G) = ∅) : Subsingleton (Homology k n G) :=
  subsingleton_homology_of_subsingleton_chain (subsingleton_chain_of_edgeSet_empty hE)

/-- For the empty hypergraph `⊥`, `Chain k n ⊥` is subsingleton. -/
theorem subsingleton_chain_bot (k : CubeKind) (n : ℕ) :
    Subsingleton (Chain k n (⊥ : _root_.Hypergraph V)) :=
  subsingleton_chain_of_vertexSet_empty rfl

/-- For the empty hypergraph `⊥`, `Homology k n ⊥` is subsingleton. -/
theorem subsingleton_homology_bot (k : CubeKind) (n : ℕ) :
    Subsingleton (Homology k n (⊥ : _root_.Hypergraph V)) :=
  subsingleton_homology_of_vertexSet_empty rfl

/-- Raw augmentation `ε : Q_0^*(G) →+ ℤ` summing coefficients of singular `0`-cubes. -/
@[expose] noncomputable def rawAugmentation (k : CubeKind) (G : _root_.Hypergraph V)
  : RawChain k 0 G →+ ℤ :=
  Finsupp.liftAddHom fun _ ↦ AddMonoidHom.id ℤ

lemma rawAugmentation_def (k : CubeKind) (G : _root_.Hypergraph V) :
    rawAugmentation k G = Finsupp.liftAddHom fun _ ↦ AddMonoidHom.id ℤ := rfl

@[simp] theorem rawAugmentation_single {k : CubeKind} {G : _root_.Hypergraph V}
    (σ : SingularCube k 0 G) (m : ℤ) :
    rawAugmentation k G (Finsupp.single σ m) = m := by
  simp [rawAugmentation_def]

/-- Degree-`0` augmentation `ε : C_0^*(G) →+ ℤ`. -/
@[expose] noncomputable def augmentation (k : CubeKind) (G : _root_.Hypergraph V)
  : Chain k 0 G →+ ℤ :=
  QuotientAddGroup.lift (degenSubgroup k 0 G) (rawAugmentation k G) fun _ hc ↦ by
    rw [degenSubgroup_zero] at hc; subst hc; simp

lemma augmentation_def (k : CubeKind) (G : _root_.Hypergraph V) :
    augmentation k G = QuotientAddGroup.lift (degenSubgroup k 0 G) (rawAugmentation k G)
      (fun _ hc ↦ by rw [degenSubgroup_zero] at hc; subst hc; simp) := rfl

@[simp] theorem augmentation_mk {k : CubeKind} {G : _root_.Hypergraph V} (c : RawChain k 0 G) :
    augmentation k G (QuotientAddGroup.mk c) = rawAugmentation k G c := rfl

/-- Evaluating `augmentation` on a generator `Finsupp.single σ m` yields `m`. -/
theorem augmentation_mk_single {k : CubeKind} {G : _root_.Hypergraph V}
    (σ : SingularCube k 0 G) (m : ℤ) :
    augmentation k G (QuotientAddGroup.mk (Finsupp.single σ m)) = m := by
  simp

/-- Augmentation vanishes on `1`-boundaries: `ε ∘ ∂_1 = 0`. -/
theorem augmentation_comp_boundaryAt (k : CubeKind) (G : _root_.Hypergraph V) :
    (augmentation k G).comp (boundaryAt k 0 G) = 0 := by
  refine AddMonoidHom.ext fun x ↦ ?_
  induction x using QuotientAddGroup.induction_on with | _ c =>
  rw [AddMonoidHom.comp_apply, boundaryAt_mk, augmentation_mk, AddMonoidHom.zero_apply]
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add _ _ ha hb => simp [ha, hb]
  | single σ m =>
    rw [rawBoundary_single, Fin.sum_univ_one]
    simp

/-- Degree-zero homology equivalence `H_0^*(G) ≃+ ℤ` from a basepoint `0`-cube and `ker ε ≤ B_0`. -/
@[expose] noncomputable def homologyZeroEquivOfKer (k : CubeKind) (G : _root_.Hypergraph V)
    (σ₀ : SingularCube k 0 G) (hker : (augmentation k G).ker ≤ boundaries k 0 G) :
    Homology k 0 G ≃+ ℤ := by
  let x₀ : Chain k 0 G := QuotientAddGroup.mk (Finsupp.single σ₀ 1)
  have hx₀ : augmentation k G x₀ = 1 := augmentation_mk_single σ₀ 1
  let toFun : Homology k 0 G →+ ℤ :=
    QuotientAddGroup.lift ((boundaries k 0 G).addSubgroupOf (cycles k 0 G))
      ((augmentation k G).comp (cycles k 0 G).subtype) <| by
      rintro z ⟨w, hw⟩
      change augmentation k G z.1 = 0
      change boundaryAt k 0 G w = z.1 at hw
      rw [← hw]
      exact DFunLike.congr_fun (augmentation_comp_boundaryAt k G) w
  let invFun : ℤ →+ Homology k 0 G :=
    { toFun := fun m ↦ m • (QuotientAddGroup.mk (⟨x₀, by simp⟩ : cycles k 0 G) : Homology k 0 G)
      map_zero' := zero_zsmul _
      map_add' := fun _ _ ↦ add_zsmul _ _ _ }
  refine AddMonoidHom.toAddEquiv toFun invFun ?_ ?_
  · refine AddMonoidHom.ext fun q ↦ ?_
    induction q using QuotientAddGroup.induction_on with | _ z =>
    rcases z with ⟨z, hz⟩
    change (augmentation k G z) •
        (QuotientAddGroup.mk (⟨x₀, by simp⟩ : cycles k 0 G) : Homology k 0 G) =
      QuotientAddGroup.mk ⟨z, hz⟩
    rw [← QuotientAddGroup.mk_zsmul, eq_comm, QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
    refine hker ?_
    change augmentation k G (-z + augmentation k G z • x₀) = 0
    simp [hx₀]
  · refine AddMonoidHom.ext fun m ↦ ?_
    change toFun (m • (QuotientAddGroup.mk (⟨x₀, by simp⟩ : cycles k 0 G) : Homology k 0 G)) = m
    rw [map_zsmul]
    change m • augmentation k G x₀ = m
    simp [hx₀]

/-- Singular cube taking all values inside a single hyperedge `e ∈ E(G)`. -/
@[expose] def homCubeOfMemEdge (k : CubeKind) (m : ℕ) {G : _root_.Hypergraph V} {e : Set V}
    (he : e ∈ E(G)) (f : (Fin m → Fin 2) → V(G)) (hf : ∀ v, (f v : V) ∈ e) :
    SingularCube k m G where
  toFun v := f v.1
  map_edge' _ _ := ⟨e, he, fun _ hw ↦ by
    obtain ⟨v, -, rfl⟩ := mem_mapVertexSet_iff.mp hw; exact hf v.1⟩

/-- Constant singular `m`-cube at a vertex `v₀` belonging to a hyperedge `e ∈ E(G)`. -/
@[expose] def constCube (k : CubeKind) (m : ℕ) {G : _root_.Hypergraph V} {e : Set V}
    (he : e ∈ E(G)) (v₀ : V(G)) (hv₀ : v₀.1 ∈ e) : SingularCube k m G :=
  homCubeOfMemEdge k m he (fun _ ↦ v₀) (fun _ ↦ hv₀)

private lemma isDegenerate_constCube {k : CubeKind} {m : ℕ} {G : _root_.Hypergraph V} {e : Set V}
    (he : e ∈ E(G)) (v₀ : V(G)) (hv₀ : v₀.1 ∈ e) :
    (constCube k (m + 1) he v₀ hv₀).IsDegenerate :=
  ⟨0, fun _ ↦ rfl⟩

/-- Cone extension of a singular `n`-cube inside a single hyperedge `e ∈ E(G)`. -/
@[expose] def coneCube {k : CubeKind} {n : ℕ} {G : _root_.Hypergraph V} {e : Set V}
    (he : e ∈ E(G)) (v₀ : V(G)) (hv₀ : v₀.1 ∈ e)
    (σ : SingularCube k n G) (hσ : ∀ x, (σ x : V) ∈ e) : SingularCube k (n + 1) G :=
  homCubeOfMemEdge k (n + 1) he
    (fun x ↦ if x 0 = 0 then v₀ else σ ⟨Fin.tail x, by simp⟩)
    (fun x ↦ by split_ifs; exacts [hv₀, hσ _])

private lemma coneCube_faceA_zero {k : CubeKind} {n : ℕ} {G : _root_.Hypergraph V} {e : Set V}
    (he : e ∈ E(G)) (v₀ : V(G)) (hv₀ : v₀.1 ∈ e)
    (σ : SingularCube k n G) (hσ : ∀ x, (σ x : V) ∈ e) :
    (coneCube he v₀ hv₀ σ hσ).faceA 0 = constCube k n he v₀ hv₀ := by
  ext v; simp [SingularCube.faceA_apply, coneCube, constCube, homCubeOfMemEdge, Fin.insertNth_zero']

private lemma coneCube_faceB_zero {k : CubeKind} {n : ℕ} {G : _root_.Hypergraph V} {e : Set V}
    (he : e ∈ E(G)) (v₀ : V(G)) (hv₀ : v₀.1 ∈ e)
    (σ : SingularCube k n G) (hσ : ∀ x, (σ x : V) ∈ e) :
    (coneCube he v₀ hv₀ σ hσ).faceB 0 = σ := by
  ext v; simp [SingularCube.faceB_apply, coneCube, homCubeOfMemEdge, Fin.insertNth_zero']

private lemma insertNth_succ_eq_cons_tail {n : ℕ} (i : Fin (n + 1)) (b : Fin 2)
    (x : Fin (n + 1) → Fin 2) :
    Fin.insertNth (α := fun _ ↦ Fin 2) i.succ b x =
      Fin.cons (x 0) (Fin.insertNth (α := fun _ ↦ Fin 2) i b (Fin.tail x)) := by
  calc Fin.insertNth (α := fun _ ↦ Fin 2) i.succ b x
      = Fin.insertNth (α := fun _ ↦ Fin 2) i.succ b (Fin.cons (x 0) (Fin.tail x)) := by
        rw [Fin.cons_self_tail]
    _ = Fin.cons (x 0) (Fin.insertNth (α := fun _ ↦ Fin 2) i b (Fin.tail x)) :=
        Fin.insertNth_succ_cons i b (x 0) (Fin.tail x)

private lemma coneCube_faceA_succ {k : CubeKind} {n : ℕ} {G : _root_.Hypergraph V} {e : Set V}
    (he : e ∈ E(G)) (v₀ : V(G)) (hv₀ : v₀.1 ∈ e)
    (σ : SingularCube k (n + 1) G) (hσ : ∀ x, (σ x : V) ∈ e) (i : Fin (n + 1))
    (hA : ∀ x, (σ.faceA i x : V) ∈ e) :
    (coneCube he v₀ hv₀ σ hσ).faceA i.succ = coneCube he v₀ hv₀ (σ.faceA i) hA := by
  ext v
  rw [Hom.toFun_eq_coe, Hom.toFun_eq_coe, SingularCube.faceA_apply]
  simp only [coneCube, homCubeOfMemEdge, Hom.coe_mk, insertNth_succ_eq_cons_tail, Fin.cons_zero,
    Fin.tail_cons]
  split_ifs
  · rfl
  · exact congrArg Subtype.val (SingularCube.faceA_apply i σ ⟨Fin.tail v.1, by simp⟩).symm

private lemma coneCube_faceB_succ {k : CubeKind} {n : ℕ} {G : _root_.Hypergraph V} {e : Set V}
    (he : e ∈ E(G)) (v₀ : V(G)) (hv₀ : v₀.1 ∈ e)
    (σ : SingularCube k (n + 1) G) (hσ : ∀ x, (σ x : V) ∈ e) (i : Fin (n + 1))
    (hB : ∀ x, (σ.faceB i x : V) ∈ e) :
    (coneCube he v₀ hv₀ σ hσ).faceB i.succ = coneCube he v₀ hv₀ (σ.faceB i) hB := by
  ext v
  rw [Hom.toFun_eq_coe, Hom.toFun_eq_coe, SingularCube.faceB_apply]
  simp only [coneCube, homCubeOfMemEdge, Hom.coe_mk, insertNth_succ_eq_cons_tail, Fin.cons_zero,
    Fin.tail_cons]
  split_ifs
  · rfl
  · exact congrArg Subtype.val (SingularCube.faceB_apply i σ ⟨Fin.tail v.1, by simp⟩).symm

/-- Cone acyclicity when every singular cube maps into a single hyperedge `e ∈ E(G)`:
`H_0^*(G) ≃+ ℤ` and `H_{n+1}^*(G)` is subsingleton for all `n`. -/
theorem cone_contractible {k : CubeKind} {G : _root_.Hypergraph V} {e : Set V}
    (he : e ∈ E(G)) (v₀ : V(G)) (hv₀ : v₀.1 ∈ e)
    (hall : ∀ m (σ : SingularCube k m G) (x : V(cube k m)), (σ x : V) ∈ e) :
    Nonempty (Homology k 0 G ≃+ ℤ) ∧ ∀ n, Subsingleton (Homology k (n + 1) G) := by
  let coneRaw (m : ℕ) : RawChain k m G →+ RawChain k (m + 1) G :=
    Finsupp.mapDomain.addMonoidHom fun σ ↦ coneCube he v₀ hv₀ σ (hall m σ)
  have hcone_deg (m : ℕ) {c : RawChain k m G} (hc : c ∈ degenSubgroup k m G) :
      coneRaw m c ∈ degenSubgroup k (m + 1) G := by
    induction hc using AddSubgroup.closure_induction with
    | mem _ hx =>
      obtain ⟨σ, hσ, rfl⟩ := hx
      cases m with
      | zero => exact (SingularCube.not_isDegenerate_zero σ hσ).elim
      | succ m' =>
        obtain ⟨j, hj⟩ := (SingularCube.isDegenerate_iff_exists_faceA_eq_faceB σ).mp hσ
        simp only [coneRaw, Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapDomain_single]
        rw [degenSubgroup_def]
        refine AddSubgroup.subset_closure ⟨coneCube he v₀ hv₀ σ (hall (m' + 1) σ), ?_, rfl⟩
        refine SingularCube.isDegenerate_of_faceA_eq_faceB (i := j.succ) ?_
        rw [coneCube_faceA_succ he v₀ hv₀ σ _ j (hall m' (σ.faceA j)),
          coneCube_faceB_succ he v₀ hv₀ σ _ j (hall m' (σ.faceB j))]
        congr 1
    | zero => simp
    | add _ _ _ _ ha hb => simpa using add_mem ha hb
    | neg _ _ ha => simpa using neg_mem ha
  let coneChain (m : ℕ) : Chain k m G →+ Chain k (m + 1) G :=
    QuotientAddGroup.map (degenSubgroup k m G) (degenSubgroup k (m + 1) G) (coneRaw m)
      (fun _ hc ↦ hcone_deg m hc)
  have hconeChain_mk (m : ℕ) (r : RawChain k m G) :
      coneChain m (QuotientAddGroup.mk r) = QuotientAddGroup.mk (coneRaw m r) := rfl
  have h0 : ∀ c : Chain k 0 G, boundaryAt k 0 G (coneChain 0 c) =
      c - (augmentation k G c) •
        QuotientAddGroup.mk (Finsupp.single (constCube k 0 he v₀ hv₀) (1 : ℤ)) := by
    intro c; induction c using QuotientAddGroup.induction_on with | _ r =>
    induction r using Finsupp.induction_linear with
    | zero => simp
    | add _ _ ha hb =>
      simp only [QuotientAddGroup.mk_add, map_add, add_zsmul] at *; rw [ha, hb]; abel
    | single σ q =>
      rw [hconeChain_mk, boundaryAt_mk, augmentation_mk_single]
      simp only [coneRaw, Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapDomain_single]
      rw [rawBoundary_single, Fin.sum_univ_one, coneCube_faceA_zero, coneCube_faceB_zero]
      simp only [Fin.val_zero, zero_add, pow_one, neg_one_zsmul, neg_sub]
      rw [smul_sub, QuotientAddGroup.mk_sub, ← QuotientAddGroup.mk_zsmul]
      have hs : q • Finsupp.single σ (1 : ℤ) = Finsupp.single σ q := by simp
      rw [hs]
  have hsucc (m : ℕ) : ∀ c : Chain k (m + 1) G,
      boundaryAt k (m + 1) G (coneChain (m + 1) c) + coneChain m (boundaryAt k m G c) = c := by
    intro c; induction c using QuotientAddGroup.induction_on with | _ r =>
    induction r using Finsupp.induction_linear with
    | zero => simp
    | add _ _ ha hb =>
      simp only [QuotientAddGroup.mk_add, map_add] at *
      rw [add_add_add_comm, ha, hb]
    | single σ q =>
      have h1 : boundaryAt k (m + 1) G (coneChain (m + 1) (QuotientAddGroup.mk
            (Finsupp.single σ q))) +
          coneChain m (boundaryAt k m G (QuotientAddGroup.mk (Finsupp.single σ q))) =
        QuotientAddGroup.mk (rawBoundary k (m + 1) G
            (Finsupp.single (coneCube he v₀ hv₀ σ (hall (m + 1) σ)) q)) +
          QuotientAddGroup.mk (coneRaw m (rawBoundary k m G (Finsupp.single σ q))) := by
        rw [hconeChain_mk, boundaryAt_mk, boundaryAt_mk, hconeChain_mk]
        simp only [coneRaw, Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapDomain_single]
      rw [h1, rawBoundary_single, Fin.sum_univ_succ, coneCube_faceA_zero, coneCube_faceB_zero]
      have hdeg0 : (QuotientAddGroup.mk (Finsupp.single (constCube k (m + 1) he v₀ hv₀) (1 : ℤ)) :
          Chain k (m + 1) G) = 0 :=
        mk_single_eq_zero_of_isDegenerate (isDegenerate_constCube (m := m) he v₀ hv₀) 1
      have hpow (x : Fin (m + 1)) :
          (-1 : ℤ) ^ (x.succ.1 + 1) = -((-1 : ℤ) ^ (x.1 + 1)) := by
        rw [Fin.val_succ, pow_succ, mul_neg_one]
      have htail : ∑ x : Fin (m + 1), ((-1 : ℤ) ^ (x.1 + 1)) •
          (Finsupp.single ((coneCube he v₀ hv₀ σ (hall (m + 1) σ)).faceA x.succ) 1 -
           Finsupp.single ((coneCube he v₀ hv₀ σ (hall (m + 1) σ)).faceB x.succ) 1) =
          coneRaw m (rawBoundary k m G (Finsupp.single σ 1)) := by
        rw [rawBoundary_single_one, map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_zsmul, map_sub]
        simp only [coneRaw, Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapDomain_single]
        rw [coneCube_faceA_succ he v₀ hv₀ σ _ i (hall m (σ.faceA i)),
          coneCube_faceB_succ he v₀ hv₀ σ _ i (hall m (σ.faceB i))]
      have hrawq : rawBoundary k m G (Finsupp.single σ q) =
          q • rawBoundary k m G (Finsupp.single σ 1) := by
        rw [rawBoundary_single, rawBoundary_single_one]
      rw [Fin.val_zero, zero_add, pow_one, neg_one_zsmul, neg_sub]
      simp only [hpow, neg_zsmul, Finset.sum_neg_distrib, htail]
      rw [hrawq, map_zsmul, smul_add, smul_neg, QuotientAddGroup.mk_add, QuotientAddGroup.mk_neg,
        QuotientAddGroup.mk_zsmul, QuotientAddGroup.mk_zsmul, QuotientAddGroup.mk_sub,
        hdeg0, sub_zero]
      have hs : q • (QuotientAddGroup.mk (Finsupp.single σ (1 : ℤ)) : Chain k (m + 1) G) =
          QuotientAddGroup.mk (Finsupp.single σ q) := by
        rw [← QuotientAddGroup.mk_zsmul]; simp
      rw [hs]; abel
  refine ⟨⟨homologyZeroEquivOfKer k G (constCube k 0 he v₀ hv₀) fun c hc ↦ ?_⟩, fun n ↦ ?_⟩
  · refine ⟨coneChain 0 c, ?_⟩
    have hz : (0 : ℤ) • (QuotientAddGroup.mk
        (Finsupp.single (constCube k 0 he v₀ hv₀) (1 : ℤ)) : Chain k 0 G) = 0 :=
      zero_zsmul _
    rw [h0, AddMonoidHom.mem_ker.mp hc, hz, sub_zero]
  · refine ⟨fun x y ↦ ?_⟩
    induction x using QuotientAddGroup.induction_on with | _ z₁ =>
    induction y using QuotientAddGroup.induction_on with | _ z₂ =>
    suffices h : ∀ z : cycles k (n + 1) G, (QuotientAddGroup.mk z : Homology k (n + 1) G) = 0 by
      rw [h z₁, h z₂]
    intro z; rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
    refine ⟨coneChain (n + 1) z.1, ?_⟩
    have hz : boundaryAt k n G z.1 = 0 := z.2
    have h1 := hsucc n z.1; rw [hz, map_zero, add_zero] at h1; exact h1

/-- If `E(G) = {e}`, then every singular cube in `G` maps all vertices into `e`. -/
theorem singularCube_apply_mem_of_edgeSet_singleton {k : CubeKind} {G : _root_.Hypergraph V}
    {e : Set V}
    (hE : E(G) = {e}) (m : ℕ) (σ : SingularCube k m G) (x : V(cube k m)) : (σ x : V) ∈ e := by
  obtain ⟨f, hf, hxf⟩ :=
    (noIsolatedVertices_iff_exists_mem_edgeSet.mp (noIsolatedVertices_cube k m)) x.1 x.2
  obtain ⟨e', he', hsub⟩ := σ.map_edge hf
  rw [hE, Set.mem_singleton_iff] at he'; subst he'
  exact hsub (mem_mapVertexSet_iff.mpr ⟨x, hxf, rfl⟩)

/-- For a hypergraph with `V(G).Nonempty` and `V(G) ∈ E(G)`, `H_0^*(G) ≃+ ℤ`. -/
@[expose] noncomputable def homologyZeroEquivOfMemEdgeSetUniv {k : CubeKind}
  {G : _root_.Hypergraph V}
    (hne : V(G).Nonempty) (hmem : V(G) ∈ E(G)) : Homology k 0 G ≃+ ℤ :=
  (cone_contractible (k := k) hmem ⟨hne.some, hne.some_mem⟩ hne.some_mem
    fun _ σ x ↦ (σ x).2).1.some

/-- For a hypergraph with `V(G).Nonempty` and `V(G) ∈ E(G)`, `H_{n+1}^*(G)` is subsingleton. -/
theorem subsingleton_homology_succ_of_mem_edgeSet_univ {k : CubeKind} {n : ℕ}
    {G : _root_.Hypergraph V}
    (hne : V(G).Nonempty) (hmem : V(G) ∈ E(G)) : Subsingleton (Homology k (n + 1) G) :=
  (cone_contractible (k := k) hmem ⟨hne.some, hne.some_mem⟩ hne.some_mem
    fun _ σ x ↦ (σ x).2).2 n

/-- For a hypergraph with a single nonempty hyperedge `E(G) = {e}`, `H_0^*(G) ≃+ ℤ`. -/
@[expose] noncomputable def homologyZeroEquivOfEdgeSetSingleton {k : CubeKind}
  {G : _root_.Hypergraph V}
    {e : Set V} (hE : E(G) = {e}) (hne : e.Nonempty) : Homology k 0 G ≃+ ℤ :=
  let he : e ∈ E(G) := hE ▸ Set.mem_singleton e
  (cone_contractible (k := k) he ⟨hne.some, G.mem_vertexSet_of_mem_edgeSet he hne.some_mem⟩
    hne.some_mem (singularCube_apply_mem_of_edgeSet_singleton hE)).1.some

/-- For a hypergraph with a single nonempty hyperedge `E(G) = {e}`, `H_{n+1}^*(G)` is
subsingleton. -/
theorem subsingleton_homology_succ_of_edgeSet_singleton {k : CubeKind} {n : ℕ}
    {G : _root_.Hypergraph V}
    {e : Set V} (hE : E(G) = {e}) (hne : e.Nonempty) : Subsingleton (Homology k (n + 1) G) :=
  let he : e ∈ E(G) := hE ▸ Set.mem_singleton e
  (cone_contractible (k := k) he ⟨hne.some, G.mem_vertexSet_of_mem_edgeSet he hne.some_mem⟩
    hne.some_mem (singularCube_apply_mem_of_edgeSet_singleton hE)).2 n

/-- Singular `0`-cube picking out a vertex `v ∈ e ∈ E(G)`. -/
@[expose] def zeroCubeOfMem (k : CubeKind) (G : _root_.Hypergraph V) {e : Set V} (he : e ∈ E(G))
    {v : V} (hv : v ∈ e) : SingularCube k 0 G :=
  constCube k 0 he ⟨v, G.mem_vertexSet_of_mem_edgeSet he hv⟩ hv

private def oneCubeOfAdj (k : CubeKind) (G : _root_.Hypergraph V) {e : Set V} (he : e ∈ E(G))
    {u v : V} (hu : u ∈ e) (hv : v ∈ e) : SingularCube k 1 G :=
  homCubeOfMemEdge k 1 he
    (fun x ↦ if x 0 = 0 then ⟨u, G.mem_vertexSet_of_mem_edgeSet he hu⟩
      else ⟨v, G.mem_vertexSet_of_mem_edgeSet he hv⟩)
    (fun x ↦ by split_ifs <;> assumption)

/-- If `u` and `v` are vertex-reachable in `G`, the difference of their singular `0`-cubes
belongs to `boundaries k 0 G`. -/
theorem mk_single_zeroCube_sub_mem_boundaries {k : CubeKind} {G : _root_.Hypergraph V}
    {u v : V} (huv : G.VertReachable u v) :
    ∀ (e₁ : Set V) (he₁ : e₁ ∈ E(G)) (hu : u ∈ e₁)
      (e₂ : Set V) (he₂ : e₂ ∈ E(G)) (hv : v ∈ e₂),
      QuotientAddGroup.mk (Finsupp.single (zeroCubeOfMem k G he₂ hv) 1) -
        QuotientAddGroup.mk (Finsupp.single (zeroCubeOfMem k G he₁ hu) 1) ∈ boundaries k 0 G := by
  rcases huv with ⟨-, -, hrel⟩
  induction hrel with
  | refl =>
    intro e₁ he₁ hu e₂ he₂ hv
    have heq : zeroCubeOfMem k G he₂ hv = zeroCubeOfMem k G he₁ hu := by
      ext x; simp [zeroCubeOfMem, constCube, homCubeOfMemEdge]
    rw [heq, sub_self]; exact zero_mem _
  | @tail x y _ hadj ih =>
    intro e₁ he₁ hu e₂ he₂ hy
    obtain ⟨e, he, hx, hy'⟩ := hadj
    have h1 := ih e₁ he₁ hu e he hx
    have hstep : QuotientAddGroup.mk (Finsupp.single (zeroCubeOfMem k G he hy') 1) -
        QuotientAddGroup.mk (Finsupp.single (zeroCubeOfMem k G he hx) 1) ∈ boundaries k 0 G := by
      refine ⟨QuotientAddGroup.mk (Finsupp.single (oneCubeOfAdj k G he hx hy') 1), ?_⟩
      rw [boundaryAt_mk, rawBoundary_single_one, Fin.sum_univ_one]
      have hA : (oneCubeOfAdj k G he hx hy').faceA 0 = zeroCubeOfMem k G he hx := by
        ext p; simp [SingularCube.faceA_apply, oneCubeOfAdj, zeroCubeOfMem, constCube,
          homCubeOfMemEdge, Fin.insertNth_zero']
      have hB : (oneCubeOfAdj k G he hx hy').faceB 0 = zeroCubeOfMem k G he hy' := by
        ext p; simp [SingularCube.faceB_apply, oneCubeOfAdj, zeroCubeOfMem, constCube,
          homCubeOfMemEdge, Fin.insertNth_zero']
      rw [hA, hB]; simp [sub_eq_add_neg, add_comm]
    have heq : zeroCubeOfMem k G he₂ hy = zeroCubeOfMem k G he hy' := by
      ext p; simp [zeroCubeOfMem, constCube, homCubeOfMemEdge]
    rw [heq]
    simpa using add_mem hstep h1

/-- Degree-zero homology equivalence `H_0^*(G) ≃+ ℤ` when every `0`-cube is reachable from `σ₀`. -/
@[expose] noncomputable def homologyZeroEquivOfReachable (k : CubeKind) (G : _root_.Hypergraph V)
    (σ₀ : SingularCube k 0 G)
    (hreach : ∀ σ : SingularCube k 0 G,
      G.VertReachable (σ ⟨Fin.elim0, by simp⟩ : V) (σ₀ ⟨Fin.elim0, by simp⟩ : V)) :
    Homology k 0 G ≃+ ℤ := by
  refine homologyZeroEquivOfKer k G σ₀ fun c hc ↦ ?_
  induction c using QuotientAddGroup.induction_on with | _ r =>
  have haug : rawAugmentation k G r = 0 := hc
  let x₀ : Chain k 0 G := QuotientAddGroup.mk (Finsupp.single σ₀ 1)
  have heq : QuotientAddGroup.mk r =
      ∑ σ ∈ r.support, (r σ) • (QuotientAddGroup.mk (Finsupp.single σ 1) - x₀) := by
    have hsub : ∑ σ ∈ r.support, (r σ) • (QuotientAddGroup.mk (Finsupp.single σ 1) - x₀) =
        (∑ σ ∈ r.support, QuotientAddGroup.mk (Finsupp.single σ (r σ))) -
          (∑ σ ∈ r.support, r σ) • x₀ := by
      have hterm : ∀ σ, (r σ) • (QuotientAddGroup.mk (Finsupp.single σ 1) - x₀) =
          QuotientAddGroup.mk (Finsupp.single σ (r σ)) - (r σ) • x₀ := by
        intro σ
        rw [zsmul_sub, ← QuotientAddGroup.mk_zsmul]
        have hs : (r σ) • Finsupp.single σ (1 : ℤ) = Finsupp.single σ (r σ) := by simp
        rw [hs]
      simp_rw [hterm, Finset.sum_sub_distrib]
      let f : ℤ →+ Chain k 0 G :=
        { toFun := fun a ↦ a • x₀
          map_zero' := zero_zsmul x₀
          map_add' := fun a b ↦ add_zsmul x₀ a b }
      have hsmulHom : ∑ σ ∈ r.support, (r σ) • x₀ = (∑ σ ∈ r.support, r σ) • x₀ :=
        (map_sum f r r.support).symm
      rw [hsmulHom]
    have hsum1 : (∑ σ ∈ r.support, QuotientAddGroup.mk (Finsupp.single σ (r σ)) : Chain k 0 G) =
        QuotientAddGroup.mk r := by
      conv_rhs => rw [← Finsupp.sum_single r, Finsupp.sum]
      exact (map_sum (QuotientAddGroup.mk' (degenSubgroup k 0 G))
        (fun σ ↦ Finsupp.single σ (r σ)) r.support).symm
    have hsum2 : ∑ σ ∈ r.support, r σ = rawAugmentation k G r := by
      simp [rawAugmentation_def, Finsupp.liftAddHom_apply, Finsupp.sum]
    rw [hsub, hsum1, hsum2, haug, zero_zsmul x₀, sub_zero]
  rw [heq]
  refine sum_mem fun σ _ ↦ AddSubgroup.zsmul_mem _ ?_ _
  obtain ⟨e₁, he₁, hσ₁⟩ := σ.map_edge (cube_zero_edgeSet k ▸ Set.mem_singleton Set.univ)
  obtain ⟨e₀, he₀, hσ₀⟩ := σ₀.map_edge (cube_zero_edgeSet k ▸ Set.mem_singleton Set.univ)
  have hu₁ : (σ ⟨Fin.elim0, by simp⟩ : V) ∈ e₁ :=
    hσ₁ (mem_mapVertexSet_iff.mpr ⟨⟨Fin.elim0, by simp⟩, Set.mem_univ _, rfl⟩)
  have hu₀ : (σ₀ ⟨Fin.elim0, by simp⟩ : V) ∈ e₀ :=
    hσ₀ (mem_mapVertexSet_iff.mpr ⟨⟨Fin.elim0, by simp⟩, Set.mem_univ _, rfl⟩)
  have hmem := mk_single_zeroCube_sub_mem_boundaries (k := k) (hreach σ) e₁ he₁ hu₁ e₀ he₀ hu₀
  have h1 : σ = zeroCubeOfMem k G he₁ hu₁ := by
    ext x; rw [Subsingleton.elim x ⟨Fin.elim0, by simp⟩]; rfl
  have h0 : σ₀ = zeroCubeOfMem k G he₀ hu₀ := by
    ext x; rw [Subsingleton.elim x ⟨Fin.elim0, by simp⟩]; rfl
  rw [← h1, ← h0] at hmem
  simpa [x₀] using neg_mem hmem

/-- For a `1`-connected hypergraph with at least one nonempty hyperedge, `H_0^*(G) ≃+ ℤ`. -/
@[expose] noncomputable def homologyZeroEquivOfIsSConnectedOne {k : CubeKind}
  {G : _root_.Hypergraph V}
    (hG : IsSConnected G 1) (hne : ∃ e ∈ E(G), e.Nonempty) : Homology k 0 G ≃+ ℤ :=
  let e₀ := hne.choose
  let he₀ : e₀ ∈ E(G) := hne.choose_spec.1
  let hv₀ : e₀.Nonempty := hne.choose_spec.2
  let σ₀ := zeroCubeOfMem k G he₀ hv₀.some_mem
  homologyZeroEquivOfReachable k G σ₀ fun σ ↦ by
    obtain ⟨e, he, hsub⟩ := σ.map_edge (cube_zero_edgeSet k ▸ Set.mem_singleton Set.univ)
    have hmem : (σ ⟨Fin.elim0, by simp⟩ : V) ∈ e :=
      hsub (mem_mapVertexSet_iff.mpr ⟨⟨Fin.elim0, by simp⟩, Set.mem_univ _, rfl⟩)
    exact hG.vertReachable hmem he hv₀.some_mem he₀

/-- For an `s`-connected hypergraph (`1 ≤ s`) with at least one nonempty hyperedge,
`H_0^*(G) ≃+ ℤ`. -/
@[expose] noncomputable def homologyZeroEquivOfIsSConnected {k : CubeKind} {s : ℕ}
  {G : _root_.Hypergraph V}
    (hs : 1 ≤ s) (hG : IsSConnected G s) (hne : ∃ e ∈ E(G), e.Nonempty) : Homology k 0 G ≃+ ℤ :=
  homologyZeroEquivOfIsSConnectedOne (hG.mono hs) hne

/-- For a connected hypergraph with no isolated vertices, `H_0^*(G) ≃+ ℤ`. -/
@[expose] noncomputable def homologyZeroEquivOfIsConnected {k : CubeKind} {G : _root_.Hypergraph V}
    (hG : G.IsConnected) (hiso : NoIsolatedVertices G) : Homology k 0 G ≃+ ℤ :=
  let v₀ := hG.1.some
  let hv₀ : v₀ ∈ V(G) := hG.1.some_mem
  let h0 : ∃ e ∈ E(G), v₀ ∈ e := (noIsolatedVertices_iff_exists_mem_edgeSet.mp hiso) v₀ hv₀
  let σ₀ := zeroCubeOfMem k G h0.choose_spec.1 h0.choose_spec.2
  homologyZeroEquivOfReachable k G σ₀ fun σ ↦ hG.2 (σ ⟨Fin.elim0, by simp⟩).2 hv₀

private lemma isConnected_cube (k : CubeKind) (n : ℕ) : (cube k n).IsConnected := by
  refine ⟨⟨fun _ ↦ 0, by simp⟩, fun u _ v _ ↦ ?_⟩
  cases n with
  | zero =>
    have heq : u = v := Subsingleton.elim u v
    subst heq; exact VertReachable.refl (by simp)
  | succ m =>
    suffices h : ∀ d : ℕ, ∀ u v : Fin (m + 1) → Fin 2, hammingDist u v = d →
        (cube k (m + 1)).VertReachable u v from h (hammingDist u v) u v rfl
    intro d
    induction d with
    | zero =>
      intro u v hd; obtain rfl := hammingDist_eq_zero.mp hd; exact VertReachable.refl (by simp)
    | succ d ih =>
      intro u v hd
      obtain ⟨i, hi⟩ := Function.ne_iff.mp (hammingDist_pos.mp (by omega : 0 < hammingDist u v))
      let u' := Function.update u i (v i)
      have hfilt : Finset.univ.filter (fun j ↦ u j ≠ u' j) = {i} := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, u']
        by_cases hji : j = i <;> simp [hji, hi]
      have hdist1 : hammingDist u u' = 1 := by rw [hammingDist, hfilt, Finset.card_singleton]
      have hadj : (cube k (m + 1)).Adj u u' := by
        cases k with
        | gamma => rw [cube_gamma, gammaCube_adj_iff_hammingDist]; omega
        | box => rw [cube_box, boxCube_adj_iff_hammingDist (Nat.succ_pos m)]; omega
        | times => rw [cube_times]; exact timesCube_adj (m + 1) u u'
      have hfilt2 : Finset.univ.filter (fun j ↦ u' j ≠ v j) =
          (Finset.univ.filter (fun j ↦ u j ≠ v j)).erase i := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, u']
        by_cases hji : j = i <;> simp [hji]
      have hcard := Finset.card_erase_add_one
        (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩ : i ∈ Finset.univ.filter (fun j ↦ u j ≠ v j))
      have hdist2 : hammingDist u' v = d := by
        change #{j | u' j ≠ v j} = d; rw [hfilt2]
        have : #{j | u j ≠ v j} = d + 1 := hd
        omega
      exact (VertReachable.of_adj hadj).trans (ih u' v hdist2)

private lemma vertReachable_map {U : Type*} {G : _root_.Hypergraph U} {H : _root_.Hypergraph V}
    (f : Hom G H)
    {u v : V(G)} (h : G.VertReachable u.1 v.1) : H.VertReachable (f u : V) (f v : V) := by
  have key : ∀ {a b : U}, Relation.ReflTransGen G.Adj a b → ∀ (ha : a ∈ V(G)) (hb : b ∈ V(G)),
      H.VertReachable (f ⟨a, ha⟩ : V) (f ⟨b, hb⟩ : V) := by
    intro a b hrel
    induction hrel with
    | refl => intro ha _; exact VertReachable.refl (f ⟨a, ha⟩).2
    | @tail x y _ hadj ih =>
      intro ha hy
      have ⟨e, he, hx, _⟩ := hadj
      have hxG := G.mem_vertexSet_of_mem_edgeSet he hx
      exact (ih ha hxG).trans (VertReachable.of_adj (f.map_adj hadj hxG hy))
  exact key h.2.2 u.2 v.2

/-- Every singular cube in a hypergraph partitioned into disjoint sets `V₁, V₂` with no crossing
hyperedges has vertex range contained in `V₁` or `V₂`. -/
theorem singularCube_range_partition {k : CubeKind} {n : ℕ} {G : _root_.Hypergraph V}
    {V₁ V₂ : Set V} (hdisj : Disjoint V₁ V₂) (hV : V(G) ⊆ V₁ ∪ V₂)
    (hE : ∀ e ∈ E(G), e ⊆ V₁ ∨ e ⊆ V₂) (σ : SingularCube k n G) :
    σ.rangeVertices ⊆ V₁ ∨ σ.rangeVertices ⊆ V₂ := by
  have hstay : ∀ {a b : V}, G.VertReachable a b → (a ∈ V₁ ↔ b ∈ V₁) := by
    intro a b hab
    have key : ∀ {x y : V}, Relation.ReflTransGen G.Adj x y → (x ∈ V₁ ↔ y ∈ V₁) := by
      intro x y hrel; induction hrel with
      | refl => rfl
      | @tail p q _ hadj ih =>
        obtain ⟨e, he, hp, hq⟩ := hadj
        have hpq : p ∈ V₁ ↔ q ∈ V₁ := by
          rcases hE e he with h1 | h2
          · exact ⟨fun _ ↦ h1 hq, fun _ ↦ h1 hp⟩
          · exact ⟨fun hp1 ↦ (hdisj.notMem_of_mem_left hp1 (h2 hp)).elim,
              fun hq1 ↦ (hdisj.notMem_of_mem_left hq1 (h2 hq)).elim⟩
        exact ih.trans hpq
    exact key hab.2.2
  let x₀ : V(cube k n) := ⟨fun _ ↦ 0, by simp⟩
  rcases hV (σ x₀).2 with hx₁ | hx₂
  · refine Or.inl fun w hw ↦ ?_
    obtain ⟨v, rfl⟩ := Hom.mem_rangeVertices_iff.mp hw
    have hr := vertReachable_map σ ((isConnected_cube k n).2 x₀.2 v.2)
    exact (hstay hr).mp hx₁
  · refine Or.inr fun w hw ↦ ?_
    obtain ⟨v, rfl⟩ := Hom.mem_rangeVertices_iff.mp hw
    have hr := vertReachable_map σ ((isConnected_cube k n).2 x₀.2 v.2)
    have hnot : (σ x₀ : V) ∉ V₁ := hdisj.notMem_of_mem_right hx₂
    have hnot' : (σ v : V) ∉ V₁ := mt (hstay hr).mpr hnot
    exact (hV (σ v).2).resolve_left hnot'

/-- Homology additivity induced by a degreewise chain-group direct-sum equivalence commuting with
the boundary operators. -/
@[expose] noncomputable def homologyAdditivityOfChainEquiv {k : CubeKind} {n : ℕ}
    {G G₁ G₂ : _root_.Hypergraph V} (e : ∀ m, Chain k m G ≃+ Chain k m G₁ × Chain k m G₂)
    (hb : ∀ m (c : Chain k (m + 1) G),
      e m (boundaryAt k m G c) =
        (boundaryAt k m G₁ (e (m + 1) c).1, boundaryAt k m G₂ (e (m + 1) c).2)) :
    Homology k n G ≃+ Homology k n G₁ × Homology k n G₂ := by
  have hcyc : ∀ c : Chain k n G,
      c ∈ cycles k n G ↔ (e n c).1 ∈ cycles k n G₁ ∧ (e n c).2 ∈ cycles k n G₂ := by
    intro c; cases n with
    | zero => simp [cycles_zero]
    | succ m =>
      change boundaryAt k m G c = 0 ↔
        boundaryAt k m G₁ (e (m + 1) c).1 = 0 ∧ boundaryAt k m G₂ (e (m + 1) c).2 = 0
      rw [← (e m).map_eq_zero_iff, hb m c, Prod.mk_eq_zero]
  have hbd : ∀ c : Chain k n G,
      c ∈ boundaries k n G ↔ (e n c).1 ∈ boundaries k n G₁ ∧ (e n c).2 ∈ boundaries k n G₂ := by
    intro c; constructor
    · rintro ⟨x, rfl⟩
      rw [hb n x]
      exact ⟨⟨(e (n + 1) x).1, rfl⟩, ⟨(e (n + 1) x).2, rfl⟩⟩
    · rintro ⟨⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩⟩
      refine ⟨(e (n + 1)).symm (x₁, x₂), (e n).injective ?_⟩
      rw [hb n, (e (n + 1)).apply_symm_apply]; exact Prod.ext hx₁ hx₂
  let fwdZ : cycles k n G →+ cycles k n G₁ × cycles k n G₂ :=
    { toFun := fun z ↦ (⟨(e n z.1).1, ((hcyc z.1).mp z.2).1⟩, ⟨(e n z.1).2, ((hcyc z.1).mp z.2).2⟩)
      map_zero' := by ext <;> simp
      map_add' := fun _ _ ↦ by ext <;> simp }
  let m₁ : cycles k n G₁ →+ Homology k n G₁ :=
    QuotientAddGroup.mk' ((boundaries k n G₁).addSubgroupOf (cycles k n G₁))
  let m₂ : cycles k n G₂ →+ Homology k n G₂ :=
    QuotientAddGroup.mk' ((boundaries k n G₂).addSubgroupOf (cycles k n G₂))
  let fwd : Homology k n G →+ Homology k n G₁ × Homology k n G₂ :=
    QuotientAddGroup.lift (M := Homology k n G₁ × Homology k n G₂)
      ((boundaries k n G).addSubgroupOf (cycles k n G))
      ((m₁.prodMap m₂).comp fwdZ) fun z hz ↦ by
      have hz' := (hbd z.1).mp hz
      refine Prod.ext ?_ ?_
      · exact (QuotientAddGroup.eq_zero_iff _).mpr hz'.1
      · exact (QuotientAddGroup.eq_zero_iff _).mpr hz'.2
  let bwd1 : Homology k n G₁ →+ Homology k n G :=
    QuotientAddGroup.lift ((boundaries k n G₁).addSubgroupOf (cycles k n G₁))
      ((QuotientAddGroup.mk' _).comp
        { toFun := fun z₁ ↦ ⟨(e n).symm (z₁.1, 0), (hcyc _).mpr (by simp [z₁.2])⟩
          map_zero' := Subtype.ext (by simp)
          map_add' := fun x y ↦ Subtype.ext <| by
            change (e n).symm (x.1 + y.1, 0) = (e n).symm (x.1, 0) + (e n).symm (y.1, 0)
            rw [← map_add, Prod.mk_add_mk, add_zero] }) fun z₁ hz₁ ↦ by
      change (QuotientAddGroup.mk (⟨(e n).symm (z₁.1, 0), (hcyc _).mpr (by simp [z₁.2])⟩ :
          cycles k n G) : Homology k n G) = 0
      rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
      exact (hbd _).mpr (by simp [AddSubgroup.mem_addSubgroupOf.mp hz₁])
  let bwd2 : Homology k n G₂ →+ Homology k n G :=
    QuotientAddGroup.lift ((boundaries k n G₂).addSubgroupOf (cycles k n G₂))
      ((QuotientAddGroup.mk' _).comp
        { toFun := fun z₂ ↦ ⟨(e n).symm (0, z₂.1), (hcyc _).mpr (by simp [z₂.2])⟩
          map_zero' := Subtype.ext (by simp)
          map_add' := fun x y ↦ Subtype.ext <| by
            change (e n).symm (0, x.1 + y.1) = (e n).symm (0, x.1) + (e n).symm (0, y.1)
            rw [← map_add, Prod.mk_add_mk, add_zero] }) fun z₂ hz₂ ↦ by
      change (QuotientAddGroup.mk (⟨(e n).symm (0, z₂.1), (hcyc _).mpr (by simp [z₂.2])⟩ :
          cycles k n G) : Homology k n G) = 0
      rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
      exact (hbd _).mpr (by simp [AddSubgroup.mem_addSubgroupOf.mp hz₂])
  let bwd : Homology k n G₁ × Homology k n G₂ →+ Homology k n G :=
    { toFun := fun p ↦ bwd1 p.1 + bwd2 p.2
      map_zero' := by
        rw [Prod.fst_zero, Prod.snd_zero, map_zero, map_zero]
        exact @add_zero (Homology k n G)
          (@AddMonoid.toAddZeroClass _
            (QuotientAddGroup.Quotient.addGroup
              ((boundaries k n G).addSubgroupOf (cycles k n G))).toAddMonoid) 0
      map_add' := fun p q ↦ by
        simp only [Prod.fst_add, Prod.snd_add, map_add]
        abel }
  refine AddMonoidHom.toAddEquiv fwd bwd ?_ ?_
  · refine AddMonoidHom.ext fun q ↦ ?_
    induction q using QuotientAddGroup.induction_on with | _ z =>
    rcases z with ⟨z, hz⟩
    change QuotientAddGroup.mk (⟨(e n).symm ((e n z).1, 0),
          (hcyc _).mpr (by simp [((hcyc z).mp hz).1])⟩ : cycles k n G) +
        QuotientAddGroup.mk (⟨(e n).symm (0, (e n z).2),
          (hcyc _).mpr (by simp [((hcyc z).mp hz).2])⟩ : cycles k n G) =
      QuotientAddGroup.mk ⟨z, hz⟩
    rw [← QuotientAddGroup.mk_add]
    refine congrArg QuotientAddGroup.mk (Subtype.ext ?_)
    change (e n).symm ((e n z).1, 0) + (e n).symm (0, (e n z).2) = z
    rw [← map_add]; simp [Prod.mk_add_mk]
  · refine AddMonoidHom.ext fun p ↦ ?_
    rcases p with ⟨q₁, q₂⟩
    induction q₁ using QuotientAddGroup.induction_on with | _ z₁ =>
    induction q₂ using QuotientAddGroup.induction_on with | _ z₂ =>
    rcases z₁ with ⟨z₁, hz₁⟩; rcases z₂ with ⟨z₂, hz₂⟩
    have hadd : bwd (QuotientAddGroup.mk ⟨z₁, hz₁⟩, QuotientAddGroup.mk ⟨z₂, hz₂⟩) =
        QuotientAddGroup.mk (⟨(e n).symm (z₁, z₂), (hcyc _).mpr (by simp [hz₁, hz₂])⟩ :
          cycles k n G) := by
      change QuotientAddGroup.mk (⟨(e n).symm (z₁, 0),
            (hcyc _).mpr (by simp [hz₁])⟩ : cycles k n G) +
          QuotientAddGroup.mk (⟨(e n).symm (0, z₂),
            (hcyc _).mpr (by simp [hz₂])⟩ : cycles k n G) = _
      rw [← QuotientAddGroup.mk_add]
      refine congrArg QuotientAddGroup.mk (Subtype.ext ?_)
      change (e n).symm (z₁, 0) + (e n).symm (0, z₂) = (e n).symm (z₁, z₂)
      rw [← map_add]; simp [Prod.mk_add_mk]
    change fwd (bwd (QuotientAddGroup.mk ⟨z₁, hz₁⟩, QuotientAddGroup.mk ⟨z₂, hz₂⟩)) = _
    rw [hadd]
    refine Prod.ext ?_ ?_
    · exact congrArg QuotientAddGroup.mk (Subtype.ext (by simp [fwdZ]))
    · exact congrArg QuotientAddGroup.mk (Subtype.ext (by simp [fwdZ]))

/-- Sum of trace inclusions `C_n^*(G|_{V₁}) × C_n^*(G|_{V₂}) →+ C_n^*(G)`. -/
@[expose] noncomputable def chainAdditivityInv (k : CubeKind) (n : ℕ) (G : _root_.Hypergraph V)
    (V₁ V₂ : Set V) : Chain k n (G.trace V₁) × Chain k n (G.trace V₂) →+ Chain k n G where
  toFun p := chainMap k n (traceInclusion G V₁) p.1 + chainMap k n (traceInclusion G V₂) p.2
  map_zero' := by simp
  map_add' p q := by simp only [Prod.fst_add, Prod.snd_add, map_add]; abel

/-- When `V(G) = V₁ ∪ V₂` is a disjoint partition with every hyperedge inside `V₁` or `V₂`,
`chainAdditivityInv k n G V₁ V₂` is bijective. -/
theorem chainAdditivityInv_bijective (k : CubeKind) (n : ℕ) (G : _root_.Hypergraph V)
    {V₁ V₂ : Set V} (hdisj : Disjoint V₁ V₂) (hV : V(G) = V₁ ∪ V₂)
    (hE : ∀ e ∈ E(G), e ⊆ V₁ ∨ e ⊆ V₂) :
    Function.Bijective (chainAdditivityInv k n G V₁ V₂) := by
  constructor
  · refine (injective_iff_map_eq_zero _).mpr fun ⟨p₁, p₂⟩ hp ↦ ?_
    change chainMap k n (traceInclusion G V₁) p₁ + chainMap k n (traceInclusion G V₂) p₂ = 0 at hp
    have heq : chainMap k n (traceInclusion G V₁) p₁ =
        chainMap k n (traceInclusion G V₂) (-p₂) := by
      rw [map_neg, eq_neg_iff_add_eq_zero]; exact hp
    have hinter : chainMap k n (traceInclusion G V₁) p₁ ∈ relSubchain k n G (V₁ ∩ V₂) := by
      rw [relSubchain_inter]; exact ⟨⟨p₁, rfl⟩, heq ▸ ⟨-p₂, rfl⟩⟩
    have h0 : chainMap k n (traceInclusion G V₁) p₁ = 0 := by
      apply (chainEquivNondeg k n G).injective
      rw [map_zero]; ext σ
      by_contra hne
      have hsub := (mem_relSubchain_iff.mp hinter) σ hne
      have hv := hsub (Hom.mem_rangeVertices_iff.mpr ⟨⟨fun _ ↦ 0, by simp⟩, rfl⟩)
      exact hdisj.notMem_of_mem_left hv.1 hv.2
    have hp1 : p₁ = 0 := chainMap_traceInclusion_injective k n G V₁ (h0.trans (map_zero _).symm)
    have hp2 : p₂ = 0 := chainMap_traceInclusion_injective k n G V₂
      (by rw [hp1, map_zero, zero_add] at hp; exact hp.trans (map_zero _).symm)
    ext <;> simp [hp1, hp2]
  · intro c
    obtain ⟨c₁, c₂, hc, hc₁, hnot⟩ := split_chain_by_subset k n G V₁ c
    have hc₂ : c₂ ∈ relSubchain k n G V₂ := mem_relSubchain_iff.mpr fun σ hσ ↦
      (singularCube_range_partition hdisj hV.subset hE σ.1).resolve_left (hnot σ hσ)
    obtain ⟨p₁, hp₁⟩ := hc₁; obtain ⟨p₂, hp₂⟩ := hc₂
    exact ⟨(p₁, p₂), by simp [chainAdditivityInv, hp₁, hp₂, hc]⟩

/-- Disjoint-union additivity for cubical chain groups
`C_n^*(G) ≃+ C_n^*(G|_{V₁}) × C_n^*(G|_{V₂})`. -/
@[expose] noncomputable def chainAdditivityEquiv (k : CubeKind) (n : ℕ) (G : _root_.Hypergraph V)
    {V₁ V₂ : Set V} (hdisj : Disjoint V₁ V₂) (hV : V(G) = V₁ ∪ V₂)
    (hE : ∀ e ∈ E(G), e ⊆ V₁ ∨ e ⊆ V₂) :
    Chain k n G ≃+ Chain k n (G.trace V₁) × Chain k n (G.trace V₂) :=
  (AddEquiv.ofBijective (chainAdditivityInv k n G V₁ V₂)
    (chainAdditivityInv_bijective k n G hdisj hV hE)).symm

/-- Disjoint-union additivity for cubical homology `H_n^*(G) ≃+ H_n^*(G|_{V₁}) × H_n^*(G|_{V₂})`. -/
@[expose] noncomputable def homologyAdditivityEquiv (k : CubeKind) (n : ℕ) (G : _root_.Hypergraph V)
    {V₁ V₂ : Set V} (hdisj : Disjoint V₁ V₂) (hV : V(G) = V₁ ∪ V₂)
    (hE : ∀ e ∈ E(G), e ⊆ V₁ ∨ e ⊆ V₂) :
    Homology k n G ≃+ Homology k n (G.trace V₁) × Homology k n (G.trace V₂) :=
  homologyAdditivityOfChainEquiv (fun m ↦ chainAdditivityEquiv k m G hdisj hV hE) fun m c ↦ by
    apply (chainAdditivityEquiv k m G hdisj hV hE).symm.injective
    simp only [AddEquiv.symm_apply_apply]
    change boundaryAt k m G c = chainAdditivityInv k m G V₁ V₂
      (boundaryAt k m (G.trace V₁) (chainAdditivityEquiv k (m + 1) G hdisj hV hE c).1,
       boundaryAt k m (G.trace V₂) (chainAdditivityEquiv k (m + 1) G hdisj hV hE c).2)
    have hc : c = chainAdditivityInv k (m + 1) G V₁ V₂
        (chainAdditivityEquiv k (m + 1) G hdisj hV hE c) :=
      ((chainAdditivityEquiv k (m + 1) G hdisj hV hE).symm_apply_apply c).symm
    conv_lhs => rw [hc]
    have h1 := DFunLike.congr_fun (boundaryAt_comp_chainMap k m (traceInclusion G V₁))
      (chainAdditivityEquiv k (m + 1) G hdisj hV hE c).1
    have h2 := DFunLike.congr_fun (boundaryAt_comp_chainMap k m (traceInclusion G V₂))
      (chainAdditivityEquiv k (m + 1) G hdisj hV hE c).2
    simpa only [chainAdditivityInv, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_add,
      AddMonoidHom.comp_apply] using congrArg₂ (· + ·) h1 h2

/-- Disjoint-union additivity for cubical homology on subhypergraphs `G₁, G₂` partitioning
`V(G)` and `E(G)`. -/
@[expose] noncomputable def homologyAdditivityEquivOfSubhypergraphs (k : CubeKind) (n : ℕ)
    (G G₁ G₂ : _root_.Hypergraph V) (hdisj : Disjoint V(G₁) V(G₂))
    (hV : V(G) = V(G₁) ∪ V(G₂)) (hE : E(G) = E(G₁) ∪ E(G₂)) :
    Homology k n G ≃+ Homology k n G₁ × Homology k n G₂ := by
  have h1 : IsWeakSubhypergraph G₁ G :=
    ⟨hV ▸ Set.subset_union_left, fun e he ↦ ⟨e, hE ▸ Or.inl he, Set.Subset.rfl⟩⟩
  have h2 : IsWeakSubhypergraph G₂ G :=
    ⟨hV ▸ Set.subset_union_right, fun e he ↦ ⟨e, hE ▸ Or.inr he, Set.Subset.rfl⟩⟩
  let i₁ := Hom.ofIsWeakSubhypergraph h1
  let i₂ := Hom.ofIsWeakSubhypergraph h2
  have hE' : ∀ e ∈ E(G), e ⊆ V(G₁) ∨ e ⊆ V(G₂) := fun e he ↦ by
    rcases (hE ▸ he : e ∈ E(G₁) ∪ E(G₂)) with he1 | he2
    · exact Or.inl (G₁.subset_vertexSet_of_mem_edgeSet he1)
    · exact Or.inr (G₂.subset_vertexSet_of_mem_edgeSet he2)
  let inv (m : ℕ) : Chain k m G₁ × Chain k m G₂ →+ Chain k m G :=
    { toFun := fun p ↦ chainMap k m i₁ p.1 + chainMap k m i₂ p.2
      map_zero' := by simp
      map_add' := fun _ _ ↦ by simp; abel }
  have hbij (m : ℕ) : Function.Bijective (inv m) := by
    constructor
    · refine (injective_iff_map_eq_zero _).mpr fun ⟨p₁, p₂⟩ hp ↦ ?_
      change chainMap k m i₁ p₁ + chainMap k m i₂ p₂ = 0 at hp
      have heq : chainMap k m i₁ p₁ = chainMap k m i₂ (-p₂) := by
        rw [map_neg, eq_neg_iff_add_eq_zero]; exact hp
      have hmem1 : chainMap k m i₁ p₁ ∈ relSubchain k m G V(G₁) := by
        induction p₁ using QuotientAddGroup.induction_on with | _ r =>
        rw [chainMap_mk, mem_relSubchain_iff]; intro τ hτ
        have hmem : τ.1 ∈ (Finsupp.mapDomain (fun σ : SingularCube k m G₁ ↦ i₁.comp σ) r).support :=
          Finsupp.mem_support_iff.mpr hτ
        classical
        obtain ⟨σ, -, hστ⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hmem)
        intro w hw; obtain ⟨v, rfl⟩ := Hom.mem_rangeVertices_iff.mp hw
        have hv : (τ.1 v : V) = (i₁ (σ v) : V) :=
          congrArg (fun f : SingularCube k m G ↦ (f v : V)) hστ.symm
        rw [hv]; exact (σ v).2
      have hmem2 : chainMap k m i₁ p₁ ∈ relSubchain k m G V(G₂) := by
        rw [heq]; induction (-p₂) using QuotientAddGroup.induction_on with | _ r =>
        rw [chainMap_mk, mem_relSubchain_iff]; intro τ hτ
        have hmem : τ.1 ∈ (Finsupp.mapDomain (fun σ : SingularCube k m G₂ ↦ i₂.comp σ) r).support :=
          Finsupp.mem_support_iff.mpr hτ
        classical
        obtain ⟨σ, -, hστ⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hmem)
        intro w hw; obtain ⟨v, rfl⟩ := Hom.mem_rangeVertices_iff.mp hw
        have hv : (τ.1 v : V) = (i₂ (σ v) : V) :=
          congrArg (fun f : SingularCube k m G ↦ (f v : V)) hστ.symm
        rw [hv]; exact (σ v).2
      have h0 : chainMap k m i₁ p₁ = 0 := by
        apply (chainEquivNondeg k m G).injective; rw [map_zero]; ext σ; by_contra hne
        have h1' := (mem_relSubchain_iff.mp hmem1) σ hne
        have h2' := (mem_relSubchain_iff.mp hmem2) σ hne
        have hx := hdisj.notMem_of_mem_left
          (h1' (Hom.mem_rangeVertices_iff.mpr ⟨⟨fun _ ↦ 0, by simp⟩, rfl⟩))
        exact hx (h2' (Hom.mem_rangeVertices_iff.mpr ⟨⟨fun _ ↦ 0, by simp⟩, rfl⟩))
      have hp1 : p₁ = 0 := chainMap_injective_of_injective k m i₁
        (Hom.ofIsWeakSubhypergraph_injective h1) (h0.trans (map_zero _).symm)
      have hp2 : p₂ = 0 := chainMap_injective_of_injective k m i₂
        (Hom.ofIsWeakSubhypergraph_injective h2)
        (by rw [hp1, map_zero, zero_add] at hp; exact hp.trans (map_zero _).symm)
      ext <;> simp [hp1, hp2]
    · intro c
      obtain ⟨c₁, c₂, hc, hc₁, hnot⟩ := split_chain_by_subset k m G V(G₁) c
      have factor1 : c₁ ∈ (chainMap k m i₁).range := by
        set f := chainEquivNondeg k m G c₁
        have hf : ∀ τ ∈ f.support, τ.1.rangeVertices ⊆ V(G₁) := fun τ hτ ↦
          (mem_relSubchain_iff.mp hc₁) τ (Finsupp.mem_support_iff.mp hτ)
        let lift (τ : f.support) : SingularCube k m G₁ :=
          { toFun := fun v ↦ ⟨(τ.1.1 v : V), hf τ.1 τ.2 (Hom.mem_rangeVertices_iff.mpr ⟨v, rfl⟩)⟩
            map_edge' := fun e he ↦ by
              obtain ⟨e', he', hsub⟩ := τ.1.1.map_edge he
              obtain ⟨u, hue⟩ := hasNonemptyEdges_cube k m e he
              let u' : V(cube k m) := ⟨u, (cube k m).mem_vertexSet_of_mem_edgeSet he hue⟩
              have hu1 : (τ.1.1 u' : V) ∈ e' ∩ V(G₁) :=
                ⟨hsub (mem_mapVertexSet_iff.mpr ⟨u', hue, rfl⟩),
                  hf τ.1 τ.2 (Hom.mem_rangeVertices_iff.mpr ⟨u', rfl⟩)⟩
              have he1 : e' ∈ E(G₁) := by
                rcases (hE ▸ he' : e' ∈ E(G₁) ∪ E(G₂)) with he1 | he2
                · exact he1
                · exact (hdisj.notMem_of_mem_left hu1.2
                    (G₂.subset_vertexSet_of_mem_edgeSet he2 hu1.1)).elim
              exact ⟨e', he1, fun _ hw ↦ by
                obtain ⟨v, hv, rfl⟩ := mem_mapVertexSet_iff.mp hw
                exact hsub (mem_mapVertexSet_iff.mpr ⟨v, hv, rfl⟩)⟩ }
        refine ⟨QuotientAddGroup.mk (∑ τ : f.support, Finsupp.single (lift τ) (f τ.1)), ?_⟩
        rw [chainMap_mk]; apply (chainEquivNondeg k m G).injective
        have hraw : rawChainMap k m i₁ (∑ τ : f.support, Finsupp.single (lift τ) (f τ.1)) =
            Finsupp.mapDomain Subtype.val f := by
          simp only [map_sum, rawChainMap_single]
          have hfac (τ : f.support) : i₁.comp (lift τ) = τ.1.1 := by ext v; rfl
          simp only [hfac]
          rw [Finsupp.mapDomain, Finsupp.sum, ← Finset.sum_coe_sort f.support]
        rw [hraw, ← chainEquivNondeg_symm_apply, AddEquiv.symm_apply_apply]
      have factor2 : c₂ ∈ (chainMap k m i₂).range := by
        set f := chainEquivNondeg k m G c₂
        have hf : ∀ τ ∈ f.support, τ.1.rangeVertices ⊆ V(G₂) := fun τ hτ ↦
          (singularCube_range_partition hdisj hV.subset hE' τ.1).resolve_left
            (hnot τ (Finsupp.mem_support_iff.mp hτ))
        let lift (τ : f.support) : SingularCube k m G₂ :=
          { toFun := fun v ↦ ⟨(τ.1.1 v : V), hf τ.1 τ.2 (Hom.mem_rangeVertices_iff.mpr ⟨v, rfl⟩)⟩
            map_edge' := fun e he ↦ by
              obtain ⟨e', he', hsub⟩ := τ.1.1.map_edge he
              obtain ⟨u, hue⟩ := hasNonemptyEdges_cube k m e he
              let u' : V(cube k m) := ⟨u, (cube k m).mem_vertexSet_of_mem_edgeSet he hue⟩
              have hu2 : (τ.1.1 u' : V) ∈ e' ∩ V(G₂) :=
                ⟨hsub (mem_mapVertexSet_iff.mpr ⟨u', hue, rfl⟩),
                  hf τ.1 τ.2 (Hom.mem_rangeVertices_iff.mpr ⟨u', rfl⟩)⟩
              have he2 : e' ∈ E(G₂) := by
                rcases (hE ▸ he' : e' ∈ E(G₁) ∪ E(G₂)) with he1 | he2
                · exact (hdisj.notMem_of_mem_right hu2.2
                    (G₁.subset_vertexSet_of_mem_edgeSet he1 hu2.1)).elim
                · exact he2
              exact ⟨e', he2, fun _ hw ↦ by
                obtain ⟨v, hv, rfl⟩ := mem_mapVertexSet_iff.mp hw
                exact hsub (mem_mapVertexSet_iff.mpr ⟨v, hv, rfl⟩)⟩ }
        refine ⟨QuotientAddGroup.mk (∑ τ : f.support, Finsupp.single (lift τ) (f τ.1)), ?_⟩
        rw [chainMap_mk]; apply (chainEquivNondeg k m G).injective
        have hraw : rawChainMap k m i₂ (∑ τ : f.support, Finsupp.single (lift τ) (f τ.1)) =
            Finsupp.mapDomain Subtype.val f := by
          simp only [map_sum, rawChainMap_single]
          have hfac (τ : f.support) : i₂.comp (lift τ) = τ.1.1 := by ext v; rfl
          simp only [hfac]
          rw [Finsupp.mapDomain, Finsupp.sum, ← Finset.sum_coe_sort f.support]
        rw [hraw, ← chainEquivNondeg_symm_apply, AddEquiv.symm_apply_apply]
      obtain ⟨p₁, hp₁⟩ := factor1; obtain ⟨p₂, hp₂⟩ := factor2
      exact ⟨(p₁, p₂), by change chainMap k m i₁ p₁ + chainMap k m i₂ p₂ = c; rw [hp₁, hp₂, ← hc]⟩
  let eqv (m : ℕ) : Chain k m G ≃+ Chain k m G₁ × Chain k m G₂ :=
    (AddEquiv.ofBijective (inv m) (hbij m)).symm
  refine homologyAdditivityOfChainEquiv eqv fun m c ↦ ?_
  apply (eqv m).symm.injective
  simp only [AddEquiv.symm_apply_apply]
  change boundaryAt k m G c = inv m
    (boundaryAt k m G₁ (eqv (m + 1) c).1, boundaryAt k m G₂ (eqv (m + 1) c).2)
  have hc : c = inv (m + 1) (eqv (m + 1) c) := ((eqv (m + 1)).symm_apply_apply c).symm
  conv_lhs => rw [hc]
  have h1' := DFunLike.congr_fun (boundaryAt_comp_chainMap k m i₁) (eqv (m + 1) c).1
  have h2' := DFunLike.congr_fun (boundaryAt_comp_chainMap k m i₂) (eqv (m + 1) c).2
  simpa only [inv, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_add,
    AddMonoidHom.comp_apply] using congrArg₂ (· + ·) h1' h2'

end DimensionConnectivityAndAdditivity

section BoxHomotopyInvariance

variable {V W : Type*}

/-- Time-`t` slice morphism `v ↦ F(v, t)` of an `m`-step homotopy `F`. -/
@[expose] def sliceHom {G : _root_.Hypergraph V} {H : _root_.Hypergraph W} {m : ℕ}
    (F : Hom (G.boxProd (intervalHypergraph m)) H) (t : Fin (m + 1)) : Hom G H where
  toFun v := F ⟨(v.1, t), v.2, Set.mem_univ _⟩
  map_edge' e he := by
    obtain ⟨e', he', hsub⟩ := F.map_edge (mem_boxProd_edgeSet_iff.mpr
      (Or.inl ⟨e, he, t, Set.mem_univ _, rfl⟩))
    refine ⟨e', he', fun _ hw ↦ ?_⟩
    obtain ⟨v, hv, rfl⟩ := mem_mapVertexSet_iff.mp hw
    exact hsub (mem_mapVertexSet_iff.mpr ⟨⟨(v.1, t), v.2, Set.mem_univ _⟩, ⟨hv, rfl⟩, rfl⟩)

private def stepIntervalHom (m : ℕ) (j : Fin m) :
    Hom (intervalHypergraph 1) (intervalHypergraph m) where
  toFun t := ⟨if t.1 = 0 then j.castSucc else j.succ, Set.mem_univ _⟩
  map_edge' e he := by
    obtain ⟨i, rfl⟩ := mem_intervalHypergraph_edgeSet_iff.mp he
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    refine ⟨{j.castSucc, j.succ}, mem_intervalHypergraph_edgeSet_iff.mpr ⟨j, rfl⟩, fun _ hw ↦ ?_⟩
    obtain ⟨t, -, rfl⟩ := mem_mapVertexSet_iff.mp hw
    by_cases h : t.1 = 0 <;> simp [h]

private def stepHom {G : _root_.Hypergraph V} {H : _root_.Hypergraph W} {m : ℕ}
    (F : Hom (G.boxProd (intervalHypergraph m)) H) (j : Fin m) :
    Hom (G.boxProd (intervalHypergraph 1)) H :=
  F.comp ((Hom.id G).boxProdMap (stepIntervalHom m j))

private lemma sliceHom_stepHom_zero {G : _root_.Hypergraph V} {H : _root_.Hypergraph W} {m : ℕ}
    (F : Hom (G.boxProd (intervalHypergraph m)) H) (j : Fin m) :
    sliceHom (stepHom F j) 0 = sliceHom F j.castSucc := by
  ext v; rfl

private lemma sliceHom_stepHom_one {G : _root_.Hypergraph V} {H : _root_.Hypergraph W} {m : ℕ}
    (F : Hom (G.boxProd (intervalHypergraph m)) H) (j : Fin m) :
    sliceHom (stepHom F j) 1 = sliceHom F j.succ := by
  ext v; rfl

/-- The 1-step prism cube `prismCube F σ : SingularCube .box (n + 1) H` sending
`x ↦ F(σ(Fin.tail x), x 0)`. -/
@[expose] def prismCube {G : _root_.Hypergraph V} {H : _root_.Hypergraph W}
    (F : Hom (G.boxProd (intervalHypergraph 1)) H) {n : ℕ} (σ : SingularCube .box n G) :
    SingularCube .box (n + 1) H where
  toFun x := F ⟨((σ ⟨Fin.tail x.1, by simp⟩ : V), (x.1 0 : Fin 2)),
    (σ ⟨Fin.tail x.1, by simp⟩).2, Set.mem_univ _⟩
  map_edge' s hs := by
    rw [cube_box] at hs
    obtain ⟨u, v, hdist, rfl⟩ := (mem_boxCube_edgeSet_iff_hammingDist (Nat.succ_pos n)).mp hs
    obtain ⟨p, hp, hother⟩ :=
      SimpleGraph.uniformHammingGraph_adj_iff_hammingDist_eq_one.mpr hdist
    cases p using Fin.cases with
    | zero =>
      have htail : Fin.tail u = Fin.tail v := funext fun i ↦ hother i.succ (Fin.succ_ne_zero i)
      let w := σ ⟨Fin.tail u, by simp⟩
      obtain ⟨e', he', hsub⟩ := F.map_edge (mem_boxProd_edgeSet_iff.mpr
        (Or.inr ⟨w.1, w.2, {(0 : Fin 1).castSucc, (0 : Fin 1).succ},
          mem_intervalHypergraph_edgeSet_iff.mpr ⟨0, rfl⟩, rfl⟩))
      refine ⟨e', he', fun _ hq ↦ ?_⟩
      obtain ⟨x, hx, rfl⟩ := mem_mapVertexSet_iff.mp hq
      have htx : Fin.tail x.1 = Fin.tail u := by
        rcases Set.mem_insert_iff.mp hx with hx | hx
        · exact congrArg Fin.tail hx
        · rw [Set.mem_singleton_iff.mp hx, htail]
      have hx_tail : σ ⟨Fin.tail x.1, by simp⟩ = w := congrArg σ (Subtype.ext htx)
      have hmem : (⟨(w.1, x.1 0), w.2, Set.mem_univ _⟩ : V(G.boxProd (intervalHypergraph 1))).1 ∈
          {(w.1 : V)} ×ˢ {(0 : Fin 1).castSucc, (0 : Fin 1).succ} := by
        refine ⟨rfl, ?_⟩
        generalize x.1 0 = b; fin_cases b <;> simp
      have h1 := hsub (mem_mapVertexSet_iff.mpr ⟨⟨(w.1, x.1 0), w.2, Set.mem_univ _⟩, hmem, rfl⟩)
      have hv_eq : (⟨((σ ⟨Fin.tail x.1, by simp⟩ : V), x.1 0),
          (σ ⟨Fin.tail x.1, by simp⟩).2, Set.mem_univ _⟩ : V(G.boxProd (intervalHypergraph 1))) =
          ⟨(w.1, x.1 0), w.2, Set.mem_univ _⟩ :=
        Subtype.ext (Prod.ext (congrArg Subtype.val hx_tail) rfl)
      rw [hv_eq]; exact h1
    | succ i =>
      cases n with
      | zero => exact Fin.elim0 i
      | succ m =>
        have h0 : u 0 = v 0 := hother 0 (Fin.succ_ne_zero i).symm
        have hdt : hammingDist (Fin.tail u) (Fin.tail v) = 1 :=
          SimpleGraph.uniformHammingGraph_adj_iff_hammingDist_eq_one.mp
            ⟨i, hp, fun j hj ↦ hother j.succ ((Fin.succ_injective _).ne hj)⟩
        have hedge : {Fin.tail u, Fin.tail v} ∈ E(cube .box (m + 1)) := by
          rw [cube_box, mem_boxCube_edgeSet_iff_hammingDist (Nat.succ_pos m)]
          exact ⟨Fin.tail u, Fin.tail v, hdt, rfl⟩
        obtain ⟨e, he, hsub_σ⟩ := σ.map_edge hedge
        obtain ⟨e', he', hsub_F⟩ := F.map_edge (mem_boxProd_edgeSet_iff.mpr
          (Or.inl ⟨e, he, u 0, Set.mem_univ _, rfl⟩))
        refine ⟨e', he', fun _ hq ↦ ?_⟩
        obtain ⟨x, hx, rfl⟩ := mem_mapVertexSet_iff.mp hq
        have hx0 : x.1 0 = u 0 := by
          rcases Set.mem_insert_iff.mp hx with hx | hx
          · rw [hx]
          · rw [Set.mem_singleton_iff.mp hx, h0]
        have hxt : Fin.tail x.1 ∈ ({Fin.tail u, Fin.tail v} : Set (Fin (m + 1) → Fin 2)) := by
          rcases Set.mem_insert_iff.mp hx with hx | hx
          · exact Or.inl (congrArg Fin.tail hx)
          · exact Or.inr (congrArg Fin.tail (Set.mem_singleton_iff.mp hx))
        have hσx : (σ ⟨Fin.tail x.1, by simp⟩ : V) ∈ e :=
          hsub_σ (mem_mapVertexSet_iff.mpr ⟨⟨Fin.tail x.1, by simp⟩, hxt, rfl⟩)
        exact hsub_F (mem_mapVertexSet_iff.mpr
          ⟨⟨((σ ⟨Fin.tail x.1, by simp⟩ : V), x.1 0), (σ ⟨Fin.tail x.1, by simp⟩).2,
              Set.mem_univ _⟩, ⟨hσx, hx0⟩, rfl⟩)

private lemma prismCube_faceA_zero {G : _root_.Hypergraph V} {H : _root_.Hypergraph W}
    (F : Hom (G.boxProd (intervalHypergraph 1)) H) {n : ℕ} (σ : SingularCube .box n G) :
    (prismCube F σ).faceA 0 = (sliceHom F 0).comp σ := by
  ext v
  rw [Hom.toFun_eq_coe, Hom.toFun_eq_coe, SingularCube.faceA_apply, Hom.comp_apply]
  rfl

private lemma prismCube_faceB_zero {G : _root_.Hypergraph V} {H : _root_.Hypergraph W}
    (F : Hom (G.boxProd (intervalHypergraph 1)) H) {n : ℕ} (σ : SingularCube .box n G) :
    (prismCube F σ).faceB 0 = (sliceHom F 1).comp σ := by
  ext v
  rw [Hom.toFun_eq_coe, Hom.toFun_eq_coe, SingularCube.faceB_apply, Hom.comp_apply]
  rfl

private lemma prismCube_faceA_succ {G : _root_.Hypergraph V} {H : _root_.Hypergraph W}
    (F : Hom (G.boxProd (intervalHypergraph 1)) H) {n : ℕ} (σ : SingularCube .box (n + 1) G)
    (i : Fin (n + 1)) : (prismCube F σ).faceA i.succ = prismCube F (σ.faceA i) := by
  ext v
  rw [Hom.toFun_eq_coe, Hom.toFun_eq_coe, SingularCube.faceA_apply]
  dsimp only [prismCube, Hom.coe_mk]
  refine congrArg (fun x : V(H) ↦ (x : W)) (congrArg F (Subtype.ext (Prod.ext ?_ ?_)))
  · dsimp only
    rw [SingularCube.faceA_apply]
    exact congrArg (fun x : V(G) ↦ (x : V))
      (congrArg σ (Subtype.ext (by rw [insertNth_succ_eq_cons_tail, Fin.tail_cons])))
  · dsimp only
    rw [insertNth_succ_eq_cons_tail, Fin.cons_zero]

private lemma prismCube_faceB_succ {G : _root_.Hypergraph V} {H : _root_.Hypergraph W}
    (F : Hom (G.boxProd (intervalHypergraph 1)) H) {n : ℕ} (σ : SingularCube .box (n + 1) G)
    (i : Fin (n + 1)) : (prismCube F σ).faceB i.succ = prismCube F (σ.faceB i) := by
  ext v
  rw [Hom.toFun_eq_coe, Hom.toFun_eq_coe, SingularCube.faceB_apply]
  dsimp only [prismCube, Hom.coe_mk]
  refine congrArg (fun x : V(H) ↦ (x : W)) (congrArg F (Subtype.ext (Prod.ext ?_ ?_)))
  · dsimp only
    rw [SingularCube.faceB_apply]
    exact congrArg (fun x : V(G) ↦ (x : V))
      (congrArg σ (Subtype.ext (by rw [insertNth_succ_eq_cons_tail, Fin.tail_cons])))
  · dsimp only
    rw [insertNth_succ_eq_cons_tail, Fin.cons_zero]

/-- Raw 1-step prism homomorphism `Q_n^□(G) →+ Q_{n+1}^□(H)`. -/
@[expose] noncomputable def prismRawHom {G : _root_.Hypergraph V} {H : _root_.Hypergraph W}
    (F : Hom (G.boxProd (intervalHypergraph 1)) H) (n : ℕ) :
    RawChain .box n G →+ RawChain .box (n + 1) H :=
  Finsupp.mapDomain.addMonoidHom (prismCube F)

lemma prismRawHom_def {G : _root_.Hypergraph V} {H : _root_.Hypergraph W}
    (F : Hom (G.boxProd (intervalHypergraph 1)) H) (n : ℕ) :
    prismRawHom F n = Finsupp.mapDomain.addMonoidHom (prismCube F) := rfl

@[simp] theorem prismRawHom_single {G : _root_.Hypergraph V} {H : _root_.Hypergraph W}
    (F : Hom (G.boxProd (intervalHypergraph 1)) H) {n : ℕ} (σ : SingularCube .box n G) (m : ℤ) :
    prismRawHom F n (Finsupp.single σ m) = Finsupp.single (prismCube F σ) m := by
  simp [prismRawHom_def]

/-- `prismRawHom F n` preserves degenerate chains. -/
theorem prismRawHom_mem_degenSubgroup {G : _root_.Hypergraph V} {H : _root_.Hypergraph W}
    (F : Hom (G.boxProd (intervalHypergraph 1)) H) (n : ℕ) {c : RawChain .box n G}
    (hc : c ∈ degenSubgroup .box n G) :
    prismRawHom F n c ∈ degenSubgroup .box (n + 1) H := by
  induction hc using AddSubgroup.closure_induction with
  | mem _ hx =>
    obtain ⟨σ, hσ, rfl⟩ := hx
    cases n with
    | zero => exact (SingularCube.not_isDegenerate_zero σ hσ).elim
    | succ m =>
      obtain ⟨j, hj⟩ := (SingularCube.isDegenerate_iff_exists_faceA_eq_faceB σ).mp hσ
      rw [prismRawHom_single, degenSubgroup_def]
      refine AddSubgroup.subset_closure ⟨prismCube F σ, ?_, rfl⟩
      refine SingularCube.isDegenerate_of_faceA_eq_faceB (i := j.succ) ?_
      rw [prismCube_faceA_succ, prismCube_faceB_succ, hj]
  | zero => simp
  | add _ _ _ _ ha hb => simpa using add_mem ha hb
  | neg _ _ ha => simpa using neg_mem ha

/-- Normalized 1-step prism homomorphism `C_n^□(G) →+ C_{n+1}^□(H)`. -/
@[expose] noncomputable def prismChainHom {G : _root_.Hypergraph V} {H : _root_.Hypergraph W}
    (F : Hom (G.boxProd (intervalHypergraph 1)) H) (n : ℕ) :
    Chain .box n G →+ Chain .box (n + 1) H :=
  QuotientAddGroup.map (degenSubgroup .box n G) (degenSubgroup .box (n + 1) H) (prismRawHom F n)
    (fun _ hc ↦ prismRawHom_mem_degenSubgroup F n hc)

lemma prismChainHom_def {G : _root_.Hypergraph V} {H : _root_.Hypergraph W}
    (F : Hom (G.boxProd (intervalHypergraph 1)) H) (n : ℕ) :
    prismChainHom F n = QuotientAddGroup.map (degenSubgroup .box n G)
      (degenSubgroup .box (n + 1) H) (prismRawHom F n)
      (fun _ hc ↦ prismRawHom_mem_degenSubgroup F n hc) := rfl

@[simp] theorem prismChainHom_mk {G : _root_.Hypergraph V} {H : _root_.Hypergraph W}
    (F : Hom (G.boxProd (intervalHypergraph 1)) H) (n : ℕ) (c : RawChain .box n G) :
    prismChainHom F n (QuotientAddGroup.mk c) = QuotientAddGroup.mk (prismRawHom F n c) := rfl

/-- Degree-`0` prism chain homotopy identity `∂_1(P_0 c) = (f_1)_#(c) - (f_0)_#(c)`. -/
theorem boundaryAt_comp_prismChainHom_zero {G : _root_.Hypergraph V} {H : _root_.Hypergraph W}
    (F : Hom (G.boxProd (intervalHypergraph 1)) H) (c : Chain .box 0 G) :
    boundaryAt .box 0 H (prismChainHom F 0 c) =
      chainMap .box 0 (sliceHom F 1) c - chainMap .box 0 (sliceHom F 0) c := by
  induction c using QuotientAddGroup.induction_on with | _ r =>
  induction r using Finsupp.induction_linear with
  | zero => simp
  | add _ _ ha hb => simp only [QuotientAddGroup.mk_add, map_add] at *; rw [ha, hb]; abel
  | single σ m =>
    rw [prismChainHom_mk, boundaryAt_mk, prismRawHom_single, rawBoundary_single,
      Fin.sum_univ_one, prismCube_faceA_zero, prismCube_faceB_zero,
      chainMap_mk, chainMap_mk, rawChainMap_single, rawChainMap_single,
      Fin.val_zero, zero_add, pow_one, neg_one_zsmul, neg_sub, smul_sub,
      QuotientAddGroup.mk_sub]
    have hs (τ : SingularCube .box 0 H) :
        m • Finsupp.single τ (1 : ℤ) = Finsupp.single τ m := by simp
    rw [hs ((sliceHom F 1).comp σ), hs ((sliceHom F 0).comp σ)]

/-- Positive-degree prism chain homotopy identity
`∂_{n+2}(P_{n+1} c) + P_n(∂_{n+1} c) = (f_1)_#(c) - (f_0)_#(c)`. -/
theorem boundaryAt_comp_prismChainHom_succ {G : _root_.Hypergraph V} {H : _root_.Hypergraph W}
    (F : Hom (G.boxProd (intervalHypergraph 1)) H) (n : ℕ) (c : Chain .box (n + 1) G) :
    boundaryAt .box (n + 1) H (prismChainHom F (n + 1) c) +
        prismChainHom F n (boundaryAt .box n G c) =
      chainMap .box (n + 1) (sliceHom F 1) c - chainMap .box (n + 1) (sliceHom F 0) c := by
  induction c using QuotientAddGroup.induction_on with | _ r =>
  induction r using Finsupp.induction_linear with
  | zero => simp
  | add _ _ ha hb =>
    simp only [QuotientAddGroup.mk_add, map_add] at *
    rw [add_add_add_comm, ha, hb]; abel
  | single σ m =>
    have h1 : boundaryAt .box (n + 1) H (prismChainHom F (n + 1) (QuotientAddGroup.mk
          (Finsupp.single σ m))) +
        prismChainHom F n (boundaryAt .box n G (QuotientAddGroup.mk (Finsupp.single σ m))) =
      QuotientAddGroup.mk (rawBoundary .box (n + 1) H (Finsupp.single (prismCube F σ) m)) +
        QuotientAddGroup.mk (prismRawHom F n (rawBoundary .box n G (Finsupp.single σ m))) := by
      rw [prismChainHom_mk, prismRawHom_single, boundaryAt_mk, boundaryAt_mk, prismChainHom_mk]
    rw [h1, chainMap_mk, chainMap_mk, rawChainMap_single, rawChainMap_single,
      ← QuotientAddGroup.mk_add, ← QuotientAddGroup.mk_sub]
    apply congrArg QuotientAddGroup.mk
    rw [rawBoundary_single, Fin.sum_univ_succ, prismCube_faceA_zero, prismCube_faceB_zero,
      Fin.val_zero, zero_add, pow_one, neg_one_zsmul, neg_sub]
    have hpow (x : Fin (n + 1)) :
        (-1 : ℤ) ^ (x.succ.1 + 1) = -((-1 : ℤ) ^ (x.1 + 1)) := by
      rw [Fin.val_succ, pow_succ, mul_neg_one]
    have htail : ∑ x : Fin (n + 1), ((-1 : ℤ) ^ (x.1 + 1)) •
        (Finsupp.single ((prismCube F σ).faceA x.succ) 1 -
         Finsupp.single ((prismCube F σ).faceB x.succ) 1) =
        prismRawHom F n (rawBoundary .box n G (Finsupp.single σ 1)) := by
      rw [rawBoundary_single_one, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_zsmul, map_sub, prismRawHom_single, prismRawHom_single,
        prismCube_faceA_succ, prismCube_faceB_succ]
    simp only [hpow, neg_zsmul, Finset.sum_neg_distrib, htail]
    have hraw : rawBoundary .box n G (Finsupp.single σ m) =
        m • rawBoundary .box n G (Finsupp.single σ 1) := by
      rw [rawBoundary_single, rawBoundary_single_one]
    rw [hraw, map_zsmul, smul_add, smul_neg, neg_add_cancel_right]
    have hs (τ : SingularCube .box (n + 1) H) :
        Finsupp.single τ m = m • Finsupp.single τ (1 : ℤ) := by simp
    rw [hs ((sliceHom F 1).comp σ), hs ((sliceHom F 0).comp σ), ← smul_sub]

private theorem homologyMap_eq_of_one_step {G : _root_.Hypergraph V} {H : _root_.Hypergraph W}
    (n : ℕ) (F : Hom (G.boxProd (intervalHypergraph 1)) H) :
    homologyMap .box n (sliceHom F 0) = homologyMap .box n (sliceHom F 1) := by
  refine AddMonoidHom.ext fun q ↦ ?_
  induction q using QuotientAddGroup.induction_on with | _ z =>
  rcases z with ⟨z, hz⟩
  rw [homologyMap_mk, homologyMap_mk, eq_comm, QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
  change -(chainMap .box n (sliceHom F 1) z) + chainMap .box n (sliceHom F 0) z ∈
    boundaries .box n H
  have hneg : chainMap .box n (sliceHom F 1) z - chainMap .box n (sliceHom F 0) z ∈
      boundaries .box n H := by
    cases n with
    | zero => exact ⟨prismChainHom F 0 z, boundaryAt_comp_prismChainHom_zero F z⟩
    | succ m =>
      refine ⟨prismChainHom F (m + 1) z, ?_⟩
      have hcy : boundaryAt .box m G z = 0 := hz
      have hid := boundaryAt_comp_prismChainHom_succ F m z
      rw [hcy, map_zero, add_zero] at hid; exact hid
  simpa [sub_eq_add_neg, add_comm] using neg_mem hneg

/-- `m`-step homotopic morphisms induce equal maps on $\Box$-homology in every degree. -/
theorem homologyMap_eq_of_isHomotopicSteps {G : _root_.Hypergraph V} {H : _root_.Hypergraph W}
    {m n : ℕ} {f g : Hom G H} (h : IsHomotopicSteps m f g) :
    homologyMap .box n f = homologyMap .box n g := by
  obtain ⟨F, h0, hm⟩ := h
  have hind : ∀ t : ℕ, (ht : t ≤ m) →
      homologyMap .box n (sliceHom F ⟨t, Nat.lt_succ_of_le ht⟩) =
        homologyMap .box n (sliceHom F 0) := by
    intro t; induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro ht
      have h1 := homologyMap_eq_of_one_step n (stepHom F ⟨t, by omega⟩)
      rw [sliceHom_stepHom_zero, sliceHom_stepHom_one] at h1
      exact h1.symm.trans (ih (Nat.le_of_succ_le ht))
  have hf : sliceHom F 0 = f := by ext v; exact congrArg Subtype.val (h0 v)
  have hg : sliceHom F (Fin.last m) = g := by ext v; exact congrArg Subtype.val (hm v)
  rw [← hf, ← hg]; exact (hind m le_rfl).symm

/-- Homotopic morphisms induce equal maps on $\Box$-homology in every degree. -/
theorem homologyMap_eq_of_isHomotopic {G : _root_.Hypergraph V} {H : _root_.Hypergraph W}
    {n : ℕ} {f g : Hom G H} (h : IsHomotopic f g) :
    homologyMap .box n f = homologyMap .box n g :=
  let ⟨_, hm⟩ := h; homologyMap_eq_of_isHomotopicSteps hm

/-- A homotopy equivalence `φ : HomotopyEquiv G H` induces an isomorphism
`H_n^□(G) ≃+ H_n^□(H)` in every degree `n`. -/
@[expose] noncomputable def HomotopyEquiv.homologyBoxEquiv {G : _root_.Hypergraph V}
  {H : _root_.Hypergraph W}
    (n : ℕ) (φ : HomotopyEquiv G H) : Homology .box n G ≃+ Homology .box n H :=
  AddMonoidHom.toAddEquiv (homologyMap .box n φ.toFun) (homologyMap .box n φ.invFun)
    (by
      rw [← homologyMap_comp, homologyMap_eq_of_isHomotopic φ.left_inv, homologyMap_id])
    (by
      rw [← homologyMap_comp, homologyMap_eq_of_isHomotopic φ.right_inv, homologyMap_id])

/-- Homotopy equivalent hypergraphs have isomorphic $\Box$-homology groups in every degree `n`. -/
theorem IsHomotopyEquiv.nonempty_homologyBoxEquiv {G : _root_.Hypergraph V}
    {H : _root_.Hypergraph W}
    (n : ℕ) (h : IsHomotopyEquiv G H) : Nonempty (Homology .box n G ≃+ Homology .box n H) :=
  let ⟨φ⟩ := h; ⟨φ.homologyBoxEquiv n⟩

end BoxHomotopyInvariance

end PaperLib.Hypergraph
