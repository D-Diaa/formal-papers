module

public import PaperLib.AlgebraicTopology.SimplicialComplex.HypergraphHomology.Basic
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Cubical Chain Complexes, Homology, and Relative Homology for Hypergraphs

Formalizes singular $(n, *)$-hypercubes, normalized cubical chain complexes, functoriality,
relative homology, and the localization-to-excision passage for set-based undirected hypergraphs
(`Hypergraph V`).

## Main definitions

- **Singular cubes and face operators**: `PaperLib.Hypergraph.SingularCube`,
  `PaperLib.Hypergraph.SingularCube.IsDegenerate`, `PaperLib.Hypergraph.NondegCube`,
  `PaperLib.Hypergraph.SingularCube.faceA`, `PaperLib.Hypergraph.SingularCube.faceB`.
- **Raw and normalized cubical chain complexes**: `PaperLib.Hypergraph.RawChain`,
  `PaperLib.Hypergraph.degenSubgroup`, `PaperLib.Hypergraph.Chain`,
  `PaperLib.Hypergraph.chainEquivNondeg`, `PaperLib.Hypergraph.rawBoundary`,
  `PaperLib.Hypergraph.boundaryAt`, `PaperLib.Hypergraph.boundary`.
- **Homology and relative homology**: `PaperLib.Hypergraph.cycles`,
  `PaperLib.Hypergraph.boundaries`, `PaperLib.Hypergraph.Homology`,
  `PaperLib.Hypergraph.rawChainMap`, `PaperLib.Hypergraph.chainMap`,
  `PaperLib.Hypergraph.homologyMap`, `PaperLib.Hypergraph.homologyEquivOfIso`,
  `PaperLib.Hypergraph.relSubchain`, `PaperLib.Hypergraph.RelChain`,
  `PaperLib.Hypergraph.relBoundaryAt`, `PaperLib.Hypergraph.relBoundary`,
  `PaperLib.Hypergraph.relCycles`, `PaperLib.Hypergraph.relBoundaries`,
  `PaperLib.Hypergraph.RelHomology`, `PaperLib.Hypergraph.relChainMap`,
  `PaperLib.Hypergraph.relHomologyMap`, and `PaperLib.Hypergraph.relHomologyEquivOfCover`.

## Main results

- `PaperLib.Hypergraph.SingularCube.faceA_faceA`,
  `PaperLib.Hypergraph.rawBoundary_mem_degenSubgroup`,
  `PaperLib.Hypergraph.boundary_comp_boundary`, `PaperLib.Hypergraph.boundaries_le_cycles`,
  `PaperLib.Hypergraph.homologyMap_comp`, `PaperLib.Hypergraph.relBoundary_comp_relBoundary`,
  `PaperLib.Hypergraph.relHomologyMap_traceInclusion_bijective`.

## References

- H. Barcelo, V. Capraro, J. A. White, *Discrete homology theory for metric spaces*,
  Bull. Lond. Math. Soc. **46** (2014), no. 5, 889–905, `doi:10.1112/blms/bdu043`.
- S. Bressan, J. Li, S. Ren, J. Wu, *The embedded homology of hypergraphs and applications*,
  Asian J. Math. **23** (2019), no. 3, 479–500, `doi:10.4310/ajm.2019.v23.n3.a6`.
- A. Hatcher, *Algebraic Topology*, Cambridge University Press (2002), ISBN `0-521-79540-0`.
- W. S. Massey, *A Basic Course in Algebraic Topology*, GTM 127, Springer (1991),
  `doi:10.1007/978-1-4939-9063-4`.
- C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press (1994),
  `doi:10.1017/cbo9781139644136`.
-/

public section

namespace PaperLib.Hypergraph

open _root_.Hypergraph
open scoped Finset

section SingularCubes

variable {V : Type*}

/-- A *singular `(n, k)`-hypercube* in `G` is a hypergraph morphism `Hom (cube k n) G`. -/
abbrev SingularCube {V : Type*} (k : CubeKind) (n : ℕ) (G : _root_.Hypergraph V) : Type _ :=
  Hom (cube k n) G

namespace SingularCube

/-- A singular `(n, k)`-hypercube `σ` is *degenerate* if it is independent of some coordinate
`i : Fin n`. -/
@[expose] def IsDegenerate {k : CubeKind} {n : ℕ} {G : _root_.Hypergraph V} (σ : SingularCube k n G)
  : Prop :=
  ∃ i : Fin n, ∀ v : Fin n → Fin 2,
    σ ⟨Function.update v i 0, cube_vertexSet k n ▸ Set.mem_univ _⟩ =
      σ ⟨Function.update v i 1, cube_vertexSet k n ▸ Set.mem_univ _⟩

lemma isDegenerate_def {k : CubeKind} {n : ℕ} {G : _root_.Hypergraph V} (σ : SingularCube k n G) :
    σ.IsDegenerate ↔ ∃ i : Fin n, ∀ v : Fin n → Fin 2,
      σ ⟨Function.update v i 0, cube_vertexSet k n ▸ Set.mem_univ _⟩ =
        σ ⟨Function.update v i 1, cube_vertexSet k n ▸ Set.mem_univ _⟩ :=
  Iff.rfl

/-- Every singular `0`-cube is nondegenerate. -/
@[simp] theorem not_isDegenerate_zero {k : CubeKind} {G : _root_.Hypergraph V}
  (σ : SingularCube k 0 G) :
    ¬ σ.IsDegenerate := by
  rintro ⟨i, -⟩; exact Fin.elim0 i

/-- Characterization of `IsDegenerate` at positive dimension via `Fin.insertNth`. -/
theorem isDegenerate_iff_insertNth {k : CubeKind} {n : ℕ} {G : _root_.Hypergraph V}
    (σ : SingularCube k (n + 1) G) :
    σ.IsDegenerate ↔ ∃ i : Fin (n + 1), ∀ v : Fin n → Fin 2,
      σ ⟨Fin.insertNth (α := fun _ ↦ Fin 2) i 0 v, cube_vertexSet k (n + 1) ▸ Set.mem_univ _⟩ =
        σ ⟨Fin.insertNth (α := fun _ ↦ Fin 2) i 1 v,
          cube_vertexSet k (n + 1) ▸ Set.mem_univ _⟩ := by
  refine exists_congr fun i ↦ ⟨fun h v ↦ ?_, fun h v ↦ ?_⟩
  · have h0 := h (Fin.insertNth (α := fun _ ↦ Fin 2) i 0 v)
    simpa only [Fin.update_insertNth] using h0
  · have h0 : (⟨Function.update v i 0, by simp⟩ : V(cube k (n + 1))) =
        ⟨Fin.insertNth (α := fun _ ↦ Fin 2) i 0 (Fin.removeNth i v), by simp⟩ :=
      Subtype.ext (Fin.insertNth_removeNth i 0 v).symm
    have h1 : (⟨Function.update v i 1, by simp⟩ : V(cube k (n + 1))) =
        ⟨Fin.insertNth (α := fun _ ↦ Fin 2) i 1 (Fin.removeNth i v), by simp⟩ :=
      Subtype.ext (Fin.insertNth_removeNth i 1 v).symm
    exact (congrArg σ h0).trans ((h (Fin.removeNth i v)).trans (congrArg σ h1).symm)

/-- The lower `i`-th face operator `A_i σ = σ ∘ δ_i^0`. -/
@[expose] def faceA {k : CubeKind} {n : ℕ} {G : _root_.Hypergraph V}
    (i : Fin (n + 1)) (σ : SingularCube k (n + 1) G) : SingularCube k n G :=
  σ.comp (faceInclusion k n i 0)

lemma faceA_def {k : CubeKind} {n : ℕ} {G : _root_.Hypergraph V}
    (i : Fin (n + 1)) (σ : SingularCube k (n + 1) G) :
    σ.faceA i = σ.comp (faceInclusion k n i 0) := rfl

/-- The upper `i`-th face operator `B_i σ = σ ∘ δ_i^1`. -/
@[expose] def faceB {k : CubeKind} {n : ℕ} {G : _root_.Hypergraph V}
    (i : Fin (n + 1)) (σ : SingularCube k (n + 1) G) : SingularCube k n G :=
  σ.comp (faceInclusion k n i 1)

lemma faceB_def {k : CubeKind} {n : ℕ} {G : _root_.Hypergraph V}
    (i : Fin (n + 1)) (σ : SingularCube k (n + 1) G) :
    σ.faceB i = σ.comp (faceInclusion k n i 1) := rfl

@[simp] theorem faceA_apply {k : CubeKind} {n : ℕ} {G : _root_.Hypergraph V}
    (i : Fin (n + 1)) (σ : SingularCube k (n + 1) G) (v : V(cube k n)) :
    σ.faceA i v =
      σ ⟨Fin.insertNth (α := fun _ ↦ Fin 2) i 0 v.1,
        cube_vertexSet k (n + 1) ▸ Set.mem_univ _⟩ := by
  rw [faceA_def, Hom.comp_apply]; exact congrArg σ (Subtype.ext (faceInclusion_apply k n i 0 v))

@[simp] theorem faceB_apply {k : CubeKind} {n : ℕ} {G : _root_.Hypergraph V}
    (i : Fin (n + 1)) (σ : SingularCube k (n + 1) G) (v : V(cube k n)) :
    σ.faceB i v =
      σ ⟨Fin.insertNth (α := fun _ ↦ Fin 2) i 1 v.1,
        cube_vertexSet k (n + 1) ▸ Set.mem_univ _⟩ := by
  rw [faceB_def, Hom.comp_apply]; exact congrArg σ (Subtype.ext (faceInclusion_apply k n i 1 v))

/-- A singular `(n + 1)`-cube is degenerate iff `σ.faceA i = σ.faceB i` for some `i`. -/
theorem isDegenerate_iff_exists_faceA_eq_faceB {k : CubeKind} {n : ℕ} {G : _root_.Hypergraph V}
    (σ : SingularCube k (n + 1) G) : σ.IsDegenerate ↔ ∃ i : Fin (n + 1), σ.faceA i = σ.faceB i := by
  rw [isDegenerate_iff_insertNth]
  exact exists_congr fun i ↦
    ⟨fun h ↦ by ext v; exact congrArg Subtype.val (by simpa using h v.1),
      fun h v ↦ by
        simpa using DFunLike.congr_fun h ⟨v, cube_vertexSet k n ▸ Set.mem_univ _⟩⟩

/-- If `σ.faceA i = σ.faceB i`, then `σ` is degenerate. -/
theorem isDegenerate_of_faceA_eq_faceB {k : CubeKind} {n : ℕ} {G : _root_.Hypergraph V}
    {σ : SingularCube k (n + 1) G} {i : Fin (n + 1)} (h : σ.faceA i = σ.faceB i) :
    σ.IsDegenerate :=
  (isDegenerate_iff_exists_faceA_eq_faceB σ).mpr ⟨i, h⟩

/-- Cubical face identity `A_i A_{j+1} σ = A_j A_i σ` for `i ≤ j`. -/
theorem faceA_faceA {k : CubeKind} {n : ℕ} {G : _root_.Hypergraph V}
    (σ : SingularCube k (n + 2) G) {i j : Fin (n + 1)} (hij : i ≤ j) :
    (σ.faceA j.succ).faceA i = (σ.faceA i.castSucc).faceA j := by
  simp only [faceA_def, Hom.comp_assoc, faceInclusion_comp_faceInclusion hij 0 0]

/-- Cubical face identity `A_i B_{j+1} σ = B_j A_i σ` for `i ≤ j`. -/
theorem faceB_faceA {k : CubeKind} {n : ℕ} {G : _root_.Hypergraph V}
    (σ : SingularCube k (n + 2) G) {i j : Fin (n + 1)} (hij : i ≤ j) :
    (σ.faceB j.succ).faceA i = (σ.faceA i.castSucc).faceB j := by
  simp only [faceA_def, faceB_def, Hom.comp_assoc, faceInclusion_comp_faceInclusion hij 0 1]

/-- Cubical face identity `B_i A_{j+1} σ = A_j B_i σ` for `i ≤ j`. -/
theorem faceA_faceB {k : CubeKind} {n : ℕ} {G : _root_.Hypergraph V}
    (σ : SingularCube k (n + 2) G) {i j : Fin (n + 1)} (hij : i ≤ j) :
    (σ.faceA j.succ).faceB i = (σ.faceB i.castSucc).faceA j := by
  simp only [faceA_def, faceB_def, Hom.comp_assoc, faceInclusion_comp_faceInclusion hij 1 0]

/-- Cubical face identity `B_i B_{j+1} σ = B_j B_i σ` for `i ≤ j`. -/
theorem faceB_faceB {k : CubeKind} {n : ℕ} {G : _root_.Hypergraph V}
    (σ : SingularCube k (n + 2) G) {i j : Fin (n + 1)} (hij : i ≤ j) :
    (σ.faceB j.succ).faceB i = (σ.faceB i.castSucc).faceB j := by
  simp only [faceB_def, Hom.comp_assoc, faceInclusion_comp_faceInclusion hij 1 1]

private lemma exists_cast_of_ne {n : ℕ} {i j : Fin (n + 2)} (hij : i ≠ j) :
    (∃ (i' j' : Fin (n + 1)), i' ≤ j' ∧ i = i'.castSucc ∧ j = j'.succ) ∨
      (∃ (i' j' : Fin (n + 1)), j' ≤ i' ∧ i = i'.succ ∧ j = j'.castSucc) := by
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · rw [Fin.lt_def] at hlt
    refine Or.inl ⟨⟨i.1, by omega⟩, ⟨j.1 - 1, by omega⟩, ?_, Fin.ext rfl, Fin.ext (by simp; omega)⟩
    rw [Fin.le_def]; simp; omega
  · rw [Fin.lt_def] at hgt
    refine Or.inr ⟨⟨i.1 - 1, by omega⟩, ⟨j.1, by omega⟩, ?_, Fin.ext (by simp; omega), Fin.ext rfl⟩
    rw [Fin.le_def]; simp; omega

/-- If `σ` is degenerate at coordinate `j ≠ i`, then `σ.faceA i` is degenerate. -/
theorem IsDegenerate.faceA_of_ne {k : CubeKind} {n : ℕ} {G : _root_.Hypergraph V}
    {σ : SingularCube k (n + 2) G} {i j : Fin (n + 2)}
    (hj : σ.faceA j = σ.faceB j) (hij : i ≠ j) : (σ.faceA i).IsDegenerate := by
  rcases exists_cast_of_ne hij with ⟨i', j', hle, rfl, rfl⟩ | ⟨i', j', hle, rfl, rfl⟩
  · refine isDegenerate_of_faceA_eq_faceB (i := j') ?_
    rw [← faceA_faceA σ hle, hj, faceB_faceA σ hle]
  · refine isDegenerate_of_faceA_eq_faceB (i := j') ?_
    rw [faceA_faceA σ hle, hj, ← faceA_faceB σ hle]

/-- If `σ` is degenerate at coordinate `j ≠ i`, then `σ.faceB i` is degenerate. -/
theorem IsDegenerate.faceB_of_ne {k : CubeKind} {n : ℕ} {G : _root_.Hypergraph V}
    {σ : SingularCube k (n + 2) G} {i j : Fin (n + 2)}
    (hj : σ.faceA j = σ.faceB j) (hij : i ≠ j) : (σ.faceB i).IsDegenerate := by
  rcases exists_cast_of_ne hij with ⟨i', j', hle, rfl, rfl⟩ | ⟨i', j', hle, rfl, rfl⟩
  · refine isDegenerate_of_faceA_eq_faceB (i := j') ?_
    rw [← faceA_faceB σ hle, hj, faceB_faceB σ hle]
  · refine isDegenerate_of_faceA_eq_faceB (i := j') ?_
    rw [faceB_faceA σ hle, hj, ← faceB_faceB σ hle]

end SingularCube

/-- Nondegenerate singular `(n, k)`-hypercubes in `G`. -/
abbrev NondegCube {V : Type*} (k : CubeKind) (n : ℕ) (G : _root_.Hypergraph V) : Type _ :=
  {σ : SingularCube k n G // ¬ σ.IsDegenerate}

end SingularCubes

section RawAndNormalizedChains

variable {V : Type*}

/-- The raw cubical chain group `Q_n^*(G) = ℤ^{(S_n^*(G))}`. -/
abbrev RawChain {V : Type*} (k : CubeKind) (n : ℕ) (G : _root_.Hypergraph V) : Type _ :=
  SingularCube k n G →₀ ℤ

/-- The subgroup `D_n^*(G) ≤ Q_n^*(G)` generated by degenerate singular `(n, k)`-hypercubes. -/
@[expose] noncomputable def degenSubgroup (k : CubeKind) (n : ℕ) (G : _root_.Hypergraph V) :
    AddSubgroup (RawChain k n G) :=
  AddSubgroup.closure {Finsupp.single σ (1 : ℤ) | (σ : SingularCube k n G) (_ : σ.IsDegenerate)}

lemma degenSubgroup_def (k : CubeKind) (n : ℕ) (G : _root_.Hypergraph V) :
    degenSubgroup k n G =
      AddSubgroup.closure
        {Finsupp.single σ (1 : ℤ) | (σ : SingularCube k n G) (_ : σ.IsDegenerate)} := rfl

/-- Membership in `degenSubgroup k n G` holds iff all nondegenerate coefficients vanish. -/
@[grind =] theorem mem_degenSubgroup_iff_forall {k : CubeKind} {n : ℕ}
  {G : _root_.Hypergraph V}
    {c : RawChain k n G} :
    c ∈ degenSubgroup k n G ↔ ∀ σ : SingularCube k n G, ¬ σ.IsDegenerate → c σ = 0 := by
  constructor
  · let P : AddSubgroup (RawChain k n G) :=
      { carrier := {x | ∀ σ : SingularCube k n G, ¬ σ.IsDegenerate → x σ = 0}
        zero_mem' := fun _ _ ↦ rfl
        add_mem' := fun ha hb σ hσ ↦ by simp [ha σ hσ, hb σ hσ]
        neg_mem' := fun ha σ hσ ↦ by simp [ha σ hσ] }
    have hle : degenSubgroup k n G ≤ P := (AddSubgroup.closure_le P).mpr <| by
      rintro _ ⟨τ, hτ, rfl⟩ σ hσ; classical
      simp only [Finsupp.single_apply, ite_eq_right_iff]
      rintro rfl; exact (hσ hτ).elim
    exact fun hc ↦ hle hc
  · intro hc
    rw [← Finsupp.sum_single c, Finsupp.sum]
    refine sum_mem fun σ hσ ↦ ?_
    have hdeg : σ.IsDegenerate := by
      by_contra hnd; exact (Finsupp.mem_support_iff.mp hσ) (hc σ hnd)
    have hsingle : Finsupp.single σ (c σ) = (c σ) • Finsupp.single σ (1 : ℤ) := by simp
    rw [hsingle, degenSubgroup_def]
    refine AddSubgroup.zsmul_mem _ ?_ _
    exact AddSubgroup.subset_closure ⟨σ, hdeg, rfl⟩

/-- At dimension `0`, the degenerate subgroup vanishes. -/
@[simp] theorem degenSubgroup_zero (k : CubeKind) (G : _root_.Hypergraph V) :
    degenSubgroup k 0 G = ⊥ := by
  ext c; simp [mem_degenSubgroup_iff_forall, Finsupp.ext_iff]

/-- The normalized cubical chain group `C_n^*(G) = Q_n^*(G) ⧸ D_n^*(G)`. -/
abbrev Chain {V : Type*} (k : CubeKind) (n : ℕ) (G : _root_.Hypergraph V) : Type _ :=
  RawChain k n G ⧸ degenSubgroup k n G

/-- Canonical basis isomorphism `C_n^*(G) ≃+ (NondegCube k n G →₀ ℤ)`. -/
@[expose] noncomputable def chainEquivNondeg (k : CubeKind) (n : ℕ) (G : _root_.Hypergraph V) :
    Chain k n G ≃+ (NondegCube k n G →₀ ℤ) :=
  AddMonoidHom.toAddEquiv
    (QuotientAddGroup.lift (degenSubgroup k n G) Finsupp.subtypeDomainAddMonoidHom fun _ hc ↦
      Finsupp.subtypeDomain_eq_zero_iff'.mpr (mem_degenSubgroup_iff_forall.mp hc))
    ((QuotientAddGroup.mk' (degenSubgroup k n G)).comp (Finsupp.mapDomain.addMonoidHom Subtype.val))
    (by
      refine AddMonoidHom.ext fun x ↦ QuotientAddGroup.induction_on x fun c ↦ ?_
      change QuotientAddGroup.mk (Finsupp.mapDomain Subtype.val
        (c.subtypeDomain fun σ ↦ ¬ σ.IsDegenerate)) = QuotientAddGroup.mk c
      rw [QuotientAddGroup.eq, mem_degenSubgroup_iff_forall]
      intro σ hσ
      have hsub : (Finsupp.mapDomain Subtype.val
          (c.subtypeDomain fun τ ↦ ¬ τ.IsDegenerate)) σ = c σ := by
        simpa using Finsupp.mapDomain_apply_of_injective Subtype.val_injective
          (c.subtypeDomain fun τ ↦ ¬ τ.IsDegenerate) ⟨σ, hσ⟩
      simp [hsub])
    (by
      refine AddMonoidHom.ext fun f ↦ Finsupp.ext fun ⟨σ, hσ⟩ ↦ ?_
      change (Finsupp.mapDomain Subtype.val f) σ = f ⟨σ, hσ⟩
      exact Finsupp.mapDomain_apply_of_injective Subtype.val_injective f ⟨σ, hσ⟩)

@[simp] theorem chainEquivNondeg_apply_mk {k : CubeKind} {n : ℕ} {G : _root_.Hypergraph V}
    (c : RawChain k n G) (σ : NondegCube k n G) :
    chainEquivNondeg k n G (QuotientAddGroup.mk c) σ = c σ.1 := rfl

theorem chainEquivNondeg_symm_apply {k : CubeKind} {n : ℕ} {G : _root_.Hypergraph V}
    (f : NondegCube k n G →₀ ℤ) :
    (chainEquivNondeg k n G).symm f = QuotientAddGroup.mk (Finsupp.mapDomain Subtype.val f) := rfl

@[simp] theorem chainEquivNondeg_symm_single {k : CubeKind} {n : ℕ} {G : _root_.Hypergraph V}
    (σ : NondegCube k n G) (m : ℤ) :
    (chainEquivNondeg k n G).symm (Finsupp.single σ m) =
      QuotientAddGroup.mk (Finsupp.single σ.1 m) := by
  simp [chainEquivNondeg_symm_apply]

/-- Cosets of degenerate singular cubes vanish in `Chain k n G`. -/
@[simp] theorem mk_single_eq_zero_of_isDegenerate {k : CubeKind} {n : ℕ} {G : _root_.Hypergraph V}
    {σ : SingularCube k n G} (hσ : σ.IsDegenerate) (m : ℤ) :
    (QuotientAddGroup.mk (Finsupp.single σ m) : Chain k n G) = 0 := by
  rw [QuotientAddGroup.eq_zero_iff, mem_degenSubgroup_iff_forall]
  intro τ hτ; classical
  rw [Finsupp.single_apply, ite_eq_right_iff]
  intro heq; exact (hτ (heq ▸ hσ)).elim

/-- Scalar-multiplication homomorphism `m ↦ m • a` from `ℤ` into an additive commutative group. -/
@[expose] def zsmulHom {A : Type*} [AddCommGroup A] (a : A) : ℤ →+ A where
  toFun m := m • a
  map_zero' := zero_zsmul a
  map_add' _ _ := add_zsmul a _ _

lemma zsmulHom_def {A : Type*} [AddCommGroup A] (a : A) :
    zsmulHom a = { toFun := fun m ↦ m • a, map_zero' := zero_zsmul a, map_add' := add_zsmul a } :=
  rfl

@[simp] theorem zsmulHom_apply {A : Type*} [AddCommGroup A] (a : A) (m : ℤ) :
    zsmulHom a m = m • a := rfl

/-- The raw cubical boundary map `∂_{n+1} : Q_{n+1}^*(G) →+ Q_n^*(G)`. -/
@[expose] noncomputable def rawBoundary (k : CubeKind) (n : ℕ) (G : _root_.Hypergraph V) :
    RawChain k (n + 1) G →+ RawChain k n G :=
  Finsupp.liftAddHom fun σ ↦
    zsmulHom (∑ i : Fin (n + 1), ((-1 : ℤ) ^ (i.1 + 1)) •
      (Finsupp.single (σ.faceA i) 1 - Finsupp.single (σ.faceB i) 1))

lemma rawBoundary_def (k : CubeKind) (n : ℕ) (G : _root_.Hypergraph V) :
    rawBoundary k n G = Finsupp.liftAddHom fun σ ↦
      zsmulHom (∑ i : Fin (n + 1), ((-1 : ℤ) ^ (i.1 + 1)) •
        (Finsupp.single (σ.faceA i) 1 - Finsupp.single (σ.faceB i) 1)) := rfl

@[simp] theorem rawBoundary_single {k : CubeKind} {n : ℕ} {G : _root_.Hypergraph V}
    (σ : SingularCube k (n + 1) G) (m : ℤ) :
    rawBoundary k n G (Finsupp.single σ m) =
      m • ∑ i : Fin (n + 1), ((-1 : ℤ) ^ (i.1 + 1)) •
        (Finsupp.single (σ.faceA i) 1 - Finsupp.single (σ.faceB i) 1) := by
  rw [rawBoundary_def, Finsupp.liftAddHom_apply_single]; rfl

/-- Raw boundary evaluation on a generator `Finsupp.single σ 1`. -/
theorem rawBoundary_single_one {k : CubeKind} {n : ℕ} {G : _root_.Hypergraph V}
    (σ : SingularCube k (n + 1) G) :
    rawBoundary k n G (Finsupp.single σ 1) =
      ∑ i : Fin (n + 1), ((-1 : ℤ) ^ (i.1 + 1)) •
        (Finsupp.single (σ.faceA i) 1 - Finsupp.single (σ.faceB i) 1) := by
  rw [rawBoundary_single, one_zsmul]

/-- `rawBoundary k n G` maps `degenSubgroup k (n + 1) G` into `degenSubgroup k n G`. -/
theorem rawBoundary_mem_degenSubgroup (k : CubeKind) (n : ℕ) (G : _root_.Hypergraph V)
    {c : RawChain k (n + 1) G} (hc : c ∈ degenSubgroup k (n + 1) G) :
    rawBoundary k n G c ∈ degenSubgroup k n G := by
  induction hc using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨σ, hσ, rfl⟩ := hx
    obtain ⟨j, hj⟩ := (SingularCube.isDegenerate_iff_exists_faceA_eq_faceB σ).mp hσ
    rw [rawBoundary_single_one]
    refine sum_mem fun i _ ↦ ?_
    cases n with
    | zero =>
      have hij : i = j := Fin.ext (by omega)
      subst hij; simp [hj]
    | succ m =>
      by_cases hij : i = j
      · subst hij; simp [hj]
      · rw [degenSubgroup_def]
        refine AddSubgroup.zsmul_mem _ (sub_mem ?_ ?_) _
        · exact AddSubgroup.subset_closure
            ⟨σ.faceA i, SingularCube.IsDegenerate.faceA_of_ne hj hij, rfl⟩
        · exact AddSubgroup.subset_closure
            ⟨σ.faceB i, SingularCube.IsDegenerate.faceB_of_ne hj hij, rfl⟩
  | zero => simp
  | add _ _ _ _ ha hb => simpa using add_mem ha hb
  | neg _ _ ha => simpa using neg_mem ha

/-- The normalized cubical boundary operator `∂_{n+1} : C_{n+1}^*(G) →+ C_n^*(G)`. -/
@[expose] noncomputable def boundaryAt (k : CubeKind) (n : ℕ) (G : _root_.Hypergraph V) :
    Chain k (n + 1) G →+ Chain k n G :=
  QuotientAddGroup.map (degenSubgroup k (n + 1) G) (degenSubgroup k n G) (rawBoundary k n G)
    (fun _ hc ↦ rawBoundary_mem_degenSubgroup k n G hc)

lemma boundaryAt_def (k : CubeKind) (n : ℕ) (G : _root_.Hypergraph V) :
    boundaryAt k n G = QuotientAddGroup.map (degenSubgroup k (n + 1) G) (degenSubgroup k n G)
      (rawBoundary k n G) (fun _ hc ↦ rawBoundary_mem_degenSubgroup k n G hc) := rfl

@[simp] theorem boundaryAt_mk {k : CubeKind} {n : ℕ} {G : _root_.Hypergraph V}
    (c : RawChain k (n + 1) G) :
    boundaryAt k n G (QuotientAddGroup.mk c) = QuotientAddGroup.mk (rawBoundary k n G c) := rfl

/-- The unified normalized boundary operator `∂_n : C_n^*(G) →+ C_{n-1}^*(G)` (`0` at `n = 0`). -/
@[expose] noncomputable def boundary (k : CubeKind) (n : ℕ) (G : _root_.Hypergraph V) :
    Chain k n G →+ Chain k (n - 1) G :=
  match n with
  | 0 => 0
  | n + 1 => boundaryAt k n G

lemma boundary_def (k : CubeKind) (n : ℕ) (G : _root_.Hypergraph V) :
    boundary k n G = match n with | 0 => 0 | n + 1 => boundaryAt k n G := rfl

@[simp] theorem boundary_zero (k : CubeKind) (G : _root_.Hypergraph V) : boundary k 0 G = 0 := rfl

@[simp] theorem boundary_succ (k : CubeKind) (n : ℕ) (G : _root_.Hypergraph V) :
    boundary k (n + 1) G = boundaryAt k n G := rfl

private lemma swapPair_spec {n : ℕ} :
    let swap : Fin (n + 2) × Fin (n + 1) → Fin (n + 2) × Fin (n + 1) :=
      fun p ↦ if h : p.1.1 ≤ p.2.1 then (p.2.succ, ⟨p.1.1, by omega⟩)
        else (⟨p.2.1, by omega⟩, ⟨p.1.1 - 1, by omega⟩)
    (∀ p, swap p ≠ p) ∧ (∀ p, swap (swap p) = p) := by
  intro swap
  refine ⟨fun p hp ↦ ?_, fun p ↦ ?_⟩
  · by_cases h : p.1.1 ≤ p.2.1
    · have h1 := congrArg (fun x : Fin (n + 2) × Fin (n + 1) ↦ x.1.1) hp
      simp only [swap, h, ↓reduceDIte, Fin.val_succ] at h1; omega
    · have h1 := congrArg (fun x : Fin (n + 2) × Fin (n + 1) ↦ x.1.1) hp
      simp only [swap, h, ↓reduceDIte] at h1; omega
  · by_cases h : p.1.1 ≤ p.2.1
    · have h1 : swap p = (p.2.succ, ⟨p.1.1, by omega⟩) := by simp [swap, h]
      have h2 : ¬ p.2.succ.1 ≤ p.1.1 := by simp; omega
      rw [h1]; dsimp only [swap]; simp only [h2, ↓reduceDIte]
      ext <;> simp
    · have h1 : swap p = (⟨p.2.1, by omega⟩, ⟨p.1.1 - 1, by omega⟩) := by simp [swap, h]
      have h2 : p.2.1 ≤ p.1.1 - 1 := by omega
      rw [h1]; dsimp only [swap]; simp only [h2, ↓reduceDIte]
      ext <;> simp; omega

private lemma rawBoundary_pair_cancel {V : Type*} {k : CubeKind} {n : ℕ} {G : _root_.Hypergraph V}
    (σ : SingularCube k (n + 2) G) (i' j' : Fin (n + 1)) (hij : i' ≤ j') :
    let term (p : Fin (n + 2) × Fin (n + 1)) : RawChain k n G :=
      ((-1 : ℤ) ^ (p.1.1 + 1 + (p.2.1 + 1))) •
        (Finsupp.single ((σ.faceA p.1).faceA p.2) 1 - Finsupp.single ((σ.faceA p.1).faceB p.2) 1 -
          (Finsupp.single ((σ.faceB p.1).faceA p.2) 1 -
            Finsupp.single ((σ.faceB p.1).faceB p.2) 1))
    term (i'.castSucc, j') + term (j'.succ, i') = 0 := by
  intro term; dsimp only [term]
  have hpow :
      (-1 : ℤ) ^ (j'.succ.1 + 1 + (i'.1 + 1)) =
        -((-1 : ℤ) ^ (i'.castSucc.1 + 1 + (j'.1 + 1))) := by
    rw [Fin.val_succ, Fin.val_castSucc]
    rw [show j'.1 + 1 + 1 + (i'.1 + 1) = (i'.1 + 1 + (j'.1 + 1)) + 1 by omega, pow_succ,
      mul_neg_one]
  rw [hpow, neg_zsmul, σ.faceA_faceA hij, σ.faceB_faceA hij, σ.faceA_faceB hij, σ.faceB_faceB hij]
  simp only [smul_sub]
  abel

/-- On raw chains, `∂_{n+1} ∘ ∂_{n+2} = 0`. -/
theorem rawBoundary_comp_rawBoundary (k : CubeKind) (n : ℕ) (G : _root_.Hypergraph V) :
    (rawBoundary k n G).comp (rawBoundary k (n + 1) G) = 0 := by
  refine AddMonoidHom.ext fun c ↦ ?_
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add _ _ ha hb =>
    simp only [AddMonoidHom.comp_apply, map_add, AddMonoidHom.zero_apply] at *
    rw [ha, hb, add_zero]
  | single σ m =>
    have h1 : (rawBoundary k n G) (rawBoundary k (n + 1) G (Finsupp.single σ 1)) = 0 := by
      let term (p : Fin (n + 2) × Fin (n + 1)) : RawChain k n G :=
        ((-1 : ℤ) ^ (p.1.1 + 1 + (p.2.1 + 1))) •
          (Finsupp.single ((σ.faceA p.1).faceA p.2) 1 -
            Finsupp.single ((σ.faceA p.1).faceB p.2) 1 -
            (Finsupp.single ((σ.faceB p.1).faceA p.2) 1 -
              Finsupp.single ((σ.faceB p.1).faceB p.2) 1))
      let swap : Fin (n + 2) × Fin (n + 1) → Fin (n + 2) × Fin (n + 1) :=
        fun p ↦ if h : p.1.1 ≤ p.2.1 then (p.2.succ, ⟨p.1.1, by omega⟩)
          else (⟨p.2.1, by omega⟩, ⟨p.1.1 - 1, by omega⟩)
      have hEq : ∑ p : Fin (n + 2) × Fin (n + 1), term p = 0 := by
        refine Finset.sum_ninvolution swap ?_ (fun p _ ↦ swapPair_spec.1 p)
          (fun _ ↦ Finset.mem_univ _) swapPair_spec.2
        intro p
        by_cases hp : p.1.1 ≤ p.2.1
        · let i' : Fin (n + 1) := ⟨p.1.1, by omega⟩
          have hswap : swap p = (p.2.succ, i') := by simp [swap, hp, i']
          have hp_eq : p = (i'.castSucc, p.2) := Prod.ext (Fin.ext rfl) rfl
          rw [hswap, hp_eq]; exact rawBoundary_pair_cancel σ i' p.2 hp
        · let i' : Fin (n + 1) := ⟨p.2.1, p.2.2⟩
          let j' : Fin (n + 1) := ⟨p.1.1 - 1, by omega⟩
          have hij : i' ≤ j' := by rw [Fin.le_def]; simp [i', j']; omega
          have hswap : swap p = (i'.castSucc, j') := by
            simp only [swap, hp, ↓reduceDIte]
            exact Prod.ext (Fin.ext rfl) rfl
          have hp_eq : p = (j'.succ, i') := Prod.ext (Fin.ext (by simp [j']; omega)) rfl
          rw [hswap, hp_eq, add_comm]; exact rawBoundary_pair_cancel σ i' j' hij
      rw [rawBoundary_single_one, map_sum]
      calc ∑ x : Fin (n + 2),
            rawBoundary k n G (((-1 : ℤ) ^ (x.1 + 1)) •
              (Finsupp.single (σ.faceA x) 1 - Finsupp.single (σ.faceB x) 1))
          = ∑ x : Fin (n + 2), ∑ i : Fin (n + 1), term (x, i) := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            simp only [map_zsmul, map_sub, rawBoundary_single_one, ← Finset.sum_sub_distrib,
              Finset.smul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp only [term, pow_add, mul_zsmul, smul_sub]
        _ = ∑ p : Fin (n + 2) × Fin (n + 1), term p := (Fintype.sum_prod_type term).symm
        _ = 0 := hEq
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.zero_apply]
    have hs : Finsupp.single σ m = m • Finsupp.single σ (1 : ℤ) := by simp
    rw [hs, map_zsmul, map_zsmul, h1, zsmul_zero]

/-- Evaluating `(rawBoundary k n G) (rawBoundary k (n + 1) G c)` yields `0`. -/
@[simp] theorem rawBoundary_rawBoundary_apply (k : CubeKind) (n : ℕ) (G : _root_.Hypergraph V)
    (c : RawChain k (n + 2) G) : rawBoundary k n G (rawBoundary k (n + 1) G c) = 0 :=
  DFunLike.congr_fun (rawBoundary_comp_rawBoundary k n G) c

/-- On normalized chains, `∂_{n+1} ∘ ∂_{n+2} = 0`. -/
theorem boundaryAt_comp_boundaryAt (k : CubeKind) (n : ℕ) (G : _root_.Hypergraph V) :
    (boundaryAt k n G).comp (boundaryAt k (n + 1) G) = 0 :=
  AddMonoidHom.ext fun x ↦ QuotientAddGroup.induction_on x fun c ↦ by simp

/-- Evaluating `(boundaryAt k n G) (boundaryAt k (n + 1) G c)` yields `0`. -/
@[simp] theorem boundaryAt_boundaryAt_apply (k : CubeKind) (n : ℕ) (G : _root_.Hypergraph V)
    (c : Chain k (n + 2) G) : boundaryAt k n G (boundaryAt k (n + 1) G c) = 0 :=
  DFunLike.congr_fun (boundaryAt_comp_boundaryAt k n G) c

/-- Unified chain-complex differential identity `∂_n ∘ ∂_{n+1} = 0` for all `n : ℕ`. -/
theorem boundary_comp_boundary (k : CubeKind) (n : ℕ) (G : _root_.Hypergraph V) :
    (boundary k n G).comp (boundary k (n + 1) G) = 0 := by
  cases n with
  | zero => simp
  | succ m => exact boundaryAt_comp_boundaryAt k m G

/-- Evaluating `(boundary k n G) (boundary k (n + 1) G c)` yields `0`. -/
theorem boundary_boundary_apply (k : CubeKind) (n : ℕ) (G : _root_.Hypergraph V)
    (c : Chain k (n + 1) G) : boundary k n G (boundary k (n + 1) G c) = 0 :=
  DFunLike.congr_fun (boundary_comp_boundary k n G) c

end RawAndNormalizedChains

section HomologyAndFunctoriality

variable {U V W : Type*}

/-- The subgroup `Z_n^*(G) = ker ∂_n ≤ C_n^*(G)` of `n`-cycles. -/
@[expose] noncomputable def cycles (k : CubeKind) (n : ℕ) (G : _root_.Hypergraph V)
  : AddSubgroup (Chain k n G) :=
  (boundary k n G).ker

lemma cycles_def (k : CubeKind) (n : ℕ) (G : _root_.Hypergraph V) :
    cycles k n G = (boundary k n G).ker := rfl

@[simp] theorem cycles_zero (k : CubeKind) (G : _root_.Hypergraph V) : cycles k 0 G = ⊤ := by
  simp [cycles_def]

/-- The subgroup `B_n^*(G) = im ∂_{n+1} ≤ C_n^*(G)` of `n`-boundaries. -/
@[expose] noncomputable def boundaries (k : CubeKind) (n : ℕ) (G : _root_.Hypergraph V) :
    AddSubgroup (Chain k n G) :=
  (boundaryAt k n G).range

lemma boundaries_def (k : CubeKind) (n : ℕ) (G : _root_.Hypergraph V) :
    boundaries k n G = (boundaryAt k n G).range := rfl

/-- Every `n`-boundary is an `n`-cycle: `B_n^*(G) ≤ Z_n^*(G)`. -/
theorem boundaries_le_cycles (k : CubeKind) (n : ℕ) (G : _root_.Hypergraph V) :
    boundaries k n G ≤ cycles k n G := by
  rintro _ ⟨x, rfl⟩
  rw [cycles_def, AddMonoidHom.mem_ker, ← boundary_succ, boundary_boundary_apply]

/-- The `n`-th `*`-homology group `H_n^*(G) = Z_n^*(G) ⧸ B_n^*(G)`. -/
abbrev Homology {V : Type*} (k : CubeKind) (n : ℕ) (G : _root_.Hypergraph V) : Type _ :=
  cycles k n G ⧸ (boundaries k n G).addSubgroupOf (cycles k n G)

/-- Pushforward of raw cubical chains along a hypergraph morphism `f : G.Hom H`. -/
@[expose] noncomputable def rawChainMap (k : CubeKind) (n : ℕ) {G : _root_.Hypergraph V}
  {H : _root_.Hypergraph W}
    (f : Hom G H) : RawChain k n G →+ RawChain k n H :=
  Finsupp.mapDomain.addMonoidHom (f.comp ·)

lemma rawChainMap_def (k : CubeKind) (n : ℕ) {G : _root_.Hypergraph V} {H : _root_.Hypergraph W}
    (f : Hom G H) : rawChainMap k n f = Finsupp.mapDomain.addMonoidHom (f.comp ·) := rfl

@[simp] theorem rawChainMap_single {k : CubeKind} {n : ℕ} {G : _root_.Hypergraph V}
  {H : _root_.Hypergraph W}
    (f : Hom G H) (σ : SingularCube k n G) (m : ℤ) :
    rawChainMap k n f (Finsupp.single σ m) = Finsupp.single (f.comp σ) m := by
  simp [rawChainMap_def]

@[simp] theorem rawChainMap_id (k : CubeKind) (n : ℕ) (G : _root_.Hypergraph V) :
    rawChainMap k n (Hom.id G) = AddMonoidHom.id (RawChain k n G) := by
  rw [rawChainMap_def, show (fun σ : SingularCube k n G ↦ (Hom.id G).comp σ) = id from
    funext fun σ ↦ Hom.id_comp σ, Finsupp.mapDomain.addMonoidHom_id]

theorem rawChainMap_comp (k : CubeKind) (n : ℕ) {G : _root_.Hypergraph V} {H : _root_.Hypergraph W}
    {K : _root_.Hypergraph U} (g : Hom H K) (f : Hom G H) :
    rawChainMap k n (g.comp f) = (rawChainMap k n g).comp (rawChainMap k n f) := by
  rw [rawChainMap_def, rawChainMap_def, rawChainMap_def, ← Finsupp.mapDomain.addMonoidHom_comp]
  rfl

/-- Postcomposition with a hypergraph morphism preserves degenerate singular cubes. -/
theorem SingularCube.IsDegenerate.comp {k : CubeKind} {n : ℕ} {G : _root_.Hypergraph V}
    {H : _root_.Hypergraph W} (f : Hom G H) {σ : SingularCube k n G} (hσ : σ.IsDegenerate) :
    SingularCube.IsDegenerate (f.comp σ) := by
  obtain ⟨i, hi⟩ := hσ; exact ⟨i, fun v ↦ congrArg f (hi v)⟩

/-- `rawChainMap k n f` maps `degenSubgroup k n G` into `degenSubgroup k n H`. -/
theorem rawChainMap_mem_degenSubgroup (k : CubeKind) (n : ℕ) {G : _root_.Hypergraph V}
    {H : _root_.Hypergraph W}
    (f : Hom G H) {c : RawChain k n G} (hc : c ∈ degenSubgroup k n G) :
    rawChainMap k n f c ∈ degenSubgroup k n H := by
  induction hc using AddSubgroup.closure_induction with
  | mem _ hx =>
    obtain ⟨σ, hσ, rfl⟩ := hx
    rw [rawChainMap_single]
    exact AddSubgroup.subset_closure ⟨f.comp σ, SingularCube.IsDegenerate.comp f hσ, rfl⟩
  | zero => simp
  | add _ _ _ _ ha hb => simpa using add_mem ha hb
  | neg _ _ ha => simpa using neg_mem ha

/-- `rawChainMap` commutes with `rawBoundary`. -/
theorem rawBoundary_comp_rawChainMap (k : CubeKind) (n : ℕ) {G : _root_.Hypergraph V}
    {H : _root_.Hypergraph W}
    (f : Hom G H) :
    (rawBoundary k n H).comp (rawChainMap k (n + 1) f) =
      (rawChainMap k n f).comp (rawBoundary k n G) := by
  refine AddMonoidHom.ext fun c ↦ ?_
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add _ _ ha hb =>
    simp only [AddMonoidHom.comp_apply, map_add] at *
    rw [ha, hb]
  | single σ m =>
    have hfaceA (i : Fin (n + 1)) : SingularCube.faceA i (f.comp σ) = f.comp (σ.faceA i) :=
      Hom.comp_assoc f σ (faceInclusion k n i 0)
    have hfaceB (i : Fin (n + 1)) : SingularCube.faceB i (f.comp σ) = f.comp (σ.faceB i) :=
      Hom.comp_assoc f σ (faceInclusion k n i 1)
    simp only [AddMonoidHom.comp_apply, rawChainMap_single, rawBoundary_single, map_zsmul, map_sum,
      map_sub, hfaceA, hfaceB]

/-- Induced homomorphism on normalized cubical chains `C_n^*(G) →+ C_n^*(H)`. -/
@[expose] noncomputable def chainMap (k : CubeKind) (n : ℕ) {G : _root_.Hypergraph V}
  {H : _root_.Hypergraph W}
    (f : Hom G H) : Chain k n G →+ Chain k n H :=
  QuotientAddGroup.map (degenSubgroup k n G) (degenSubgroup k n H) (rawChainMap k n f)
    (fun _ hc ↦ rawChainMap_mem_degenSubgroup k n f hc)

lemma chainMap_def (k : CubeKind) (n : ℕ) {G : _root_.Hypergraph V} {H : _root_.Hypergraph W}
    (f : Hom G H) :
    chainMap k n f = QuotientAddGroup.map (degenSubgroup k n G) (degenSubgroup k n H)
      (rawChainMap k n f) (fun _ hc ↦ rawChainMap_mem_degenSubgroup k n f hc) := rfl

@[simp] theorem chainMap_mk {k : CubeKind} {n : ℕ} {G : _root_.Hypergraph V}
  {H : _root_.Hypergraph W}
    (f : Hom G H) (c : RawChain k n G) :
    chainMap k n f (QuotientAddGroup.mk c) = QuotientAddGroup.mk (rawChainMap k n f c) := rfl

@[simp] theorem chainMap_id (k : CubeKind) (n : ℕ) (G : _root_.Hypergraph V) :
    chainMap k n (Hom.id G) = AddMonoidHom.id (Chain k n G) :=
  AddMonoidHom.ext fun x ↦ QuotientAddGroup.induction_on x fun c ↦ by simp [rawChainMap_id]

theorem chainMap_comp (k : CubeKind) (n : ℕ) {G : _root_.Hypergraph V} {H : _root_.Hypergraph W}
    {K : _root_.Hypergraph U} (g : Hom H K) (f : Hom G H) :
    chainMap k n (g.comp f) = (chainMap k n g).comp (chainMap k n f) :=
  AddMonoidHom.ext fun x ↦ QuotientAddGroup.induction_on x fun c ↦ by simp [rawChainMap_comp]

/-- `chainMap` commutes with `boundaryAt`. -/
theorem boundaryAt_comp_chainMap (k : CubeKind) (n : ℕ) {G : _root_.Hypergraph V}
    {H : _root_.Hypergraph W}
    (f : Hom G H) :
    (boundaryAt k n H).comp (chainMap k (n + 1) f) = (chainMap k n f).comp (boundaryAt k n G) :=
  AddMonoidHom.ext fun x ↦ QuotientAddGroup.induction_on x fun c ↦
    congrArg QuotientAddGroup.mk (DFunLike.congr_fun (rawBoundary_comp_rawChainMap k n f) c)

/-- `chainMap` commutes with `boundary`. -/
theorem boundary_comp_chainMap (k : CubeKind) (n : ℕ) {G : _root_.Hypergraph V}
    {H : _root_.Hypergraph W}
    (f : Hom G H) :
    (boundary k n H).comp (chainMap k n f) = (chainMap k (n - 1) f).comp (boundary k n G) := by
  cases n with
  | zero => simp
  | succ m => exact boundaryAt_comp_chainMap k m f

/-- Induced homomorphism on `n`-cycles `Z_n^*(G) →+ Z_n^*(H)` along `f : G.Hom H`. -/
@[expose] noncomputable def cyclesMap (k : CubeKind) (n : ℕ) {G : _root_.Hypergraph V}
  {H : _root_.Hypergraph W}
    (f : Hom G H) : cycles k n G →+ cycles k n H where
  toFun z := ⟨chainMap k n f z.1, by
    change boundary k n H (chainMap k n f z.1) = 0
    rw [← AddMonoidHom.comp_apply, boundary_comp_chainMap, AddMonoidHom.comp_apply, z.2, map_zero]⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

/-- Induced homomorphism on `*`-homology `f_* : H_n^*(G) →+ H_n^*(H)`. -/
@[expose] noncomputable def homologyMap (k : CubeKind) (n : ℕ) {G : _root_.Hypergraph V}
  {H : _root_.Hypergraph W}
    (f : Hom G H) : Homology k n G →+ Homology k n H :=
  QuotientAddGroup.map ((boundaries k n G).addSubgroupOf (cycles k n G))
    ((boundaries k n H).addSubgroupOf (cycles k n H)) (cyclesMap k n f) <| by
    rintro z ⟨x, hx⟩
    change chainMap k n f z.1 ∈ boundaries k n H
    change boundaryAt k n G x = z.1 at hx
    rw [← hx, ← AddMonoidHom.comp_apply, ← boundaryAt_comp_chainMap]
    exact ⟨chainMap k (n + 1) f x, rfl⟩

lemma homologyMap_def (k : CubeKind) (n : ℕ) {G : _root_.Hypergraph V} {H : _root_.Hypergraph W}
    (f : Hom G H) :
    homologyMap k n f = QuotientAddGroup.map ((boundaries k n G).addSubgroupOf (cycles k n G))
      ((boundaries k n H).addSubgroupOf (cycles k n H)) (cyclesMap k n f) (by
        rintro z ⟨x, hx⟩
        change chainMap k n f z.1 ∈ boundaries k n H
        change boundaryAt k n G x = z.1 at hx
        rw [← hx, ← AddMonoidHom.comp_apply, ← boundaryAt_comp_chainMap]
        exact ⟨chainMap k (n + 1) f x, rfl⟩) := rfl

@[simp] theorem homologyMap_mk {k : CubeKind} {n : ℕ} {G : _root_.Hypergraph V}
  {H : _root_.Hypergraph W}
    (f : Hom G H) (z : cycles k n G) :
    homologyMap k n f (QuotientAddGroup.mk z) = QuotientAddGroup.mk (cyclesMap k n f z) := rfl

@[simp] theorem homologyMap_id (k : CubeKind) (n : ℕ) (G : _root_.Hypergraph V) :
    homologyMap k n (Hom.id G) = AddMonoidHom.id (Homology k n G) := by
  ext ⟨z, hz⟩
  exact congrArg QuotientAddGroup.mk (Subtype.ext (by simp [cyclesMap]))

theorem homologyMap_comp (k : CubeKind) (n : ℕ) {G : _root_.Hypergraph V} {H : _root_.Hypergraph W}
    {K : _root_.Hypergraph U} (g : Hom H K) (f : Hom G H) :
    homologyMap k n (g.comp f) = (homologyMap k n g).comp (homologyMap k n f) := by
  ext ⟨z, hz⟩
  exact congrArg QuotientAddGroup.mk (Subtype.ext (by simp [cyclesMap, chainMap_comp]))

/-- Induced isomorphism on `*`-homology from a hypergraph isomorphism `φ : G.Iso H`. -/
@[expose] noncomputable def homologyEquivOfIso (k : CubeKind) (n : ℕ) {G : _root_.Hypergraph V}
  {H : _root_.Hypergraph W}
    (φ : G.Iso H) : Homology k n G ≃+ Homology k n H :=
  AddMonoidHom.toAddEquiv (homologyMap k n (Hom.ofIso φ)) (homologyMap k n (Hom.ofIso φ.symm))
    (by
      rw [← homologyMap_comp]
      have hid : (Hom.ofIso φ.symm).comp (Hom.ofIso φ) = Hom.id G := by ext v; simp
      rw [hid, homologyMap_id])
    (by
      rw [← homologyMap_comp]
      have hid : (Hom.ofIso φ).comp (Hom.ofIso φ.symm) = Hom.id H := by ext v; simp
      rw [hid, homologyMap_id])

@[simp] theorem homologyEquivOfIso_apply {k : CubeKind} {n : ℕ} {G : _root_.Hypergraph V}
    {H : _root_.Hypergraph W} (φ : G.Iso H) (x : Homology k n G) :
    homologyEquivOfIso k n φ x = homologyMap k n (Hom.ofIso φ) x := rfl

@[simp] theorem homologyEquivOfIso_symm_apply {k : CubeKind} {n : ℕ} {G : _root_.Hypergraph V}
    {H : _root_.Hypergraph W} (φ : G.Iso H) (y : Homology k n H) :
    (homologyEquivOfIso k n φ).symm y = homologyMap k n (Hom.ofIso φ.symm) y := rfl

end HomologyAndFunctoriality

section RelativeHomologyAndExcisionPassage

variable {U V W : Type*}

private lemma inj_comp_of_inj {G₁ : _root_.Hypergraph V} {G₂ : _root_.Hypergraph W} (k : CubeKind)
    (n : ℕ)
    (f : Hom G₁ G₂) (hf : Function.Injective f) :
    Function.Injective (fun σ : SingularCube k n G₁ ↦ f.comp σ) := by
  intro σ₁ σ₂ h; ext v
  exact congrArg Subtype.val (hf (DFunLike.congr_fun h v))

private lemma isDegenerate_comp_iff_of_inj {G₁ : _root_.Hypergraph V} {G₂ : _root_.Hypergraph W}
    {k : CubeKind} {n : ℕ} {f : Hom G₁ G₂} (hf : Function.Injective f) {σ : SingularCube k n G₁} :
    SingularCube.IsDegenerate (f.comp σ) ↔ σ.IsDegenerate :=
  ⟨fun ⟨i, hi⟩ ↦ ⟨i, fun v ↦ hf (hi v)⟩, fun h ↦ SingularCube.IsDegenerate.comp f h⟩

/-- A vertex-injective hypergraph morphism induces an injective normalized chain map. -/
theorem chainMap_injective_of_injective {G₁ : _root_.Hypergraph V} {G₂ : _root_.Hypergraph W}
    (k : CubeKind) (n : ℕ) (f : Hom G₁ G₂) (hf : Function.Injective f) :
    Function.Injective (chainMap k n f) := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
  induction x using QuotientAddGroup.induction_on with | _ c =>
  rw [chainMap_mk, QuotientAddGroup.eq_zero_iff, mem_degenSubgroup_iff_forall] at hx
  rw [QuotientAddGroup.eq_zero_iff, mem_degenSubgroup_iff_forall]
  intro σ hσ
  have hnd : ¬ SingularCube.IsDegenerate (f.comp σ) := by rwa [isDegenerate_comp_iff_of_inj hf]
  have h0 := hx (f.comp σ) hnd
  simpa [rawChainMap_def,
    Finsupp.mapDomain_apply_of_injective (inj_comp_of_inj k n f hf)] using h0

/-- The chain map induced by `G.traceInclusion S` is injective. -/
theorem chainMap_traceInclusion_injective (k : CubeKind) (n : ℕ) (G : _root_.Hypergraph V)
    (S : Set V) :
    Function.Injective (chainMap k n (traceInclusion G S)) :=
  chainMap_injective_of_injective k n (traceInclusion G S) (traceInclusion_injective G S)

/-- The relative subchain group `C_n^*(G|_S) ≤ C_n^*(G)`. -/
@[expose] noncomputable def relSubchain (k : CubeKind) (n : ℕ) (G : _root_.Hypergraph V) (S : Set V)
  :
    AddSubgroup (Chain k n G) :=
  (chainMap k n (traceInclusion G S)).range

lemma relSubchain_def (k : CubeKind) (n : ℕ) (G : _root_.Hypergraph V) (S : Set V) :
    relSubchain k n G S = (chainMap k n (traceInclusion G S)).range := rfl

/-- A normalized chain belongs to `relSubchain k n G S` iff every nondegenerate cube in its
support has vertex range inside `S`. -/
theorem mem_relSubchain_iff {k : CubeKind} {n : ℕ} {G : _root_.Hypergraph V} {S : Set V}
    {c : Chain k n G} :
    c ∈ relSubchain k n G S ↔
      ∀ σ : NondegCube k n G, chainEquivNondeg k n G c σ ≠ 0 → σ.1.rangeVertices ⊆ S := by
  constructor
  · rintro ⟨x, rfl⟩ τ hτ
    induction x using QuotientAddGroup.induction_on with | _ r =>
    rw [chainMap_mk, chainEquivNondeg_apply_mk, rawChainMap_def] at hτ
    have hmem : τ.1 ∈ (Finsupp.mapDomain (fun σ : SingularCube k n (G.trace S) ↦
        (traceInclusion G S).comp σ) r).support := Finsupp.mem_support_iff.mpr hτ
    classical
    obtain ⟨σ, -, hστ⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hmem)
    intro w hw; obtain ⟨v, rfl⟩ := Hom.mem_rangeVertices_iff.mp hw
    have hv : (τ.1 v : V) = ((traceInclusion G S) (σ v) : V) :=
      congrArg (fun f : SingularCube k n G ↦ (f v : V)) hστ.symm
    rw [hv, traceInclusion_apply]; exact (σ v).2.2
  · intro h
    set f : NondegCube k n G →₀ ℤ := chainEquivNondeg k n G c
    have hf : ∀ τ ∈ f.support, τ.1.rangeVertices ⊆ S := fun τ hτ ↦
      h τ (Finsupp.mem_support_iff.mp hτ)
    let liftCube (τ : f.support) : SingularCube k n (G.trace S) :=
      τ.1.1.factorThroughTrace (hasNonemptyEdges_cube k n) S (hf τ.1 τ.2)
    let r : RawChain k n (G.trace S) :=
      ∑ τ : f.support, Finsupp.single (liftCube τ) (f τ.1)
    refine ⟨QuotientAddGroup.mk r, ?_⟩
    rw [chainMap_mk]
    have hraw : rawChainMap k n (traceInclusion G S) r = Finsupp.mapDomain Subtype.val f := by
      simp only [r, map_sum, rawChainMap_single]
      have hfac (τ : f.support) : (traceInclusion G S).comp (liftCube τ) = τ.1.1 :=
        Hom.traceInclusion_comp_factorThroughTrace τ.1.1 (hasNonemptyEdges_cube k n) S _
      simp only [hfac]
      rw [Finsupp.mapDomain, Finsupp.sum, ← Finset.sum_coe_sort f.support]
    rw [hraw, ← chainEquivNondeg_symm_apply, AddEquiv.symm_apply_apply]

/-- Intersection law `C_n^*(A ∩ B) = C_n^*(A) ∩ C_n^*(B)` inside `C_n^*(G)`. -/
theorem relSubchain_inter (k : CubeKind) (n : ℕ) (G : _root_.Hypergraph V) (A B : Set V) :
    relSubchain k n G (A ∩ B) = relSubchain k n G A ⊓ relSubchain k n G B := by
  ext c; simp only [AddSubgroup.mem_inf, mem_relSubchain_iff, Set.subset_inter_iff]
  exact ⟨fun h ↦ ⟨fun σ hσ ↦ (h σ hσ).1, fun σ hσ ↦ (h σ hσ).2⟩,
    fun ⟨hA, hB⟩ σ hσ ↦ ⟨hA σ hσ, hB σ hσ⟩⟩

/-- Relative cubical chain group `C_n^*(G, G|_S) = C_n^*(G) ⧸ C_n^*(G|_S)`. -/
abbrev RelChain {V : Type*} (k : CubeKind) (n : ℕ) (G : _root_.Hypergraph V) (S : Set V) : Type _ :=
  Chain k n G ⧸ relSubchain k n G S

/-- `boundaryAt k n G` maps `relSubchain k (n + 1) G S` into `relSubchain k n G S`. -/
theorem boundaryAt_mem_relSubchain (k : CubeKind) (n : ℕ) (G : _root_.Hypergraph V) (S : Set V)
    {c : Chain k (n + 1) G} (hc : c ∈ relSubchain k (n + 1) G S) :
    boundaryAt k n G c ∈ relSubchain k n G S := by
  obtain ⟨x, rfl⟩ := hc
  rw [← AddMonoidHom.comp_apply, boundaryAt_comp_chainMap]
  exact ⟨boundaryAt k n (G.trace S) x, rfl⟩

/-- Relative boundary operator `∂_{n+1}^{rel} : C_{n+1}^*(G, G|_S) →+ C_n^*(G, G|_S)`. -/
@[expose] noncomputable def relBoundaryAt (k : CubeKind) (n : ℕ) (G : _root_.Hypergraph V)
  (S : Set V) :
    RelChain k (n + 1) G S →+ RelChain k n G S :=
  QuotientAddGroup.map (relSubchain k (n + 1) G S) (relSubchain k n G S) (boundaryAt k n G)
    (fun _ hc ↦ boundaryAt_mem_relSubchain k n G S hc)

lemma relBoundaryAt_def (k : CubeKind) (n : ℕ) (G : _root_.Hypergraph V) (S : Set V) :
    relBoundaryAt k n G S = QuotientAddGroup.map (relSubchain k (n + 1) G S) (relSubchain k n G S)
      (boundaryAt k n G) (fun _ hc ↦ boundaryAt_mem_relSubchain k n G S hc) := rfl

@[simp] theorem relBoundaryAt_mk {k : CubeKind} {n : ℕ} {G : _root_.Hypergraph V} {S : Set V}
    (c : Chain k (n + 1) G) :
    relBoundaryAt k n G S (QuotientAddGroup.mk c) = QuotientAddGroup.mk (boundaryAt k n G c) := rfl

/-- Unified relative boundary operator `∂_n^{rel} : C_n^*(G, G|_S) →+ C_{n-1}^*(G, G|_S)`. -/
@[expose] noncomputable def relBoundary (k : CubeKind) (n : ℕ) (G : _root_.Hypergraph V) (S : Set V)
  :
    RelChain k n G S →+ RelChain k (n - 1) G S :=
  match n with
  | 0 => 0
  | n + 1 => relBoundaryAt k n G S

lemma relBoundary_def (k : CubeKind) (n : ℕ) (G : _root_.Hypergraph V) (S : Set V) :
    relBoundary k n G S = match n with | 0 => 0 | n + 1 => relBoundaryAt k n G S := rfl

@[simp] theorem relBoundary_zero (k : CubeKind) (G : _root_.Hypergraph V) (S : Set V) :
    relBoundary k 0 G S = 0 := rfl

@[simp] theorem relBoundary_succ (k : CubeKind) (n : ℕ) (G : _root_.Hypergraph V) (S : Set V) :
    relBoundary k (n + 1) G S = relBoundaryAt k n G S := rfl

/-- Relative differential identity `∂_n^{rel} ∘ ∂_{n+1}^{rel} = 0`. -/
theorem relBoundary_comp_relBoundary (k : CubeKind) (n : ℕ) (G : _root_.Hypergraph V) (S : Set V) :
    (relBoundary k n G S).comp (relBoundary k (n + 1) G S) = 0 := by
  cases n with
  | zero => simp
  | succ m =>
    refine AddMonoidHom.ext fun q ↦ QuotientAddGroup.induction_on q fun c ↦ ?_
    simp

/-- Subgroup `Z_n^*(G, G|_S) = ker ∂_n^{rel}` of relative `n`-cycles. -/
@[expose] noncomputable def relCycles (k : CubeKind) (n : ℕ) (G : _root_.Hypergraph V) (S : Set V) :
    AddSubgroup (RelChain k n G S) :=
  (relBoundary k n G S).ker

lemma relCycles_def (k : CubeKind) (n : ℕ) (G : _root_.Hypergraph V) (S : Set V) :
    relCycles k n G S = (relBoundary k n G S).ker := rfl

@[simp] theorem relCycles_zero (k : CubeKind) (G : _root_.Hypergraph V) (S : Set V) :
    relCycles k 0 G S = ⊤ := by
  simp [relCycles_def]

/-- Subgroup `B_n^*(G, G|_S) = im ∂_{n+1}^{rel}` of relative `n`-boundaries. -/
@[expose] noncomputable def relBoundaries (k : CubeKind) (n : ℕ) (G : _root_.Hypergraph V)
  (S : Set V) :
    AddSubgroup (RelChain k n G S) :=
  (relBoundaryAt k n G S).range

lemma relBoundaries_def (k : CubeKind) (n : ℕ) (G : _root_.Hypergraph V) (S : Set V) :
    relBoundaries k n G S = (relBoundaryAt k n G S).range := rfl

/-- Every relative `n`-boundary is a relative `n`-cycle. -/
theorem relBoundaries_le_relCycles (k : CubeKind) (n : ℕ) (G : _root_.Hypergraph V) (S : Set V) :
    relBoundaries k n G S ≤ relCycles k n G S := by
  rintro _ ⟨x, rfl⟩
  change relBoundary k n G S (relBoundaryAt k n G S x) = 0
  rw [← relBoundary_succ, ← AddMonoidHom.comp_apply, relBoundary_comp_relBoundary,
    AddMonoidHom.zero_apply]

/-- Relative `*`-homology group `H_n^*(G, G|_S) = Z_n^*(G, G|_S) ⧸ B_n^*(G, G|_S)`. -/
abbrev RelHomology {V : Type*} (k : CubeKind) (n : ℕ) (G : _root_.Hypergraph V) (S : Set V)
    : Type _ :=
  relCycles k n G S ⧸ (relBoundaries k n G S).addSubgroupOf (relCycles k n G S)

noncomputable instance instAddCommGroupRelHomology {V : Type*} (k : CubeKind) (n : ℕ)
    (G : _root_.Hypergraph V) (S : Set V) : AddCommGroup (RelHomology k n G S) :=
  @QuotientAddGroup.Quotient.addCommGroup _
    (@AddSubgroup.toAddCommGroup _
      (@QuotientAddGroup.Quotient.addCommGroup _
        (QuotientAddGroup.Quotient.addCommGroup (degenSubgroup k n G))
        (relSubchain k n G S))
      (relCycles k n G S))
    ((relBoundaries k n G S).addSubgroupOf (relCycles k n G S))

noncomputable instance instNormalRelBoundaries {V : Type*} (k : CubeKind) (n : ℕ)
    (G : _root_.Hypergraph V) (S : Set V) :
    ((relBoundaries k n G S).addSubgroupOf (relCycles k n G S)).Normal :=
  ⟨fun x hx g ↦ by
    have hcomm : g + x + -g = x := by
      have hgx : g + x = x + g := Subtype.ext (add_comm g.1 x.1)
      rw [hgx, add_neg_cancel_right]
    rwa [hcomm]⟩

/-- Restriction of `f : G.Hom H` to trace subhypergraphs `(G.trace S).Hom (H.trace T)` when
`mapVertexSet f S ⊆ T`. -/
@[expose] def Hom.traceMap {G : _root_.Hypergraph V} {H : _root_.Hypergraph W} (f : Hom G H)
    {S : Set V} {T : Set W} (hf : mapVertexSet f S ⊆ T) : Hom (G.trace S) (H.trace T) where
  toFun v := ⟨(f ⟨v.1, v.2.1⟩ : W), (f ⟨v.1, v.2.1⟩).2,
    hf (mem_mapVertexSet_iff.mpr ⟨⟨v.1, v.2.1⟩, v.2.2, rfl⟩)⟩
  map_edge' e he := by
    obtain ⟨e₀, he₀, ⟨w, hw₀, hwS⟩, rfl⟩ := mem_trace_edgeSet_iff.mp he
    obtain ⟨e', he', hsub⟩ := f.map_edge he₀
    let w' : V(G) := ⟨w, G.mem_vertexSet_of_mem_edgeSet he₀ hw₀⟩
    have hne : (e' ∩ T).Nonempty :=
      ⟨(f w' : W), hsub (mem_mapVertexSet_iff.mpr ⟨w', hw₀, rfl⟩),
        hf (mem_mapVertexSet_iff.mpr ⟨w', hwS, rfl⟩)⟩
    refine ⟨e' ∩ T, mem_trace_edgeSet_iff.mpr ⟨e', he', hne, rfl⟩, fun _ hz ↦ ?_⟩
    obtain ⟨u, ⟨hu₀, huS⟩, rfl⟩ := mem_mapVertexSet_iff.mp hz
    exact ⟨hsub (mem_mapVertexSet_iff.mpr ⟨⟨u.1, u.2.1⟩, hu₀, rfl⟩),
      hf (mem_mapVertexSet_iff.mpr ⟨⟨u.1, u.2.1⟩, huS, rfl⟩)⟩

private lemma traceInclusion_comp_traceMap {G : _root_.Hypergraph V} {H : _root_.Hypergraph W}
    (f : Hom G H) {S : Set V} {T : Set W} (hf : mapVertexSet f S ⊆ T) :
    (traceInclusion H T).comp (f.traceMap hf) = f.comp (traceInclusion G S) := by
  ext v; rfl

/-- Relative chain map `C_n^*(G, G|_S) →+ C_n^*(H, H|_T)` induced by `f : G.Hom H` with
`mapVertexSet f S ⊆ T`. -/
@[expose] noncomputable def relChainMap (k : CubeKind) (n : ℕ) {G : _root_.Hypergraph V}
  {H : _root_.Hypergraph W}
    {S : Set V} {T : Set W} (f : Hom G H) (hf : mapVertexSet f S ⊆ T) :
    RelChain k n G S →+ RelChain k n H T :=
  QuotientAddGroup.map (relSubchain k n G S) (relSubchain k n H T) (chainMap k n f) <| by
    rintro _ ⟨x, rfl⟩
    change chainMap k n f (chainMap k n (traceInclusion G S) x) ∈ relSubchain k n H T
    rw [← AddMonoidHom.comp_apply, ← chainMap_comp, ← traceInclusion_comp_traceMap f hf,
      chainMap_comp, AddMonoidHom.comp_apply]
    exact ⟨chainMap k n (f.traceMap hf) x, rfl⟩

@[simp] theorem relChainMap_mk {k : CubeKind} {n : ℕ} {G : _root_.Hypergraph V}
  {H : _root_.Hypergraph W}
    {S : Set V} {T : Set W} (f : Hom G H) (hf : mapVertexSet f S ⊆ T) (c : Chain k n G) :
    relChainMap k n f hf (QuotientAddGroup.mk c) = QuotientAddGroup.mk (chainMap k n f c) := rfl

@[simp] theorem relChainMap_id (k : CubeKind) (n : ℕ) (G : _root_.Hypergraph V) (S : Set V)
    (h : mapVertexSet (Hom.id G) S ⊆ S) :
    relChainMap k n (Hom.id G) h = AddMonoidHom.id (RelChain k n G S) :=
  AddMonoidHom.ext fun q ↦ QuotientAddGroup.induction_on q fun c ↦ by simp

theorem relChainMap_comp (k : CubeKind) (n : ℕ) {G : _root_.Hypergraph V} {H : _root_.Hypergraph W}
    {K : _root_.Hypergraph U} {S : Set V} {T : Set W} {R : Set U}
    (g : Hom H K) (f : Hom G H) (hf : mapVertexSet f S ⊆ T) (hg : mapVertexSet g T ⊆ R)
    (hgf : mapVertexSet (g.comp f) S ⊆ R) :
    relChainMap k n (g.comp f) hgf = (relChainMap k n g hg).comp (relChainMap k n f hf) :=
  AddMonoidHom.ext fun q ↦ QuotientAddGroup.induction_on q fun c ↦ by simp [chainMap_comp]

/-- `relChainMap` commutes with `relBoundaryAt`. -/
theorem relBoundaryAt_comp_relChainMap (k : CubeKind) (n : ℕ) {G : _root_.Hypergraph V}
    {H : _root_.Hypergraph W}
    {S : Set V} {T : Set W} (f : Hom G H) (hf : mapVertexSet f S ⊆ T) :
    (relBoundaryAt k n H T).comp (relChainMap k (n + 1) f hf) =
      (relChainMap k n f hf).comp (relBoundaryAt k n G S) := by
  refine AddMonoidHom.ext fun q ↦ QuotientAddGroup.induction_on q fun c ↦ ?_
  simp only [AddMonoidHom.comp_apply, relChainMap_mk, relBoundaryAt_mk]
  exact congrArg QuotientAddGroup.mk (DFunLike.congr_fun (boundaryAt_comp_chainMap k n f) c)

/-- `relChainMap` commutes with `relBoundary`. -/
theorem relBoundary_comp_relChainMap (k : CubeKind) (n : ℕ) {G : _root_.Hypergraph V}
    {H : _root_.Hypergraph W}
    {S : Set V} {T : Set W} (f : Hom G H) (hf : mapVertexSet f S ⊆ T) :
    (relBoundary k n H T).comp (relChainMap k n f hf) =
      (relChainMap k (n - 1) f hf).comp (relBoundary k n G S) := by
  cases n with
  | zero => simp
  | succ m => exact relBoundaryAt_comp_relChainMap k m f hf

/-- Induced homomorphism on relative `n`-cycles `Z_n^*(G, G|_S) →+ Z_n^*(H, H|_T)`. -/
@[expose] noncomputable def relCyclesMap (k : CubeKind) (n : ℕ) {G : _root_.Hypergraph V}
    {H : _root_.Hypergraph W} {S : Set V} {T : Set W} (f : Hom G H) (hf : mapVertexSet f S ⊆ T) :
    relCycles k n G S →+ relCycles k n H T where
  toFun z := ⟨relChainMap k n f hf z.1, by
    change relBoundary k n H T (relChainMap k n f hf z.1) = 0
    rw [← AddMonoidHom.comp_apply, relBoundary_comp_relChainMap, AddMonoidHom.comp_apply, z.2,
      map_zero]⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

/-- Induced homomorphism on relative `*`-homology `H_n^*(G, G|_S) →+ H_n^*(H, H|_T)`. -/
@[expose] noncomputable def relHomologyMap (k : CubeKind) (n : ℕ) {G : _root_.Hypergraph V}
  {H : _root_.Hypergraph W}
    {S : Set V} {T : Set W} (f : Hom G H) (hf : mapVertexSet f S ⊆ T) :
    RelHomology k n G S →+ RelHomology k n H T :=
  QuotientAddGroup.map ((relBoundaries k n G S).addSubgroupOf (relCycles k n G S))
    ((relBoundaries k n H T).addSubgroupOf (relCycles k n H T)) (relCyclesMap k n f hf) <| by
    rintro z ⟨x, hx⟩
    change relChainMap k n f hf z.1 ∈ relBoundaries k n H T
    change relBoundaryAt k n G S x = z.1 at hx
    rw [← hx, ← AddMonoidHom.comp_apply, ← relBoundaryAt_comp_relChainMap]
    exact ⟨relChainMap k (n + 1) f hf x, rfl⟩

@[simp] theorem relHomologyMap_mk {k : CubeKind} {n : ℕ} {G : _root_.Hypergraph V}
  {H : _root_.Hypergraph W}
    {S : Set V} {T : Set W} (f : Hom G H) (hf : mapVertexSet f S ⊆ T)
    (z : relCycles k n G S) :
    relHomologyMap k n f hf (QuotientAddGroup.mk z) =
      QuotientAddGroup.mk (relCyclesMap k n f hf z) := rfl

@[simp] theorem relHomologyMap_id (k : CubeKind) (n : ℕ) (G : _root_.Hypergraph V) (S : Set V)
    (h : mapVertexSet (Hom.id G) S ⊆ S) :
    relHomologyMap k n (Hom.id G) h = AddMonoidHom.id (RelHomology k n G S) := by
  ext ⟨z, hz⟩
  exact congrArg QuotientAddGroup.mk (Subtype.ext (by simp [relCyclesMap]))

theorem relHomologyMap_comp (k : CubeKind) (n : ℕ) {G : _root_.Hypergraph V}
    {H : _root_.Hypergraph W}
    {K : _root_.Hypergraph U} {S : Set V} {T : Set W} {R : Set U}
    (g : Hom H K) (f : Hom G H) (hf : mapVertexSet f S ⊆ T) (hg : mapVertexSet g T ⊆ R)
    (hgf : mapVertexSet (g.comp f) S ⊆ R) :
    relHomologyMap k n (g.comp f) hgf =
      (relHomologyMap k n g hg).comp (relHomologyMap k n f hf) := by
  ext ⟨z, hz⟩
  exact congrArg QuotientAddGroup.mk
    (Subtype.ext (DFunLike.congr_fun (relChainMap_comp k n g f hf hg hgf) z))

/-- Iterated trace `(G.trace B).trace A` equals `G.trace (A ∩ B)`. -/
@[simp] theorem trace_trace_eq_trace_inter (G : _root_.Hypergraph V) (A B : Set V) :
    (G.trace B).trace A = G.trace (A ∩ B) := by
  ext x
  · simp [Set.inter_comm, Set.inter_left_comm]
  · simp only [mem_trace_edgeSet_iff]
    constructor
    · rintro ⟨_, ⟨e, he, -, rfl⟩, ⟨w, hwB, hwA⟩, rfl⟩
      exact ⟨e, he, ⟨w, hwB.1, hwA, hwB.2⟩, by ext y; simp only [Set.mem_inter_iff]; tauto⟩
    · rintro ⟨e, he, ⟨w, hwA, hwB⟩, rfl⟩
      exact ⟨e ∩ B, ⟨e, he, ⟨w, hwA, hwB.2⟩, rfl⟩, ⟨w, ⟨hwA, hwB.2⟩, hwB.1⟩,
        by ext y; simp only [Set.mem_inter_iff]; tauto⟩

/-- Inclusion `G.traceInclusion B` sends `V(G.trace B) ∩ A` into `A`. -/
theorem mapVertexSet_traceInclusion_inter_subset (G : _root_.Hypergraph V) (A B : Set V) :
    mapVertexSet (traceInclusion G B) (V(G.trace B) ∩ A) ⊆ A := by
  intro w hw; obtain ⟨v, hv, rfl⟩ := mem_mapVertexSet_iff.mp hw; exact hv.2

private lemma relChainMap_traceInclusion_injective (k : CubeKind) (m : ℕ) (G : _root_.Hypergraph V)
    (A B : Set V) :
    Function.Injective (relChainMap k m (traceInclusion G B)
      (mapVertexSet_traceInclusion_inter_subset G A B)) := by
  refine (injective_iff_map_eq_zero _).mpr fun q hq ↦ ?_
  induction q using QuotientAddGroup.induction_on with | _ x =>
  rw [relChainMap_mk, QuotientAddGroup.eq_zero_iff, mem_relSubchain_iff] at hq
  rw [QuotientAddGroup.eq_zero_iff, mem_relSubchain_iff]
  intro σ hσ
  have hτ : ¬ SingularCube.IsDegenerate ((traceInclusion G B).comp σ.1) :=
    fun h ↦ σ.2 ((isDegenerate_comp_iff_of_inj (traceInclusion_injective G B)).mp h)
  have hval : chainEquivNondeg k m G (chainMap k m (traceInclusion G B) x)
      ⟨(traceInclusion G B).comp σ.1, hτ⟩ ≠ 0 := by
    induction x using QuotientAddGroup.induction_on with | _ r =>
    simpa [rawChainMap_def,
      Finsupp.mapDomain_apply_of_injective
        (inj_comp_of_inj k m (traceInclusion G B) (traceInclusion_injective G B))]
      using hσ
  have hA := hq ⟨(traceInclusion G B).comp σ.1, hτ⟩ hval
  intro w hw; obtain ⟨v, rfl⟩ := Hom.mem_rangeVertices_iff.mp hw
  refine ⟨(σ.1 v).2, hA (Hom.mem_rangeVertices_iff.mpr ⟨v, rfl⟩)⟩

/-- Split a normalized chain `c` as `cA + cB` where `cA` lies in `relSubchain k m G A` and
every nondegenerate cube in the support of `cB` escapes `A`. -/
theorem split_chain_by_subset (k : CubeKind) (m : ℕ) (G : _root_.Hypergraph V) (A : Set V)
    (c : Chain k m G) :
    ∃ (cA cB : Chain k m G), c = cA + cB ∧ cA ∈ relSubchain k m G A ∧
      ∀ σ : NondegCube k m G, chainEquivNondeg k m G cB σ ≠ 0 → ¬ σ.1.rangeVertices ⊆ A := by
  classical
  set f := chainEquivNondeg k m G c
  let cA := (chainEquivNondeg k m G).symm (f.filter fun τ ↦ τ.1.rangeVertices ⊆ A)
  let cB := (chainEquivNondeg k m G).symm (f.filter fun τ ↦ ¬ τ.1.rangeVertices ⊆ A)
  refine ⟨cA, cB, ?_, ?_, ?_⟩
  · apply (chainEquivNondeg k m G).injective
    simp [cA, cB, f, Finsupp.filter_add_filter_not]
  · rw [mem_relSubchain_iff]; intro τ hτ
    have h1 : f.filter (fun σ ↦ σ.1.rangeVertices ⊆ A) τ ≠ 0 := by simpa [cA] using hτ
    by_contra hnot; exact h1 (Finsupp.filter_apply_neg _ _ hnot)
  · intro τ hτ hA
    have h1 : f.filter (fun σ ↦ ¬ σ.1.rangeVertices ⊆ A) τ ≠ 0 := by simpa [cB] using hτ
    exact h1 (Finsupp.filter_apply_neg _ _ (not_not.mpr hA))

private lemma relChainMap_traceInclusion_surjective (k : CubeKind) (m : ℕ) (G : _root_.Hypergraph V)
    (A B : Set V) (hm : ∀ σ : SingularCube k m G, σ.rangeVertices ⊆ A ∨ σ.rangeVertices ⊆ B) :
    Function.Surjective (relChainMap k m (traceInclusion G B)
      (mapVertexSet_traceInclusion_inter_subset G A B)) := by
  intro p; induction p using QuotientAddGroup.induction_on with | _ c =>
  obtain ⟨cA, cB, hc, hcA, hnotA⟩ := split_chain_by_subset k m G A c
  have hcB : cB ∈ relSubchain k m G B :=
    mem_relSubchain_iff.mpr fun τ hτ ↦ (hm τ.1).resolve_left (hnotA τ hτ)
  obtain ⟨x, hx⟩ := hcB
  refine ⟨QuotientAddGroup.mk x, ?_⟩
  rw [relChainMap_mk, hx, hc, QuotientAddGroup.mk_add, (QuotientAddGroup.eq_zero_iff _).mpr hcA,
    zero_add (QuotientAddGroup.mk cB : RelChain k m G A)]

/-- **Localization-to-Excision Passage.** If every singular `n`-cube and `(n + 1)`-cube of `G`
lands in `A` or `B`, then the inclusion `(G.trace B, V(G.trace B) ∩ A) ↪ (G, A)` induces a
bijection on relative `*`-homology in degree `n`. -/
theorem relHomologyMap_traceInclusion_bijective {k : CubeKind} {n : ℕ} {G : _root_.Hypergraph V}
    {A B : Set V}
    (hcov : ∀ m, (m = n ∨ m = n + 1) →
      ∀ σ : SingularCube k m G, σ.rangeVertices ⊆ A ∨ σ.rangeVertices ⊆ B) :
    Function.Bijective (relHomologyMap k n (traceInclusion G B)
      (mapVertexSet_traceInclusion_inter_subset G A B)) := by
  let j₀ := relChainMap k (n - 1) (traceInclusion G B)
    (mapVertexSet_traceInclusion_inter_subset G A B)
  have hinj_n := relChainMap_traceInclusion_injective k n G A B
  have hinj_prev := relChainMap_traceInclusion_injective k (n - 1) G A B
  have hsurj_n := relChainMap_traceInclusion_surjective k n G A B (hcov n (Or.inl rfl))
  have hsurj_succ :=
    relChainMap_traceInclusion_surjective k (n + 1) G A B (hcov (n + 1) (Or.inr rfl))
  constructor
  · refine (injective_iff_map_eq_zero _).mpr fun q hq ↦ ?_
    induction q using QuotientAddGroup.induction_on with | _ z =>
    rw [relHomologyMap_mk, QuotientAddGroup.eq_zero_iff] at hq
    obtain ⟨u, hu⟩ := hq
    obtain ⟨v, rfl⟩ := hsurj_succ u
    rw [QuotientAddGroup.eq_zero_iff]
    refine ⟨v, hinj_n ?_⟩
    have hcomm := DFunLike.congr_fun
      (relBoundaryAt_comp_relChainMap k n (traceInclusion G B)
        (mapVertexSet_traceInclusion_inter_subset G A B)) v
    exact hcomm.symm.trans hu
  · intro p; induction p using QuotientAddGroup.induction_on with | _ w =>
    obtain ⟨z, hz⟩ := hsurj_n w.1
    have hcyc : z ∈ relCycles k n (G.trace B) (V(G.trace B) ∩ A) := by
      refine hinj_prev ?_
      change j₀ (relBoundary k n (G.trace B) (V(G.trace B) ∩ A) z) = j₀ 0
      rw [map_zero, ← AddMonoidHom.comp_apply, ← relBoundary_comp_relChainMap,
        AddMonoidHom.comp_apply, hz, w.2]
    refine ⟨QuotientAddGroup.mk ⟨z, hcyc⟩, ?_⟩
    rw [relHomologyMap_mk]; exact congrArg QuotientAddGroup.mk (Subtype.ext hz)

/-- Excision isomorphism `H_n^*(G|_B, G|_{A ∩ B}) ≃+ H_n^*(G, G|_A)` under `n` and `(n + 1)`
cube localization. -/
@[expose] noncomputable def relHomologyEquivOfCover (k : CubeKind) (n : ℕ) (G : _root_.Hypergraph V)
  (A B : Set V)
    (hcov : ∀ m, (m = n ∨ m = n + 1) →
      ∀ σ : SingularCube k m G, σ.rangeVertices ⊆ A ∨ σ.rangeVertices ⊆ B) :
    RelHomology k n (G.trace B) (V(G.trace B) ∩ A) ≃+ RelHomology k n G A :=
  AddEquiv.ofBijective _ (relHomologyMap_traceInclusion_bijective hcov)

end RelativeHomologyAndExcisionPassage

end PaperLib.Hypergraph
