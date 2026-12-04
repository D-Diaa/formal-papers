module

public import PaperLib.Combinatorics.SignedPermutation.Basic
public import PaperLib.Combinatorics.SimpleGraph.HammingGraph

/-!
# Graph Maps, Singular Cubes, Degeneracy, and Hyperoctahedral Symmetry

This module develops foundational infrastructure for discrete cubical homology on simple graphs:

1. **Non-expansive graph maps (`PaperLib.SimpleGraph.GraphMap`)**: vertex maps collapsing or
   preserving edges (`H.Adj (f u) (f v) ∨ f u = f v`), with `DFunLike`, identity, composition,
   constant maps, embedding of `SimpleGraph.Hom`, finiteness, and decidable equality.
2. **Singular cubes and faces (`PaperLib.SimpleGraph.SingularCube`)**: graph maps from the
   $d$-dimensional hypercube graph $Q_d = \mathrm{hypercubeGraph}\,d$, cubical face embeddings
   `cubeFaceHom` and face operators `SingularCube.face` satisfying the cubical face-commutation
   identity `face_face_of_le`, and support predicates `IsSupportedBy`.
3. **Cubical degeneracy (`PaperLib.SimpleGraph.SingularCube.IsDegenerate`)**:
   coordinate-independence degeneracy, decidability, zero-dimensional nondegeneracy,
   characterization in terms of coinciding opposite faces, preservation under non-collapsing faces
   and postcomposition, and nondegeneracy of injective cubes.
4. **Hyperoctahedral cube symmetries (`PaperLib.SignedPerm`)**: the left `MulAction` of
   `SignedPerm d` on `Fin d → Bool`, hypercube graph automorphisms `toHypercubeIso`, induced left
   action on `SingularCube G d` preserving support and degeneracy, the signed-permutation
   determinant sign homomorphism `detSign`, and canonical generators `axisFlip`, `coordSwap`, and
   `quarterTurn`.

## Main definitions

- `PaperLib.SimpleGraph.GraphMap`, `PaperLib.SimpleGraph.GraphMap.id`,
  `PaperLib.SimpleGraph.GraphMap.comp`, `PaperLib.SimpleGraph.GraphMap.const`,
  `PaperLib.SimpleGraph.GraphMap.ofHom`.
- `PaperLib.SimpleGraph.cubeFaceHom`, `PaperLib.SimpleGraph.SingularCube`,
  `PaperLib.SimpleGraph.SingularCube.face`, `PaperLib.SimpleGraph.SingularCube.IsSupportedBy`,
  `PaperLib.SimpleGraph.SingularCube.IsDegenerate`.
- `PaperLib.SignedPerm.instMulActionBool`, `PaperLib.SignedPerm.toHypercubeIso`,
  `PaperLib.SignedPerm.instMulActionSingularCube`, `PaperLib.SignedPerm.detSign`,
  `PaperLib.SignedPerm.axisFlip`, `PaperLib.SignedPerm.coordSwap`,
  `PaperLib.SignedPerm.quarterTurn`.

## Main results

- `PaperLib.SimpleGraph.GraphMap.map_adj_or_eq`, `PaperLib.SimpleGraph.GraphMap.map_refl_adj`,
  `PaperLib.SimpleGraph.GraphMap.comp_face`, `PaperLib.SimpleGraph.SingularCube.face_face_of_le`,
  `PaperLib.SimpleGraph.SingularCube.range_face_subset`,
  `PaperLib.SimpleGraph.SingularCube.IsSupportedBy.injective_of_equiv`.
- `PaperLib.SimpleGraph.SingularCube.not_isDegenerate_zero`,
  `PaperLib.SimpleGraph.SingularCube.isDegenerate_succ_iff_exists_face_eq`,
  `PaperLib.SimpleGraph.SingularCube.IsDegenerate.face`,
  `PaperLib.SimpleGraph.GraphMap.IsDegenerate.comp`,
  `PaperLib.SimpleGraph.SingularCube.not_isDegenerate_of_injective`.
- `PaperLib.SimpleGraph.GraphMap.comp_smul`,
  `PaperLib.SimpleGraph.SingularCube.IsSupportedBy.smul`,
  `PaperLib.SimpleGraph.SingularCube.isDegenerate_smul_iff`,
  `PaperLib.SignedPerm.detSign_axisFlip`, `PaperLib.SignedPerm.detSign_coordSwap`,
  `PaperLib.SignedPerm.quarterTurn_pow_four`, `PaperLib.SignedPerm.detSign_quarterTurn`.

## References

* H. Barcelo, V. Capraro, and J. A. White, *Discrete homology theory for metric spaces*,
  Bull. Lond. Math. Soc. **46** (2014), no. 5, 889–905, `doi:10.1112/blms/bdu043`.
* E. Babson, H. Barcelo, M. de Longueville, and R. Laubenbacher, *Homotopy theory of graphs*,
  J. Algebraic Combin. **24** (2006), no. 1, 31–44, `doi:10.1007/s10801-006-9100-0`.
* W. S. Massey, *Singular Homology Theory*, Graduate Texts in Mathematics, vol. 70, Springer,
  New York, 1980, `doi:10.1007/978-1-4684-9231-6`.
-/

public section

open SimpleGraph (hypercubeGraph hypercubeGraph_adj hypercubeGraph_adj_iff_exists_update_not)

namespace PaperLib

namespace SimpleGraph

/-! ### Non-expansive graph maps -/

/-- A discrete graph map from `G` to `H`: a map on vertices sending every edge of `G` either to an
edge of `H` or to a single collapsed vertex. -/
@[ext]
structure GraphMap {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) where
  /-- The underlying vertex function of a graph map. -/
  toFun : V → W
  /-- Adjacency in `G` maps either to adjacency in `H` or to vertex equality. -/
  map_rel' : ∀ ⦃u v : V⦄, G.Adj u v → H.Adj (toFun u) (toFun v) ∨ toFun u = toFun v

namespace GraphMap

section Basic

variable {U V W : Type*} {G : SimpleGraph U} {H : SimpleGraph V} {K : SimpleGraph W}

/-- `DFunLike` instance coercing a `GraphMap G H` to a vertex function `U → V`. -/
instance instDFunLikeGraphMap : DFunLike (GraphMap G H) U (fun _ ↦ V) where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr

@[simp, grind =]
theorem coe_mk (f : U → V)
    (hf : ∀ ⦃u v : U⦄, G.Adj u v → H.Adj (f u) (f v) ∨ f u = f v) :
    ((⟨f, hf⟩ : GraphMap G H) : U → V) = f := rfl

@[simp]
theorem toFun_eq_coe (f : GraphMap G H) : f.toFun = f := rfl

/-- Pointwise extensionality for `PaperLib.SimpleGraph.GraphMap`. -/
theorem ext_apply {f g : GraphMap G H} (h : ∀ x : U, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- The identity graph map on `G`. -/
@[expose] def id (G : SimpleGraph U) : GraphMap G G :=
  ⟨fun x ↦ x, fun _ _ h ↦ Or.inl h⟩

/-- Definitional expansion of `PaperLib.SimpleGraph.GraphMap.id`. -/
theorem id_def (G : SimpleGraph U) :
    id G = ⟨fun x ↦ x, fun _ _ h ↦ Or.inl h⟩ := rfl

@[simp, grind =]
theorem id_apply (G : SimpleGraph U) (x : U) : id G x = x := rfl

/-- Composition of graph maps `g : GraphMap H K` and `f : GraphMap G H`. -/
@[expose] def comp (g : GraphMap H K) (f : GraphMap G H) : GraphMap G K :=
  ⟨g ∘ f, fun _ _ h ↦ (f.map_rel' h).elim (fun h' ↦ g.map_rel' h') (fun heq ↦
    Or.inr (congrArg g heq))⟩

/-- Definitional expansion of `PaperLib.SimpleGraph.GraphMap.comp`. -/
theorem comp_def (g : GraphMap H K) (f : GraphMap G H) :
    g.comp f = ⟨g ∘ f, fun _ _ h ↦ (f.map_rel' h).elim (fun h' ↦ g.map_rel' h')
      (fun heq ↦ Or.inr (congrArg g heq))⟩ := rfl

@[simp, grind =]
theorem comp_apply (g : GraphMap H K) (f : GraphMap G H) (x : U) :
    g.comp f x = g (f x) := rfl

/-- The constant graph map sending every vertex of `G` to `w : V`. -/
@[expose] def const (G : SimpleGraph U) (H : SimpleGraph V) (w : V) : GraphMap G H :=
  ⟨fun _ ↦ w, fun _ _ _ ↦ Or.inr rfl⟩

/-- Definitional expansion of `PaperLib.SimpleGraph.GraphMap.const`. -/
theorem const_def (G : SimpleGraph U) (H : SimpleGraph V) (w : V) :
    const G H w = ⟨fun _ ↦ w, fun _ _ _ ↦ Or.inr rfl⟩ := rfl

@[simp, grind =]
theorem const_apply (G : SimpleGraph U) (H : SimpleGraph V) (w : V) (x : U) :
    const G H w x = w := rfl

/-- Viewing a strict graph homomorphism `G →g H` as a `GraphMap G H`. -/
@[expose] def ofHom (f : G →g H) : GraphMap G H :=
  ⟨f, fun _ _ h ↦ Or.inl (f.map_adj h)⟩

/-- Definitional expansion of `PaperLib.SimpleGraph.GraphMap.ofHom`. -/
theorem ofHom_def (f : G →g H) :
    ofHom f = ⟨f, fun _ _ h ↦ Or.inl (f.map_adj h)⟩ := rfl

@[simp, grind =]
theorem ofHom_apply (f : G →g H) (x : U) : ofHom f x = f x := rfl

@[simp]
theorem comp_id (f : GraphMap G H) : f.comp (id G) = f :=
  ext_apply fun _ ↦ rfl

@[simp]
theorem id_comp (f : GraphMap G H) : (id H).comp f = f :=
  ext_apply fun _ ↦ rfl

@[simp]
theorem comp_assoc {X : Type*} {L : SimpleGraph X}
    (h : GraphMap K L) (g : GraphMap H K) (f : GraphMap G H) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

@[simp]
theorem ofHom_id (G : SimpleGraph U) : ofHom (SimpleGraph.Hom.id : G →g G) = id G :=
  ext_apply fun _ ↦ rfl

@[simp]
theorem ofHom_comp (g : H →g K) (f : G →g H) :
    ofHom (g.comp f) = (ofHom g).comp (ofHom f) :=
  ext_apply fun _ ↦ rfl

/-- A graph map sends adjacent vertices either to adjacent vertices or to the same vertex. -/
theorem map_adj_or_eq (f : GraphMap G H) {u v : U} (h : G.Adj u v) :
    H.Adj (f u) (f v) ∨ f u = f v :=
  f.map_rel' h

/-- A graph map preserves the reflexive closure of adjacency. -/
theorem map_refl_adj (f : GraphMap G H) {u v : U} (h : G.Adj u v ∨ u = v) :
    H.Adj (f u) (f v) ∨ f u = f v :=
  h.elim (f.map_adj_or_eq) (fun heq ↦ Or.inr (congrArg f heq))

/-- Graph maps between finite vertex types form a finite type. -/
instance instFinite [Finite U] [Finite V] : Finite (GraphMap G H) :=
  Finite.of_injective _ DFunLike.coe_injective

/-- Equality of graph maps is decidable when the domain is finite with a `Fintype` instance and
codomain equality is decidable. -/
instance instDecidableEq [Fintype U] [DecidableEq V] : DecidableEq (GraphMap G H) :=
  fun f g ↦ decidable_of_iff ((f : U → V) = g) DFunLike.coe_injective.eq_iff

end Basic

end GraphMap

/-- Definitional evaluation of a `GraphMap` constructed via `⟨f, hf⟩`. -/
theorem graphMap_def {U V : Type*} {G : SimpleGraph U} {H : SimpleGraph V} (f : U → V)
    (hf : ∀ ⦃u v : U⦄, G.Adj u v → H.Adj (f u) (f v) ∨ f u = f v) :
    ∀ x : U, (⟨f, hf⟩ : GraphMap G H) x = f x :=
  fun _ ↦ rfl

/-! ### Cube face embeddings and singular cubes -/

/-- The canonical codimension-`1` face embedding `hypercubeGraph d ↪g hypercubeGraph (d + 1)`
inserting `dir : Bool` at coordinate `i : Fin (d + 1)`. -/
@[expose] def cubeFaceHom {d : ℕ} (i : Fin (d + 1)) (dir : Bool) :
    hypercubeGraph d ↪g hypercubeGraph (d + 1) :=
  let f : (Fin d → Bool) ↪ (Fin (d + 1) → Bool) :=
    ⟨fun v ↦ Fin.insertNth i dir v, Fin.insertNth_right_injective (α := fun _ ↦ Bool) dir⟩
  { toEmbedding := f
    map_rel_iff' := by
      intro u v
      change (hypercubeGraph (d + 1)).Adj (Fin.insertNth i dir u) (Fin.insertNth i dir v) ↔
        (hypercubeGraph d).Adj u v
      rw [hypercubeGraph_adj_iff_exists_update_not, hypercubeGraph_adj_iff_exists_update_not]
      refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
      · have hki : k ≠ i := by
          intro h
          subst h
          have hi := congrFun hk k
          simp at hi
        obtain ⟨k', rfl⟩ := Fin.exists_succAbove_eq hki
        refine ⟨k', ?_⟩
        have hrem := congrArg (Fin.removeNth i) hk
        simpa [Fin.insertNth_apply_succAbove] using hrem
      · refine ⟨i.succAbove k, ?_⟩
        rw [hk, Fin.insertNth_update, Fin.insertNth_apply_succAbove] }

/-- Definitional formula for `PaperLib.SimpleGraph.cubeFaceHom`. -/
theorem cubeFaceHom_def {d : ℕ} (i : Fin (d + 1)) (dir : Bool) (v : Fin d → Bool) :
    cubeFaceHom i dir v = Fin.insertNth i dir v := rfl

@[simp, grind =]
theorem cubeFaceHom_apply {d : ℕ} (i : Fin (d + 1)) (dir : Bool) (v : Fin d → Bool) :
    cubeFaceHom i dir v = Fin.insertNth i dir v := rfl

/-- A singular `d`-cube in a simple graph `G`: a graph map from the `d`-dimensional hypercube
graph `hypercubeGraph d` to `G`. -/
abbrev SingularCube {V : Type*} (G : SimpleGraph V) (d : ℕ) :=
  GraphMap (hypercubeGraph d) G

namespace SingularCube

section FacesAndSupport

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {d : ℕ}

/-- The `(i, dir)`-face of a singular `(d + 1)`-cube `σ`, obtained by fixing coordinate `i` to
`dir : Bool`. -/
@[expose] def face (σ : SingularCube G (d + 1)) (i : Fin (d + 1)) (dir : Bool) :
    SingularCube G d :=
  σ.comp (GraphMap.ofHom (cubeFaceHom i dir).toHom)

/-- Definitional formula for `PaperLib.SimpleGraph.SingularCube.face`. -/
theorem face_def (σ : SingularCube G (d + 1)) (i : Fin (d + 1)) (dir : Bool) :
    σ.face i dir = σ.comp (GraphMap.ofHom (cubeFaceHom i dir).toHom) := rfl

@[simp, grind =]
theorem face_apply (σ : SingularCube G (d + 1)) (i : Fin (d + 1)) (dir : Bool)
    (v : Fin d → Bool) :
    σ.face i dir v = σ (Fin.insertNth i dir v) := rfl

/-- Cubical face identity: for `i ≤ j`, taking face `j.succ` at `b` and then `i` at `a` equals
taking face `i.castSucc` at `a` and then `j` at `b`. -/
theorem face_face_of_le {i j : Fin (d + 1)} (hij : i ≤ j) (a b : Bool)
    (σ : SingularCube G (d + 2)) :
    (σ.face j.succ b).face i a = (σ.face i.castSucc a).face j b := by
  refine GraphMap.ext_apply fun v ↦ ?_
  simp only [face_apply]
  refine congrArg σ ?_
  have h1 : i.castSucc.succAbove j = j.succ :=
    Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.mpr hij)
  have h2 : j.predAbove i.castSucc = i :=
    Fin.predAbove_castSucc_of_le _ _ hij
  have h3 : j.succ.succAbove i = i.castSucc :=
    Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_succ_iff.mpr hij)
  rw [Fin.insertNth_eq_iff, Fin.insertNth_eq_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [← h1, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same]
  · rw [Fin.removeNth_apply, h3, Fin.insertNth_apply_same]
  · ext k
    simp only [Fin.removeNth_apply]
    have hsucc := Fin.succAbove_succAbove_succAbove_predAbove i.castSucc j k
    rw [h1, h2] at hsucc
    rw [hsucc, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]

/-- Predicate asserting that a singular `d`-cube `σ` has image exactly equal to `S : Set V`. -/
@[expose] def IsSupportedBy (σ : SingularCube G d) (S : Set V) : Prop :=
  Set.range σ = S

/-- Definitional expansion of `PaperLib.SimpleGraph.SingularCube.IsSupportedBy`. -/
theorem isSupportedBy_def (σ : SingularCube G d) (S : Set V) :
    σ.IsSupportedBy S = (Set.range σ = S) := rfl

@[simp, grind =]
theorem isSupportedBy_iff (σ : SingularCube G d) (S : Set V) :
    σ.IsSupportedBy S ↔ Set.range σ = S := Iff.rfl

/-- The vertex image of any face of a cube is contained in the vertex image of the cube. -/
theorem range_face_subset (σ : SingularCube G (d + 1)) (i : Fin (d + 1)) (dir : Bool) :
    Set.range (σ.face i dir) ⊆ Set.range σ := by
  rintro _ ⟨v, rfl⟩
  exact ⟨Fin.insertNth i dir v, (face_apply σ i dir v).symm⟩

/-- If `σ` is supported by `S` and `G.induce S` is isomorphic to `hypercubeGraph d`, then `σ` is
injective. -/
theorem IsSupportedBy.injective_of_equiv {σ : SingularCube G d} {S : Set V}
    (hσ : σ.IsSupportedBy S) (e : (G.induce S) ≃g hypercubeGraph d) :
    Function.Injective σ := by
  let g : (Fin d → Bool) → (Fin d → Bool) := fun x ↦
    e ⟨σ x, hσ ▸ Set.mem_range_self x⟩
  have hg_surj : Function.Surjective g := by
    intro y
    have hy : (e.symm y).1 ∈ Set.range σ := hσ.symm ▸ (e.symm y).2
    obtain ⟨x, hx⟩ := hy
    refine ⟨x, ?_⟩
    have hsub : (⟨σ x, hσ ▸ Set.mem_range_self x⟩ : S) = e.symm y :=
      Subtype.ext hx
    simp only [g, hsub, RelIso.apply_symm_apply]
  have hg_inj : Function.Injective g := hg_surj.bijective_of_finite.injective
  intro x₁ x₂ hx
  apply hg_inj
  simp only [g, hx]

end FacesAndSupport

/-! ### Degenerate singular cubes -/

section Degeneracy

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {d : ℕ}

/-- A singular `d`-cube `σ` is degenerate if it is constant along at least one coordinate
`i : Fin d`. -/
@[expose] def IsDegenerate (σ : SingularCube G d) : Prop :=
  ∃ i : Fin d, ∀ v : Fin d → Bool,
    σ (Function.update v i false) = σ (Function.update v i true)

/-- Definitional expansion of `PaperLib.SimpleGraph.SingularCube.IsDegenerate`. -/
theorem isDegenerate_def (σ : SingularCube G d) :
    σ.IsDegenerate = ∃ i : Fin d, ∀ v : Fin d → Bool,
      σ (Function.update v i false) = σ (Function.update v i true) := rfl

/-- Equivalence characterization of cubical degeneracy along a coordinate `i : Fin d`. -/
@[grind =]
theorem isDegenerate_iff (σ : SingularCube G d) :
    σ.IsDegenerate ↔ ∃ i : Fin d, ∀ v : Fin d → Bool,
      σ (Function.update v i false) = σ (Function.update v i true) := Iff.rfl

/-- Decidability of `SingularCube.IsDegenerate` when vertex equality in `V` is decidable. -/
instance instDecidablePredIsDegenerate [DecidableEq V] (G : SimpleGraph V) (d : ℕ) :
    DecidablePred (IsDegenerate (G := G) (d := d)) := fun σ ↦
  decidable_of_iff
    (∃ i : Fin d, ∀ v : Fin d → Bool,
      σ (Function.update v i false) = σ (Function.update v i true))
    (isDegenerate_iff σ).symm

/-- Every `0`-dimensional singular cube is nondegenerate. -/
theorem not_isDegenerate_zero (σ : SingularCube G 0) : ¬ σ.IsDegenerate :=
  fun ⟨i, _⟩ ↦ Fin.elim0 i

/-- A positive-dimensional singular cube is degenerate if and only if two opposite faces in some
coordinate coincide. -/
theorem isDegenerate_succ_iff_exists_face_eq (σ : SingularCube G (d + 1)) :
    σ.IsDegenerate ↔ ∃ i : Fin (d + 1), σ.face i false = σ.face i true := by
  rw [isDegenerate_iff]
  refine exists_congr fun i ↦ ⟨fun h ↦ GraphMap.ext_apply fun u ↦ ?_, fun h v ↦ ?_⟩
  · have h' := h (Fin.insertNth i false u)
    simpa [Fin.update_insertNth] using h'
  · have hu := DFunLike.congr_fun h (Fin.removeNth i v)
    simpa [face_apply, Fin.insertNth_removeNth] using hu

/-- Taking a face in coordinate `j ≠ i` preserves degeneracy coming from coordinate `i`. -/
theorem IsDegenerate.face {σ : SingularCube G (d + 1)} {i j : Fin (d + 1)}
    (hi : ∀ v : Fin (d + 1) → Bool,
      σ (Function.update v i false) = σ (Function.update v i true))
    (hne : j ≠ i) (dir : Bool) : (σ.face j dir).IsDegenerate := by
  obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hne.symm
  refine ⟨k, fun v ↦ ?_⟩
  simp only [face_apply, Fin.insertNth_update, hk]
  exact hi (Fin.insertNth j dir v)

/-- Every injective singular cube is nondegenerate. -/
theorem not_isDegenerate_of_injective {σ : SingularCube G d} (hσ : Function.Injective σ) :
    ¬ σ.IsDegenerate := by
  rintro ⟨i, hi⟩
  have hval := congrFun (hσ (hi (fun _ ↦ false))) i
  simp at hval

end Degeneracy

end SingularCube

/-- Postcomposition commutes with taking cubical faces. -/
theorem GraphMap.comp_face {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {d : ℕ}
    (f : GraphMap G H) (σ : SingularCube G (d + 1)) (i : Fin (d + 1)) (dir : Bool) :
    SingularCube.face (f.comp σ) i dir = f.comp (σ.face i dir) := rfl

/-- Postcomposition with a graph map preserves degeneracy of singular cubes. -/
theorem GraphMap.IsDegenerate.comp {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {d : ℕ}
    (f : GraphMap G H) {σ : SingularCube G d} (h : σ.IsDegenerate) :
    SingularCube.IsDegenerate (f.comp σ) := by
  obtain ⟨i, hi⟩ := h
  exact ⟨i, fun v ↦ by simp only [GraphMap.comp_apply]; exact congrArg f (hi v)⟩

end SimpleGraph

/-! ### Hyperoctahedral actions, determinant sign, and canonical generators -/

namespace SignedPerm

section BoolAction

variable {d : ℕ}

/-- Left action of `SignedPerm d` on Boolean cube vertices `Fin d → Bool`, permuting coordinates
and flipping signs according to `P.sign`. -/
instance instMulActionBool (d : ℕ) : MulAction (SignedPerm d) (Fin d → Bool) where
  smul P v i := xor (P.sign (P.perm⁻¹ i)) (v (P.perm⁻¹ i))
  one_smul v := funext fun i ↦ by
    change xor ((1 : SignedPerm d).sign ((1 : SignedPerm d).perm⁻¹ i)) _ = v i
    simp
  mul_smul P Q v := funext fun i ↦ by
    change xor ((P * Q).sign ((P * Q).perm⁻¹ i)) (v ((P * Q).perm⁻¹ i)) =
      xor (P.sign (P.perm⁻¹ i)) (xor (Q.sign (Q.perm⁻¹ (P.perm⁻¹ i)))
        (v (Q.perm⁻¹ (P.perm⁻¹ i))))
    simp only [SignedPerm.mul_perm, mul_inv_rev, Equiv.Perm.mul_apply, SignedPerm.mul_sign,
      Equiv.Perm.inv_def, Equiv.apply_symm_apply, Bool.xor_assoc]

/-- Definitional expansion of the `SignedPerm d` action on `Fin d → Bool`. -/
theorem smul_bool_def (P : SignedPerm d) (v : Fin d → Bool) :
    P • v = fun i ↦ xor (P.sign (P.perm⁻¹ i)) (v (P.perm⁻¹ i)) := rfl

@[simp, grind =]
theorem smul_bool_apply (P : SignedPerm d) (v : Fin d → Bool) (i : Fin d) :
    (P • v) i = xor (P.sign (P.perm⁻¹ i)) (v (P.perm⁻¹ i)) := rfl

/-- Evaluation of the inverse action `P⁻¹ • v` at coordinate `i`. -/
theorem inv_smul_bool_apply (P : SignedPerm d) (v : Fin d → Bool) (i : Fin d) :
    (P⁻¹ • v) i = xor (P.sign i) (v (P.perm i)) := by
  simp

/-- Graph automorphism of `SimpleGraph.hypercubeGraph d` induced by a signed permutation
`P : SignedPerm d`. -/
@[expose] def toHypercubeIso (P : SignedPerm d) :
    SimpleGraph.hypercubeGraph d ≃g SimpleGraph.hypercubeGraph d where
  toEquiv := MulAction.toPerm P
  map_rel_iff' {u v} := by
    have hcoord : ∀ j : Fin d, (P • u) (P.perm j) = (P • v) (P.perm j) ↔ u j = v j := by
      intro j
      simp only [smul_bool_apply, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
      cases P.sign j <;> simp
    change (SimpleGraph.hypercubeGraph d).Adj (P • u) (P • v) ↔
      (SimpleGraph.hypercubeGraph d).Adj u v
    simp only [SimpleGraph.hypercubeGraph_adj, ne_eq]
    refine ⟨fun ⟨k, hne, heq⟩ ↦ ⟨P.perm⁻¹ k, ?_, fun j hj ↦ ?_⟩,
      fun ⟨i, hne, heq⟩ ↦ ⟨P.perm i, ?_, fun k hk ↦ ?_⟩⟩
    · simpa [← hcoord (P.perm⁻¹ k), Equiv.Perm.inv_def] using hne
    · rw [← hcoord j]
      exact heq (P.perm j) fun h ↦ hj (by simp [← h])
    · rwa [hcoord i]
    · have hpk : P.perm⁻¹ k ≠ i := fun h ↦ hk (by simp [← h])
      have hEq := heq (P.perm⁻¹ k) hpk
      rw [← hcoord (P.perm⁻¹ k), Equiv.Perm.inv_def, Equiv.apply_symm_apply] at hEq
      exact hEq

@[simp, grind =]
theorem toHypercubeIso_apply (P : SignedPerm d) (v : Fin d → Bool) :
    toHypercubeIso P v = P • v := rfl

@[simp, grind =]
theorem toHypercubeIso_symm_apply (P : SignedPerm d) (v : Fin d → Bool) :
    (toHypercubeIso P).symm v = P⁻¹ • v := rfl

/-- The identity signed permutation induces the identity hypercube automorphism. -/
theorem toHypercubeIso_one (d : ℕ) :
    toHypercubeIso (1 : SignedPerm d) = SimpleGraph.Iso.refl := by
  ext v i
  simp

/-- Multiplicativity of `toHypercubeIso` as graph isomorphism composition. -/
theorem toHypercubeIso_mul (P Q : SignedPerm d) :
    toHypercubeIso (P * Q) = (toHypercubeIso Q).trans (toHypercubeIso P) :=
  RelIso.ext fun v ↦ mul_smul P Q v

end BoolAction

section SingularCubeAction

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {d : ℕ}

/-- Left action of `SignedPerm d` on `PaperLib.SimpleGraph.SingularCube G d` by precomposing with
`P⁻¹`. -/
instance instMulActionSingularCube (G : SimpleGraph V) (d : ℕ) :
    MulAction (SignedPerm d) (SimpleGraph.SingularCube G d) where
  smul P σ := σ.comp (SimpleGraph.GraphMap.ofHom (toHypercubeIso P⁻¹).toHom)
  one_smul σ := SimpleGraph.GraphMap.ext_apply fun v ↦ by
    change σ ((1 : SignedPerm d)⁻¹ • v) = σ v
    simp
  mul_smul P Q σ := SimpleGraph.GraphMap.ext_apply fun v ↦ by
    change σ ((P * Q)⁻¹ • v) = σ (Q⁻¹ • (P⁻¹ • v))
    rw [mul_inv_rev, mul_smul]

/-- Definitional expansion of the `SignedPerm d` action on `SingularCube G d`. -/
theorem smul_singularCube_def (P : SignedPerm d) (σ : SimpleGraph.SingularCube G d) :
    P • σ = σ.comp (SimpleGraph.GraphMap.ofHom (toHypercubeIso P⁻¹).toHom) := rfl

@[simp, grind =]
theorem smul_singularCube_apply (P : SignedPerm d) (σ : SimpleGraph.SingularCube G d)
    (v : Fin d → Bool) :
    (P • σ) v = σ (P⁻¹ • v) := rfl

end SingularCubeAction

end SignedPerm

namespace SimpleGraph

open PaperLib.SignedPerm

section SignedPermAction

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {d : ℕ}

/-- Postcomposing a singular cube with a graph map commutes with the `SignedPerm d` action. -/
theorem GraphMap.comp_smul (f : GraphMap G H)
    (P : SignedPerm d) (σ : SingularCube G d) :
    f.comp (P • σ) = P • (f.comp σ) := rfl

/-- The `SignedPerm d` action on singular cubes preserves vertex support sets. -/
theorem SingularCube.IsSupportedBy.smul (P : SignedPerm d)
    (σ : SingularCube G d) (S : Set V) :
    SingularCube.IsSupportedBy (P • σ) S ↔ σ.IsSupportedBy S := by
  have hrange : Set.range (P • σ) = Set.range σ := by
    ext v
    refine ⟨fun ⟨x, hx⟩ ↦ ⟨P⁻¹ • x, hx⟩, fun ⟨x, hx⟩ ↦ ⟨P • x, ?_⟩⟩
    simpa [smul_singularCube_apply] using hx
  simp only [SingularCube.isSupportedBy_iff, hrange]

/-- A singular cube `P • σ` is degenerate if and only if `σ` is degenerate. -/
theorem SingularCube.isDegenerate_smul_iff (P : SignedPerm d)
    (σ : SingularCube G d) :
    SingularCube.IsDegenerate (P • σ) ↔ σ.IsDegenerate := by
  have hfwd : ∀ (Q : SignedPerm d) (τ : SingularCube G d),
      τ.IsDegenerate → SingularCube.IsDegenerate (Q • τ) := by
    rintro Q τ ⟨i, hi⟩
    refine ⟨Q.perm i, fun v ↦ ?_⟩
    simp only [smul_singularCube_apply]
    have hupd : ∀ b : Bool,
        Q⁻¹ • Function.update v (Q.perm i) b =
          Function.update (Q⁻¹ • v) i (xor (Q.sign i) b) := by
      intro b
      ext j
      rw [inv_smul_bool_apply]
      by_cases hji : j = i
      · subst hji; simp
      · have hp : Q.perm j ≠ Q.perm i := Q.perm.injective.ne hji
        simp [Function.update_of_ne hji, Function.update_of_ne hp]
    rw [hupd false, hupd true]
    cases hsi : Q.sign i
    · simpa using hi (Q⁻¹ • v)
    · simpa using (hi (Q⁻¹ • v)).symm
  exact ⟨fun h ↦ by simpa using hfwd P⁻¹ (P • σ) h, hfwd P σ⟩

end SignedPermAction

end SimpleGraph

namespace SignedPerm

/-! ### Determinant sign homomorphism and canonical generators -/

section DetSignAndGenerators

variable {d : ℕ}

private lemma xor_sign_unit (a b : Bool) :
    (if xor a b then (-1 : ℤˣ) else 1) =
      (if a then (-1 : ℤˣ) else 1) * (if b then (-1 : ℤˣ) else 1) := by
  cases a <;> cases b <;> rfl

/-- The determinant sign homomorphism `SignedPerm d →* ℤˣ` sending `P` to the product of
`Equiv.Perm.sign P.perm` and `(-1)` for each negative coordinate sign of `P`. -/
@[expose] def detSign (d : ℕ) : SignedPerm d →* ℤˣ where
  toFun P := Equiv.Perm.sign P.perm * ∏ k : Fin d, (if P.sign k then (-1 : ℤˣ) else 1)
  map_one' := by simp
  map_mul' P Q := by
    simp only [SignedPerm.mul_perm, Equiv.Perm.sign_mul, SignedPerm.mul_sign, xor_sign_unit,
      Finset.prod_mul_distrib]
    have hperm : (∏ k : Fin d, if P.sign (Q.perm k) then (-1 : ℤˣ) else 1) =
        ∏ k : Fin d, if P.sign k then (-1 : ℤˣ) else 1 :=
      Equiv.prod_comp Q.perm fun k ↦ if P.sign k then (-1 : ℤˣ) else 1
    rw [hperm]
    ac_rfl

/-- Definitional formula for `PaperLib.SignedPerm.detSign`. -/
theorem detSign_def (d : ℕ) (P : SignedPerm d) :
    detSign d P = Equiv.Perm.sign P.perm * ∏ k : Fin d, (if P.sign k then (-1 : ℤˣ) else 1) :=
  rfl

@[simp, grind =]
theorem detSign_one (d : ℕ) : detSign d 1 = 1 :=
  (detSign d).map_one

@[simp, grind =]
theorem detSign_mul (d : ℕ) (P Q : SignedPerm d) :
    detSign d (P * Q) = detSign d P * detSign d Q :=
  (detSign d).map_mul P Q

@[simp, grind =]
theorem detSign_inv (d : ℕ) (P : SignedPerm d) : detSign d P⁻¹ = detSign d P := by
  rw [map_inv, Int.units_inv_eq_self]

/-- The integer coercion of `detSign d P` squares to `1`. -/
theorem detSign_coe_sq (d : ℕ) (P : SignedPerm d) : (detSign d P : ℤ) ^ 2 = 1 := by
  rw [← Units.val_pow_eq_pow_val, Int.units_sq, Units.val_one]

/-- Reflection flipping the sign of coordinate `i : Fin d`. -/
@[expose] def axisFlip (i : Fin d) : SignedPerm d :=
  ⟨1, fun k ↦ decide (k = i)⟩

/-- Definitional expansion of `PaperLib.SignedPerm.axisFlip`. -/
theorem axisFlip_def (i : Fin d) : axisFlip i = ⟨1, fun k ↦ decide (k = i)⟩ := rfl

@[simp, grind =]
theorem axisFlip_perm (i : Fin d) : (axisFlip i).perm = 1 := rfl

@[simp, grind =]
theorem axisFlip_sign (i k : Fin d) : (axisFlip i).sign k = decide (k = i) := rfl

@[simp]
theorem axisFlip_smul (i : Fin d) (v : Fin d → Bool) :
    axisFlip i • v = Function.update v i (!v i) := by
  ext k
  by_cases hki : k = i
  · subst hki; simp
  · simp [hki]

/-- Every axis flip is an involution (`axisFlip i * axisFlip i = 1`). -/
@[simp]
theorem axisFlip_mul_self (i : Fin d) : axisFlip i * axisFlip i = 1 := by
  ext k <;> simp

@[simp]
theorem axisFlip_inv (i : Fin d) : (axisFlip i)⁻¹ = axisFlip i :=
  inv_eq_iff_mul_eq_one.mpr (axisFlip_mul_self i)

/-- Every axis flip has determinant sign `-1`. -/
@[simp]
theorem detSign_axisFlip (i : Fin d) : detSign d (axisFlip i) = -1 := by
  rw [detSign_def, axisFlip_perm, Equiv.Perm.sign_one, one_mul]
  have hprod : (∏ k : Fin d, if (axisFlip i).sign k then (-1 : ℤˣ) else 1) =
      ∏ k : Fin d, if k = i then (-1 : ℤˣ) else 1 :=
    Finset.prod_congr rfl fun k _ ↦ by simp
  rw [hprod, Finset.prod_ite_eq']
  simp

/-- Transposition swapping coordinates `i` and `j` with all signs positive. -/
@[expose] def coordSwap (i j : Fin d) : SignedPerm d :=
  ⟨Equiv.swap i j, fun _ ↦ false⟩

/-- Definitional expansion of `PaperLib.SignedPerm.coordSwap`. -/
theorem coordSwap_def (i j : Fin d) : coordSwap i j = ⟨Equiv.swap i j, fun _ ↦ false⟩ := rfl

@[simp, grind =]
theorem coordSwap_perm (i j : Fin d) : (coordSwap i j).perm = Equiv.swap i j := rfl

@[simp, grind =]
theorem coordSwap_sign (i j k : Fin d) : (coordSwap i j).sign k = false := rfl

@[simp]
theorem coordSwap_smul (i j : Fin d) (v : Fin d → Bool) :
    coordSwap i j • v = v ∘ Equiv.swap i j := by
  ext k
  simp

@[simp]
theorem coordSwap_self (i : Fin d) : coordSwap i i = 1 := by
  ext k <;> simp

/-- Symmetry of coordinate swaps. -/
theorem coordSwap_comm (i j : Fin d) : coordSwap i j = coordSwap j i := by
  ext k <;> simp [Equiv.swap_comm]

/-- Every coordinate swap is an involution (`coordSwap i j * coordSwap i j = 1`). -/
@[simp]
theorem coordSwap_mul_self (i j : Fin d) : coordSwap i j * coordSwap i j = 1 := by
  ext k <;> simp

@[simp]
theorem coordSwap_inv (i j : Fin d) : (coordSwap i j)⁻¹ = coordSwap i j :=
  inv_eq_iff_mul_eq_one.mpr (coordSwap_mul_self i j)

/-- A coordinate swap of distinct indices `i ≠ j` has determinant sign `-1`. -/
@[simp]
theorem detSign_coordSwap {i j : Fin d} (hij : i ≠ j) :
    detSign d (coordSwap i j) = -1 := by
  rw [detSign_def, coordSwap_perm, Equiv.Perm.sign_swap hij]
  simp

/-- Planar quarter-turn `axisFlip i * coordSwap i j` in the `(i, j)`-plane. -/
@[expose] def quarterTurn (i j : Fin d) : SignedPerm d :=
  axisFlip i * coordSwap i j

/-- Definitional expansion of `PaperLib.SignedPerm.quarterTurn`. -/
theorem quarterTurn_def (i j : Fin d) :
    quarterTurn i j = axisFlip i * coordSwap i j := rfl

@[simp, grind =]
theorem quarterTurn_perm (i j : Fin d) : (quarterTurn i j).perm = Equiv.swap i j := by
  simp [quarterTurn_def]

@[simp, grind =]
theorem quarterTurn_sign (i j k : Fin d) : (quarterTurn i j).sign k = decide (k = j) := by
  simp [quarterTurn_def, Equiv.swap_apply_eq_iff]

@[simp]
theorem quarterTurn_smul (i j : Fin d) (v : Fin d → Bool) :
    quarterTurn i j • v = Function.update (v ∘ Equiv.swap i j) i (!(v j)) := by
  rw [quarterTurn_def, mul_smul, coordSwap_smul, axisFlip_smul]
  simp

/-- Every quarter-turn has order dividing `4`: `(quarterTurn i j) ^ 4 = 1`. -/
theorem quarterTurn_pow_four (i j : Fin d) : quarterTurn i j ^ 4 = 1 := by
  have hsq : quarterTurn i j * quarterTurn i j =
      ⟨1, fun k ↦ xor (decide (k = i)) (decide (k = j))⟩ := by
    ext k
    · simp
    · simp only [SignedPerm.mul_sign, quarterTurn_perm, quarterTurn_sign,
        Equiv.swap_apply_eq_iff, Equiv.swap_apply_right]
  have hpow4 : quarterTurn i j ^ 4 =
      (quarterTurn i j * quarterTurn i j) * (quarterTurn i j * quarterTurn i j) := by
    rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, pow_two]
  rw [hpow4, hsq]
  ext k
  · simp
  · simp only [SignedPerm.mul_sign, SignedPerm.one_sign, Equiv.Perm.one_apply]
    exact Bool.xor_self _

/-- A quarter-turn on distinct coordinates `i ≠ j` has determinant sign `1`. -/
@[simp]
theorem detSign_quarterTurn {i j : Fin d} (hij : i ≠ j) :
    detSign d (quarterTurn i j) = 1 := by
  rw [quarterTurn_def, detSign_mul, detSign_axisFlip, detSign_coordSwap hij]
  norm_num

end DetSignAndGenerators

/-! ### Concrete witnesses -/

section Witnesses

-- Concrete `SignedPerm 3` witness verifying the product `axisFlip 0 * axisFlip 2 * coordSwap 0 2`
-- and its determinant sign `-1`.
example :
    axisFlip (0 : Fin 3) * axisFlip 2 * coordSwap 0 2 =
      ⟨Equiv.swap 0 2, fun k ↦ k == 0 ∨ k == 2⟩ ∧
      detSign 3 (axisFlip 0 * axisFlip 2 * coordSwap 0 2) = -1 := by
  refine ⟨?_, ?_⟩
  · ext k
    · simp
    · fin_cases k <;> decide
  · simp

end Witnesses

end SignedPerm

namespace SimpleGraph.SingularCube

-- Concrete `hypercubeGraph 2` witnesses: the identity `2`-cube is nondegenerate and supported by
-- `Set.univ`, the constant `2`-cube at `fun _ ↦ false` is degenerate, and acting by
-- `SignedPerm.quarterTurn 0 1` preserves `detSign = 1` while yielding a distinct `2`-cube.
example :
    let idCube : SingularCube (hypercubeGraph 2) 2 := GraphMap.id (hypercubeGraph 2)
    let constCube : SingularCube (hypercubeGraph 2) 2 :=
      GraphMap.const (hypercubeGraph 2) (hypercubeGraph 2) (fun _ ↦ false)
    ¬ idCube.IsDegenerate ∧ idCube.IsSupportedBy Set.univ ∧ constCube.IsDegenerate ∧
      SignedPerm.detSign 2 (SignedPerm.quarterTurn 0 1) = 1 ∧
      SignedPerm.quarterTurn (0 : Fin 2) 1 • idCube ≠ idCube := by
  intro idCube constCube
  refine ⟨not_isDegenerate_of_injective fun _ _ h ↦ h, Set.range_id, ⟨0, fun _ ↦ rfl⟩,
    SignedPerm.detSign_quarterTurn (by decide), fun h ↦ ?_⟩
  have hval := DFunLike.congr_fun h (fun _ ↦ false)
  have h1 := congrFun hval 1
  simp [idCube] at h1

end SimpleGraph.SingularCube

end PaperLib
