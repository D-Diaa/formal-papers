module

public import PaperLib.Combinatorics.SimpleGraph.HarmonicCover.Defs
public import PaperLib.Combinatorics.RigiditySymmetricFrameworks.GainGraph.Defs
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Combinatorics.Quiver.Cast
public import Mathlib.Combinatorics.Quiver.Covering
public import TauCeti.Combinatorics.Graph.Serre.Cycle.Basis
public import TauCeti.Combinatorics.Graph.Serre.Multigraph

/-!
# Valency, Euler Characteristic, and Unramified Covers of Serre Graphs

This module develops outgoing dart stars, vertex valency, orientation bijections, combinatorial
and homological Euler characteristics, unramified coverings, trivial multi-sheeted disconnected
cover witnesses, unique path and automorphism lifting, fiber transport, cover degree
multiplicativity, and the unramified Riemann--Hurwitz formula for Serre graphs
(`TauCeti.SerreGraph`).

## Main declarations

* **Valency, orientations, finite edge counts, and Euler characteristic**:
  `TauCeti.SerreGraph.dartStar`, `TauCeti.SerreGraph.dartStar_eq_tangentSet`,
  `TauCeti.SerreGraph.valency_eq_card_dartStar`,
  `TauCeti.SerreGraph.orientationEquivEdge`, `TauCeti.SerreGraph.boolProdOrientationEquivDart`,
  `TauCeti.SerreGraph.card_orientation_eq_card_edge`,
  `TauCeti.SerreGraph.two_mul_card_orientation`, `TauCeti.SerreGraph.two_mul_card_edge`,
  `TauCeti.SerreGraph.eulerChar`, `TauCeti.SerreGraph.Iso.eulerChar_eq`,
  `TauCeti.SerreGraph.eulerChar_eq_one_sub_finrank_ker_incidenceBoundary`.
* **Unramified covers, disconnected cover witness, unique lifting, degree, and Riemann--Hurwitz**:
  `TauCeti.SerreGraph.Hom.IsCover`, `TauCeti.SerreGraph.Hom.IsCover.outDartsEquiv`,
  `TauCeti.SerreGraph.trivialCover`, `TauCeti.SerreGraph.trivialCoverProj`,
  `TauCeti.SerreGraph.not_connected_trivialCover_rose_bool`,
  `TauCeti.SerreGraph.Hom.IsCover.existsUnique_liftDart`,
  `TauCeti.SerreGraph.Hom.IsCover.liftDart`, `TauCeti.SerreGraph.Hom.IsCover.liftPath`,
  `TauCeti.SerreGraph.Hom.IsCover.mapPath_liftPath`,
  `TauCeti.SerreGraph.Hom.IsCover.eq_liftPath_of_mapPath`,
  `TauCeti.SerreGraph.Hom.IsCover.aut_eq_of_comp_eq_of_smul_eq`,
  `TauCeti.SerreGraph.Hom.IsCover.fiberEquiv`, `TauCeti.SerreGraph.Hom.degree`,
  `TauCeti.SerreGraph.Hom.IsCover.natCard_fiber_eq_degree`,
  `TauCeti.SerreGraph.Hom.IsCover.degree_pos`,
  `TauCeti.SerreGraph.Hom.IsCover.card_V_eq_degree_mul`,
  `TauCeti.SerreGraph.Hom.IsCover.card_E_eq_degree_mul`,
  `TauCeti.SerreGraph.Hom.IsCover.card_edge_eq_degree_mul`,
  `TauCeti.SerreGraph.Hom.IsCover.degree_comp`,
  `TauCeti.SerreGraph.Hom.IsCover.eulerChar_eq_degree_mul`.
-/

@[expose] public section

universe u v w x y z

namespace TauCeti.SerreGraph

/-! ### Part A: Outgoing dart stars, valency, orientations, and Euler characteristic -/

section ValencyAndEuler

variable (Γ : SerreGraph.{u, v})

/-- The outgoing dart star `{e : Γ.E | Γ.src e = v}` at a vertex `v` of a Serre graph `Γ`. -/
def dartStar (v : Γ.V) : Set Γ.E := {e | Γ.src e = v}

/-- Definitional unfolding of `TauCeti.SerreGraph.dartStar`. -/
theorem dartStar_def (v : Γ.V) : Γ.dartStar v = {e | Γ.src e = v} := rfl

@[simp, grind =]
theorem mem_dartStar {v : Γ.V} {e : Γ.E} : e ∈ Γ.dartStar v ↔ Γ.src e = v := Iff.rfl

/-- `Γ.dartStar v` agrees with `PaperLib.HarmonicCover.tangentSet Γ v`. -/
theorem dartStar_eq_tangentSet (v : Γ.V) :
    Γ.dartStar v = PaperLib.HarmonicCover.tangentSet Γ v := rfl

/-- Vertex valency expressed in terms of `Γ.dartStar v`. -/
theorem valency_eq_card_dartStar (v : Γ.V) :
    PaperLib.HarmonicCover.valency Γ v = Nat.card (Γ.dartStar v) := by
  rw [PaperLib.HarmonicCover.valency_def]; rfl

private theorem exists_isOrientation_aux : ∃ O : Set Γ.E, Γ.IsOrientation O := by
  let rep : Γ.Edge → Γ.E := fun q ↦ Classical.choose (Γ.edge_surjective q)
  have hrep : ∀ q : Γ.Edge, Γ.edge (rep q) = q := fun q ↦
    Classical.choose_spec (Γ.edge_surjective q)
  refine ⟨Set.range rep, (Γ.isOrientation_iff _).mpr fun e ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨q, hq⟩ ⟨q', hq'⟩
    have heq : q = q' := by rw [← hrep q, ← hrep q', hq, hq', Γ.edge_rev]
    subst heq
    exact Γ.rev_ne e ((congrArg Γ.rev hq).symm.trans (by rw [hq', Γ.rev_rev]))
  · intro hnot
    refine ⟨Γ.edge e, ?_⟩
    rcases (Γ.edge_eq_iff (rep (Γ.edge e)) e).mp (hrep (Γ.edge e)) with h | h
    · exact h
    · exact False.elim (hnot ⟨Γ.edge e, h⟩)

variable {Γ} in
/-- Restricting `Γ.edge` to an orientation `O` yields a bijection `O ≃ Γ.Edge`. -/
noncomputable def orientationEquivEdge {O : Set Γ.E} (hO : Γ.IsOrientation O) : O ≃ Γ.Edge :=
  Equiv.ofBijective (fun e ↦ Γ.edge e.1) ⟨by
    rintro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ h
    rcases (Γ.edge_eq_iff e₁ e₂).mp h with rfl | rfl
    · rfl
    · exact False.elim ((hO.rev_notMem_of_mem Γ e₂ he₂) he₁),
    fun q ↦ by
      obtain ⟨e, rfl⟩ := Γ.edge_surjective q
      by_cases he : e ∈ O
      · exact ⟨⟨e, he⟩, rfl⟩
      · exact ⟨⟨Γ.rev e, (hO.mem_rev_iff Γ e).mpr he⟩, Γ.edge_rev e⟩⟩

variable {Γ} in
@[simp, grind =]
theorem orientationEquivEdge_apply {O : Set Γ.E} (hO : Γ.IsOrientation O) (e : O) :
    Γ.orientationEquivEdge hO e = Γ.edge e.1 := rfl

variable {Γ} in
@[simp]
theorem edge_orientationEquivEdge_symm {O : Set Γ.E} (hO : Γ.IsOrientation O) (q : Γ.Edge) :
    Γ.edge ((Γ.orientationEquivEdge hO).symm q).1 = q :=
  (Γ.orientationEquivEdge hO).apply_symm_apply q

variable {Γ} in
/-- Given an orientation `O` of `Γ`, `Bool × O` corresponds bijectively to `Γ.E` via
`(true, e) ↦ e.1` and `(false, e) ↦ Γ.rev e.1`. -/
noncomputable def boolProdOrientationEquivDart {O : Set Γ.E} (hO : Γ.IsOrientation O) :
    Bool × O ≃ Γ.E where
  toFun be := cond be.1 be.2.1 (Γ.rev be.2.1)
  invFun d := by
    classical
    exact if hd : d ∈ O then (true, ⟨d, hd⟩) else (false, ⟨Γ.rev d, (hO.mem_rev_iff Γ d).mpr hd⟩)
  left_inv := by
    rintro ⟨(_ | _), ⟨e, he⟩⟩
    · simp [hO.rev_notMem_of_mem Γ e he]
    · simp [he]
  right_inv d := by
    classical by_cases hd : d ∈ O <;> simp [hd]

variable {Γ} in
@[simp, grind =]
theorem boolProdOrientationEquivDart_true {O : Set Γ.E} (hO : Γ.IsOrientation O) (e : O) :
    Γ.boolProdOrientationEquivDart hO (true, e) = e.1 := rfl

variable {Γ} in
@[simp, grind =]
theorem boolProdOrientationEquivDart_false {O : Set Γ.E} (hO : Γ.IsOrientation O) (e : O) :
    Γ.boolProdOrientationEquivDart hO (false, e) = Γ.rev e.1 := rfl

local instance instFiniteEdgeOfFiniteE [Finite Γ.E] : Finite Γ.Edge :=
  Finite.of_surjective Γ.edge Γ.edge_surjective

variable {Γ} in
/-- Every orientation of a Serre graph has the same `Nat.card` as its undirected edge type. -/
theorem card_orientation_eq_card_edge {O : Set Γ.E} (hO : Γ.IsOrientation O) :
    Nat.card O = Nat.card Γ.Edge :=
  Nat.card_congr (Γ.orientationEquivEdge hO)

variable {Γ} in
/-- Twice the `Nat.card` of any orientation equals `Nat.card Γ.E`. -/
theorem two_mul_card_orientation {O : Set Γ.E} (hO : Γ.IsOrientation O) :
    2 * Nat.card O = Nat.card Γ.E := by
  rw [← Nat.card_congr (Γ.boolProdOrientationEquivDart hO), Nat.card_prod,
    Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]

/-- Twice `Nat.card Γ.Edge` equals `Nat.card Γ.E`. -/
theorem two_mul_card_edge : 2 * Nat.card Γ.Edge = Nat.card Γ.E := by
  obtain ⟨O, hO⟩ := Γ.exists_isOrientation_aux
  rw [← Γ.card_orientation_eq_card_edge hO, Γ.two_mul_card_orientation hO]

/-- The combinatorial Euler characteristic `|V_Γ| - |E_Γ| ∈ ℤ` of a Serre graph `Γ`. -/
noncomputable def eulerChar : ℤ := (Nat.card Γ.V : ℤ) - (Nat.card Γ.Edge : ℤ)

/-- Definitional unfolding of `TauCeti.SerreGraph.eulerChar`. -/
theorem eulerChar_def : Γ.eulerChar = (Nat.card Γ.V : ℤ) - (Nat.card Γ.Edge : ℤ) := rfl

variable {Γ} in
/-- A Serre-graph isomorphism maps any orientation of `Γ` to an orientation of `Δ`. -/
theorem IsOrientation.image_iso {Δ : SerreGraph.{w, x}} {O : Set Γ.E} (hO : Γ.IsOrientation O)
    (φ : Γ.Iso Δ) : Δ.IsOrientation (φ.equivE '' O) := by
  rw [Δ.isOrientation_iff]
  intro d
  obtain ⟨e, rfl⟩ := φ.equivE.surjective d
  rw [← φ.map_rev, φ.equivE.injective.mem_set_image, φ.equivE.injective.mem_set_image]
  exact (Γ.isOrientation_iff O).mp hO e

variable {Γ} in
/-- Isomorphic Serre graphs have identical Euler characteristics. -/
theorem Iso.eulerChar_eq {Δ : SerreGraph.{w, x}} (φ : Γ.Iso Δ) :
    Γ.eulerChar = Δ.eulerChar := by
  obtain ⟨O, hO⟩ := Γ.exists_isOrientation_aux
  rw [eulerChar_def, eulerChar_def, Nat.card_congr φ.equivV,
    ← Γ.card_orientation_eq_card_edge hO, ← Δ.card_orientation_eq_card_edge (hO.image_iso φ),
    Nat.card_congr (Equiv.Set.image φ.equivE O φ.equivE.injective)]

private theorem supportGraph_connected_of_isOrientation {O : Set Γ.E}
    (hO : Γ.IsOrientation O) (hconn : Γ.Connected) :
    (Γ.supportGraph O).Connected := by
  obtain ⟨⟨v₀⟩, hpre⟩ := (Γ.connected_iff).mp hconn
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨v₀, fun b ↦ ?_⟩
  obtain ⟨p⟩ := (Γ.preconnected_iff).mp hpre v₀ b
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons x y _ e ih =>
    by_cases hxy : x = y
    · subst hxy; exact ih
    · refine ih.trans (SimpleGraph.Adj.reachable ((Γ.supportGraph_adj O x y).mpr ⟨hxy, ?_⟩))
      by_cases heO : e.1 ∈ O
      · exact Or.inl ⟨e.1, heO, e.2.1, e.2.2⟩
      · exact Or.inr ⟨Γ.rev e.1, (hO.mem_rev_iff Γ e.1).mpr heO,
          (Γ.src_rev e.1).trans e.2.2, (Γ.tgt_rev e.1).trans e.2.1⟩

variable {Γ} in
/-- Homological Betti formula for the Euler characteristic of a finite connected Serre graph:
for any orientation `O`, `Γ.eulerChar = 1 - Module.finrank ℚ (Γ.incidenceBoundary O ℚ).ker`. -/
theorem eulerChar_eq_one_sub_finrank_ker_incidenceBoundary [Finite Γ.V] [Finite Γ.E]
    {O : Set Γ.E} (hO : Γ.IsOrientation O) (hconn : Γ.Connected) :
    Γ.eulerChar = 1 - (Module.finrank ℚ (Γ.incidenceBoundary O ℚ).ker : ℤ) := by
  have hcomp : Nat.card (Γ.supportGraph O).ConnectedComponent = 1 :=
    SimpleGraph.card_connectedComponent_eq_one_iff.mpr
      (Γ.supportGraph_connected_of_isOrientation hO hconn)
  have hrank := Γ.finrank_ker_incidenceBoundary_add_card (O := O) (R := ℚ)
  rw [hcomp, Γ.card_orientation_eq_card_edge hO] at hrank
  rw [eulerChar_def]
  omega

end ValencyAndEuler

/-! ### Part B: Unramified covers, unique lifting, degree, and Riemann--Hurwitz -/

section Cover

variable {Y : SerreGraph.{u, v}} {X : SerreGraph.{w, x}} {Z : SerreGraph.{y, z}}

/-- A morphism `f : Y.Hom X` of Serre graphs is an (unramified) cover if `f.mapV` is surjective
and `f.mapE` restricts to a bijection from `Y.dartStar w` onto `X.dartStar (f.mapV w)` for every
vertex `w : Y.V`. -/
def Hom.IsCover (f : Y.Hom X) : Prop :=
  Function.Surjective f.mapV ∧ ∀ w : Y.V, Set.BijOn f.mapE (Y.dartStar w) (X.dartStar (f.mapV w))

/-- Definitional unfolding of `TauCeti.SerreGraph.Hom.IsCover`. -/
theorem Hom.isCover_def (f : Y.Hom X) :
    f.IsCover = (Function.Surjective f.mapV ∧
      ∀ w : Y.V, Set.BijOn f.mapE (Y.dartStar w) (X.dartStar (f.mapV w))) := rfl

@[simp, grind =]
theorem Hom.isCover_iff (f : Y.Hom X) :
    f.IsCover ↔ Function.Surjective f.mapV ∧
      ∀ w : Y.V, Set.BijOn f.mapE (Y.dartStar w) (X.dartStar (f.mapV w)) := Iff.rfl

/-- Every cover is surjective on vertices. -/
theorem Hom.IsCover.mapV_surjective {f : Y.Hom X} (hf : f.IsCover) :
    Function.Surjective f.mapV := hf.1

/-- Every cover maps each outgoing dart star bijectively onto that of its image vertex. -/
theorem Hom.IsCover.bijOn_outDarts {f : Y.Hom X} (hf : f.IsCover) (w : Y.V) :
    Set.BijOn f.mapE (Y.dartStar w) (X.dartStar (f.mapV w)) := hf.2 w

/-- Every cover is surjective on darts. -/
theorem Hom.IsCover.mapE_surjective {f : Y.Hom X} (hf : f.IsCover) :
    Function.Surjective f.mapE := by
  intro e
  obtain ⟨w, hw⟩ := hf.mapV_surjective (X.src e)
  obtain ⟨d, _, hd⟩ := (hf.bijOn_outDarts w).surjOn (hw.symm : e ∈ X.dartStar (f.mapV w))
  exact ⟨d, hd⟩

/-- Bundled equivalence `Y.dartStar w ≃ X.dartStar (f.mapV w)` on outgoing dart stars. -/
noncomputable def Hom.IsCover.outDartsEquiv {f : Y.Hom X} (hf : f.IsCover) (w : Y.V) :
    Y.dartStar w ≃ X.dartStar (f.mapV w) := (hf.bijOn_outDarts w).equiv

@[simp, grind =]
theorem Hom.IsCover.outDartsEquiv_apply_coe {f : Y.Hom X} (hf : f.IsCover) (w : Y.V)
    (d : Y.dartStar w) : (hf.outDartsEquiv w d : X.E) = f.mapE d.1 := rfl

@[simp]
theorem Hom.IsCover.mapE_outDartsEquiv_symm {f : Y.Hom X} (hf : f.IsCover) (w : Y.V)
    (e : X.dartStar (f.mapV w)) :
    f.mapE ((hf.outDartsEquiv w).symm e).1 = e.1 :=
  congrArg Subtype.val ((hf.outDartsEquiv w).apply_symm_apply e)

@[simp]
theorem Hom.IsCover.outDartsEquiv_symm_apply {f : Y.Hom X} (hf : f.IsCover) (w : Y.V)
    (d : Y.dartStar w) :
    (hf.outDartsEquiv w).symm ⟨f.mapE d.1, (f.map_src d.1).trans (congrArg f.mapV d.2)⟩ = d :=
  (hf.outDartsEquiv w).symm_apply_apply d

/-- The identity morphism on any Serre graph is a cover. -/
theorem Hom.isCover_id (X : SerreGraph.{w, x}) : (Hom.id X).IsCover :=
  ⟨by rw [Hom.id_mapV]; exact Function.surjective_id,
    fun w ↦ by simpa [Hom.id_mapE, Hom.id_mapV] using Set.bijOn_id (X.dartStar w)⟩

/-- Covers are closed under composition of Serre-graph morphisms. -/
theorem Hom.IsCover.comp {g : X.Hom Z} {f : Y.Hom X} (hg : g.IsCover) (hf : f.IsCover) :
    (Hom.comp g f).IsCover :=
  ⟨by rw [Hom.comp_mapV]; exact hg.mapV_surjective.comp hf.mapV_surjective,
    fun w ↦ by
      rw [Hom.comp_mapE, Hom.comp_mapV, Function.comp_apply]
      exact (hg.bijOn_outDarts (f.mapV w)).comp (hf.bijOn_outDarts w)⟩

/-- The morphism underlying any Serre-graph isomorphism is a cover. -/
theorem Iso.isCover_toHom (φ : Y.Iso X) : φ.toHom.IsCover :=
  ⟨φ.equivV.surjective, fun w ↦
    ⟨fun _ hd ↦ (φ.map_src _).trans (congrArg φ.equivV hd), φ.equivE.injective.injOn,
      fun e he ↦ ⟨φ.equivE.symm e, by
        rw [mem_dartStar, ← φ.equivV.apply_eq_iff_eq, ← φ.map_src, Equiv.apply_symm_apply]
        exact he, φ.equivE.apply_symm_apply e⟩⟩⟩

/-- Every cover carries preconnectedness of the covering graph to the base graph. -/
theorem Hom.IsCover.preconnected_of_preconnected {f : Y.Hom X} (hf : f.IsCover)
    (hY : Y.Preconnected) : X.Preconnected :=
  f.preconnected_of_surjective hf.mapV_surjective hY

/-- Every cover carries connectedness of the covering graph to the base graph. -/
theorem Hom.IsCover.connected_of_connected {f : Y.Hom X} (hf : f.IsCover)
    (hY : Y.Connected) : X.Connected :=
  f.connected_of_surjective hf.mapV_surjective hY

/-- Covers preserve vertex valencies:
`PaperLib.HarmonicCover.valency Y w = PaperLib.HarmonicCover.valency X (f.mapV w)`. -/
theorem Hom.IsCover.valency_eq {f : Y.Hom X} (hf : f.IsCover) (w : Y.V) :
    PaperLib.HarmonicCover.valency Y w = PaperLib.HarmonicCover.valency X (f.mapV w) := by
  rw [valency_eq_card_dartStar, valency_eq_card_dartStar]
  exact Nat.card_congr (hf.outDartsEquiv w)

/-- Trivial `I`-sheeted covering Serre graph `I × X` consisting of `I`-indexed disjoint copies of
`X`, with vertex set `I × X.V`, dart set `I × X.E`, and sheet-preserving `src` and `rev`. -/
@[instance_reducible]
def trivialCover (X : SerreGraph.{w, x}) (I : Type u) : SerreGraph.{max u w, max u x} where
  V := I × X.V
  E := I × X.E
  src ie := (ie.1, X.src ie.2)
  rev ie := (ie.1, X.rev ie.2)
  rev_rev ie := Prod.ext rfl (X.rev_rev ie.2)
  rev_ne ie h := X.rev_ne ie.2 (congrArg Prod.snd h)

/-- Canonical covering projection `I × X → X` forgetting the sheet index `I`. -/
def trivialCoverProj (X : SerreGraph.{w, x}) (I : Type u) : (X.trivialCover I).Hom X where
  mapV iv := iv.2
  mapE ie := ie.2
  map_src _ := rfl
  map_rev _ := rfl

@[simp, grind =]
theorem trivialCoverProj_mapV (X : SerreGraph.{w, x}) (I : Type u) (iv : I × X.V) :
    (X.trivialCoverProj I).mapV iv = iv.2 := rfl

@[simp, grind =]
theorem trivialCoverProj_mapE (X : SerreGraph.{w, x}) (I : Type u) (ie : I × X.E) :
    (X.trivialCoverProj I).mapE ie = ie.2 := rfl

/-- When `I` is nonempty, `X.trivialCoverProj I : I × X → X` is an unramified cover. -/
theorem isCover_trivialCoverProj (X : SerreGraph.{w, x}) (I : Type u) [Nonempty I] :
    (X.trivialCoverProj I).IsCover :=
  ⟨fun v ↦ ⟨(Classical.arbitrary I, v), rfl⟩, fun ⟨i, _⟩ ↦
    ⟨fun ⟨_, _⟩ h ↦ congrArg Prod.snd h,
      fun ⟨_, _⟩ hi₁ ⟨_, _⟩ hi₂ he ↦
        Prod.ext ((congrArg Prod.fst hi₁).trans (congrArg Prod.fst hi₂).symm) he,
      fun e he ↦ ⟨(i, e), Prod.ext rfl he, rfl⟩⟩⟩

/-- When `I` has at least two sheets and `X.V` is nonempty, `X.trivialCover I` is disconnected. -/
theorem not_connected_trivialCover (X : SerreGraph.{w, x}) (I : Type u)
    [Nontrivial I] [Nonempty X.V] : ¬ (X.trivialCover I).Connected := by
  intro hconn
  obtain ⟨_, hpre⟩ := (X.trivialCover I).connected_iff.mp hconn
  obtain ⟨i₁, i₂, hne⟩ := exists_pair_ne I
  let v₀ : X.V := Classical.arbitrary X.V
  obtain ⟨p⟩ := (X.trivialCover I).preconnected_iff.mp hpre (i₁, v₀) (i₂, v₀)
  have hsheet : ∀ {a b : (X.trivialCover I).V}, (X.trivialCover I).Path a b → a.1 = b.1 := by
    intro a b q
    induction q with
    | nil => rfl
    | @cons x y _ e ih =>
      have h₁ : x.1 = e.1.1 := (congrArg Prod.fst e.2.1).symm
      have h₂ : e.1.1 = y.1 := congrArg Prod.fst e.2.2
      exact ih.trans (h₁.trans h₂)
  exact hne (hsheet p)

/-- **Sharpness of base connectedness**: `Bool` disjoint copies of `rose Unit` form a cover over
the connected graph `rose Unit` whose total graph is disconnected, showing that `Hom.IsCover`
does not transport connectedness from the base graph to the covering graph. -/
theorem not_connected_trivialCover_rose_bool :
    ((rose Unit).trivialCoverProj Bool).IsCover ∧ (rose Unit).Connected ∧
      ¬ ((rose Unit).trivialCover Bool).Connected :=
  ⟨(rose Unit).isCover_trivialCoverProj Bool, rose_connected Unit,
    have : Nonempty (rose Unit).V := ⟨PUnit.unit⟩
    (rose Unit).not_connected_trivialCover Bool⟩

/-- Unique dart lifting for covers: given `w : Y.V` and `e : X.E` with `X.src e = f.mapV w`,
there exists a unique dart `d : Y.E` starting at `w` with `f.mapE d = e`. -/
theorem Hom.IsCover.existsUnique_liftDart {f : Y.Hom X} (hf : f.IsCover) (w : Y.V)
    {e : X.E} (he : X.src e = f.mapV w) :
    ∃! d : Y.E, Y.src d = w ∧ f.mapE d = e := by
  let d₀ := (hf.outDartsEquiv w).symm ⟨e, he⟩
  refine ⟨d₀.1, ⟨d₀.2, hf.mapE_outDartsEquiv_symm w ⟨e, he⟩⟩, fun d ⟨hd_src, hd_map⟩ ↦ ?_⟩
  have hsub : (⟨d, hd_src⟩ : Y.dartStar w) = d₀ := by
    apply (hf.outDartsEquiv w).injective
    apply Subtype.ext
    change f.mapE d = f.mapE d₀.1
    rw [hd_map, hf.mapE_outDartsEquiv_symm w ⟨e, he⟩]
  exact congrArg Subtype.val hsub

/-- The unique dart in `Y` starting at `w` and projecting via `f` to `e`. -/
noncomputable def Hom.IsCover.liftDart {f : Y.Hom X} (hf : f.IsCover) (w : Y.V)
    {e : X.E} (he : X.src e = f.mapV w) : Y.E :=
  (hf.existsUnique_liftDart w he).choose

/-- Definitional unfolding of `TauCeti.SerreGraph.Hom.IsCover.liftDart`. -/
theorem Hom.IsCover.liftDart_def {f : Y.Hom X} (hf : f.IsCover) (w : Y.V)
    {e : X.E} (he : X.src e = f.mapV w) :
    hf.liftDart w he = (hf.existsUnique_liftDart w he).choose := rfl

@[simp, grind =]
theorem Hom.IsCover.src_liftDart {f : Y.Hom X} (hf : f.IsCover) (w : Y.V)
    {e : X.E} (he : X.src e = f.mapV w) : Y.src (hf.liftDart w he) = w :=
  (hf.existsUnique_liftDart w he).choose_spec.1.1

@[simp, grind =]
theorem Hom.IsCover.mapE_liftDart {f : Y.Hom X} (hf : f.IsCover) (w : Y.V)
    {e : X.E} (he : X.src e = f.mapV w) : f.mapE (hf.liftDart w he) = e :=
  (hf.existsUnique_liftDart w he).choose_spec.1.2

@[simp, grind =]
theorem Hom.IsCover.mapV_tgt_liftDart {f : Y.Hom X} (hf : f.IsCover) (w : Y.V)
    {e : X.E} (he : X.src e = f.mapV w) : f.mapV (Y.tgt (hf.liftDart w he)) = X.tgt e := by
  rw [← f.map_tgt, hf.mapE_liftDart]

/-- Uniqueness characterization of `Hom.IsCover.liftDart`. -/
theorem Hom.IsCover.eq_liftDart {f : Y.Hom X} (hf : f.IsCover) {w : Y.V}
    {e : X.E} (he : X.src e = f.mapV w) {d : Y.E} (hsrc : Y.src d = w) (hmap : f.mapE d = e) :
    d = hf.liftDart w he :=
  (hf.existsUnique_liftDart w he).choose_spec.2 d ⟨hsrc, hmap⟩

/-- Reversal compatibility of `liftDart`. -/
theorem Hom.IsCover.liftDart_rev {f : Y.Hom X} (hf : f.IsCover) (w : Y.V)
    {e : X.E} (he : X.src e = f.mapV w) :
    hf.liftDart (Y.tgt (hf.liftDart w he))
        ((X.src_rev e).trans (hf.mapV_tgt_liftDart w he).symm) =
      Y.rev (hf.liftDart w he) := by
  symm; refine hf.eq_liftDart _ (Y.src_rev _) ?_; rw [f.map_rev, hf.mapE_liftDart]

/-- For any cover `f : Y.Hom X`, `f.toPrefunctor.star w` is bijective at every `w : Y.V`. -/
theorem Hom.IsCover.star_bijective {f : Y.Hom X} (hf : f.IsCover) (w : Y.V) :
    Function.Bijective (f.toPrefunctor.star w) := by
  have hcast_val : ∀ {a b b' : X.V} (hb : b = b') (g : @Quiver.Hom X.V X.toQuiver a b),
      (Quiver.Hom.cast rfl hb g).1 = g.1 := by intro _ _ _ hb _; subst hb; rfl
  refine ⟨?_, ?_⟩
  · rintro ⟨w₁, d₁⟩ ⟨w₂, d₂⟩ h
    have h1 : f.toPrefunctor.obj w₁ = f.toPrefunctor.obj w₂ := (Sigma.mk.inj h).1
    have hcast : Quiver.Hom.cast rfl h1 (f.toPrefunctor.map d₁) = f.toPrefunctor.map d₂ :=
      (Quiver.Hom.cast_eq_iff_heq rfl h1 _ _).mpr (Sigma.mk.inj h).2
    have heq_map : f.mapE d₁.1 = f.mapE d₂.1 := by
      have hv := congrArg Subtype.val hcast; rwa [hcast_val] at hv
    have hd : d₁.1 = d₂.1 := (hf.bijOn_outDarts w).injOn d₁.2.1 d₂.2.1 heq_map
    have hw : w₁ = w₂ := d₁.2.2.symm.trans ((congrArg Y.tgt hd).trans d₂.2.2)
    subst hw
    exact Sigma.ext rfl (heq_of_eq (Subtype.ext hd))
  · rintro ⟨v', e⟩
    have he_src : X.src e.1 = f.mapV w := e.2.1.trans (f.toPrefunctor_obj w)
    let d := hf.liftDart w he_src
    refine ⟨⟨Y.tgt d, ⟨d, hf.src_liftDart w he_src, rfl⟩⟩, ?_⟩
    rw [Prefunctor.star_apply]
    have hv' : f.toPrefunctor.obj (Y.tgt d) = v' :=
      (f.toPrefunctor_obj (Y.tgt d)).trans ((hf.mapV_tgt_liftDart w he_src).trans e.2.2)
    refine Sigma.ext hv' ((Quiver.Hom.cast_eq_iff_heq rfl hv' _ _).mp (Subtype.ext ?_))
    rw [hcast_val]; exact hf.mapE_liftDart w he_src

/-- Equivalence `Quiver.PathStar w ≃ Quiver.PathStar (f.toPrefunctor.obj w)` via path lifting. -/
noncomputable def Hom.IsCover.pathStarEquiv {f : Y.Hom X} (hf : f.IsCover) (w : Y.V) :
    Quiver.PathStar w ≃ Quiver.PathStar (f.toPrefunctor.obj w) :=
  Equiv.ofBijective (f.toPrefunctor.pathStar w)
    (f.toPrefunctor.pathStar_bijective hf.star_bijective w)

/-- Unique lifted endpoint and path in `Y` starting at `w` (`f.mapV w = a`) along a path
`p : X.Path a b`. -/
noncomputable def Hom.IsCover.liftPath {f : Y.Hom X} (hf : f.IsCover) {a b : X.V} (w : Y.V)
    (hw : f.mapV w = a) (p : X.Path a b) :
    Σ w' : Y.V, {_r : Y.Path w w' // f.mapV w' = b} :=
  let hw_obj : a = f.toPrefunctor.obj w := hw.symm.trans (f.toPrefunctor_obj w).symm
  let s := (hf.pathStarEquiv w).symm ⟨b, p.cast hw_obj rfl⟩
  have hs : f.toPrefunctor.pathStar w s = ⟨b, p.cast hw_obj rfl⟩ :=
    (hf.pathStarEquiv w).apply_symm_apply _
  ⟨s.1, ⟨s.2, (f.toPrefunctor_obj s.1).symm.trans (Sigma.mk.inj hs).1⟩⟩

private theorem path_cast_trans {U : Type*} [Quiver U] {a b a₁ b₁ a₂ b₂ : U}
    (ha₁ : a = a₁) (hb₁ : b = b₁) (ha₂ : a₁ = a₂) (hb₂ : b₁ = b₂) (p : Quiver.Path a b) :
    (p.cast ha₁ hb₁).cast ha₂ hb₂ = p.cast (ha₁.trans ha₂) (hb₁.trans hb₂) := by
  subst ha₁ hb₁ ha₂ hb₂; rfl

/-- The lifted path `hf.liftPath w hw p` projects via `f` back to `p`. -/
@[simp, grind =]
theorem Hom.IsCover.mapPath_liftPath {f : Y.Hom X} (hf : f.IsCover) {a b : X.V} (w : Y.V)
    (hw : f.mapV w = a) (p : X.Path a b) :
    (f.toPrefunctor.mapPath (hf.liftPath w hw p).2.1).cast
      ((f.toPrefunctor_obj w).trans hw)
      ((f.toPrefunctor_obj _).trans (hf.liftPath w hw p).2.2) = p := by
  let hw_obj : a = f.toPrefunctor.obj w := hw.symm.trans (f.toPrefunctor_obj w).symm
  let s := (hf.pathStarEquiv w).symm ⟨b, p.cast hw_obj rfl⟩
  have hs : f.toPrefunctor.pathStar w s = ⟨b, p.cast hw_obj rfl⟩ :=
    (hf.pathStarEquiv w).apply_symm_apply _
  have h1 : f.toPrefunctor.obj s.1 = b := (Sigma.mk.inj hs).1
  have hcast_eq : (f.toPrefunctor.mapPath s.2).cast rfl h1 = p.cast hw_obj rfl :=
    (Quiver.Path.cast_eq_iff_heq rfl h1 _ _).mpr (Sigma.mk.inj hs).2
  have hgoal : (f.toPrefunctor.mapPath s.2).cast ((f.toPrefunctor_obj w).trans hw) h1 = p := by
    rw [← path_cast_trans rfl h1 ((f.toPrefunctor_obj w).trans hw) rfl, hcast_eq, path_cast_trans]
    exact Quiver.Path.cast_rfl_rfl p
  exact hgoal

/-- Unique path lifting for general covers: any path `q : Y.Path w w'` projecting to `p` has
the same terminal vertex and path as `hf.liftPath w hw p`. -/
theorem Hom.IsCover.eq_liftPath_of_mapPath {f : Y.Hom X} (hf : f.IsCover) {a b : X.V}
    {w w' : Y.V} (hw : f.mapV w = a) (hw' : f.mapV w' = b) (p : X.Path a b) (q : Y.Path w w')
    (hmap : (f.toPrefunctor.mapPath q).cast
      ((f.toPrefunctor_obj w).trans hw) ((f.toPrefunctor_obj w').trans hw') = p) :
    (⟨w', q⟩ : Σ u : Y.V, Y.Path w u) =
      ⟨(hf.liftPath w hw p).1, (hf.liftPath w hw p).2.1⟩ := by
  apply (hf.pathStarEquiv w).injective
  let hw_obj : a = f.toPrefunctor.obj w := hw.symm.trans (f.toPrefunctor_obj w).symm
  let s := (hf.pathStarEquiv w).symm ⟨b, p.cast hw_obj rfl⟩
  change f.toPrefunctor.pathStar w ⟨w', q⟩ = (hf.pathStarEquiv w) s
  rw [(hf.pathStarEquiv w).apply_symm_apply]
  have hw'_obj : f.toPrefunctor.obj w' = b := (f.toPrefunctor_obj w').trans hw'
  refine Sigma.ext hw'_obj ((Quiver.Path.cast_eq_iff_heq rfl hw'_obj _ _).mp ?_)
  rw [← hmap, path_cast_trans]
  exact (path_cast_trans rfl hw'_obj rfl rfl (f.toPrefunctor.mapPath q)).symm

/-- Existence and uniqueness formulation of path lifting for covers. -/
theorem Hom.IsCover.existsUnique_liftPath {f : Y.Hom X} (hf : f.IsCover) {a b : X.V}
    (w : Y.V) (hw : f.mapV w = a) (p : X.Path a b) :
    ∃! wq : Σ w' : Y.V, Y.Path w w',
      ∃ hw' : f.mapV wq.1 = b,
        (f.toPrefunctor.mapPath wq.2).cast
          ((f.toPrefunctor_obj w).trans hw) ((f.toPrefunctor_obj wq.1).trans hw') = p :=
  ⟨⟨(hf.liftPath w hw p).1, (hf.liftPath w hw p).2.1⟩,
    ⟨(hf.liftPath w hw p).2.2, hf.mapPath_liftPath w hw p⟩,
    fun ⟨_, q⟩ ⟨hw', hmap⟩ ↦ hf.eq_liftPath_of_mapPath hw hw' p q hmap⟩

private theorem mapPath_reverse_hom (f : Y.Hom X) {a b : Y.V} (q : Y.Path a b) :
    f.toPrefunctor.mapPath q.reverse = (f.toPrefunctor.mapPath q).reverse := by
  induction q with
  | nil => rfl
  | cons q e ih =>
    rw [Quiver.Path.reverse, Prefunctor.mapPath_comp, Prefunctor.mapPath_toPath, ih,
      Prefunctor.mapPath_cons, Quiver.Path.reverse, Prefunctor.map_reverse]

private theorem path_reverse_cast {U : Type*} [Quiver U] [Quiver.HasReverse U]
    {a b a' b' : U} (ha : a = a') (hb : b = b') (p : Quiver.Path a b) :
    (p.cast ha hb).reverse = p.reverse.cast hb ha := by subst ha hb; rfl

private theorem mapPath_cast_eq {U W : Type*} [Quiver U] [Quiver W] (F : U ⥤q W)
    {a b a' b' : U} (ha : a = a') (hb : b = b') (p : Quiver.Path a b) :
    F.mapPath (p.cast ha hb) = (F.mapPath p).cast (congrArg F.obj ha) (congrArg F.obj hb) := by
  subst ha hb; rfl

/-- **Unique automorphism lifting for connected covers** (Sunada): if `Y` is connected,
`f : Y → X` is a cover, and `σ₁, σ₂ : Y.Aut` satisfy `f ∘ σ₁ = f ∘ σ₂` and agree on at least one
vertex `w₀`, then `σ₁ = σ₂`. -/
theorem Hom.IsCover.aut_eq_of_comp_eq_of_smul_eq {f : Y.Hom X} (hf : f.IsCover)
    (hY : Y.Connected) {σ₁ σ₂ : Y.Aut} (hcomp : Hom.comp f σ₁.toHom = Hom.comp f σ₂.toHom)
    {w₀ : Y.V} (hw₀ : σ₁ • w₀ = σ₂ • w₀) : σ₁ = σ₂ := by
  have hmapV (σ : Y.Aut) (u : Y.V) : σ.toHom.mapV u = σ • u := (Aut.smul_vertex_def σ u).symm
  have hmapE (σ : Y.Aut) (e : Y.E) : σ.toHom.mapE e = σ • e := (Aut.smul_dart_def σ e).symm
  have hV_eq : ∀ v : Y.V, f.mapV (σ₁ • v) = f.mapV (σ₂ • v) := fun v ↦ by
    simpa only [Hom.comp_mapV, Function.comp_apply, hmapV] using
      congrFun (congrArg Hom.mapV hcomp) v
  have hE_eq : ∀ e : Y.E, f.mapE (σ₁ • e) = f.mapE (σ₂ • e) := fun e ↦ by
    simpa only [Hom.comp_mapE, Function.comp_apply, hmapE] using
      congrFun (congrArg Hom.mapE hcomp) e
  have hfixV : ∀ w : Y.V, σ₁ • w = σ₂ • w := by
    intro w
    obtain ⟨q⟩ := (Y.preconnected_iff).mp (Y.connected_iff.mp hY).2 w₀ w
    let q₂ : Y.Path (σ₂ • w₀) (σ₂ • w) := (σ₂.toHom.toPrefunctor.mapPath q).cast
      (by rw [Hom.toPrefunctor_obj, hmapV])
      (by rw [Hom.toPrefunctor_obj, hmapV])
    let q₁ : Y.Path (σ₂ • w₀) (σ₁ • w) := (σ₁.toHom.toPrefunctor.mapPath q).cast
      (by rw [Hom.toPrefunctor_obj, hmapV, hw₀])
      (by rw [Hom.toPrefunctor_obj, hmapV])
    let p : X.Path (f.mapV (σ₂ • w₀)) (f.mapV (σ₂ • w)) :=
      (f.toPrefunctor.mapPath q₂).cast (f.toPrefunctor_obj _) (f.toPrefunctor_obj _)
    have hcomp_mapPath : ∀ (σ : Y.Aut) (ha : σ.toHom.toPrefunctor.obj w₀ = σ₂ • w₀)
        (hb : σ.toHom.toPrefunctor.obj w = σ • w) (hc : f.mapV (σ • w) = f.mapV (σ₂ • w)),
        (f.toPrefunctor.mapPath ((σ.toHom.toPrefunctor.mapPath q).cast ha hb)).cast
          ((f.toPrefunctor_obj _).trans rfl) ((f.toPrefunctor_obj _).trans hc) =
        ((Hom.comp f σ.toHom).toPrefunctor.mapPath q).cast
          ((Hom.toPrefunctor_obj (Hom.comp f σ.toHom) w₀).trans
            ((congrFun (Hom.comp_mapV Y f σ.toHom) w₀).trans
              (congrArg f.mapV ((Hom.toPrefunctor_obj σ.toHom w₀).symm.trans ha))))
          ((Hom.toPrefunctor_obj (Hom.comp f σ.toHom) w).trans
            ((congrFun (Hom.comp_mapV Y f σ.toHom) w).trans
              ((congrArg f.mapV (hmapV σ w)).trans hc))) := by
      intro σ ha hb hc
      rw [mapPath_cast_eq, path_cast_trans, ← Prefunctor.mapPath_comp_apply]
      have hpref := Hom.toPrefunctor_comp Y f σ.toHom
      have hfun : ∀ (F G : Y.V ⥤q X.V), F = G →
          ∀ (h₁ : F.obj w₀ = f.mapV (σ₂ • w₀)) (h₂ : F.obj w = f.mapV (σ₂ • w))
            (h₃ : G.obj w₀ = f.mapV (σ₂ • w₀)) (h₄ : G.obj w = f.mapV (σ₂ • w)),
          (F.mapPath q).cast h₁ h₂ = (G.mapPath q).cast h₃ h₄ := by
        intro _ _ hFG _ _ _ _; subst hFG; rfl
      exact (hfun _ _ hpref _ _ _ _).symm
    have hq₁ : (f.toPrefunctor.mapPath q₁).cast
        ((f.toPrefunctor_obj _).trans rfl) ((f.toPrefunctor_obj _).trans (hV_eq w)) = p := by
      dsimp only [p, q₁, q₂]
      have h₁ := hcomp_mapPath σ₁
        (by rw [Hom.toPrefunctor_obj, hmapV, hw₀])
        (by rw [Hom.toPrefunctor_obj, hmapV]) (hV_eq w)
      have h₂ := hcomp_mapPath σ₂
        (by rw [Hom.toPrefunctor_obj, hmapV])
        (by rw [Hom.toPrefunctor_obj, hmapV]) rfl
      have hcast_eq : ∀ (g₁ g₂ : Y.Hom X), g₁ = g₂ →
          ∀ (ha₁ : g₁.toPrefunctor.obj w₀ = f.mapV (σ₂ • w₀))
            (hb₁ : g₁.toPrefunctor.obj w = f.mapV (σ₂ • w))
            (ha₂ : g₂.toPrefunctor.obj w₀ = f.mapV (σ₂ • w₀))
            (hb₂ : g₂.toPrefunctor.obj w = f.mapV (σ₂ • w)),
          (g₁.toPrefunctor.mapPath q).cast ha₁ hb₁ =
            (g₂.toPrefunctor.mapPath q).cast ha₂ hb₂ := by
        intro _ _ hg _ _ _ _; subst hg; rfl
      change _ = (f.toPrefunctor.mapPath ((σ₂.toHom.toPrefunctor.mapPath q).cast _ _)).cast
        ((f.toPrefunctor_obj _).trans rfl) ((f.toPrefunctor_obj _).trans rfl)
      rw [h₁, h₂]
      exact hcast_eq _ _ hcomp _ _ _ _
    exact congrArg Sigma.fst
      ((hf.eq_liftPath_of_mapPath rfl (hV_eq w) p q₁ hq₁).trans
        (hf.eq_liftPath_of_mapPath rfl rfl p q₂ rfl).symm)
  refine Iso.ext (fun w ↦ by simpa only [← Aut.smul_vertex_def] using hfixV w) fun d ↦ ?_
  rw [← Aut.smul_dart_def, ← Aut.smul_dart_def]
  have hsrc₁ : Y.src (σ₁ • d) = σ₂ • Y.src d := (Aut.src_smul σ₁ d).trans (hfixV (Y.src d))
  have hsrc₂ : Y.src (σ₂ • d) = σ₂ • Y.src d := Aut.src_smul σ₂ d
  have hproj : X.src (f.mapE (σ₂ • d)) = f.mapV (σ₂ • Y.src d) :=
    (f.map_src (σ₂ • d)).trans (congrArg f.mapV hsrc₂)
  exact (hf.eq_liftDart hproj hsrc₁ (hE_eq d)).trans (hf.eq_liftDart hproj hsrc₂ rfl).symm

/-- Endpoint transport between vertex fibers `f.mapV ⁻¹' {v₁}` and `f.mapV ⁻¹' {v₂}` along
`p : X.Path v₁ v₂`. -/
noncomputable def Hom.IsCover.fiberEquivOfPath {f : Y.Hom X} (hf : f.IsCover)
    {v₁ v₂ : X.V} (p : X.Path v₁ v₂) : (f.mapV ⁻¹' {v₁}) ≃ (f.mapV ⁻¹' {v₂}) where
  toFun w := ⟨(hf.liftPath w.1 w.2 p).1, (hf.liftPath w.1 w.2 p).2.2⟩
  invFun w' := ⟨(hf.liftPath w'.1 w'.2 p.reverse).1, (hf.liftPath w'.1 w'.2 p.reverse).2.2⟩
  left_inv := fun ⟨w, hw⟩ ↦ Subtype.ext <| by
    let L := hf.liftPath w hw p
    have hrev_map : (f.toPrefunctor.mapPath L.2.1.reverse).cast
        ((f.toPrefunctor_obj L.1).trans L.2.2) ((f.toPrefunctor_obj w).trans hw) = p.reverse := by
      rw [mapPath_reverse_hom, ← path_reverse_cast, hf.mapPath_liftPath w hw p]
    exact (congrArg Sigma.fst
      (hf.eq_liftPath_of_mapPath L.2.2 hw p.reverse L.2.1.reverse hrev_map)).symm
  right_inv := fun ⟨w', hw'⟩ ↦ Subtype.ext <| by
    let L := hf.liftPath w' hw' p.reverse
    have hrev_map : (f.toPrefunctor.mapPath L.2.1.reverse).cast
        ((f.toPrefunctor_obj L.1).trans L.2.2) ((f.toPrefunctor_obj w').trans hw') = p := by
      rw [mapPath_reverse_hom, ← path_reverse_cast, hf.mapPath_liftPath w' hw' p.reverse,
        Quiver.Path.reverse_reverse]
    exact (congrArg Sigma.fst
      (hf.eq_liftPath_of_mapPath L.2.2 hw' p L.2.1.reverse hrev_map)).symm

/-- Over a preconnected base `X`, any two vertex fibers of a cover `f : Y.Hom X` are in bijection
via path lifting. -/
noncomputable def Hom.IsCover.fiberEquiv {f : Y.Hom X} (hf : f.IsCover) (hX : X.Preconnected)
    (v₁ v₂ : X.V) : (f.mapV ⁻¹' {v₁}) ≃ (f.mapV ⁻¹' {v₂}) :=
  hf.fiberEquivOfPath ((X.preconnected_iff.mp hX v₁ v₂).some)

/-- The degree `[Y : X]_f` of `f : Y.Hom X`, defined via the cardinality of the fiber above a
chosen reference vertex when `X.V` is nonempty, and `0` when `X.V` is empty. -/
noncomputable def Hom.degree (f : Y.Hom X) : ℕ := by
  classical exact if h : Nonempty X.V then Nat.card (f.mapV ⁻¹' {Classical.choice h}) else 0

/-- Definitional unfolding of `TauCeti.SerreGraph.Hom.degree`. -/
theorem Hom.degree_def (f : Y.Hom X) :
    f.degree = @dite _ (Nonempty X.V) (Classical.propDecidable _)
      (fun h ↦ Nat.card (f.mapV ⁻¹' {Classical.choice h})) (fun _ ↦ 0) := rfl

/-- Over a preconnected base `X`, every vertex fiber of a cover `f` has cardinality `f.degree`. -/
theorem Hom.IsCover.natCard_fiber_eq_degree {f : Y.Hom X} (hf : f.IsCover)
    (hX : X.Preconnected) (v : X.V) : Nat.card (f.mapV ⁻¹' {v}) = f.degree := by
  have hne : Nonempty X.V := ⟨v⟩
  rw [Hom.degree_def, dite_eq_left_of_eq_true (eq_true hne)]
  exact Nat.card_congr (hf.fiberEquiv hX v (Classical.choice hne))

/-- Every cover of a connected graph by a vertex-finite graph has positive degree. -/
theorem Hom.IsCover.degree_pos [Finite Y.V] {f : Y.Hom X} (hf : f.IsCover)
    (hX : X.Connected) : 0 < f.degree := by
  obtain ⟨⟨v₀⟩, hpre⟩ := (X.connected_iff).mp hX
  rw [← hf.natCard_fiber_eq_degree hpre v₀]
  obtain ⟨w₀, hw₀⟩ := hf.mapV_surjective v₀
  have : Nonempty (f.mapV ⁻¹' {v₀}) := ⟨⟨w₀, hw₀⟩⟩
  exact Nat.card_pos

/-- Vertex count multiplicativity for covers over a connected base. -/
theorem Hom.IsCover.card_V_eq_degree_mul {f : Y.Hom X}
    (hf : f.IsCover) (hX : X.Connected) : Nat.card Y.V = f.degree * Nat.card X.V := by
  obtain ⟨⟨v₀⟩, hpre⟩ := (X.connected_iff).mp hX
  let eqv : Y.V ≃ (f.mapV ⁻¹' {v₀}) × X.V :=
    (Equiv.sigmaFiberEquiv f.mapV).symm.trans
      ((Equiv.sigmaCongrRight fun v ↦ hf.fiberEquiv hpre v v₀).trans
        ((Equiv.sigmaEquivProd X.V (f.mapV ⁻¹' {v₀})).trans (Equiv.prodComm _ _)))
  rw [Nat.card_congr eqv, Nat.card_prod, hf.natCard_fiber_eq_degree hpre v₀]

/-- Dart fiber equivalence `(f.mapE ⁻¹' {e}) ≃ (f.mapV ⁻¹' {X.src e})` via `d ↦ Y.src d`. -/
noncomputable def Hom.IsCover.dartFiberEquiv {f : Y.Hom X} (hf : f.IsCover) (e : X.E) :
    (f.mapE ⁻¹' {e}) ≃ (f.mapV ⁻¹' {X.src e}) where
  toFun d := ⟨Y.src d.1, (f.map_src d.1).symm.trans (congrArg X.src d.2)⟩
  invFun w := ⟨hf.liftDart w.1 (Eq.symm w.2), hf.mapE_liftDart w.1 (Eq.symm w.2)⟩
  left_inv := fun ⟨d, hd⟩ ↦ Subtype.ext
    (hf.eq_liftDart ((congrArg X.src hd).symm.trans (f.map_src d)) rfl hd).symm
  right_inv := fun ⟨w, hw⟩ ↦ Subtype.ext (hf.src_liftDart w hw.symm)

/-- Dart count multiplicativity for covers over a connected base. -/
theorem Hom.IsCover.card_E_eq_degree_mul {f : Y.Hom X}
    (hf : f.IsCover) (hX : X.Connected) : Nat.card Y.E = f.degree * Nat.card X.E := by
  obtain ⟨⟨v₀⟩, hpre⟩ := (X.connected_iff).mp hX
  let eqv : Y.E ≃ (f.mapV ⁻¹' {v₀}) × X.E :=
    (Equiv.sigmaFiberEquiv f.mapE).symm.trans
      ((Equiv.sigmaCongrRight fun e ↦
          (hf.dartFiberEquiv e).trans (hf.fiberEquiv hpre (X.src e) v₀)).trans
        ((Equiv.sigmaEquivProd X.E (f.mapV ⁻¹' {v₀})).trans (Equiv.prodComm _ _)))
  rw [Nat.card_congr eqv, Nat.card_prod, hf.natCard_fiber_eq_degree hpre v₀]

/-- Undirected edge count multiplicativity for covers over a connected base. -/
theorem Hom.IsCover.card_edge_eq_degree_mul {f : Y.Hom X}
    (hf : f.IsCover) (hX : X.Connected) : Nat.card Y.Edge = f.degree * Nat.card X.Edge := by
  have hE := hf.card_E_eq_degree_mul hX
  rw [← Y.two_mul_card_edge, ← X.two_mul_card_edge] at hE
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (hE.trans (by ring))

/-- Multiplicativity of cover degrees in towers over a connected intermediate graph. -/
theorem Hom.IsCover.degree_comp {g : X.Hom Z} {f : Y.Hom X} (hg : g.IsCover) (hf : f.IsCover)
    (hX : X.Connected) : (Hom.comp g f).degree = f.degree * g.degree := by
  obtain ⟨⟨z₀⟩, hZpre⟩ := (Z.connected_iff).mp (hg.connected_of_connected hX)
  obtain ⟨⟨x₀⟩, hXpre⟩ := (X.connected_iff).mp hX
  rw [← (hg.comp hf).natCard_fiber_eq_degree hZpre z₀,
    ← hf.natCard_fiber_eq_degree hXpre x₀, ← hg.natCard_fiber_eq_degree hZpre z₀]
  let eqv₁ : ((Hom.comp g f).mapV ⁻¹' {z₀}) ≃ Σ x : (g.mapV ⁻¹' {z₀}), (f.mapV ⁻¹' {x.1}) :=
    { toFun := fun y ↦ ⟨⟨f.mapV y.1, (congrFun (Hom.comp_mapV Y g f) y.1).symm.trans y.2⟩,
        ⟨y.1, rfl⟩⟩
      invFun := fun xy ↦ ⟨xy.2.1, (congrFun (Hom.comp_mapV Y g f) xy.2.1).trans
        ((congrArg g.mapV xy.2.2).trans xy.1.2)⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, hy⟩⟩ ↦ by cases hy; rfl }
  let eqv₂ : (Σ x : (g.mapV ⁻¹' {z₀}), (f.mapV ⁻¹' {x.1})) ≃
      (f.mapV ⁻¹' {x₀}) × (g.mapV ⁻¹' {z₀}) :=
    (Equiv.sigmaCongrRight fun x ↦ hf.fiberEquiv hXpre x.1 x₀).trans
      ((Equiv.sigmaEquivProd (g.mapV ⁻¹' {z₀}) (f.mapV ⁻¹' {x₀})).trans (Equiv.prodComm _ _))
  rw [Nat.card_congr (eqv₁.trans eqv₂), Nat.card_prod]

/-- **Unramified Riemann--Hurwitz formula for Serre graphs**: for any cover `f : Y.Hom X` over a
connected base `X`, `Y.eulerChar = (f.degree : ℤ) * X.eulerChar`. -/
theorem Hom.IsCover.eulerChar_eq_degree_mul {f : Y.Hom X} (hf : f.IsCover) (hX : X.Connected) :
    Y.eulerChar = (f.degree : ℤ) * X.eulerChar := by
  rw [eulerChar_def, eulerChar_def, hf.card_V_eq_degree_mul hX, hf.card_edge_eq_degree_mul hX]
  push_cast; ring

end Cover

end TauCeti.SerreGraph
