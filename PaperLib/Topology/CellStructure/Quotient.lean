module

public import PaperLib.Topology.CellStructure.Basic
public import PaperLib.Topology.Constructions.Quotient.Saturation

/-!
# Cell Structures, Generalized Cell Structures, Quotients, and Cell Maps

This module builds the theory of Debski–Tymchatyn cell structures (`Topology.IsCellStructure`),
generalized cell structures (`Topology.IsGCellStructure`), quotient spaces
`Topology.GCellQuotient`, tail-separated quotient subsets
(`Topology.CellularInverseSeq.leonelBasicSet`), the neighborhood separation property
(`Topology.CellularInverseSeq.HasNeighborhoodSep`), and Debski–Tymchatyn cell maps
(`Topology.IsDTCellMap`) on top of `Topology.CellularInverseSeq`.

## Main declarations

* `Topology.IsCellStructure`: Debski–Tymchatyn cell structure on a `CellularInverseSeq`, together
  with `IsCellStructure.ballThree_refine` and `IsCellStructure.toIsGCellStructure`.
* `Topology.IsGCellStructure`: generalized cell structure requiring `C.limitRel` to be transitive
  (hence an equivalence relation `C.limitSetoid`).
* `Topology.GCellQuotient`, `Topology.CellularInverseSeq.gcellQuotProj`: the quotient topological
  space `G^* = G_∞ / r` and its quotient projection.
* `Topology.CellularInverseSeq.tailSepThreadPred`, `Topology.CellularInverseSeq.leonelBasicSet`:
  tail-separated quotient subsets $A_{i, U} \subseteq G^\ast$, coordinate-membership invariance,
  saturation under levelwise transitivity, and a counterexample without levelwise transitivity.
* `Topology.CellularInverseSeq.HasNeighborhoodSep` and `Topology.IsDTCellMap`: neighborhood
  separation property and Debski–Tymchatyn cell maps, together with positive and negative witnesses.
-/

@[expose] public section

namespace Topology

universe u v

section CellAndGCell

/-- A Debski–Tymchatyn cell structure on a cellular inverse sequence `C`: every level graph
`C.graph n` carries the discrete topology, and for every thread `x ∈ InverseLimit C.toInverseSeq`
and every index `i`, there exist `j ≥ i` refining `B(x_j, 2r_j)` into `B(x_i, r_i)` and
making `g_i^j(B(x_j, r_j))` finite. -/
class IsCellStructure (C : CellularInverseSeq.{u}) : Prop where
  /-- Discreteness of every factor cellular graph `C.graph n`. -/
  discrete : ∀ n : ℕ, DiscreteTopology (C.graph n)
  /-- Two-step star-refinement along threads. -/
  starRefine : ∀ (x : InverseLimit C.toInverseSeq) (i : ℕ),
    ∃ j : ℕ, ∃ h : i ≤ j,
      C.bondingMap i j h '' (C.graph j).ballTwo (x j) ⊆ (C.graph i).ball (x i)
  /-- Local finiteness along threads. -/
  localFinite : ∀ (x : InverseLimit C.toInverseSeq) (i : ℕ),
    ∃ j : ℕ, ∃ h : i ≤ j,
      (C.bondingMap i j h '' (C.graph j).ball (x j)).Finite

/-- Definitional unfolding of `Topology.IsCellStructure`. -/
lemma isCellStructure_def (C : CellularInverseSeq.{u}) :
    IsCellStructure C ↔
      (∀ n : ℕ, DiscreteTopology (C.graph n)) ∧
      (∀ (x : InverseLimit C.toInverseSeq) (i : ℕ),
        ∃ j : ℕ, ∃ h : i ≤ j,
          C.bondingMap i j h '' (C.graph j).ballTwo (x j) ⊆ (C.graph i).ball (x i)) ∧
      (∀ (x : InverseLimit C.toInverseSeq) (i : ℕ),
        ∃ j : ℕ, ∃ h : i ≤ j,
          (C.bondingMap i j h '' (C.graph j).ball (x j)).Finite) :=
  ⟨fun h ↦ ⟨h.discrete, h.starRefine, h.localFinite⟩, fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩⟩

/-- Every cell structure satisfies the iterated $3r$-refinement property: for every thread `x` and
level `i`, there exists `m ≥ i` with `g_i^m(B(x_m, 3r_m)) ⊆ B(x_i, r_i)`. -/
theorem IsCellStructure.ballThree_refine {C : CellularInverseSeq.{u}} [IsCellStructure C]
    (x : InverseLimit C.toInverseSeq) (i : ℕ) :
    ∃ m : ℕ, ∃ h : i ≤ m,
      C.bondingMap i m h '' (C.graph m).ballThree (x m) ⊆ (C.graph i).ball (x i) := by
  obtain ⟨k, hik, hk⟩ := IsCellStructure.starRefine x i
  obtain ⟨m, hkm, hm⟩ := IsCellStructure.starRefine x k
  refine ⟨m, le_trans hik hkm, ?_⟩
  rintro _ ⟨a, ha, rfl⟩
  rcases (CellularGraph.mem_ballThree_iff).mp ha with ⟨b, hab, hxb⟩
  have hbm_rel : (C.graph m).rel b a := (CellularGraph.mem_ball_iff).mp hab
  have hbk_rel : (C.graph k).rel (C.bondingMap k m hkm b) (C.bondingMap k m hkm a) :=
    C.map_rel_bondingMap hkm hbm_rel
  have hbk_mem : C.bondingMap k m hkm b ∈ (C.graph k).ball (x k) :=
    hm ⟨b, hxb, rfl⟩
  have hak_mem : C.bondingMap k m hkm a ∈ (C.graph k).ballTwo (x k) :=
    (CellularGraph.mem_ballTwo_iff).mpr
      ⟨C.bondingMap k m hkm b, (CellularGraph.mem_ball_iff).mp hbk_mem, hbk_rel⟩
  rw [← C.bondingMap_comp hik hkm a]
  exact hk ⟨C.bondingMap k m hkm a, hak_mem, rfl⟩

/-- Transitivity of `C.limitRel` for any Debski–Tymchatyn cell structure `C`. -/
theorem IsCellStructure.limitRel_trans {C : CellularInverseSeq.{u}} [IsCellStructure C] :
    ∀ ⦃u v w : InverseLimit C.toInverseSeq⦄,
      C.limitRel u v → C.limitRel v w → C.limitRel u w := by
  intro u v w huv hvw i
  obtain ⟨j, hij, hj⟩ := IsCellStructure.starRefine u i
  have hw_ballTwo : w j ∈ (C.graph j).ballTwo (u j) :=
    (CellularGraph.mem_ballTwo_iff).mpr ⟨v j, huv j, hvw j⟩
  have hwi : C.bondingMap i j hij (w j) ∈ (C.graph i).ball (u i) :=
    hj ⟨w j, hw_ballTwo, rfl⟩
  rw [C.bondingMap_def, InverseLimit.bondingMap_proj w hij] at hwi
  exact (CellularGraph.mem_ball_iff).mp hwi

/-- A generalized cell structure (g-cell structure): a cellular inverse sequence `C` whose
coordinatewise limit relation `C.limitRel` is transitive (and hence an equivalence relation on
`InverseLimit C.toInverseSeq`). -/
class IsGCellStructure (C : CellularInverseSeq.{u}) : Prop where
  /-- Transitivity of the limit relation `C.limitRel`. -/
  limitRel_trans : ∀ ⦃u v w : InverseLimit C.toInverseSeq⦄,
    C.limitRel u v → C.limitRel v w → C.limitRel u w

/-- Characterization of `Topology.IsGCellStructure`. -/
@[simp, grind =]
lemma isGCellStructure_iff (C : CellularInverseSeq.{u}) :
    IsGCellStructure C ↔
      ∀ ⦃u v w : InverseLimit C.toInverseSeq⦄,
        C.limitRel u v → C.limitRel v w → C.limitRel u w :=
  ⟨fun h ↦ h.limitRel_trans, fun h ↦ ⟨h⟩⟩

/-- Every Debski–Tymchatyn cell structure is a generalized cell structure. -/
theorem IsCellStructure.toIsGCellStructure {C : CellularInverseSeq.{u}} [IsCellStructure C] :
    IsGCellStructure C :=
  ⟨IsCellStructure.limitRel_trans⟩

end CellAndGCell

section Quotients

namespace CellularInverseSeq

variable (C : CellularInverseSeq.{u})

/-- The equivalence relation `limitSetoid` on `InverseLimit C.toInverseSeq` induced by a g-cell
structure `C`. -/
def limitSetoid [IsGCellStructure C] : Setoid (InverseLimit C.toInverseSeq) where
  r := C.limitRel
  iseqv := ⟨C.limitRel_refl, @C.limitRel_symm, @IsGCellStructure.limitRel_trans C _⟩

@[simp, grind =]
lemma limitSetoid_rel [IsGCellStructure C] (x y : InverseLimit C.toInverseSeq) :
    C.limitSetoid x y ↔ C.limitRel x y :=
  Iff.rfl

end CellularInverseSeq

/-- The quotient space `G^* = G_∞ / r` associated to a g-cell structure `C`. -/
abbrev GCellQuotient (C : CellularInverseSeq.{u}) [IsGCellStructure C] : Type u :=
  Quotient (C.limitSetoid)

namespace CellularInverseSeq

variable (C : CellularInverseSeq.{u})

/-- The canonical quotient projection `π : G_∞ → G^*` for a g-cell structure `C`. -/
def gcellQuotProj [IsGCellStructure C] : InverseLimit C.toInverseSeq → GCellQuotient C :=
  Quotient.mk (C.limitSetoid)

/-- Definitional unfolding of `Topology.CellularInverseSeq.gcellQuotProj`. -/
lemma gcellQuotProj_def [IsGCellStructure C] :
    C.gcellQuotProj = Quotient.mk (C.limitSetoid) := rfl

lemma continuous_gcellQuotProj [IsGCellStructure C] :
    let _ : ∀ n, TopologicalSpace (C.toInverseSeq.obj n) := fun n ↦ (C.graph n).topology
    Continuous C.gcellQuotProj := by
  intro _
  exact continuous_quotient_mk'

lemma isQuotientMap_gcellQuotProj [IsGCellStructure C] :
    let _ : ∀ n, TopologicalSpace (C.toInverseSeq.obj n) := fun n ↦ (C.graph n).topology
    IsQuotientMap C.gcellQuotProj := by
  intro _
  exact ⟨⟨rfl⟩, Quotient.mk_surjective⟩

@[simp, grind =]
lemma gcellQuotProj_eq_iff [IsGCellStructure C] {x y : InverseLimit C.toInverseSeq} :
    C.gcellQuotProj x = C.gcellQuotProj y ↔ C.limitRel x y :=
  Quotient.eq

/-- The thread-level tail-separation predicate defining the subset $A_{x_i, U}$: $z_i \in U$ and
there exists $j > i$ separating $z_j$ from every $w_j$ with $w_i \in B(U, r_i) \setminus U$. -/
def tailSepThreadPred (i : ℕ) (U : Set (C.graph i))
    (z : InverseLimit C.toInverseSeq) : Prop :=
  z i ∈ U ∧
    ∃ j : ℕ, i < j ∧
      ∀ w : InverseLimit C.toInverseSeq,
        w i ∈ (C.graph i).ballSet U \ U → ¬ (C.graph j).rel (z j) (w j)

/-- Definitional unfolding of `Topology.CellularInverseSeq.tailSepThreadPred`. -/
lemma tailSepThreadPred_def (i : ℕ) (U : Set (C.graph i))
    (z : InverseLimit C.toInverseSeq) :
    C.tailSepThreadPred i U z =
      (z i ∈ U ∧
        ∃ j : ℕ, i < j ∧
          ∀ w : InverseLimit C.toInverseSeq,
            w i ∈ (C.graph i).ballSet U \ U → ¬ (C.graph j).rel (z j) (w j)) := rfl

/-- The subset $A_{i, U} \subseteq G^\ast$ formed by quotient classes of threads satisfying
`tailSepThreadPred`. -/
def leonelBasicSet [IsGCellStructure C] (i : ℕ) (U : Set (C.graph i)) :
    Set (GCellQuotient C) :=
  C.gcellQuotProj '' {z : InverseLimit C.toInverseSeq | C.tailSepThreadPred i U z}

/-- Definitional unfolding of `Topology.CellularInverseSeq.leonelBasicSet`. -/
lemma leonelBasicSet_def [IsGCellStructure C] (i : ℕ) (U : Set (C.graph i)) :
    C.leonelBasicSet i U =
      C.gcellQuotProj '' {z : InverseLimit C.toInverseSeq | C.tailSepThreadPred i U z} := rfl

/-- If `z` satisfies `tailSepThreadPred i U` and `z'` is `limitRel`-equivalent to `z`, then
necessarily `z' i ∈ U`. -/
theorem tailSepThreadPred_mem_of_limitRel {i : ℕ} {U : Set (C.graph i)}
    {z z' : InverseLimit C.toInverseSeq}
    (hz : C.tailSepThreadPred i U z) (hzz' : C.limitRel z z') : z' i ∈ U := by
  rcases hz with ⟨hzi, j, _, hj⟩
  by_contra hz'i
  have hz'_ball : z' i ∈ (C.graph i).ballSet U :=
    (CellularGraph.mem_ballSet_iff).mpr ⟨z i, hzi, hzz' i⟩
  exact hj z' ⟨hz'_ball, hz'i⟩ (hzz' j)

/-- If every level relation `(C.graph j).rel` for `j > i` is transitive, then
`tailSepThreadPred i U` is `C.limitSetoid`-saturated. -/
theorem tailSepThreadPred_isSaturated_of_transitive [IsGCellStructure C] {i : ℕ}
    (htrans : ∀ j : ℕ, i < j →
      ∀ ⦃x y z : C.graph j⦄, (C.graph j).rel x y → (C.graph j).rel y z → (C.graph j).rel x z)
    (U : Set (C.graph i)) :
    PaperLib.Setoid.IsSaturated C.limitSetoid
      {z : InverseLimit C.toInverseSeq | C.tailSepThreadPred i U z} := by
  intro z z' hzz' hz
  have hz'i : z' i ∈ U := C.tailSepThreadPred_mem_of_limitRel hz hzz'
  rcases hz with ⟨_, j, hij, hj⟩
  refine ⟨hz'i, j, hij, fun w hw hrel ↦ ?_⟩
  exact hj w hw (htrans j hij (hzz' j) hrel)

/-- When `tailSepThreadPred i U` is saturated under `limitSetoid`, membership of `[z]` in
`leonelBasicSet i U` reduces directly to `tailSepThreadPred i U z`. -/
lemma mem_leonelBasicSet_iff_of_transitive [IsGCellStructure C] {i : ℕ}
    (htrans : ∀ j : ℕ, i < j →
      ∀ ⦃x y z : C.graph j⦄, (C.graph j).rel x y → (C.graph j).rel y z → (C.graph j).rel x z)
    (U : Set (C.graph i)) (z : InverseLimit C.toInverseSeq) :
    C.gcellQuotProj z ∈ C.leonelBasicSet i U ↔ C.tailSepThreadPred i U z := by
  have hsat := C.tailSepThreadPred_isSaturated_of_transitive htrans U
  refine ⟨?_, fun hz ↦ ⟨z, hz, rfl⟩⟩
  rintro ⟨w, hw, hweq⟩
  exact hsat ((C.gcellQuotProj_eq_iff).mp hweq) hw

/-- Neighborhood separation property: for every level `n`, `x ∈ G_n`, and open neighborhood `U` of
`B(x, r_n)`, there exists an open neighborhood `O` of `x` such that `B(O, r_n) ⊆ U`. -/
def HasNeighborhoodSep : Prop :=
  ∀ (n : ℕ) (x : C.graph n) (U : Set (C.graph n)),
    IsOpen U → (C.graph n).ball x ⊆ U →
      ∃ O : Set (C.graph n), IsOpen O ∧ x ∈ O ∧ (C.graph n).ballSet O ⊆ U

/-- Definitional unfolding of `Topology.CellularInverseSeq.HasNeighborhoodSep`. -/
lemma hasNeighborhoodSep_def :
    C.HasNeighborhoodSep =
      (∀ (n : ℕ) (x : C.graph n) (U : Set (C.graph n)),
        IsOpen U → (C.graph n).ball x ⊆ U →
          ∃ O : Set (C.graph n), IsOpen O ∧ x ∈ O ∧ (C.graph n).ballSet O ⊆ U) := rfl

/-- Characterization of `Topology.CellularInverseSeq.HasNeighborhoodSep`. -/
lemma hasNeighborhoodSep_iff :
    C.HasNeighborhoodSep ↔
      ∀ (n : ℕ) (x : C.graph n) (U : Set (C.graph n)),
        IsOpen U → (C.graph n).ball x ⊆ U →
          ∃ O : Set (C.graph n), IsOpen O ∧ x ∈ O ∧ (C.graph n).ballSet O ⊆ U :=
  Iff.rfl

/-- Every cellular inverse sequence with discrete level topologies satisfies
`HasNeighborhoodSep`. -/
lemma HasNeighborhoodSep.of_discrete (hdisc : ∀ n : ℕ, DiscreteTopology (C.graph n)) :
    C.HasNeighborhoodSep := by
  intro n x U _ hxU
  have _ : DiscreteTopology (C.graph n) := hdisc n
  refine ⟨{x}, isOpen_discrete {x}, Set.mem_singleton x, fun v hv ↦ ?_⟩
  rcases (CellularGraph.mem_ballSet_iff).mp hv with ⟨a, ha, hav⟩
  rw [Set.mem_singleton_iff.mp ha] at hav
  exact hxU hav

end CellularInverseSeq

end Quotients

section DTCellMap

/-- A Debski–Tymchatyn cell map between cellular inverse sequences `G` and `H`: a map on the
disjoint sums `Σ n, G.graph n → Σ k, H.graph k` sending close cells to close cells and Cauchy cell
sequences to Cauchy cell sequences. -/
def IsDTCellMap (G : CellularInverseSeq.{u}) (H : CellularInverseSeq.{v})
    (f : (Σ n, G.graph n) → (Σ k, H.graph k)) : Prop :=
  (∀ ⦃m n : ℕ⦄ ⦃a : G.graph m⦄ ⦃b : G.graph n⦄,
    G.CloseCells a b → H.CloseCells (f ⟨m, a⟩).2 (f ⟨n, b⟩).2) ∧
  (∀ u : ℕ → Σ n, G.graph n, G.IsCauchyCellSeq u → H.IsCauchyCellSeq (f ∘ u))

/-- Definitional unfolding of `Topology.IsDTCellMap`. -/
lemma isDTCellMap_def (G : CellularInverseSeq.{u}) (H : CellularInverseSeq.{v})
    (f : (Σ n, G.graph n) → (Σ k, H.graph k)) :
    IsDTCellMap G H f =
      ((∀ ⦃m n : ℕ⦄ ⦃a : G.graph m⦄ ⦃b : G.graph n⦄,
        G.CloseCells a b → H.CloseCells (f ⟨m, a⟩).2 (f ⟨n, b⟩).2) ∧
       (∀ u : ℕ → Σ n, G.graph n, G.IsCauchyCellSeq u → H.IsCauchyCellSeq (f ∘ u))) := rfl

/-- Characterization of `Topology.IsDTCellMap`. -/
@[simp, grind =]
lemma isDTCellMap_iff (G : CellularInverseSeq.{u}) (H : CellularInverseSeq.{v})
    (f : (Σ n, G.graph n) → (Σ k, H.graph k)) :
    IsDTCellMap G H f ↔
      (∀ ⦃m n : ℕ⦄ ⦃a : G.graph m⦄ ⦃b : G.graph n⦄,
        G.CloseCells a b → H.CloseCells (f ⟨m, a⟩).2 (f ⟨n, b⟩).2) ∧
      (∀ u : ℕ → Σ n, G.graph n, G.IsCauchyCellSeq u → H.IsCauchyCellSeq (f ∘ u)) :=
  Iff.rfl

/-- The identity map on `Σ n, G.graph n` is a Debski–Tymchatyn cell map. -/
lemma isDTCellMap_id (G : CellularInverseSeq.{u}) : IsDTCellMap G G id :=
  ⟨fun _ _ _ _ h ↦ h, fun _ hu ↦ hu⟩

end DTCellMap

section Witnesses

/-- A discrete diagonal cellular inverse sequence on `Bool` is a cell structure (and hence a
g-cell structure). -/
theorem isCellStructure_const_ofEq_bool :
    IsCellStructure (CellularInverseSeq.const (CellularGraph.ofEq Bool)) := by
  refine ⟨fun _ ↦ inferInstanceAs (DiscreteTopology Bool),
    fun x i ↦ ⟨i, le_rfl, ?_⟩, fun x i ↦ ⟨i, le_rfl, ?_⟩⟩
  · rintro _ ⟨a, ha, rfl⟩
    rcases (CellularGraph.mem_ballTwo_iff).mp ha with ⟨b, hxb, hba⟩
    change x i = b at hxb
    change b = a at hba
    subst hxb hba
    rw [CellularInverseSeq.bondingMap_self]
    exact (CellularGraph.mem_ball_iff).mpr rfl
  · exact Set.Finite.subset (Set.finite_singleton (x i)) fun _ ⟨a, ha, heq⟩ ↦ by
      change x i = a at ha
      subst ha
      rw [CellularInverseSeq.bondingMap_self] at heq
      exact heq ▸ rfl

/-- The constant complete cellular inverse sequence on `Bool` equipped with the indiscrete topology
`⊤` is a g-cell structure that fails `IsCellStructure` (since `Bool` is not discrete). -/
theorem exists_isGCellStructure_not_isCellStructure :
    ∃ C : CellularInverseSeq.{0}, IsGCellStructure C ∧ ¬ IsCellStructure C := by
  let G : CellularGraph.{0} :=
    @CellularGraph.complete Bool ⊤ inferInstance
  let C := CellularInverseSeq.const G
  refine ⟨C, ⟨fun _ _ _ _ _ _ ↦ trivial⟩, fun hcell ↦ ?_⟩
  have hdisc := hcell.discrete 0
  have hopen : @IsOpen Bool ⊤ ({true} : Set Bool) := @isOpen_discrete Bool ⊤ hdisc {true}
  rcases (TopologicalSpace.isOpen_top_iff ({true} : Set Bool)).mp hopen with hemp | huniv
  · exact Set.singleton_ne_empty true hemp
  · have hf : false ∈ ({true} : Set Bool) := huniv.symm ▸ Set.mem_univ false
    exact Bool.noConfusion (Set.mem_singleton_iff.mp hf)

/-- Without transitivity of `limitRel`, a cellular inverse sequence fails to be a g-cell structure:
the constant path graph on `Fin 3` (`0 ~ 1 ~ 2` with `0 ≁ 2`) is a `CellularInverseSeq` that is not
an `IsGCellStructure`. -/
theorem exists_cellularInverseSeq_not_isGCellStructure :
    ∃ C : CellularInverseSeq.{0}, ¬ IsGCellStructure C := by
  let G : CellularGraph.{0} :=
    { carrier := Fin 3
      topology := ⊥
      nonempty := ⟨0⟩
      rel := fun x y ↦ x = y ∨ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) ∨
        (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1)
      refl := fun x ↦ Or.inl rfl
      symm := by
        rintro x y (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
          simp }
  let C := CellularInverseSeq.const G
  refine ⟨C, fun hg ↦ ?_⟩
  let t : Fin 3 → InverseLimit C.toInverseSeq := fun a ↦ ⟨fun _ ↦ a, fun _ ↦ rfl⟩
  have h01 : C.limitRel (t 0) (t 1) := fun _ ↦ Or.inr (Or.inl ⟨rfl, rfl⟩)
  have h12 : C.limitRel (t 1) (t 2) := fun _ ↦ Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  have h02 : C.limitRel (t 0) (t 2) := hg.limitRel_trans h01 h12
  rcases h02 0 with h | h | h | h | h <;> exact absurd h (by decide)

/-- Helper type for the discrete counterexample to `tailSepThreadPred` saturation: levels `0` and
`n ≥ 1` use `Fin 3 ⊕ ℕ`. -/
private inductive TailSepObj (n : ℕ) : Type
  | a : TailSepObj n
  | b : TailSepObj n
  | d : TailSepObj n
  | c : ℕ → TailSepObj n
  deriving DecidableEq

private def tailSepRel : ∀ n : ℕ, TailSepObj n → TailSepObj n → Prop
  | 0, x, y => x = y ∨ (x = .a ∧ y = .b) ∨ (x = .b ∧ y = .a) ∨
      (x = .b ∧ y = .d) ∨ (x = .d ∧ y = .b)
  | n + 1, x, y => x = y ∨ (x = .a ∧ y = .b) ∨ (x = .b ∧ y = .a) ∨
      (∃ m : ℕ, n + 1 ≤ m + 1 ∧ ((x = .b ∧ y = .c m) ∨ (x = .c m ∧ y = .b)))

private def tailSepBond : ∀ n : ℕ, TailSepObj (n + 1) → TailSepObj n
  | 0, .a => .a
  | 0, .b => .b
  | 0, .d => .d
  | 0, .c _ => .d
  | _ + 1, .a => .a
  | _ + 1, .b => .b
  | _ + 1, .d => .d
  | _ + 1, .c m => .c m

private noncomputable def tailSepGraph (n : ℕ) : CellularGraph.{0} where
  carrier := TailSepObj n
  topology := ⊥
  nonempty := ⟨.a⟩
  rel := tailSepRel n
  refl x := by cases n <;> exact Or.inl rfl
  symm := by
    intro x y hxy
    cases n with
    | zero =>
      rcases hxy with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [tailSepRel]
    | succ n =>
      rcases hxy with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨m, hm, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨m, hm, Or.inr ⟨rfl, rfl⟩⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨m, hm, Or.inl ⟨rfl, rfl⟩⟩))

private noncomputable def tailSepSeq : CellularInverseSeq.{0} where
  graph := tailSepGraph
  bond := tailSepBond
  continuous_bond _ := continuous_bot
  map_rel_bond := by
    intro n x y hxy
    cases n with
    | zero =>
      rcases hxy with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨m, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
    | succ n =>
      rcases hxy with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨m, hm, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨m, Nat.le_of_succ_le hm, Or.inl ⟨rfl, rfl⟩⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨m, Nat.le_of_succ_le hm, Or.inr ⟨rfl, rfl⟩⟩))

private lemma tailSep_thread_eq_a (z : InverseLimit tailSepSeq.toInverseSeq) (hz0 : z 0 = .a)
    (k : ℕ) : z k = .a := by
  induction k with
  | zero => exact hz0
  | succ k ih =>
    have hb : tailSepBond k (z (k + 1)) = z k := InverseLimit.bond_proj z k
    rw [ih] at hb
    cases k with
    | zero =>
      cases h : z 1 with
      | a => rfl
      | b => rw [h] at hb; cases hb
      | d => rw [h] at hb; cases hb
      | c _ => rw [h] at hb; cases hb
    | succ k =>
      cases h : z (k + 2) with
      | a => rfl
      | b => rw [h] at hb; cases hb
      | d => rw [h] at hb; cases hb
      | c _ => rw [h] at hb; cases hb

private lemma tailSep_thread_eq_b (z : InverseLimit tailSepSeq.toInverseSeq) (hz0 : z 0 = .b)
    (k : ℕ) : z k = .b := by
  induction k with
  | zero => exact hz0
  | succ k ih =>
    have hb : tailSepBond k (z (k + 1)) = z k := InverseLimit.bond_proj z k
    rw [ih] at hb
    cases k with
    | zero =>
      cases h : z 1 with
      | a => rw [h] at hb; cases hb
      | b => rfl
      | d => rw [h] at hb; cases hb
      | c _ => rw [h] at hb; cases hb
    | succ k =>
      cases h : z (k + 2) with
      | a => rw [h] at hb; cases hb
      | b => rfl
      | d => rw [h] at hb; cases hb
      | c _ => rw [h] at hb; cases hb

private lemma tailSep_thread_of_zero_ne_ab (z : InverseLimit tailSepSeq.toInverseSeq)
    (ha : z 0 ≠ .a) (hb : z 0 ≠ .b) :
    (z 0 = .d ∧ ((∀ k, z (k + 1) = .d) ∨ ∃ m, ∀ k, z (k + 1) = .c m)) := by
  have hzd : z 0 = .d := by
    have hproj : tailSepBond 0 (z 1) = z 0 := InverseLimit.bond_proj z 0
    cases hz1 : z 1 with
    | a => rw [hz1] at hproj; exact absurd hproj.symm ha
    | b => rw [hz1] at hproj; exact absurd hproj.symm hb
    | d => rw [hz1] at hproj; exact hproj.symm
    | c _ => rw [hz1] at hproj; exact hproj.symm
  refine ⟨hzd, ?_⟩
  have hproj0 : tailSepBond 0 (z 1) = z 0 := InverseLimit.bond_proj z 0
  rw [hzd] at hproj0
  cases hz1 : z 1 with
  | a => rw [hz1] at hproj0; cases hproj0
  | b => rw [hz1] at hproj0; cases hproj0
  | d =>
    left
    intro k
    induction k with
    | zero => exact hz1
    | succ k ih =>
      have hk : tailSepBond (k + 1) (z (k + 2)) = z (k + 1) := InverseLimit.bond_proj z (k + 1)
      rw [ih] at hk
      cases hk2 : z (k + 2) with
      | a => rw [hk2] at hk; cases hk
      | b => rw [hk2] at hk; cases hk
      | d => rfl
      | c _ => rw [hk2] at hk; cases hk
  | c m =>
    right
    refine ⟨m, fun k ↦ ?_⟩
    induction k with
    | zero => exact hz1
    | succ k ih =>
      have hk : tailSepBond (k + 1) (z (k + 2)) = z (k + 1) := InverseLimit.bond_proj z (k + 1)
      rw [ih] at hk
      cases hk2 : z (k + 2) with
      | a => rw [hk2] at hk; cases hk
      | b => rw [hk2] at hk; cases hk
      | d => rw [hk2] at hk; cases hk
      | c m' =>
        rw [hk2] at hk
        injection hk with hm
        subst hm
        rfl

private lemma tailSep_limitRel_iff {x y : InverseLimit tailSepSeq.toInverseSeq} :
    tailSepSeq.limitRel x y ↔
      x = y ∨ (x 0 = .a ∧ y 0 = .b) ∨ (x 0 = .b ∧ y 0 = .a) := by
  constructor
  · intro hxy
    by_cases hxa : x 0 = .a
    · have hy0 : y 0 = .a ∨ y 0 = .b := by
        rcases hxy 0 with h | ⟨h1, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
        · exact Or.inl (h.symm.trans hxa)
        · exact Or.inr h2
        · exact absurd (hxa.symm.trans h1) (fun hc ↦ by cases hc)
        · exact absurd (hxa.symm.trans h1) (fun hc ↦ by cases hc)
        · exact absurd (hxa.symm.trans h1) (fun hc ↦ by cases hc)
      rcases hy0 with hya | hyb
      · left; ext k; exact (tailSep_thread_eq_a x hxa k).trans (tailSep_thread_eq_a y hya k).symm
      · exact Or.inr (Or.inl ⟨hxa, hyb⟩)
    · by_cases hxb : x 0 = .b
      · have hxall : ∀ k, x k = .b := tailSep_thread_eq_b x hxb
        have hxy0 := hxy 0
        rw [hxb] at hxy0
        rcases hxy0 with hy0 | ⟨h1, _⟩ | ⟨_, hy0⟩ | ⟨_, hyd⟩ | ⟨h1, _⟩
        · left; ext k
          exact (hxall k).trans (tailSep_thread_eq_b y hy0.symm k).symm
        · cases h1
        · exact Or.inr (Or.inr ⟨hxb, hy0⟩)
        · have hyab : y 0 ≠ .a ∧ y 0 ≠ .b := by
            rw [hyd]
            refine ⟨?_, ?_⟩ <;> intro h <;> cases h
          rcases (tailSep_thread_of_zero_ne_ab y hyab.1 hyab.2).2 with hyd_all | ⟨m, hyc_all⟩
          · have hrel1 := hxy 1
            rw [hxall 1, hyd_all 0] at hrel1
            rcases hrel1 with h | ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨_, _, ⟨_, h2⟩ | ⟨h1, _⟩⟩
            · cases h
            · cases h1
            · cases h2
            · cases h2
            · cases h1
          · have hrel_high := hxy (m + 2)
            rw [hxall (m + 2), hyc_all (m + 1)] at hrel_high
            rcases hrel_high with h | ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨m', hm', ⟨_, h2⟩ | ⟨h1, _⟩⟩
            · cases h
            · cases h1
            · cases h2
            · have : m = m' := TailSepObj.c.inj h2
              subst this
              omega
            · cases h1
        · cases h1
      · obtain ⟨hxd, hx_tail⟩ := tailSep_thread_of_zero_ne_ab x hxa hxb
        rcases hx_tail with hxd_all | ⟨m, hxc_all⟩
        · have hrel1 := hxy 1
          rw [hxd_all 0] at hrel1
          rcases hrel1 with hy1 | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, _, ⟨h1, _⟩ | ⟨h1, _⟩⟩
          · have hy0_ne : y 0 ≠ .a ∧ y 0 ≠ .b := by
              constructor <;> intro hy_eq
              · have := tailSep_thread_eq_a y hy_eq 1
                rw [this] at hy1; cases hy1
              · have := tailSep_thread_eq_b y hy_eq 1
                rw [this] at hy1; cases hy1
            obtain ⟨hyd, hy_tail⟩ := tailSep_thread_of_zero_ne_ab y hy0_ne.1 hy0_ne.2
            rcases hy_tail with hyd_all | ⟨m, hyc_all⟩
            · left; ext k
              cases k with
              | zero => exact hxd.trans hyd.symm
              | succ k => exact (hxd_all k).trans (hyd_all k).symm
            · have := hyc_all 0
              rw [← hy1] at this; cases this
          · cases h1
          · cases h1
          · cases h1
          · cases h1
        · have hrel_high := hxy (m + 2)
          rw [hxc_all (m + 1)] at hrel_high
          rcases hrel_high with hyh | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨m', hm', ⟨h1, _⟩ | ⟨h1, _⟩⟩
          · have hy0_ne : y 0 ≠ .a ∧ y 0 ≠ .b := by
              constructor <;> intro hy_eq
              · have := tailSep_thread_eq_a y hy_eq (m + 2)
                rw [this] at hyh; cases hyh
              · have := tailSep_thread_eq_b y hy_eq (m + 2)
                rw [this] at hyh; cases hyh
            obtain ⟨hyd, hy_tail⟩ := tailSep_thread_of_zero_ne_ab y hy0_ne.1 hy0_ne.2
            rcases hy_tail with hyd_all | ⟨m', hyc_all⟩
            · have := hyd_all (m + 1)
              rw [← hyh] at this; cases this
            · have hm_eq : m = m' := TailSepObj.c.inj (hyh.trans (hyc_all (m + 1)))
              subst hm_eq
              left; ext k
              cases k with
              | zero => exact hxd.trans hyd.symm
              | succ k => exact (hxc_all k).trans (hyc_all k).symm
          · cases h1
          · cases h1
          · cases h1
          · have hm_eq : m = m' := TailSepObj.c.inj h1
            subst hm_eq
            omega
  · rintro (rfl | ⟨hxa, hyb⟩ | ⟨hxb, hya⟩) k
    · exact (tailSepSeq.graph k).refl _
    · rw [tailSep_thread_eq_a x hxa k, tailSep_thread_eq_b y hyb k]
      cases k <;> exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · rw [tailSep_thread_eq_b x hxb k, tailSep_thread_eq_a y hya k]
      cases k <;> exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))

/-- Even for a discrete g-cell structure, `CellularInverseSeq.tailSepThreadPred` need not be
`limitSetoid`-saturated when individual level relations fail transitivity. -/
theorem exists_gcell_not_isSaturated_tailSepThreadPred :
    ∃ (C : CellularInverseSeq.{0}) (_ : IsGCellStructure C) (i : ℕ) (U : Set (C.graph i)),
      ¬ PaperLib.Setoid.IsSaturated C.limitSetoid {z | C.tailSepThreadPred i U z} := by
  have htrans : IsGCellStructure tailSepSeq := by
    refine ⟨fun {u v w} huv hvw k ↦ ?_⟩
    rcases tailSep_limitRel_iff.mp huv with rfl | ⟨hua, hvb⟩ | ⟨hub, hva⟩
    · exact hvw k
    · rcases tailSep_limitRel_iff.mp hvw with rfl | ⟨hva, hwb⟩ | ⟨hvb', hwa⟩
      · exact huv k
      · cases (hvb.symm.trans hva)
      · rw [tailSep_thread_eq_a u hua k, tailSep_thread_eq_a w hwa k]
        exact (tailSepSeq.graph k).refl _
    · rcases tailSep_limitRel_iff.mp hvw with rfl | ⟨hva', hwb⟩ | ⟨hvb, hwa⟩
      · exact huv k
      · rw [tailSep_thread_eq_b u hub k, tailSep_thread_eq_b w hwb k]
        exact (tailSepSeq.graph k).refl _
      · cases (hva.symm.trans hvb)
  refine ⟨tailSepSeq, htrans, 0, {.a, .b}, fun hsat ↦ ?_⟩
  let za : InverseLimit tailSepSeq.toInverseSeq := ⟨fun _ ↦ .a, fun k ↦ by cases k <;> rfl⟩
  let zb : InverseLimit tailSepSeq.toInverseSeq := ⟨fun _ ↦ .b, fun k ↦ by cases k <;> rfl⟩
  have hza : tailSepSeq.tailSepThreadPred 0 {.a, .b} za := by
    refine ⟨Or.inl rfl, 1, Nat.zero_lt_one, fun w hw hrel ↦ ?_⟩
    have hw_ne : w 0 ≠ .a ∧ w 0 ≠ .b :=
      ⟨fun ha ↦ hw.2 (ha ▸ Or.inl rfl), fun hb ↦ hw.2 (hb ▸ Or.inr rfl)⟩
    have hw1 : w 1 = .d ∨ ∃ m, w 1 = .c m := by
      rcases (tailSep_thread_of_zero_ne_ab w hw_ne.1 hw_ne.2).2 with hd | ⟨m, hc⟩
      · exact Or.inl (hd 0)
      · exact Or.inr ⟨m, hc 0⟩
    change tailSepRel 1 .a (w 1) at hrel
    rcases hw1 with hw1d | ⟨m, hw1c⟩
    · rw [hw1d] at hrel
      rcases hrel with h | ⟨_, h⟩ | ⟨h, _⟩ | ⟨_, _, ⟨_, h⟩ | ⟨h, _⟩⟩ <;> cases h
    · rw [hw1c] at hrel
      rcases hrel with h | ⟨_, h⟩ | ⟨h, _⟩ | ⟨_, _, ⟨h, _⟩ | ⟨h, _⟩⟩ <;> cases h
  have hab : tailSepSeq.limitSetoid za zb :=
    tailSep_limitRel_iff.mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have hzb := hsat hab hza
  rcases hzb with ⟨_, j, hj, hnot⟩
  let wc : InverseLimit tailSepSeq.toInverseSeq :=
    ⟨fun k ↦ if k = 0 then .d else .c j, fun k ↦ by cases k <;> rfl⟩
  have hwc_mem : wc 0 ∈ (tailSepSeq.graph 0).ballSet {.a, .b} \ {.a, .b} := by
    refine ⟨(CellularGraph.mem_ballSet_iff).mpr ⟨.b, Or.inr rfl, ?_⟩, ?_⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    · change ¬ ((TailSepObj.d = TailSepObj.a) ∨ (TailSepObj.d = TailSepObj.b))
      rintro (h | h) <;> cases h
  have hrel_j : (tailSepSeq.graph j).rel (zb j) (wc j) := by
    have hjne : j ≠ 0 := Nat.ne_of_gt hj
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hjne
    change tailSepRel (k + 1) .b (.c (k + 1))
    exact Or.inr (Or.inr (Or.inr ⟨k + 1, Nat.le_succ (k + 1), Or.inl ⟨rfl, rfl⟩⟩))
  exact hnot wc hwc_mem hrel_j

end Witnesses

end Topology
