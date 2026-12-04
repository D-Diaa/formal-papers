module

public import PaperLib.Combinatorics.RibbonGraph.EdgeDeletion

/-!
# Pointed Ribbon Graphs, Rooted Rigidity, and Canonical Dart Map Classification

This module develops the general combinatorial theory of rooted orientable maps on
`PaperLib.RibbonGraph` under standard Lean axioms, establishing both pointed ribbon graphs in
arbitrary universes and their universe-independent classification via canonical dart rotation
systems on `Fin (2 * n)`:

1. **Pointed finite ribbon graphs (`PaperLib.RootedMap.PointedRibbonGraph`)**: a finite ribbon
   graph `M : RibbonGraph.{u}` equipped with a distinguished `root : M.D`, together with
   root-preserving isomorphisms (`PointedRibbonGraph.Iso`), Poincaré duality
   (`PointedRibbonGraph.dual`), double-dual isomorphism (`dualDualIso`), and rooted rigidity
   (`PointedRibbonGraph.Iso.unique`, `PointedRibbonGraph.aut_eq_refl`): every connected pointed
   ribbon graph has a trivial automorphism group and at most one root-preserving isomorphism to any
   target.
2. **Canonical dart rotation model (`PaperLib.RootedMap.dartEdgeInvolution`,
   `PaperLib.RootedMap.dartRibbonGraph`)**: on `Fin (2 * n)`, the canonical fixed-point-free edge
   involution `2k ↔ 2k + 1`, the subgroup `RootedDartEdgeAut n` of order
   `2 ^ (n - 1) * (n - 1)!`, the cellular genus-`g` predicate `IsCellularDartRotation g n σ`
   (including the edgeless spherical base case `n = 0`), the finite class quotient
   `RootedOrientableMapClass g n`, and exact cardinality `rootedOrientableMapCount g n`.
3. **Universe-independent classification and orbit-counting**: for every `n ≥ 1`, every pointed
   ribbon graph with `n` edges admits a canonical dart numbering (`exists_canonDartEquiv`), and
   sending a pointed ribbon graph of connected genus-edge type `(g, n)` to its rooted-map class
   defines a bijection from pointed isomorphism classes in any universe `u` onto
   `RootedOrientableMapClass g n`. Combined with rooted rigidity, this proves the free-action orbit
   identity `rootedOrientableMapCount g n * (2 ^ (n - 1) * (n - 1)!) = card {σ // IsCellular...}`
   and the genus threshold `rootedOrientableMapCount g n = 0` for `n < 2 * g`.

## Main definitions

* `PaperLib.RootedMap.PointedRibbonGraph`, `PaperLib.RootedMap.PointedRibbonGraph.Iso`,
  `PaperLib.RootedMap.PointedRibbonGraph.dual`,
  `PaperLib.RootedMap.PointedRibbonGraph.dualDualIso`: pointed ribbon graphs, root-preserving
  isomorphisms, and Poincaré duality.
* `PaperLib.RootedMap.dartEdgeInvolution`, `PaperLib.RootedMap.dartRibbonGraph`,
  `PaperLib.RootedMap.IsRootedDartEdgeAut`, `PaperLib.RootedMap.RootedDartEdgeAut`: standard
  `Fin (2 * n)` dart model and root-preserving edge-automorphism subgroup.
* `PaperLib.RootedMap.IsCellularDartRotation`, `PaperLib.RootedMap.RootedDartRotationEquiv`,
  `PaperLib.RootedMap.RootedOrientableMapClass`, `PaperLib.RootedMap.rootedOrientableMapCount`,
  `PaperLib.RootedMap.RootedOrientableMapClass.dualEquiv`: canonical genus-`g` rooted map classes
  and Poincaré duality bijection.

## Main results

* `PaperLib.RootedMap.PointedRibbonGraph.Iso.unique`,
  `PaperLib.RootedMap.PointedRibbonGraph.aut_eq_refl`,
  `PaperLib.RootedMap.PointedRibbonGraph.one_le_edgeCount`,
  `PaperLib.RootedMap.PointedRibbonGraph.two_sub_two_mul_genus_of_isConnected`: rooted rigidity,
  edge-count positivity, and Euler–Poincaré genus identity.
* `PaperLib.RootedMap.card_rootedDartEdgeAut`,
  `PaperLib.RootedMap.RootedOrientableMapClass.eulerChar_eq`: order `2 ^ (n - 1) * (n - 1)!` of
  `RootedDartEdgeAut n` and Euler characteristic `2 - 2g`.
* `PaperLib.RootedMap.PointedRibbonGraph.exists_canonDartEquiv`,
  `PaperLib.RootedMap.PointedRibbonGraph.equivRootedOrientableMapClass`,
  `PaperLib.RootedMap.rootedOrientableMapCount_mul_autCard_eq`,
  `PaperLib.RootedMap.rootedOrientableMapCount_eq_zero_of_lt_two_mul`: universe-independent
  classification, free-action orbit counting, and genus threshold `n < 2 * g`.

## Implementation notes

Bibliographic annotations are in
`annotations/PaperLib/Combinatorics/SimpleGraph/RibbonGraph/RootedMap/Basic.jsonl`.

## References

* W. T. Tutte, *A Census of Planar Maps*, Canad. J. Math. **15** (1963), 249–271,
  `doi:10.4153/cjm-1963-029-x`.
* T. R. S. Walsh and A. B. Lehman, *Counting rooted maps by genus. I*, J. Combin. Theory Ser. B
  **13** (1972), no. 3, 192–218, `doi:10.1016/0095-8956(72)90056-1`.
* D. M. Jackson and T. I. Visentin, *A character-theoretic approach to embeddings of rooted maps in
  an orientable surface of given genus*, Trans. Amer. Math. Soc. **322** (1990), no. 1, 343–363,
  `doi:10.1090/s0002-9947-1990-1012517-8`.
* S. K. Lando and A. K. Zvonkin, *Graphs on Surfaces and Their Applications*, Encyclopaedia Math.
  Sci. **141**, Springer, 2004, `doi:10.1007/978-3-540-38361-1`.
-/

public section

namespace PaperLib.RootedMap

open Equiv Equiv.Perm Finset TauCeti

universe u

/-! ### 1. Pointed Finite Ribbon Graphs, Rooted Rigidity, and Poincaré Duality -/

/-- A **pointed finite ribbon graph** (rooted combinatorial map), consisting of an uncolored finite
ribbon graph `map` and a distinguished root dart `root : map.D`. -/
@[ext]
structure PointedRibbonGraph : Type (u + 1) where
  /-- The underlying uncolored finite ribbon graph. -/
  map : RibbonGraph.{u}
  /-- The distinguished root dart. -/
  root : map.D

namespace PointedRibbonGraph

variable (P : PointedRibbonGraph.{u})

/-- Every pointed ribbon graph has at least one dart, hence at least one edge (`1 ≤ edgeCount`). -/
theorem one_le_edgeCount : 1 ≤ P.map.edgeCount := by
  have hcard : 1 ≤ Fintype.card P.map.D := Fintype.card_pos_iff.mpr ⟨P.root⟩
  have htwo := P.map.two_mul_edgeCount
  omega

/-- A connected pointed ribbon graph of genus `g` and edge count `n` satisfies `n ≥ 1`,
`χ = 2 - 2g`, and `V + F + 2g = n + 2`. -/
theorem two_sub_two_mul_genus_of_isConnected (hconn : P.map.IsConnected) :
    1 ≤ P.map.edgeCount ∧
      2 - 2 * (P.map.genus : ℤ) = P.map.eulerChar ∧
      P.map.vertexCount + P.map.faceCount + 2 * P.map.genus = P.map.edgeCount + 2 := by
  refine ⟨P.one_le_edgeCount, hconn.two_sub_two_mul_genus, ?_⟩
  have hχ := hconn.two_sub_two_mul_genus
  rw [P.map.eulerChar_def] at hχ
  omega

/-- A **root-preserving isomorphism** between pointed finite ribbon graphs is a ribbon-graph
isomorphism sending `P.root` to `Q.root`. -/
structure Iso (Q : PointedRibbonGraph.{u}) : Type u where
  /-- The underlying ribbon-graph isomorphism. -/
  toIso : P.map.Iso Q.map
  /-- Root-dart preservation. -/
  map_root : toIso.dart P.root = Q.root

namespace Iso

variable {P Q : PointedRibbonGraph.{u}}

/-- Two root-preserving isomorphisms with the same dart map are equal. -/
@[ext]
theorem ext {f g : P.Iso Q} (h : f.toIso.dart = g.toIso.dart) : f = g := by
  cases f
  cases g
  congr
  exact RibbonGraph.Iso.ext h

/-- The identity root-preserving isomorphism. -/
@[expose, refl]
def refl (P : PointedRibbonGraph.{u}) : P.Iso P where
  toIso := RibbonGraph.Iso.refl P.map
  map_root := RibbonGraph.Iso.refl_dart_apply P.root

/-- The inverse of a root-preserving isomorphism. -/
@[expose, symm]
def symm (f : P.Iso Q) : Q.Iso P where
  toIso := f.toIso.symm
  map_root := by
    rw [RibbonGraph.Iso.symm_dart_apply, ← f.map_root, f.toIso.dart.symm_apply_apply]

/-- Composition of root-preserving isomorphisms. -/
@[expose, trans]
def trans {R : PointedRibbonGraph.{u}} (f : P.Iso Q) (g : Q.Iso R) : P.Iso R where
  toIso := f.toIso.trans g.toIso
  map_root := by
    rw [RibbonGraph.Iso.trans_dart_apply, f.map_root, g.map_root]

@[simp]
theorem refl_toIso (P : PointedRibbonGraph.{u}) : (refl P).toIso = RibbonGraph.Iso.refl P.map :=
  rfl

@[simp]
theorem symm_toIso (f : P.Iso Q) : f.symm.toIso = f.toIso.symm := rfl

@[simp]
theorem trans_toIso {R : PointedRibbonGraph.{u}} (f : P.Iso Q) (g : Q.Iso R) :
    (f.trans g).toIso = f.toIso.trans g.toIso := rfl

theorem refl_dart_apply (P : PointedRibbonGraph.{u}) (d : P.map.D) :
    (refl P).toIso.dart d = d := by
  rw [refl_toIso, RibbonGraph.Iso.refl_dart_apply]

theorem symm_dart_apply (f : P.Iso Q) (d : Q.map.D) :
    f.symm.toIso.dart d = f.toIso.dart.symm d := by
  rw [symm_toIso, RibbonGraph.Iso.symm_dart_apply]

theorem trans_dart_apply {R : PointedRibbonGraph.{u}} (f : P.Iso Q) (g : Q.Iso R) (d : P.map.D) :
    (f.trans g).toIso.dart d = g.toIso.dart (f.toIso.dart d) := by
  rw [trans_toIso, RibbonGraph.Iso.trans_dart_apply]

/-- Root-preserving isomorphisms preserve vertex, edge, face counts, Euler characteristic, genus,
and connectedness. -/
theorem invariants_eq (f : P.Iso Q) :
    P.map.vertexCount = Q.map.vertexCount ∧
      P.map.edgeCount = Q.map.edgeCount ∧
      P.map.faceCount = Q.map.faceCount ∧
      P.map.eulerChar = Q.map.eulerChar ∧
      P.map.genus = Q.map.genus ∧
      (P.map.IsConnected ↔ Q.map.IsConnected) :=
  ⟨f.toIso.vertexCount_eq, f.toIso.edgeCount_eq, f.toIso.faceCount_eq,
    f.toIso.eulerChar_eq, f.toIso.genus_eq, f.toIso.isConnected_iff⟩

/-- **Rooted isomorphism rigidity.** Between a connected pointed ribbon graph and any pointed
ribbon graph there is at most one root-preserving isomorphism. -/
theorem unique (hconn : P.map.IsConnected) (f g : P.Iso Q) : f = g := by
  apply ext
  have hiso := hconn.iso_eq_of_apply_eq (f := f.toIso) (g := g.toIso)
    (d₀ := P.root) (f.map_root.trans g.map_root.symm)
  exact congrArg RibbonGraph.Iso.dart hiso

end Iso

/-- **Rooted automorphism rigidity.** Every root-preserving automorphism of a connected pointed
ribbon graph is the identity. -/
theorem aut_eq_refl (hconn : P.map.IsConnected) (f : P.Iso P) : f = Iso.refl P :=
  Iso.unique hconn f (Iso.refl P)

/-- The **Poincaré dual** of a pointed ribbon graph, replacing `P.map` by `P.map.dual` while
retaining the same root dart `P.root`. -/
@[expose] def dual : PointedRibbonGraph.{u} where
  map := P.map.dual
  root := P.root

@[simp]
theorem dual_map : P.dual.map = P.map.dual := (rfl)

@[simp]
theorem dual_root : P.dual.root = P.root := (rfl)

/-- Poincaré duality preserves connectedness, edge count, Euler characteristic, and genus while
exchanging vertex and face counts. -/
theorem dual_invariants :
    P.dual.map.vertexCount = P.map.faceCount ∧
      P.dual.map.edgeCount = P.map.edgeCount ∧
      P.dual.map.faceCount = P.map.vertexCount ∧
      P.dual.map.eulerChar = P.map.eulerChar ∧
      P.dual.map.genus = P.map.genus ∧
      (P.dual.map.IsConnected ↔ P.map.IsConnected) :=
  ⟨P.map.vertexCount_dual, P.map.edgeCount_dual, P.map.faceCount_dual,
    P.map.eulerChar_dual, P.map.genus_dual, P.map.isConnected_dual_iff⟩

/-- **Double-dual pointed isomorphism.** The double Poincaré dual `P.dual.dual` is canonically
isomorphic via `P.map.edgeRev` to `(P.map, P.map.edgeRev P.root)`. -/
@[expose] def dualDualIso : P.dual.dual.Iso ⟨P.map, P.map.edgeRev P.root⟩ where
  toIso := P.map.dualDualIso
  map_root := P.map.dualDualIso_dart_apply P.root

end PointedRibbonGraph

/-! ### 2. Standard Dart Model on `Fin (2 * n)` and Rooted Edge Automorphisms -/

section CanonicalDartModel

/-- The canonical fixed-point-free edge involution on `Fin (2 * n)` pairing `2k ↔ 2k + 1`. -/
@[expose] def dartEdgeInvolution (n : ℕ) : Perm (Fin (2 * n)) where
  toFun i := ⟨if i.1 % 2 = 0 then i.1 + 1 else i.1 - 1, by split_ifs <;> omega⟩
  invFun i := ⟨if i.1 % 2 = 0 then i.1 + 1 else i.1 - 1, by split_ifs <;> omega⟩
  left_inv i := by ext; dsimp; split_ifs <;> omega
  right_inv i := by ext; dsimp; split_ifs <;> omega

lemma dartEdgeInvolution_def (n : ℕ) (i : Fin (2 * n)) :
    (dartEdgeInvolution n i).1 = if i.1 % 2 = 0 then i.1 + 1 else i.1 - 1 := rfl

@[simp, grind =]
theorem dartEdgeInvolution_apply_apply (n : ℕ) (i : Fin (2 * n)) :
    dartEdgeInvolution n (dartEdgeInvolution n i) = i :=
  (dartEdgeInvolution n).left_inv i

@[simp]
theorem dartEdgeInvolution_mul_self (n : ℕ) :
    dartEdgeInvolution n * dartEdgeInvolution n = 1 := by
  ext i
  exact congrArg Fin.val (dartEdgeInvolution_apply_apply n i)

@[simp]
theorem dartEdgeInvolution_inv (n : ℕ) : (dartEdgeInvolution n)⁻¹ = dartEdgeInvolution n := rfl

theorem dartEdgeInvolution_ne (n : ℕ) (i : Fin (2 * n)) : dartEdgeInvolution n i ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  rw [dartEdgeInvolution_def] at hv
  split_ifs at hv <;> omega

/-- `dartEdgeInvolution n` is a fixed-point-free involution (`TauCeti.IsPerfectMatching`). -/
theorem isPerfectMatching_dartEdgeInvolution (n : ℕ) :
    IsPerfectMatching (dartEdgeInvolution n) :=
  (isPerfectMatching_iff).mpr ⟨dartEdgeInvolution_apply_apply n, dartEdgeInvolution_ne n⟩

/-- The canonical `n`-edge `PaperLib.RibbonGraph` on `Fin (2 * n)` determined by vertex rotation
`σ` and canonical edge-reversal involution `dartEdgeInvolution n`. -/
@[expose] def dartRibbonGraph (n : ℕ) (σ : Perm (Fin (2 * n))) : RibbonGraph.{0} where
  D := Fin (2 * n)
  fintypeD := inferInstance
  decidableEqD := inferInstance
  rot := σ
  edgeRev := dartEdgeInvolution n
  isPerfectMatching_edgeRev := isPerfectMatching_dartEdgeInvolution n

lemma dartRibbonGraph_def (n : ℕ) (σ : Perm (Fin (2 * n))) :
    dartRibbonGraph n σ =
      { D := Fin (2 * n)
        fintypeD := inferInstance
        decidableEqD := inferInstance
        rot := σ
        edgeRev := dartEdgeInvolution n
        isPerfectMatching_edgeRev := isPerfectMatching_dartEdgeInvolution n } := rfl

@[simp]
theorem rot_dartRibbonGraph (n : ℕ) (σ : Perm (Fin (2 * n))) :
    (dartRibbonGraph n σ).rot = σ := (rfl)

@[simp]
theorem edgeRev_dartRibbonGraph (n : ℕ) (σ : Perm (Fin (2 * n))) :
    (dartRibbonGraph n σ).edgeRev = dartEdgeInvolution n := (rfl)

@[simp]
theorem edgeCount_dartRibbonGraph (n : ℕ) (σ : Perm (Fin (2 * n))) :
    (dartRibbonGraph n σ).edgeCount = n := by
  have h := (dartRibbonGraph n σ).two_mul_edgeCount
  change 2 * (dartRibbonGraph n σ).edgeCount = Fintype.card (Fin (2 * n)) at h
  rw [Fintype.card_fin] at h
  omega

@[simp]
theorem vertexCount_dartRibbonGraph (n : ℕ) (σ : Perm (Fin (2 * n))) :
    (dartRibbonGraph n σ).vertexCount = orbitCount σ :=
  (dartRibbonGraph n σ).vertexCount_eq_orbitCount

@[simp]
theorem faceCount_dartRibbonGraph (n : ℕ) (σ : Perm (Fin (2 * n))) :
    (dartRibbonGraph n σ).faceCount = orbitCount (dartEdgeInvolution n * σ) :=
  (dartRibbonGraph n σ).faceCount_eq_orbitCount_mul

/-- The face permutation `(dartEdgeInvolution n * σ)⁻¹` on `Fin (2 * n)` equals
`σ⁻¹ * dartEdgeInvolution n`, matching `RibbonGraph.facePerm`. -/
@[simp]
theorem facePerm_dartRibbonGraph (n : ℕ) (σ : Perm (Fin (2 * n))) :
    (dartRibbonGraph n σ).facePerm = σ⁻¹ * dartEdgeInvolution n :=
  (dartRibbonGraph n σ).facePerm_eq_rot_inv_mul_edgeRev

/-- The pointed canonical dart map on `Fin (2 * n)` rooted at `0` for `n ≥ 1`. -/
@[expose] def pointedDartRibbonGraph {n : ℕ} (hn : 0 < n) (σ : Perm (Fin (2 * n))) :
    PointedRibbonGraph.{0} where
  map := dartRibbonGraph n σ
  root := ⟨0, by omega⟩

/-- A permutation `π` of `Fin (2 * n)` is a **rooted edge automorphism** if it commutes with
`dartEdgeInvolution n` and fixes the root dart `0` whenever `n ≥ 1`. -/
@[expose] def IsRootedDartEdgeAut (n : ℕ) (π : Perm (Fin (2 * n))) : Prop :=
  π * dartEdgeInvolution n = dartEdgeInvolution n * π ∧ ∀ h : 0 < 2 * n, π ⟨0, h⟩ = ⟨0, h⟩

@[grind =]
theorem isRootedDartEdgeAut_iff (n : ℕ) (π : Perm (Fin (2 * n))) :
    IsRootedDartEdgeAut n π ↔
      π * dartEdgeInvolution n = dartEdgeInvolution n * π ∧
        ∀ h : 0 < 2 * n, π ⟨0, h⟩ = ⟨0, h⟩ :=
  Iff.rfl

instance instDecidableIsRootedDartEdgeAut (n : ℕ) (π : Perm (Fin (2 * n))) :
    Decidable (IsRootedDartEdgeAut n π) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem isRootedDartEdgeAut_one (n : ℕ) : IsRootedDartEdgeAut n 1 :=
  ⟨by simp, fun _ ↦ rfl⟩

theorem IsRootedDartEdgeAut.inv {n : ℕ} {π : Perm (Fin (2 * n))}
    (hπ : IsRootedDartEdgeAut n π) : IsRootedDartEdgeAut n π⁻¹ :=
  ⟨by
    calc π⁻¹ * dartEdgeInvolution n
        = π⁻¹ * (dartEdgeInvolution n * π) * π⁻¹ := by simp [mul_assoc]
      _ = π⁻¹ * (π * dartEdgeInvolution n) * π⁻¹ := by rw [← hπ.1]
      _ = dartEdgeInvolution n * π⁻¹ := by simp [← mul_assoc],
   fun h ↦ Perm.inv_eq_iff_eq.mpr (hπ.2 h).symm⟩

theorem IsRootedDartEdgeAut.mul {n : ℕ} {π₁ π₂ : Perm (Fin (2 * n))}
    (h₁ : IsRootedDartEdgeAut n π₁) (h₂ : IsRootedDartEdgeAut n π₂) :
    IsRootedDartEdgeAut n (π₁ * π₂) :=
  ⟨by rw [mul_assoc, h₂.1, ← mul_assoc, h₁.1, mul_assoc],
   fun h ↦ by simp [Perm.mul_apply, h₂.2 h, h₁.2 h]⟩

theorem IsRootedDartEdgeAut.conj_dartEdgeInvolution {n : ℕ} {π : Perm (Fin (2 * n))}
    (hπ : IsRootedDartEdgeAut n π) :
    π * dartEdgeInvolution n * π⁻¹ = dartEdgeInvolution n := by
  rw [hπ.1, mul_assoc, mul_inv_cancel, mul_one]

/-- The subgroup of root-preserving edge automorphisms on `Fin (2 * n)`. -/
@[expose] def RootedDartEdgeAut (n : ℕ) : Subgroup (Perm (Fin (2 * n))) where
  carrier := {π | IsRootedDartEdgeAut n π}
  one_mem' := isRootedDartEdgeAut_one n
  mul_mem' h₁ h₂ := h₁.mul h₂
  inv_mem' h := h.inv

@[simp]
theorem mem_rootedDartEdgeAut_iff {n : ℕ} (π : Perm (Fin (2 * n))) :
    π ∈ RootedDartEdgeAut n ↔ IsRootedDartEdgeAut n π :=
  Iff.rfl

instance instDecidablePredMemRootedDartEdgeAut (n : ℕ) :
    DecidablePred (· ∈ RootedDartEdgeAut n) :=
  fun π ↦ instDecidableIsRootedDartEdgeAut n π

instance instFintypeRootedDartEdgeAut (n : ℕ) : Fintype (RootedDartEdgeAut n) :=
  Subtype.fintype (· ∈ RootedDartEdgeAut n)

private def dartFinEquiv (m : ℕ) : Fin (2 * m) ≃ Fin m × Bool where
  toFun i := (⟨i.1 / 2, by omega⟩, decide (i.1 % 2 = 1))
  invFun p := ⟨2 * p.1.1 + if p.2 then 1 else 0, by cases p.2 <;> (dsimp; omega)⟩
  left_inv i := by ext; by_cases h : i.1 % 2 = 1 <;> [simp [h]; simp [h]] <;> omega
  right_inv p := by
    rcases p with ⟨e, b⟩
    cases b
    · exact Prod.ext (Fin.ext (by simp)) (by simp)
    · exact Prod.ext (Fin.ext (by simp; omega)) (by simp)

private def flipBit (m : ℕ) : Perm (Fin m × Bool) where
  toFun q := (q.1, !q.2)
  invFun q := (q.1, !q.2)
  left_inv q := by rcases q with ⟨_, b⟩; cases b <;> rfl
  right_inv q := by rcases q with ⟨_, b⟩; cases b <;> rfl

private lemma dartFinEquiv_dartEdgeInvolution (m : ℕ) (i : Fin (2 * m)) :
    dartFinEquiv m (dartEdgeInvolution m i) = flipBit m (dartFinEquiv m i) := by
  apply Prod.ext
  · simp only [dartFinEquiv, flipBit, Equiv.coe_fn_mk, dartEdgeInvolution_def]
    split_ifs <;> (ext; dsimp; omega)
  · simp only [dartFinEquiv, flipBit, Equiv.coe_fn_mk, dartEdgeInvolution_def]
    by_cases h : i.1 % 2 = 0
    · have h2 : (i.1 + 1) % 2 = 1 := by omega
      simp [h, h2]
    · have h1 : i.1 % 2 = 1 := by omega
      have h2 : ¬ ((i.1 - 1) % 2 = 1) := by omega
      simp [h1, h2]

private lemma card_rootedDartEdgeAut_succ (n : ℕ) :
    Fintype.card (RootedDartEdgeAut (n + 1)) = 2 ^ n * n.factorial := by
  classical
  let G := {ψ : Perm (Fin (n + 1) × Bool) //
    ψ * flipBit (n + 1) = flipBit (n + 1) * ψ ∧ ψ (0, false) = (0, false)}
  have h1 : Fintype.card (RootedDartEdgeAut (n + 1)) = Fintype.card G := by
    let e := dartFinEquiv (n + 1)
    have hfl := dartFinEquiv_dartEdgeInvolution (n + 1)
    have hfl' : ∀ q, dartEdgeInvolution (n + 1) (e.symm q) = e.symm (flipBit (n + 1) q) :=
      fun q ↦ e.injective (by rw [hfl, e.apply_symm_apply, e.apply_symm_apply])
    have he0 : e ⟨0, by omega⟩ = (0, false) := by ext <;> simp [e, dartFinEquiv]
    have hs0 : e.symm (0, false) = ⟨0, by omega⟩ :=
      e.injective (by rw [e.apply_symm_apply, he0])
    refine Fintype.card_of_bijective (f := fun x : RootedDartEdgeAut (n + 1) ↦ (⟨e.permCongr x.1,
      Equiv.ext fun q ↦ by
        change e (x.1 (e.symm (flipBit (n + 1) q))) = flipBit (n + 1) (e (x.1 (e.symm q)))
        rw [← hfl', ← hfl]
        exact congrArg (fun f : Perm _ ↦ e (f (e.symm q))) x.2.1,
      by
        change e (x.1 (e.symm (0, false))) = (0, false)
        rw [hs0, x.2.2 (by omega), he0]⟩ : G))
      ⟨fun _ _ h ↦ Subtype.ext (e.permCongr.injective (congrArg Subtype.val h)), ?_⟩
    rintro ⟨ψ, hcomm, h0⟩
    refine ⟨⟨e.permCongr.symm ψ, Equiv.ext fun i ↦ e.injective ?_,
      fun h ↦ e.injective ?_⟩, Subtype.ext (e.permCongr.apply_symm_apply ψ)⟩
    · change e (e.symm (ψ (e (dartEdgeInvolution (n + 1) i)))) =
        e (dartEdgeInvolution (n + 1) (e.symm (ψ (e i))))
      rw [e.apply_symm_apply, hfl, hfl, e.apply_symm_apply]
      exact congrArg (fun f : Perm _ ↦ f (e i)) hcomm
    · change e (e.symm (ψ (e ⟨0, h⟩))) = e ⟨0, h⟩
      rw [e.apply_symm_apply, he0, h0]
  let P := (Fin n → Bool) × Perm (Fin n)
  have h2 : Fintype.card P = Fintype.card G := by
    let build : P → G := fun ⟨f, p⟩ ↦
      let f' : Fin (n + 1) → Bool := Fin.cases false f
      let p' : Perm (Fin (n + 1)) := Perm.decomposeFin.symm (0, p)
      ⟨{ toFun := fun q ↦ (p' q.1, xor (f' q.1) q.2)
         invFun := fun q ↦ (p'⁻¹ q.1, xor (f' (p'⁻¹ q.1)) q.2)
         left_inv := fun ⟨k, b⟩ ↦ by cases f' k <;> cases b <;> simp
         right_inv := fun ⟨k, b⟩ ↦ by cases f' (p'⁻¹ k) <;> cases b <;> simp },
        Equiv.ext fun ⟨k, b⟩ ↦ Prod.ext rfl (by
          change xor (f' k) (!b) = !(xor (f' k) b)
          cases f' k <;> cases b <;> rfl),
        Prod.ext (Perm.decomposeFin_symm_apply_zero 0 p) rfl⟩
    refine Fintype.card_of_bijective (f := build) ⟨?_, ?_⟩
    · rintro ⟨f₁, p₁⟩ ⟨f₂, p₂⟩ heq
      have hpt : ∀ k : Fin n, ((p₁ k).succ, f₁ k) = ((p₂ k).succ, f₂ k) := fun k ↦ by
        simpa [build] using congrArg (fun ψ : Perm _ ↦ ψ (k.succ, false))
          (congrArg Subtype.val heq)
      exact Prod.ext (funext fun k ↦ congrArg Prod.snd (hpt k))
        (Equiv.ext fun k ↦ Fin.succ_injective _ (congrArg Prod.fst (hpt k)))
    · rintro ⟨ψ, hcomm, h0⟩
      have hflip : ∀ k b, ψ (k, !b) = ((ψ (k, b)).1, !(ψ (k, b)).2) := fun k b ↦
        congrArg (fun f : Perm _ ↦ f (k, b)) hcomm
      have hfst : ∀ k b, (ψ (k, b)).1 = (ψ (k, false)).1 := fun k b ↦ by
        cases b
        · rfl
        · simpa using congrArg Prod.fst (hflip k false)
      have hci : ψ⁻¹ * flipBit (n + 1) = flipBit (n + 1) * ψ⁻¹ := by
        calc ψ⁻¹ * flipBit (n + 1)
            = ψ⁻¹ * (flipBit (n + 1) * ψ) * ψ⁻¹ := by simp [mul_assoc]
          _ = ψ⁻¹ * (ψ * flipBit (n + 1)) * ψ⁻¹ := by rw [← hcomm]
          _ = flipBit (n + 1) * ψ⁻¹ := by simp [← mul_assoc]
      have hfst_i : ∀ k b, (ψ⁻¹ (k, b)).1 = (ψ⁻¹ (k, false)).1 := fun k b ↦ by
        cases b
        · rfl
        · simpa [Perm.mul_apply, flipBit] using
            congrArg (fun f : Perm _ ↦ (f (k, false)).1) hci
      let p' : Perm (Fin (n + 1)) :=
        { toFun := fun k ↦ (ψ (k, false)).1
          invFun := fun k ↦ (ψ⁻¹ (k, false)).1
          left_inv := fun k ↦ by
            have := congrArg Prod.fst (ψ.symm_apply_apply (k, false))
            change (ψ⁻¹ ((ψ (k, false)).1, false)).1 = k
            rwa [← hfst_i (ψ (k, false)).1 (ψ (k, false)).2]
          right_inv := fun k ↦ by
            have := congrArg Prod.fst (ψ.apply_symm_apply (k, false))
            change (ψ ((ψ⁻¹ (k, false)).1, false)).1 = k
            rwa [← hfst (ψ⁻¹ (k, false)).1 (ψ⁻¹ (k, false)).2] }
      have hdec : Perm.decomposeFin p' = (0, (Perm.decomposeFin p').2) :=
        Prod.ext (by
          have := congrArg (fun σ : Perm _ ↦ σ 0) (Perm.decomposeFin.symm_apply_apply p')
          rw [Perm.decomposeFin_symm_apply_zero] at this
          exact this.trans (congrArg Prod.fst h0)) rfl
      refine ⟨(fun k ↦ (ψ (k.succ, false)).2, (Perm.decomposeFin p').2),
        Subtype.ext (Equiv.ext fun ⟨k, b⟩ ↦ Prod.ext ?_ ?_)⟩
      · have hp' : Perm.decomposeFin.symm (0, (Perm.decomposeFin p').2) = p' := by
          rw [← hdec, Perm.decomposeFin.symm_apply_apply]
        change Perm.decomposeFin.symm (0, (Perm.decomposeFin p').2) k = (ψ (k, b)).1
        rw [hp']
        exact (hfst k b).symm
      · change xor (Fin.cases false (fun k ↦ (ψ (k.succ, false)).2) k) b = (ψ (k, b)).2
        have hbit : Fin.cases false (fun k ↦ (ψ (k.succ, false)).2) k = (ψ (k, false)).2 :=
          Fin.cases (congrArg Prod.snd h0).symm (fun _ ↦ rfl) k
        rw [hbit]
        cases b <;> [simp; simpa using (congrArg Prod.snd (hflip k false)).symm]
  rw [h1, ← h2, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    Fintype.card_perm, Fintype.card_fin]

/-- The group `RootedDartEdgeAut n` of root-preserving edge automorphisms on `Fin (2 * n)` has
order `2 ^ (n - 1) * (n - 1)!` (with `0 - 1 = 0` at `n = 0`). -/
theorem card_rootedDartEdgeAut (n : ℕ) :
    Fintype.card (RootedDartEdgeAut n) = 2 ^ (n - 1) * (n - 1).factorial := by
  cases n with
  | zero =>
    have h1 : Fintype.card (RootedDartEdgeAut 0) = 1 := Fintype.card_eq_one_iff.mpr
      ⟨1, fun ⟨_, _⟩ ↦ Subtype.ext (Equiv.ext fun x ↦ Fin.elim0 x)⟩
    simpa using h1
  | succ m => simpa using card_rootedDartEdgeAut_succ m

/-! ### 3. Cellular Genus-`g` Dart Rotations and Canonical Map Classes -/

/-- A vertex rotation `σ` on `Fin (2 * n)` defines a **cellular genus-`g` dart rotation** if
either `n = 0` and `g = 0` (the unique edgeless sphere), or `n ≥ 1`, `dartRibbonGraph n σ` is
connected, and `V + F + 2g = n + 2`. -/
@[expose] def IsCellularDartRotation (g n : ℕ) (σ : Perm (Fin (2 * n))) : Prop :=
  if n = 0 then g = 0
  else (dartRibbonGraph n σ).IsConnected ∧
    (dartRibbonGraph n σ).vertexCount + (dartRibbonGraph n σ).faceCount + 2 * g = n + 2

lemma isCellularDartRotation_def (g n : ℕ) (σ : Perm (Fin (2 * n))) :
    IsCellularDartRotation g n σ ↔
      if n = 0 then g = 0
      else (dartRibbonGraph n σ).IsConnected ∧
        (dartRibbonGraph n σ).vertexCount + (dartRibbonGraph n σ).faceCount + 2 * g = n + 2 :=
  Iff.rfl

@[simp]
theorem isCellularDartRotation_zero_iff (g : ℕ) (σ : Perm (Fin (2 * 0))) :
    IsCellularDartRotation g 0 σ ↔ g = 0 := by
  simp [IsCellularDartRotation]

theorem isCellularDartRotation_succ_iff (g n : ℕ) (σ : Perm (Fin (2 * (n + 1)))) :
    IsCellularDartRotation g (n + 1) σ ↔
      (dartRibbonGraph (n + 1) σ).IsConnected ∧
        (dartRibbonGraph (n + 1) σ).vertexCount + (dartRibbonGraph (n + 1) σ).faceCount + 2 * g =
          (n + 1) + 2 := by
  simp [IsCellularDartRotation]

/-- For `n ≥ 1`, `IsCellularDartRotation g n σ` is equivalent to `dartRibbonGraph n σ` being
connected of combinatorial genus `g`. -/
theorem isCellularDartRotation_iff_isConnected_and_genus_eq {g n : ℕ} (hn : n ≠ 0)
    (σ : Perm (Fin (2 * n))) :
    IsCellularDartRotation g n σ ↔
      (dartRibbonGraph n σ).IsConnected ∧ (dartRibbonGraph n σ).genus = g := by
  rw [isCellularDartRotation_def, ite_eq_right hn]
  refine and_congr_right fun hconn ↦ ?_
  have hχ := hconn.two_sub_two_mul_genus
  rw [RibbonGraph.eulerChar_def, edgeCount_dartRibbonGraph] at hχ
  omega

theorem IsCellularDartRotation.isConnected {g n : ℕ} (hn : n ≠ 0) {σ : Perm (Fin (2 * n))}
    (h : IsCellularDartRotation g n σ) : (dartRibbonGraph n σ).IsConnected := by
  rw [isCellularDartRotation_def, ite_eq_right hn] at h
  exact h.1

theorem IsCellularDartRotation.eulerChar_eq {g n : ℕ} (hn : n ≠ 0) {σ : Perm (Fin (2 * n))}
    (h : IsCellularDartRotation g n σ) :
    (dartRibbonGraph n σ).eulerChar = 2 - 2 * (g : ℤ) := by
  rw [isCellularDartRotation_def, ite_eq_right hn] at h
  rw [RibbonGraph.eulerChar_def, edgeCount_dartRibbonGraph]
  omega

/-- For any `g` and `n < 2 * g`, there is no cellular genus-`g` dart rotation on `Fin (2 * n)`. -/
theorem not_isCellularDartRotation_of_lt_two_mul {g n : ℕ} (hgn : n < 2 * g)
    (σ : Perm (Fin (2 * n))) : ¬ IsCellularDartRotation g n σ := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [isCellularDartRotation_zero_iff]
    omega
  · intro h
    rw [isCellularDartRotation_def, ite_eq_right hn] at h
    have _ : Nonempty (Fin (2 * n)) := ⟨⟨0, by omega⟩⟩
    have hv : 0 < (dartRibbonGraph n σ).vertexCount := by
      rw [vertexCount_dartRibbonGraph]
      exact Perm.orbitCount_pos σ
    have hf : 0 < (dartRibbonGraph n σ).faceCount := by
      rw [faceCount_dartRibbonGraph]
      exact Perm.orbitCount_pos (dartEdgeInvolution n * σ)
    omega

/-- Two vertex rotations `σ₁, σ₂` on `Fin (2 * n)` are **rooted-map equivalent** if some
`π ∈ RootedDartEdgeAut n` conjugates `σ₁` to `σ₂` (`π * σ₁ = σ₂ * π`). -/
@[expose] def RootedDartRotationEquiv (n : ℕ) (σ₁ σ₂ : Perm (Fin (2 * n))) : Prop :=
  ∃ π : Perm (Fin (2 * n)), IsRootedDartEdgeAut n π ∧ π * σ₁ = σ₂ * π

@[grind =]
theorem rootedDartRotationEquiv_iff (n : ℕ) (σ₁ σ₂ : Perm (Fin (2 * n))) :
    RootedDartRotationEquiv n σ₁ σ₂ ↔
      ∃ π : Perm (Fin (2 * n)), IsRootedDartEdgeAut n π ∧ π * σ₁ = σ₂ * π :=
  Iff.rfl

instance instDecidableRootedDartRotationEquiv (n : ℕ) (σ₁ σ₂ : Perm (Fin (2 * n))) :
    Decidable (RootedDartRotationEquiv n σ₁ σ₂) :=
  inferInstanceAs (Decidable (∃ _π : Perm (Fin (2 * n)), _))

namespace RootedDartRotationEquiv

theorem refl {n : ℕ} (σ : Perm (Fin (2 * n))) : RootedDartRotationEquiv n σ σ :=
  ⟨1, isRootedDartEdgeAut_one n, by simp⟩

theorem symm {n : ℕ} {σ₁ σ₂ : Perm (Fin (2 * n))} (h : RootedDartRotationEquiv n σ₁ σ₂) :
    RootedDartRotationEquiv n σ₂ σ₁ := by
  rcases h with ⟨π, hπ, heq⟩
  refine ⟨π⁻¹, hπ.inv, ?_⟩
  calc π⁻¹ * σ₂ = π⁻¹ * (σ₂ * π) * π⁻¹ := by simp [mul_assoc]
    _ = π⁻¹ * (π * σ₁) * π⁻¹ := by rw [← heq]
    _ = σ₁ * π⁻¹ := by simp [← mul_assoc]

theorem trans {n : ℕ} {σ₁ σ₂ σ₃ : Perm (Fin (2 * n))}
    (h₁ : RootedDartRotationEquiv n σ₁ σ₂) (h₂ : RootedDartRotationEquiv n σ₂ σ₃) :
    RootedDartRotationEquiv n σ₁ σ₃ := by
  rcases h₁ with ⟨π₁, hπ₁, heq₁⟩
  rcases h₂ with ⟨π₂, hπ₂, heq₂⟩
  exact ⟨π₂ * π₁, hπ₂.mul hπ₁, by rw [mul_assoc, heq₁, ← mul_assoc, heq₂, mul_assoc]⟩

/-- A `RootedDartRotationEquiv` lifts to a `RibbonGraph.Iso` between `dartRibbonGraph n σ₁` and
`dartRibbonGraph n σ₂`. -/
@[expose] noncomputable def toRibbonGraphIso {n : ℕ} {σ₁ σ₂ : Perm (Fin (2 * n))}
    (h : RootedDartRotationEquiv n σ₁ σ₂) :
    (dartRibbonGraph n σ₁).Iso (dartRibbonGraph n σ₂) :=
  let π := Classical.choose h
  let hπ := Classical.choose_spec h
  { dart := π
    map_rot := fun d ↦ by
      change π (σ₁ d) = σ₂ (π d)
      exact congrArg (fun τ : Perm (Fin (2 * n)) ↦ τ d) hπ.2
    map_edgeRev := fun d ↦ by
      change π (dartEdgeInvolution n d) = dartEdgeInvolution n (π d)
      exact congrArg (fun τ : Perm (Fin (2 * n)) ↦ τ d) hπ.1.1 }

theorem vertexCount_eq {n : ℕ} {σ₁ σ₂ : Perm (Fin (2 * n))}
    (h : RootedDartRotationEquiv n σ₁ σ₂) :
    (dartRibbonGraph n σ₁).vertexCount = (dartRibbonGraph n σ₂).vertexCount :=
  h.toRibbonGraphIso.vertexCount_eq

theorem faceCount_eq {n : ℕ} {σ₁ σ₂ : Perm (Fin (2 * n))}
    (h : RootedDartRotationEquiv n σ₁ σ₂) :
    (dartRibbonGraph n σ₁).faceCount = (dartRibbonGraph n σ₂).faceCount :=
  h.toRibbonGraphIso.faceCount_eq

theorem isConnected_iff {n : ℕ} {σ₁ σ₂ : Perm (Fin (2 * n))}
    (h : RootedDartRotationEquiv n σ₁ σ₂) :
    (dartRibbonGraph n σ₁).IsConnected ↔ (dartRibbonGraph n σ₂).IsConnected :=
  h.toRibbonGraphIso.isConnected_iff

theorem isCellularDartRotation_iff (g : ℕ) {n : ℕ} {σ₁ σ₂ : Perm (Fin (2 * n))}
    (h : RootedDartRotationEquiv n σ₁ σ₂) :
    IsCellularDartRotation g n σ₁ ↔ IsCellularDartRotation g n σ₂ := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp only [IsCellularDartRotation, ite_eq_right hn, h.isConnected_iff, h.vertexCount_eq,
      h.faceCount_eq]

end RootedDartRotationEquiv

/-- The setoid of rooted cellular dart rotations of genus `g` with `n` edges. -/
@[expose] def rootedDartRotationSetoid (g n : ℕ) :
    Setoid {σ : Perm (Fin (2 * n)) // IsCellularDartRotation g n σ} where
  r x y := RootedDartRotationEquiv n x.1 y.1
  iseqv := ⟨fun x ↦ .refl x.1, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

instance instDecidableRelRootedDartRotationSetoid (g n : ℕ) :
    DecidableRel (rootedDartRotationSetoid g n).r :=
  fun x y ↦ instDecidableRootedDartRotationEquiv n x.1 y.1

/-- The canonical finite quotient type of isomorphism classes of **rooted orientable maps** of
genus `g` with `n` edges. -/
@[expose] def RootedOrientableMapClass (g n : ℕ) : Type :=
  Quotient (rootedDartRotationSetoid g n)

noncomputable instance instFintypeRootedOrientableMapClass (g n : ℕ) :
    Fintype (RootedOrientableMapClass g n) := by
  classical
  exact @Quotient.fintype _ (Fintype.ofFinite _) (rootedDartRotationSetoid g n)
    (instDecidableRelRootedDartRotationSetoid g n)

instance instDecidableEqRootedOrientableMapClass (g n : ℕ) :
    DecidableEq (RootedOrientableMapClass g n) :=
  @Quotient.decidableEq _ _ (instDecidableRelRootedDartRotationSetoid g n)

/-- The **rooted orientable map count** `T_g(n)` of genus `g` maps with `n` edges. -/
@[expose] noncomputable def rootedOrientableMapCount (g n : ℕ) : ℕ :=
  Fintype.card (RootedOrientableMapClass g n)

lemma rootedOrientableMapCount_def (g n : ℕ) :
    rootedOrientableMapCount g n = Fintype.card (RootedOrientableMapClass g n) := rfl

namespace RootedOrientableMapClass

/-- The number of vertices of a canonical rooted orientable map class (`1` for the edgeless sphere
`n = 0`). -/
@[expose] def vertexCount {g n : ℕ} (M : RootedOrientableMapClass g n) : ℕ :=
  if n = 0 then 1
  else Quotient.liftOn M (fun x ↦ (dartRibbonGraph n x.1).vertexCount)
    (fun _ _ h ↦ h.vertexCount_eq)

@[simp]
theorem vertexCount_zero {g : ℕ} (M : RootedOrientableMapClass g 0) : M.vertexCount = 1 :=
  rfl

@[simp]
theorem vertexCount_mk_succ {g n : ℕ}
    (x : {σ : Perm (Fin (2 * (n + 1))) // IsCellularDartRotation g (n + 1) σ}) :
    vertexCount (Quotient.mk (rootedDartRotationSetoid g (n + 1)) x) =
      (dartRibbonGraph (n + 1) x.1).vertexCount :=
  rfl

/-- The number of faces of a canonical rooted orientable map class (`1` for the edgeless sphere
`n = 0`). -/
@[expose] def faceCount {g n : ℕ} (M : RootedOrientableMapClass g n) : ℕ :=
  if n = 0 then 1
  else Quotient.liftOn M (fun x ↦ (dartRibbonGraph n x.1).faceCount)
    (fun _ _ h ↦ h.faceCount_eq)

@[simp]
theorem faceCount_zero {g : ℕ} (M : RootedOrientableMapClass g 0) : M.faceCount = 1 :=
  rfl

@[simp]
theorem faceCount_mk_succ {g n : ℕ}
    (x : {σ : Perm (Fin (2 * (n + 1))) // IsCellularDartRotation g (n + 1) σ}) :
    faceCount (Quotient.mk (rootedDartRotationSetoid g (n + 1)) x) =
      (dartRibbonGraph (n + 1) x.1).faceCount :=
  rfl

/-- The Euler characteristic `V - n + F` of a canonical rooted orientable map class. -/
@[expose] def eulerChar {g n : ℕ} (M : RootedOrientableMapClass g n) : ℤ :=
  (M.vertexCount : ℤ) - (n : ℤ) + (M.faceCount : ℤ)

lemma eulerChar_def {g n : ℕ} (M : RootedOrientableMapClass g n) :
    M.eulerChar = (M.vertexCount : ℤ) - (n : ℤ) + (M.faceCount : ℤ) := rfl

/-- Every rooted orientable map class of genus `g` with `n` edges satisfies `χ = 2 - 2g`. -/
theorem eulerChar_eq {g n : ℕ} (M : RootedOrientableMapClass g n) :
    M.eulerChar = 2 - 2 * (g : ℤ) := by
  induction M using Quotient.inductionOn with
  | _ x =>
    rcases eq_or_ne n 0 with rfl | hn
    · have hg : g = 0 := (isCellularDartRotation_zero_iff g x.1).mp x.2
      subst hg
      let Q : RootedOrientableMapClass 0 0 := Quotient.mk (rootedDartRotationSetoid 0 0) x
      change Q.eulerChar = 2 - 2 * ((0 : ℕ) : ℤ)
      rw [eulerChar_def, vertexCount_zero, faceCount_zero]
      norm_num
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      have hχ := x.2.eulerChar_eq (Nat.succ_ne_zero m)
      rw [RibbonGraph.eulerChar_def, edgeCount_dartRibbonGraph] at hχ
      let Q : RootedOrientableMapClass g (m + 1) :=
        Quotient.mk (rootedDartRotationSetoid g (m + 1)) x
      change Q.eulerChar = 2 - 2 * (g : ℤ)
      rw [eulerChar_def, vertexCount_mk_succ, faceCount_mk_succ]
      exact hχ

theorem isCellularDartRotation_facePerm_iff (g n : ℕ) (σ : Perm (Fin (2 * n))) :
    IsCellularDartRotation g n (σ⁻¹ * dartEdgeInvolution n) ↔ IsCellularDartRotation g n σ := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [isCellularDartRotation_iff_isConnected_and_genus_eq hn,
      isCellularDartRotation_iff_isConnected_and_genus_eq hn]
    have hdual : dartRibbonGraph n (σ⁻¹ * dartEdgeInvolution n) = (dartRibbonGraph n σ).dual := by
      rw [← facePerm_dartRibbonGraph]
      rfl
    rw [hdual, RibbonGraph.isConnected_dual_iff, RibbonGraph.genus_dual]

theorem isCellularDartRotation_dualInv_iff (g n : ℕ) (τ : Perm (Fin (2 * n))) :
    IsCellularDartRotation g n (dartEdgeInvolution n * τ⁻¹) ↔ IsCellularDartRotation g n τ := by
  have h1 : ∀ d : Fin (2 * n),
      dartEdgeInvolution n ((dartEdgeInvolution n * τ⁻¹) d) =
        (τ⁻¹ * dartEdgeInvolution n) (dartEdgeInvolution n d) := fun d ↦ by
    simp [Perm.mul_apply, dartEdgeInvolution_apply_apply]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [← isCellularDartRotation_facePerm_iff g n τ,
      isCellularDartRotation_iff_isConnected_and_genus_eq hn,
      isCellularDartRotation_iff_isConnected_and_genus_eq hn]
    have hiso : (dartRibbonGraph n (dartEdgeInvolution n * τ⁻¹)).Iso
        (dartRibbonGraph n (τ⁻¹ * dartEdgeInvolution n)) :=
      { dart := dartEdgeInvolution n
        map_rot := h1
        map_edgeRev := fun _ ↦ rfl }
    exact and_congr hiso.isConnected_iff (by rw [hiso.genus_eq])

theorem dualInv_facePerm_dart (n : ℕ) (σ : Perm (Fin (2 * n))) :
    dartEdgeInvolution n * (σ⁻¹ * dartEdgeInvolution n)⁻¹ = σ := by
  ext i
  simp [Perm.mul_apply, dartEdgeInvolution_apply_apply]

theorem facePerm_dualInv_dart (n : ℕ) (τ : Perm (Fin (2 * n))) :
    (dartEdgeInvolution n * τ⁻¹)⁻¹ * dartEdgeInvolution n = τ := by
  ext i
  simp [Perm.mul_apply, dartEdgeInvolution_apply_apply]

theorem rootedDartRotationEquiv_facePerm_iff (n : ℕ) (σ₁ σ₂ : Perm (Fin (2 * n))) :
    RootedDartRotationEquiv n (σ₁⁻¹ * dartEdgeInvolution n) (σ₂⁻¹ * dartEdgeInvolution n) ↔
      RootedDartRotationEquiv n σ₁ σ₂ := by
  refine ⟨?_, ?_⟩
  · rintro ⟨π, hπ, heq⟩
    refine ⟨π, hπ, ?_⟩
    have h1 : π * (σ₁⁻¹ * dartEdgeInvolution n)⁻¹ = (σ₂⁻¹ * dartEdgeInvolution n)⁻¹ * π := by
      let a := σ₁⁻¹ * dartEdgeInvolution n
      let b := σ₂⁻¹ * dartEdgeInvolution n
      have hba : π * a = b * π := heq
      calc π * a⁻¹
          = (b⁻¹ * b) * (π * a⁻¹) := by simp
        _ = b⁻¹ * ((b * π) * a⁻¹) := by simp [mul_assoc]
        _ = b⁻¹ * ((π * a) * a⁻¹) := by rw [hba]
        _ = b⁻¹ * π := by simp [mul_assoc]
    calc π * σ₁
        = π * (dartEdgeInvolution n * (σ₁⁻¹ * dartEdgeInvolution n)⁻¹) := by
            rw [dualInv_facePerm_dart]
      _ = (π * dartEdgeInvolution n) * (σ₁⁻¹ * dartEdgeInvolution n)⁻¹ := by simp [mul_assoc]
      _ = dartEdgeInvolution n * (π * (σ₁⁻¹ * dartEdgeInvolution n)⁻¹) := by
            rw [hπ.1, mul_assoc]
      _ = (dartEdgeInvolution n * (σ₂⁻¹ * dartEdgeInvolution n)⁻¹) * π := by rw [h1, mul_assoc]
      _ = σ₂ * π := by rw [dualInv_facePerm_dart]
  · rintro ⟨π, hπ, heq⟩
    refine ⟨π, hπ, ?_⟩
    have hinv : π * σ₁⁻¹ = σ₂⁻¹ * π := by
      calc π * σ₁⁻¹
          = σ₂⁻¹ * (σ₂ * π) * σ₁⁻¹ := by simp
        _ = σ₂⁻¹ * (π * σ₁) * σ₁⁻¹ := by rw [heq]
        _ = σ₂⁻¹ * π := by simp [← mul_assoc]
    calc π * (σ₁⁻¹ * dartEdgeInvolution n)
        = (π * σ₁⁻¹) * dartEdgeInvolution n := by simp [mul_assoc]
      _ = σ₂⁻¹ * (π * dartEdgeInvolution n) := by rw [hinv, mul_assoc]
      _ = (σ₂⁻¹ * dartEdgeInvolution n) * π := by rw [hπ.1, mul_assoc]

theorem rootedDartRotationEquiv_dualInv_iff (n : ℕ) (τ₁ τ₂ : Perm (Fin (2 * n))) :
    RootedDartRotationEquiv n (dartEdgeInvolution n * τ₁⁻¹) (dartEdgeInvolution n * τ₂⁻¹) ↔
      RootedDartRotationEquiv n τ₁ τ₂ := by
  have himp := rootedDartRotationEquiv_facePerm_iff n (dartEdgeInvolution n * τ₁⁻¹)
    (dartEdgeInvolution n * τ₂⁻¹)
  simpa only [facePerm_dualInv_dart] using himp.symm

/-- **Poincaré duality bijection** on `RootedOrientableMapClass g n`, sending `[σ]` to
`[σ⁻¹ * dartEdgeInvolution n]` (the rooted Poincaré dual `(M*, r)`) with explicit inverse
`[τ] ↦ [dartEdgeInvolution n * τ⁻¹]`, preserving genus and exchanging vertex and face counts. -/
@[expose]
def dualEquiv (g n : ℕ) : RootedOrientableMapClass g n ≃ RootedOrientableMapClass g n where
  toFun := Quotient.map
    (fun x ↦ ⟨x.1⁻¹ * dartEdgeInvolution n,
      (isCellularDartRotation_facePerm_iff g n x.1).mpr x.2⟩)
    (fun x y h ↦ (rootedDartRotationEquiv_facePerm_iff n x.1 y.1).mpr h)
  invFun := Quotient.map
    (fun x ↦ ⟨dartEdgeInvolution n * x.1⁻¹,
      (isCellularDartRotation_dualInv_iff g n x.1).mpr x.2⟩)
    (fun x y h ↦ (rootedDartRotationEquiv_dualInv_iff n x.1 y.1).mpr h)
  left_inv M := by
    induction M using Quotient.inductionOn with
    | _ x =>
      apply Quotient.sound
      change RootedDartRotationEquiv n
        (dartEdgeInvolution n * (x.1⁻¹ * dartEdgeInvolution n)⁻¹) x.1
      rw [dualInv_facePerm_dart]
      exact RootedDartRotationEquiv.refl x.1
  right_inv M := by
    induction M using Quotient.inductionOn with
    | _ x =>
      apply Quotient.sound
      change RootedDartRotationEquiv n
        ((dartEdgeInvolution n * x.1⁻¹)⁻¹ * dartEdgeInvolution n) x.1
      rw [facePerm_dualInv_dart]
      exact RootedDartRotationEquiv.refl x.1

@[simp]
theorem vertexCount_dualEquiv (g n : ℕ) (M : RootedOrientableMapClass g n) :
    (dualEquiv g n M).vertexCount = M.faceCount := by
  induction M using Quotient.inductionOn with
  | _ x =>
    rcases eq_or_ne n 0 with rfl | hn
    · rfl
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      change (dartRibbonGraph (m + 1) (x.1⁻¹ * dartEdgeInvolution (m + 1))).vertexCount =
        (dartRibbonGraph (m + 1) x.1).faceCount
      have hdual : dartRibbonGraph (m + 1) (x.1⁻¹ * dartEdgeInvolution (m + 1)) =
          (dartRibbonGraph (m + 1) x.1).dual := by
        rw [← facePerm_dartRibbonGraph]
        rfl
      rw [hdual, RibbonGraph.vertexCount_dual]

@[simp]
theorem faceCount_dualEquiv (g n : ℕ) (M : RootedOrientableMapClass g n) :
    (dualEquiv g n M).faceCount = M.vertexCount := by
  induction M using Quotient.inductionOn with
  | _ x =>
    rcases eq_or_ne n 0 with rfl | hn
    · rfl
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      change (dartRibbonGraph (m + 1) (x.1⁻¹ * dartEdgeInvolution (m + 1))).faceCount =
        (dartRibbonGraph (m + 1) x.1).vertexCount
      have hdual : dartRibbonGraph (m + 1) (x.1⁻¹ * dartEdgeInvolution (m + 1)) =
          (dartRibbonGraph (m + 1) x.1).dual := by
        rw [← facePerm_dartRibbonGraph]
        rfl
      rw [hdual, RibbonGraph.faceCount_dual]

@[simp]
theorem vertexCount_dualEquiv_symm (g n : ℕ) (M : RootedOrientableMapClass g n) :
    ((dualEquiv g n).symm M).vertexCount = M.faceCount := by
  have h := faceCount_dualEquiv g n ((dualEquiv g n).symm M)
  rw [(dualEquiv g n).apply_symm_apply] at h
  exact h.symm

@[simp]
theorem faceCount_dualEquiv_symm (g n : ℕ) (M : RootedOrientableMapClass g n) :
    ((dualEquiv g n).symm M).faceCount = M.vertexCount := by
  have h := vertexCount_dualEquiv g n ((dualEquiv g n).symm M)
  rw [(dualEquiv g n).apply_symm_apply] at h
  exact h.symm

end RootedOrientableMapClass

/-! ### 4. Universe-Independent Classification, Free-Action Orbit Formula, and Genus Bound -/

namespace PointedRibbonGraph

/-- Every pointed ribbon graph `P` with `P.map.edgeCount = n` admits a canonical dart numbering
`e : P.map.D ≃ Fin (2 * n)` sending `P.root` to `0` and intertwining `P.map.edgeRev` with
`dartEdgeInvolution n`. -/
theorem exists_canonDartEquiv (P : PointedRibbonGraph.{u}) :
    ∃ e : P.map.D ≃ Fin (2 * P.map.edgeCount),
      e P.root = ⟨0, by have := P.one_le_edgeCount; omega⟩ ∧
        e.permCongr P.map.edgeRev = dartEdgeInvolution P.map.edgeCount := by
  classical
  set n := P.map.edgeCount
  have hn : 0 < n := P.one_le_edgeCount
  have hcardE : Fintype.card P.map.Edge = n := P.map.edgeCount_def.symm
  let eE0 : P.map.Edge ≃ Fin n := Fintype.equivFinOfCardEq hcardE
  let r0 : Fin n := eE0 (P.map.edgeOf P.root)
  let eE : P.map.Edge ≃ Fin n := eE0.trans (Equiv.swap r0 ⟨0, hn⟩)
  have heE_root : eE (P.map.edgeOf P.root) = ⟨0, hn⟩ := by
    simp [eE, r0]
  have hne_rep : ∀ q : P.map.Edge, P.map.edgeOf (Quotient.out q) = q :=
    fun q ↦ Quotient.out_eq q
  let rep : P.map.Edge → P.map.D := fun q ↦
    if q = P.map.edgeOf P.root then P.root else Quotient.out q
  have hrep_edgeOf : ∀ q : P.map.Edge, P.map.edgeOf (rep q) = q := fun q ↦ by
    dsimp only [rep]
    split_ifs with hq
    · exact hq.symm
    · exact hne_rep q
  have hrep_root : rep (P.map.edgeOf P.root) = P.root := by
    simp [rep]
  let φ : Fin n × Bool → P.map.D := fun ⟨k, b⟩ ↦
    let d := rep (eE.symm k)
    if b then P.map.edgeRev d else d
  have hφ_bij : Function.Bijective φ := by
    refine (Fintype.bijective_iff_injective_and_card φ).mpr ⟨?_, ?_⟩
    · rintro ⟨k₁, b₁⟩ ⟨k₂, b₂⟩ heq
      dsimp only [φ] at heq
      have hedge : P.map.edgeOf (if b₁ then P.map.edgeRev (rep (eE.symm k₁))
          else rep (eE.symm k₁)) =
          P.map.edgeOf (if b₂ then P.map.edgeRev (rep (eE.symm k₂))
          else rep (eE.symm k₂)) :=
        congrArg P.map.edgeOf heq
      have h1 : P.map.edgeOf (if b₁ then P.map.edgeRev (rep (eE.symm k₁))
          else rep (eE.symm k₁)) = eE.symm k₁ := by
        cases b₁ <;> simp [hrep_edgeOf]
      have h2 : P.map.edgeOf (if b₂ then P.map.edgeRev (rep (eE.symm k₂))
          else rep (eE.symm k₂)) = eE.symm k₂ := by
        cases b₂ <;> simp [hrep_edgeOf]
      rw [h1, h2] at hedge
      have hk : k₁ = k₂ := eE.symm.injective hedge
      subst hk
      cases b₁ <;> cases b₂
      · rfl
      · exfalso
        exact (P.map.edgeRev_ne _ heq.symm).elim
      · exfalso
        exact (P.map.edgeRev_ne _ heq).elim
      · rfl
    · rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm,
        P.map.two_mul_edgeCount]
  let eFin : P.map.D ≃ Fin (2 * n) :=
    (Equiv.ofBijective φ hφ_bij).symm.trans (dartFinEquiv n).symm
  refine ⟨eFin, ?_, ?_⟩
  · have h0 : φ (⟨0, hn⟩, false) = P.root := by
      dsimp only [φ]
      rw [← heE_root, eE.symm_apply_apply, hrep_root]
      rfl
    have hsym : (Equiv.ofBijective φ hφ_bij).symm P.root = (⟨0, hn⟩, false) :=
      (Equiv.ofBijective φ hφ_bij).injective (by simp [h0])
    change (dartFinEquiv n).symm ((Equiv.ofBijective φ hφ_bij).symm P.root) = ⟨0, by omega⟩
    rw [hsym]
    ext
    simp [dartFinEquiv]
  · ext i
    rw [Equiv.permCongr_apply]
    obtain ⟨p, hp⟩ : ∃ p : Fin n × Bool, eFin (φ p) = i := by
      refine ⟨(dartFinEquiv n) i, ?_⟩
      change (dartFinEquiv n).symm ((Equiv.ofBijective φ hφ_bij).symm (φ (dartFinEquiv n i))) = i
      have hL : (Equiv.ofBijective φ hφ_bij).symm (φ (dartFinEquiv n i)) = dartFinEquiv n i :=
        (Equiv.ofBijective φ hφ_bij).left_inv _
      rw [hL, (dartFinEquiv n).symm_apply_apply]
    have hi : eFin.symm i = φ p := by
      rw [← hp, eFin.symm_apply_apply]
    have hrev : P.map.edgeRev (φ p) = φ (flipBit n p) := by
      rcases p with ⟨k, b⟩
      cases b <;> simp [φ, flipBit, P.map.edgeRev_apply_apply]
    rw [hi, hrev, ← hp]
    have heFin_rev : ∀ q : Fin n × Bool, eFin (φ q) = (dartFinEquiv n).symm q := fun q ↦ by
      change (dartFinEquiv n).symm ((Equiv.ofBijective φ hφ_bij).symm (φ q)) =
        (dartFinEquiv n).symm q
      have hL : (Equiv.ofBijective φ hφ_bij).symm (φ q) = q :=
        (Equiv.ofBijective φ hφ_bij).left_inv q
      rw [hL]
    rw [heFin_rev (flipBit n p), heFin_rev p]
    have hflip := dartFinEquiv_dartEdgeInvolution n ((dartFinEquiv n).symm p)
    rw [(dartFinEquiv n).apply_symm_apply] at hflip
    exact congrArg Fin.val ((dartFinEquiv n).injective (by
      change dartFinEquiv n ((dartFinEquiv n).symm (flipBit n p)) =
        dartFinEquiv n (dartEdgeInvolution n ((dartFinEquiv n).symm p))
      rw [(dartFinEquiv n).apply_symm_apply, hflip]))

/-- **Any two canonical dart numberings differ by a `RootedDartEdgeAut`.** -/
theorem isRootedDartEdgeAut_trans_canonDartEquiv {P : PointedRibbonGraph.{u}}
    (e₁ e₂ : P.map.D ≃ Fin (2 * P.map.edgeCount))
    (hr₁ : e₁ P.root = ⟨0, by have := P.one_le_edgeCount; omega⟩)
    (hr₂ : e₂ P.root = ⟨0, by have := P.one_le_edgeCount; omega⟩)
    (he₁ : e₁.permCongr P.map.edgeRev = dartEdgeInvolution P.map.edgeCount)
    (he₂ : e₂.permCongr P.map.edgeRev = dartEdgeInvolution P.map.edgeCount) :
    IsRootedDartEdgeAut P.map.edgeCount (e₁.symm.trans e₂) := by
  refine ⟨?_, ?_⟩
  · ext i
    rw [Perm.mul_apply, Perm.mul_apply, Equiv.trans_apply, Equiv.trans_apply]
    have h1 := congrArg (fun τ : Perm (Fin (2 * P.map.edgeCount)) ↦ τ i) he₁
    have h2 := congrArg (fun τ : Perm (Fin (2 * P.map.edgeCount)) ↦ τ (e₂ (e₁.symm i))) he₂
    rw [Equiv.permCongr_apply] at h1
    rw [Equiv.permCongr_apply, e₂.symm_apply_apply] at h2
    have h1' : P.map.edgeRev (e₁.symm i) = e₁.symm (dartEdgeInvolution P.map.edgeCount i) :=
      e₁.injective (by rw [← h1, e₁.apply_symm_apply])
    rw [← h2, h1']
  · intro h
    rw [Equiv.trans_apply]
    have hsym : e₁.symm ⟨0, h⟩ = P.root := e₁.injective (by rw [e₁.apply_symm_apply, hr₁])
    rw [hsym, hr₂]

/-- Equivalence classes of pointed ribbon graphs of connected genus-edge type `(g, n)` in
universe `u` (setoid of root-preserving isomorphisms). -/
@[expose] def pointedTypeSetoid (g n : ℕ) :
    Setoid {P : PointedRibbonGraph.{u} //
      P.map.IsConnected ∧ P.map.genus = g ∧ P.map.edgeCount = n} where
  r P Q := Nonempty (P.1.Iso Q.1)
  iseqv :=
    ⟨fun P ↦ ⟨Iso.refl P.1⟩,
     fun ⟨f⟩ ↦ ⟨f.symm⟩,
     fun ⟨f⟩ ⟨g⟩ ↦ ⟨{
       toIso := f.toIso.trans g.toIso
       map_root := by rw [RibbonGraph.Iso.trans_dart_apply, f.map_root, g.map_root] }⟩⟩

/-- Canonical dart numbering `P.map.D ≃ Fin (2 * n)` transported along `P.map.edgeCount = n`. -/
@[expose] noncomputable def canonEquivOfEq {P : PointedRibbonGraph.{u}} {n : ℕ}
    (hnP : P.map.edgeCount = n) :
    {e : P.map.D ≃ Fin (2 * n) //
      (∀ h : 0 < 2 * n, e P.root = ⟨0, h⟩) ∧
        e.permCongr P.map.edgeRev = dartEdgeInvolution n} :=
  let e0 := Classical.choose P.exists_canonDartEquiv
  let he0 := Classical.choose_spec P.exists_canonDartEquiv
  let castFin : Fin (2 * P.map.edgeCount) ≃ Fin (2 * n) :=
    finCongr (congrArg (2 * ·) hnP)
  let e : P.map.D ≃ Fin (2 * n) := e0.trans castFin
  ⟨e,
    fun h ↦ by
      change castFin (e0 P.root) = ⟨0, h⟩
      rw [he0.1]
      rfl,
    by
      have hcomp : e.permCongr P.map.edgeRev =
          castFin.permCongr (e0.permCongr P.map.edgeRev) := by
        ext i
        simp [e, Equiv.permCongr_apply]
      rw [hcomp, he0.2]
      ext i
      simp only [Equiv.permCongr_apply, castFin, finCongr_apply, finCongr_symm]
      simp [dartEdgeInvolution_def]⟩

lemma ribbonGraph_ulift_invariants {n : ℕ} {D' : Type u} [Fintype D'] [DecidableEq D']
    (e : Fin (2 * n) ≃ D') (σ : Perm (Fin (2 * n))) :
    let M' : RibbonGraph.{u} :=
      { D := D'
        fintypeD := inferInstance
        decidableEqD := inferInstance
        rot := e.permCongr σ
        edgeRev := e.permCongr (dartEdgeInvolution n)
        isPerfectMatching_edgeRev :=
          PerfectMatching.isPerfectMatching_permCongr e (isPerfectMatching_dartEdgeInvolution n) }
    (M'.IsConnected ↔ (dartRibbonGraph n σ).IsConnected) ∧
      M'.genus = (dartRibbonGraph n σ).genus ∧
      M'.edgeCount = n := by
  intro M'
  have hV : M'.vertexCount = (dartRibbonGraph n σ).vertexCount := by
    rw [M'.vertexCount_eq_orbitCount, vertexCount_dartRibbonGraph]
    exact Equiv.orbitCount_permCongr e σ
  have hE : M'.edgeCount = n := by
    have h := M'.two_mul_edgeCount
    rw [Fintype.card_congr e.symm, Fintype.card_fin] at h
    omega
  have hF : M'.faceCount = (dartRibbonGraph n σ).faceCount := by
    rw [M'.faceCount_eq_orbitCount_mul, faceCount_dartRibbonGraph]
    have hmul : M'.edgeRev * M'.rot = e.permCongr (dartEdgeInvolution n * σ) :=
      (e.permCongr_mul (dartEdgeInvolution n) σ).symm
    rw [hmul, Equiv.orbitCount_permCongr]
  have hχ : M'.eulerChar = (dartRibbonGraph n σ).eulerChar := by
    rw [M'.eulerChar_def, (dartRibbonGraph n σ).eulerChar_def, hV, hE,
      edgeCount_dartRibbonGraph, hF]
  have hg : M'.genus = (dartRibbonGraph n σ).genus := by
    rw [M'.genus_def, (dartRibbonGraph n σ).genus_def, hχ]
  have hconn : M'.IsConnected ↔ (dartRibbonGraph n σ).IsConnected := by
    rw [M'.isConnected_iff, (dartRibbonGraph n σ).isConnected_iff]
    refine and_congr e.symm.nonempty_congr ?_
    constructor <;> intro hpre
    · refine ⟨fun x y ↦ ?_⟩
      obtain ⟨g, hg⟩ := hpre.exists_smul_eq (e x) (e y)
      have hmap : Subgroup.map e.symm.permCongrHom.toMonoidHom M'.monodromyGroup =
          (dartRibbonGraph n σ).monodromyGroup := by
        rw [M'.monodromyGroup_def, (dartRibbonGraph n σ).monodromyGroup_def, MonoidHom.map_closure,
          Set.image_pair]
        change Subgroup.closure {e.symm.permCongr (e.permCongr σ),
          e.symm.permCongr (e.permCongr (dartEdgeInvolution n))} =
          Subgroup.closure {σ, dartEdgeInvolution n}
        rw [← Equiv.permCongr_symm, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      have hg' : e.symm.permCongr g.1 ∈ (dartRibbonGraph n σ).monodromyGroup :=
        hmap ▸ Subgroup.mem_map_of_mem _ g.2
      refine ⟨⟨e.symm.permCongr g.1, hg'⟩, ?_⟩
      change e.symm (g.1 (e x)) = y
      have hg'' : g.1 (e x) = e y := hg
      rw [hg'']
      exact e.symm_apply_apply y
    · refine ⟨fun x y ↦ ?_⟩
      obtain ⟨g, hg⟩ := hpre.exists_smul_eq (e.symm x) (e.symm y)
      have hmap : Subgroup.map e.permCongrHom.toMonoidHom (dartRibbonGraph n σ).monodromyGroup =
          M'.monodromyGroup := by
        rw [(dartRibbonGraph n σ).monodromyGroup_def, M'.monodromyGroup_def]
        change Subgroup.map e.permCongrHom.toMonoidHom
            (Subgroup.closure {σ, dartEdgeInvolution n}) =
          Subgroup.closure {e.permCongr σ, e.permCongr (dartEdgeInvolution n)}
        rw [MonoidHom.map_closure, Set.image_pair]
        rfl
      have hg' : e.permCongr g.1 ∈ M'.monodromyGroup :=
        hmap ▸ Subgroup.mem_map_of_mem _ g.2
      refine ⟨⟨e.permCongr g.1, hg'⟩, ?_⟩
      change e (g.1 (e.symm x)) = y
      have hg'' : g.1 (e.symm x) = e.symm y := hg
      rw [hg'']
      exact e.apply_symm_apply y
  exact ⟨hconn, hg, hE⟩

lemma ribbonGraph_canon_invariants {P : PointedRibbonGraph.{u}} {n : ℕ}
    (hnP : P.map.edgeCount = n) (e : P.map.D ≃ Fin (2 * n))
    (he_rev : e.permCongr P.map.edgeRev = dartEdgeInvolution n) :
    (P.map.IsConnected ↔ (dartRibbonGraph n (e.permCongr P.map.rot)).IsConnected) ∧
      P.map.genus = (dartRibbonGraph n (e.permCongr P.map.rot)).genus := by
  let σ := e.permCongr P.map.rot
  have hV : (dartRibbonGraph n σ).vertexCount = P.map.vertexCount := by
    rw [vertexCount_dartRibbonGraph, P.map.vertexCount_eq_orbitCount]
    exact Equiv.orbitCount_permCongr e P.map.rot
  have hE : (dartRibbonGraph n σ).edgeCount = P.map.edgeCount := by
    rw [edgeCount_dartRibbonGraph, hnP]
  have hF : (dartRibbonGraph n σ).faceCount = P.map.faceCount := by
    rw [faceCount_dartRibbonGraph, P.map.faceCount_eq_orbitCount_mul, ← he_rev, ← e.permCongr_mul]
    exact Equiv.orbitCount_permCongr e (P.map.edgeRev * P.map.rot)
  have hχ : (dartRibbonGraph n σ).eulerChar = P.map.eulerChar := by
    rw [(dartRibbonGraph n σ).eulerChar_def, P.map.eulerChar_def, hV, hE, hF]
  have hg : P.map.genus = (dartRibbonGraph n σ).genus := by
    rw [P.map.genus_def, (dartRibbonGraph n σ).genus_def, hχ]
  have hconn : P.map.IsConnected ↔ (dartRibbonGraph n σ).IsConnected := by
    rw [P.map.isConnected_iff, (dartRibbonGraph n σ).isConnected_iff]
    refine and_congr e.nonempty_congr ?_
    constructor <;> intro hpre
    · refine ⟨fun x y ↦ ?_⟩
      obtain ⟨g, hg⟩ := hpre.exists_smul_eq (e.symm x) (e.symm y)
      have hmap : Subgroup.map e.permCongrHom.toMonoidHom P.map.monodromyGroup =
          (dartRibbonGraph n σ).monodromyGroup := by
        rw [P.map.monodromyGroup_def, (dartRibbonGraph n σ).monodromyGroup_def,
          MonoidHom.map_closure, Set.image_pair]
        change Subgroup.closure {e.permCongr P.map.rot, e.permCongr P.map.edgeRev} =
          Subgroup.closure {σ, dartEdgeInvolution n}
        rw [he_rev]
      have hg' : e.permCongr g.1 ∈ (dartRibbonGraph n σ).monodromyGroup :=
        hmap ▸ Subgroup.mem_map_of_mem _ g.2
      refine ⟨⟨e.permCongr g.1, hg'⟩, ?_⟩
      change e (g.1 (e.symm x)) = y
      have hg'' : g.1 (e.symm x) = e.symm y := hg
      rw [hg'']
      exact e.apply_symm_apply y
    · refine ⟨fun x y ↦ ?_⟩
      obtain ⟨g, hg⟩ := hpre.exists_smul_eq (e x) (e y)
      have hmap : Subgroup.map e.symm.permCongrHom.toMonoidHom
          (dartRibbonGraph n σ).monodromyGroup = P.map.monodromyGroup := by
        rw [(dartRibbonGraph n σ).monodromyGroup_def, P.map.monodromyGroup_def]
        change Subgroup.map e.symm.permCongrHom.toMonoidHom
            (Subgroup.closure {σ, dartEdgeInvolution n}) =
          Subgroup.closure {P.map.rot, P.map.edgeRev}
        rw [MonoidHom.map_closure, Set.image_pair]
        change Subgroup.closure {e.symm.permCongr (e.permCongr P.map.rot),
          e.symm.permCongr (dartEdgeInvolution n)} =
          Subgroup.closure {P.map.rot, P.map.edgeRev}
        rw [← he_rev, ← Equiv.permCongr_symm, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      have hg' : e.symm.permCongr g.1 ∈ P.map.monodromyGroup :=
        hmap ▸ Subgroup.mem_map_of_mem _ g.2
      refine ⟨⟨e.symm.permCongr g.1, hg'⟩, ?_⟩
      change e.symm (g.1 (e x)) = y
      have hg'' : g.1 (e x) = e y := hg
      rw [hg'']
      exact e.symm_apply_apply y
  exact ⟨hconn, hg⟩

/-- **Universe-independent classification of rooted orientable maps (`n ≥ 1`).** For `n ≥ 1`,
isomorphism classes of connected pointed ribbon graphs of genus `g` and `n` edges in any universe
`u` are in canonical bijection with `RootedOrientableMapClass g n`. -/
@[expose] noncomputable def equivRootedOrientableMapClass (g : ℕ) {n : ℕ} (hn : 0 < n) :
    Quotient (pointedTypeSetoid.{u} g n) ≃ RootedOrientableMapClass g n := by
  classical
  let liftMap :
      {P : PointedRibbonGraph.{u} //
        P.map.IsConnected ∧ P.map.genus = g ∧ P.map.edgeCount = n} →
      {σ : Perm (Fin (2 * n)) // IsCellularDartRotation g n σ} := fun P ↦
    let ce := canonEquivOfEq P.2.2.2
    let σ : Perm (Fin (2 * n)) := ce.1.permCongr P.1.map.rot
    have hinv := ribbonGraph_canon_invariants P.2.2.2 ce.1 ce.2.2
    have hcell : IsCellularDartRotation g n σ := by
      rw [isCellularDartRotation_iff_isConnected_and_genus_eq hn.ne']
      exact ⟨hinv.1.mp P.2.1, hinv.2.symm.trans P.2.2.1⟩
    ⟨σ, hcell⟩
  have hcompat : ∀ P Q, (pointedTypeSetoid.{u} g n).r P Q →
      RootedDartRotationEquiv n (liftMap P).1 (liftMap Q).1 := by
    rintro ⟨P, hP⟩ ⟨Q, hQ⟩ ⟨f⟩
    let ceP := canonEquivOfEq hP.2.2
    let ceQ := canonEquivOfEq hQ.2.2
    let π : Perm (Fin (2 * n)) := ceP.1.symm.trans (f.toIso.dart.trans ceQ.1)
    refine ⟨π, ⟨?_, ?_⟩, ?_⟩
    · ext i
      rw [Perm.mul_apply, Perm.mul_apply]
      dsimp only [π]
      rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.trans_apply, Equiv.trans_apply]
      have h1 : P.map.edgeRev (ceP.1.symm i) = ceP.1.symm (dartEdgeInvolution n i) :=
        ceP.1.injective (by
          rw [← Equiv.permCongr_apply ceP.1 P.map.edgeRev, ceP.2.2, ceP.1.apply_symm_apply])
      have h2 : ceQ.1 (Q.map.edgeRev (f.toIso.dart (ceP.1.symm i))) =
          dartEdgeInvolution n (ceQ.1 (f.toIso.dart (ceP.1.symm i))) := by
        have h2' := congrArg (fun τ : Perm (Fin (2 * n)) ↦ τ (ceQ.1 (f.toIso.dart (ceP.1.symm i))))
          ceQ.2.2
        simpa [Equiv.permCongr_apply] using h2'
      have h3 : f.toIso.dart (P.map.edgeRev (ceP.1.symm i)) =
          Q.map.edgeRev (f.toIso.dart (ceP.1.symm i)) :=
        f.toIso.map_edgeRev (ceP.1.symm i)
      rw [← h3, h1] at h2
      exact congrArg Fin.val h2
    · intro h
      dsimp only [π]
      rw [Equiv.trans_apply, Equiv.trans_apply]
      have hsym : ceP.1.symm ⟨0, h⟩ = P.root :=
        ceP.1.injective (by rw [ceP.1.apply_symm_apply, ceP.2.1 h])
      rw [hsym, f.map_root, ceQ.2.1 h]
    · ext i
      rw [Perm.mul_apply, Perm.mul_apply]
      change (ceQ.1 (f.toIso.dart (ceP.1.symm ((ceP.1.permCongr P.map.rot) i)))).1 =
        ((ceQ.1.permCongr Q.map.rot) (ceQ.1 (f.toIso.dart (ceP.1.symm i)))).1
      rw [Equiv.permCongr_apply, Equiv.permCongr_apply, ceP.1.symm_apply_apply,
        ceQ.1.symm_apply_apply, f.toIso.map_rot]
  let toFun : Quotient (pointedTypeSetoid.{u} g n) → RootedOrientableMapClass g n :=
    Quotient.lift (fun P ↦ Quotient.mk (rootedDartRotationSetoid g n) (liftMap P))
      (fun P Q h ↦ Quotient.sound (hcompat P Q h))
  let uliftPointed : {σ : Perm (Fin (2 * n)) // IsCellularDartRotation g n σ} →
      {P : PointedRibbonGraph.{u} // P.map.IsConnected ∧ P.map.genus = g ∧ P.map.edgeCount = n} :=
    fun x ↦
      let eUL : Fin (2 * n) ≃ ULift.{u, 0} (Fin (2 * n)) := Equiv.ulift.symm
      let M' : RibbonGraph.{u} :=
        { D := ULift.{u, 0} (Fin (2 * n))
          fintypeD := inferInstance
          decidableEqD := inferInstance
          rot := eUL.permCongr x.1
          edgeRev := eUL.permCongr (dartEdgeInvolution n)
          isPerfectMatching_edgeRev :=
            PerfectMatching.isPerfectMatching_permCongr eUL
              (isPerfectMatching_dartEdgeInvolution n) }
      let hinv := ribbonGraph_ulift_invariants eUL x.1
      let hcg := (isCellularDartRotation_iff_isConnected_and_genus_eq hn.ne' x.1).mp x.2
      ⟨⟨M', eUL ⟨0, by omega⟩⟩, hinv.1.mpr hcg.1, hinv.2.1.trans hcg.2, hinv.2.2⟩
  let invFun : RootedOrientableMapClass g n → Quotient (pointedTypeSetoid.{u} g n) :=
    Quotient.lift (fun x ↦ Quotient.mk (pointedTypeSetoid.{u} g n) (uliftPointed x))
      (fun x y ⟨π, hπ, heq⟩ ↦ Quotient.sound ⟨by
        let eUL : Fin (2 * n) ≃ ULift.{u, 0} (Fin (2 * n)) := Equiv.ulift.symm
        refine
          { toIso :=
              { dart := eUL.symm.trans (π.trans eUL)
                map_rot := fun d ↦ by
                  change eUL (π (eUL.symm (eUL.permCongr x.1 d))) =
                    eUL.permCongr y.1 (eUL (π (eUL.symm d)))
                  simp only [Equiv.permCongr_apply, eUL.symm_apply_apply]
                  exact congrArg eUL (congrArg (fun τ : Perm (Fin (2 * n)) ↦ τ (eUL.symm d)) heq)
                map_edgeRev := fun d ↦ by
                  change eUL (π (eUL.symm (eUL.permCongr (dartEdgeInvolution n) d))) =
                    eUL.permCongr (dartEdgeInvolution n) (eUL (π (eUL.symm d)))
                  simp only [Equiv.permCongr_apply, eUL.symm_apply_apply]
                  exact congrArg eUL
                    (congrArg (fun τ : Perm (Fin (2 * n)) ↦ τ (eUL.symm d)) hπ.1) }
            map_root := by
              change eUL (π (eUL.symm (eUL ⟨0, by omega⟩))) = eUL ⟨0, by omega⟩
              rw [eUL.symm_apply_apply, hπ.2 (by omega)] }⟩)
  refine ⟨toFun, invFun, ?_, ?_⟩
  · intro q
    induction q using Quotient.inductionOn with
    | _ P =>
      apply Quotient.sound
      change Nonempty ((uliftPointed (liftMap P)).1.Iso P.1)
      let ceP := canonEquivOfEq P.2.2.2
      let eUL : Fin (2 * n) ≃ ULift.{u, 0} (Fin (2 * n)) := Equiv.ulift.symm
      exact ⟨{
        toIso :=
          { dart := eUL.symm.trans ceP.1.symm
            map_rot := fun d ↦ by
              change ceP.1.symm (eUL.symm (eUL.permCongr (ceP.1.permCongr P.1.map.rot) d)) =
                P.1.map.rot (ceP.1.symm (eUL.symm d))
              simp [Equiv.permCongr_apply]
            map_edgeRev := fun d ↦ by
              change ceP.1.symm (eUL.symm (eUL.permCongr (dartEdgeInvolution n) d)) =
                P.1.map.edgeRev (ceP.1.symm (eUL.symm d))
              have hrev := congrArg (fun τ : Perm (Fin (2 * n)) ↦
                ceP.1.symm (τ (eUL.symm d))) ceP.2.2
              simpa [Equiv.permCongr_apply] using hrev.symm }
        map_root := by
          change ceP.1.symm (eUL.symm (eUL ⟨0, by omega⟩)) = P.1.root
          rw [eUL.symm_apply_apply]
          exact ceP.1.symm_apply_eq.mpr (ceP.2.1 (by omega)).symm }⟩
  · intro q
    induction q using Quotient.inductionOn with
    | _ x =>
      apply Quotient.sound
      let eUL : Fin (2 * n) ≃ ULift.{u, 0} (Fin (2 * n)) := Equiv.ulift.symm
      let P := uliftPointed x
      let ceP := canonEquivOfEq P.2.2.2
      let π : Perm (Fin (2 * n)) := ceP.1.symm.trans eUL.symm
      refine ⟨π, ⟨?_, ?_⟩, ?_⟩
      · ext i
        rw [Perm.mul_apply, Perm.mul_apply]
        change (eUL.symm (ceP.1.symm (dartEdgeInvolution n i))).1 =
          (dartEdgeInvolution n (eUL.symm (ceP.1.symm i))).1
        have hrev := congrArg (fun τ : Perm (Fin (2 * n)) ↦ τ i) ceP.2.2
        have hrev' : P.1.map.edgeRev (ceP.1.symm i) =
            ceP.1.symm (dartEdgeInvolution n i) :=
          ceP.1.injective (by
            rw [ceP.1.apply_symm_apply, ← Equiv.permCongr_apply ceP.1 P.1.map.edgeRev]
            exact hrev)
        have hev : eUL.symm (P.1.map.edgeRev (ceP.1.symm i)) =
            dartEdgeInvolution n (eUL.symm (ceP.1.symm i)) := by
          change eUL.symm ((eUL.permCongr (dartEdgeInvolution n)) (ceP.1.symm i)) =
            dartEdgeInvolution n (eUL.symm (ceP.1.symm i))
          simp [Equiv.permCongr_apply]
        rw [← hrev', hev]
      · intro _
        change eUL.symm (ceP.1.symm ⟨0, by omega⟩) = ⟨0, by omega⟩
        have hsym : ceP.1.symm ⟨0, by omega⟩ = P.1.root :=
          ceP.1.symm_apply_eq.mpr (ceP.2.1 (by omega)).symm
        rw [hsym]
        change eUL.symm (eUL ⟨0, by omega⟩) = ⟨0, by omega⟩
        rw [eUL.symm_apply_apply]
      · ext i
        rw [Perm.mul_apply, Perm.mul_apply]
        change (eUL.symm (ceP.1.symm ((liftMap P).1 i))).1 =
          (x.1 (eUL.symm (ceP.1.symm i))).1
        have hlift : (liftMap P).1 i = ceP.1 (P.1.map.rot (ceP.1.symm i)) := rfl
        have hrot : ∀ d, eUL.symm (P.1.map.rot d) = x.1 (eUL.symm d) := fun d ↦ by
          change eUL.symm ((eUL.permCongr x.1) d) = x.1 (eUL.symm d)
          simp [Equiv.permCongr_apply]
        rw [hlift, ceP.1.symm_apply_apply, hrot]

end PointedRibbonGraph

/-- **Free-action orbit-counting identity.** Since `RootedDartEdgeAut n` acts freely by
conjugation on cellular genus-`g` dart rotations via `PointedRibbonGraph.aut_eq_refl`, the number
of labeled cellular genus-`g` rotations equals
`rootedOrientableMapCount g n * (2 ^ (n - 1) * (n - 1)!)`. -/
theorem rootedOrientableMapCount_mul_autCard_eq (g n : ℕ) :
    rootedOrientableMapCount g n * (2 ^ (n - 1) * (n - 1).factorial) =
      Nat.card {σ : Perm (Fin (2 * n)) // IsCellularDartRotation g n σ} := by
  classical
  let _ : Fintype {σ : Perm (Fin (2 * n)) // IsCellularDartRotation g n σ} := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, ← card_rootedDartEdgeAut n, rootedOrientableMapCount_def,
    ← Fintype.card_prod]
  let outOf : RootedOrientableMapClass g n →
      {σ : Perm (Fin (2 * n)) // IsCellularDartRotation g n σ} := Quotient.out
  let f : RootedOrientableMapClass g n × RootedDartEdgeAut n →
      {σ : Perm (Fin (2 * n)) // IsCellularDartRotation g n σ} := fun q ↦
    ⟨q.2.1 * (outOf q.1).1 * q.2.1⁻¹,
      (RootedDartRotationEquiv.isCellularDartRotation_iff g
        ⟨q.2.1, q.2.2, by simp [mul_assoc]⟩).mp (outOf q.1).2⟩
  refine Fintype.card_of_bijective (f := f) ⟨?_, ?_⟩
  · rintro ⟨M₁, ⟨π₁, hπ₁⟩⟩ ⟨M₂, ⟨π₂, hπ₂⟩⟩ heq
    have hval : π₁ * (outOf M₁).1 * π₁⁻¹ = π₂ * (outOf M₂).1 * π₂⁻¹ :=
      congrArg Subtype.val heq
    have hcomm12 : (π₂⁻¹ * π₁) * (outOf M₁).1 = (outOf M₂).1 * (π₂⁻¹ * π₁) := by
      calc (π₂⁻¹ * π₁) * (outOf M₁).1
          = π₂⁻¹ * (π₁ * (outOf M₁).1 * π₁⁻¹) * π₁ := by simp [mul_assoc]
        _ = π₂⁻¹ * (π₂ * (outOf M₂).1 * π₂⁻¹) * π₁ := by rw [hval]
        _ = (outOf M₂).1 * (π₂⁻¹ * π₁) := by simp [mul_assoc]
    have hM : M₁ = M₂ := by
      rw [← Quotient.out_eq M₁, ← Quotient.out_eq M₂]
      exact Quotient.sound ⟨π₂⁻¹ * π₁, hπ₂.inv.mul hπ₁, hcomm12⟩
    subst hM
    rcases eq_or_ne n 0 with rfl | hn
    · exact Prod.ext rfl (Subtype.ext (Equiv.ext fun x ↦ Fin.elim0 x))
    · have hpn := Nat.pos_of_ne_zero hn
      let P : PointedRibbonGraph.{0} := pointedDartRibbonGraph hpn (outOf M₁).1
      have hconn : P.map.IsConnected := (outOf M₁).2.isConnected hn
      have hprod := hπ₂.inv.mul hπ₁
      let φ : P.Iso P :=
        { toIso :=
            { dart := π₂⁻¹ * π₁
              map_rot := fun d ↦ by
                change (π₂⁻¹ * π₁) ((outOf M₁).1 d) = (outOf M₁).1 ((π₂⁻¹ * π₁) d)
                exact congrArg (fun τ : Perm (Fin (2 * n)) ↦ τ d) hcomm12
              map_edgeRev := fun d ↦ by
                change (π₂⁻¹ * π₁) (dartEdgeInvolution n d) =
                  dartEdgeInvolution n ((π₂⁻¹ * π₁) d)
                exact congrArg (fun τ : Perm (Fin (2 * n)) ↦ τ d) hprod.1 }
          map_root := hprod.2 (by omega) }
      have h1 : π₂⁻¹ * π₁ = 1 := by
        have hdart := congrArg (fun ψ : P.Iso P ↦ ψ.toIso.dart) (P.aut_eq_refl hconn φ)
        ext i
        have hi := congrArg (fun τ : P.map.D ≃ P.map.D ↦ τ i) hdart
        have hL : φ.toIso.dart i = (π₂⁻¹ * π₁) i := rfl
        have hR : (PointedRibbonGraph.Iso.refl P).toIso.dart i = i :=
          PointedRibbonGraph.Iso.refl_dart_apply P i
        rw [hL, hR] at hi
        exact congrArg Fin.val hi
      exact Prod.ext rfl (Subtype.ext (inv_mul_eq_one.mp h1).symm)
  · intro x
    let M : RootedOrientableMapClass g n := Quotient.mk (rootedDartRotationSetoid g n) x
    rcases Quotient.exact (Quotient.out_eq M) with ⟨π, hπ, heq⟩
    refine ⟨(M, ⟨π, hπ⟩), Subtype.ext ?_⟩
    change π * (outOf M).1 * π⁻¹ = x.1
    rw [heq, mul_assoc, mul_inv_cancel, mul_one]

/-- **Topological genus threshold.** For any genus `g` and edge count `n < 2 * g`, there are no
rooted orientable maps (`rootedOrientableMapCount g n = 0`). -/
theorem rootedOrientableMapCount_eq_zero_of_lt_two_mul {g n : ℕ} (hgn : n < 2 * g) :
    rootedOrientableMapCount g n = 0 := by
  rw [rootedOrientableMapCount_def, Fintype.card_eq_zero_iff]
  exact ⟨fun M ↦ Quotient.inductionOn M fun x ↦
    not_isCellularDartRotation_of_lt_two_mul hgn x.1 x.2⟩

end CanonicalDartModel

end PaperLib.RootedMap
