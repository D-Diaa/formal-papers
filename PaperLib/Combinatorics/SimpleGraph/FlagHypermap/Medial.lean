module

public import PaperLib.Combinatorics.SimpleGraph.FlagHypermap.Basic
public import TauCeti.Combinatorics.Graph.Serre.Basic

/-!
# Medial Maps of Flag Hypermaps and Underlying Serre Graphs

This module constructs the **medial map** `H.medial` of a flag-model hypermap
`H : PaperLib.FlagHypermap X` on the doubled flag type `X × Bool` (where `true` encodes the black
layer $\mathsf{b}$ and `false` encodes the white layer $\mathsf{w}$), proves the half-edge
bijection `X ≃ H.medial.Tau2Edge`, characterizes all medial cell orbits and valences, proves the
cell equivalences with `H.Hyperedge`, `H.Tau1Edge`, and `H.Vertex ⊕ H.Face` (including the
black/white face checkerboard coloring across `H.medial.tau2`), and constructs the underlying
Serre graph `H.medialSerreGraph` with its orientation characterization, proved under standard Lean
axioms.

## Main definitions

* `PaperLib.FlagHypermap.medialTau0`, `PaperLib.FlagHypermap.medialTau1`,
  `PaperLib.FlagHypermap.medialTau2`, `PaperLib.FlagHypermap.medial`: the medial involutions and
  medial flag hypermap on `X × Bool`.
* `PaperLib.FlagHypermap.medialHalfEdgeEquiv`: the half-edge bijection `X ≃ H.medial.Tau2Edge`.
* `PaperLib.FlagHypermap.medialVertexEquiv`, `PaperLib.FlagHypermap.medialEdgeEquiv`,
  `PaperLib.FlagHypermap.medialFaceEquiv`: canonical cell correspondences with `H.Hyperedge`,
  `H.Tau1Edge`, and `H.Vertex ⊕ H.Face`.
* `PaperLib.FlagHypermap.medialSerreGraph`: the underlying Serre graph of `H.medial`.

## Main results

* `PaperLib.FlagHypermap.medial_vertexOf_eq_iff`,
  `PaperLib.FlagHypermap.medial_hyperedgeOf_eq_iff`,
  `PaperLib.FlagHypermap.medial_faceOf_eq_iff`,
  `PaperLib.FlagHypermap.commute_medial_tau0_tau2`,
  `PaperLib.FlagHypermap.medial_tau0_ne_tau2`,
  `PaperLib.FlagHypermap.hyperedgeFlagCount_medial_eq_four`,
  `PaperLib.FlagHypermap.hyperedgeValence_medial_eq_two`,
  `PaperLib.FlagHypermap.isConnected_medial_iff`: medial orbit structure, 4-flag hyperedges, and
  connectedness equivalence.
* `PaperLib.FlagHypermap.vertexFlagCount_medialVertexEquiv`,
  `PaperLib.FlagHypermap.vertexValence_medialVertexEquiv`,
  `PaperLib.FlagHypermap.isEulerian_medial`,
  `PaperLib.FlagHypermap.exists_face_sign_medial`,
  `PaperLib.FlagHypermap.eulerChar_medial`: vertex valences, Eulerianness, checkerboard face
  coloring, and Euler characteristic.
* `PaperLib.FlagHypermap.isOrientation_medialSerreGraph_iff`: orientation characterization for
  `H.medialSerreGraph`.

## Implementation notes

The companion exposition and bibliographic annotations live at and
`annotations/PaperLib/Combinatorics/SimpleGraph/FlagHypermap/Medial.jsonl`.

## References

* T. R. S. Walsh, *Hypermaps versus bipartite maps*, J. Combin. Theory Ser. B **18** (1975),
  155–163, `doi:10.1016/0095-8956(75)90042-8`.
* R. P. Bryant and D. Singerman, *Foundations of the theory of maps on surfaces with boundary*,
  Quart. J. Math. **36** (1985), 17–41, `doi:10.1093/qmath/36.1.17`.
* B. Mohar and C. Thomassen, *Graphs on Surfaces*, Johns Hopkins University Press, 2001,
  `doi:10.56021/9780801866890`.
* S. K. Lando and A. K. Zvonkin, *Graphs on Surfaces and Their Applications*, Springer, 2004,
  `doi:10.1007/978-3-540-38361-1`.
* S. Chmutov, *Generalized duality for graphs on surfaces and the signed Bollobás–Riordan
  polynomial*, J. Combin. Theory Ser. B (2009), `doi:10.1016/j.jctb.2008.09.007`.
* J. A. Ellis-Monaghan and I. Moffatt, *Graphs on Surfaces*, Springer, 2013,
  `doi:10.1007/978-1-4614-6971-1`.
-/

public section
open TauCeti
namespace PaperLib.FlagHypermap

universe u

/-! ### Medial involutions and the medial flag hypermap -/

section MedialDef

/-- The `2`-involution `(x, c) ↦ (x, !c)` on doubled flags `X × Bool`, independent of the
hypermap structure. -/
def medialTau2 (X : Type u) : Equiv.Perm (X × Bool) where
  toFun p := (p.1, !p.2)
  invFun p := (p.1, !p.2)
  left_inv p := Prod.ext rfl (Bool.not_not p.2)
  right_inv p := Prod.ext rfl (Bool.not_not p.2)

@[simp] theorem medialTau2_apply {X : Type u} (p : X × Bool) :
    medialTau2 X p = (p.1, !p.2) := (rfl)

@[simp] theorem medialTau2_inv (X : Type u) : (medialTau2 X)⁻¹ = medialTau2 X := (rfl)

/-- `medialTau2 X` is a fixed-point-free involution on `X × Bool`. -/
theorem isPerfectMatching_medialTau2 (X : Type u) : IsPerfectMatching (medialTau2 X) :=
  isPerfectMatching_iff.mpr
    ⟨fun ⟨x, c⟩ ↦ by simp, fun ⟨x, c⟩ h ↦ Bool.not_ne_self c (congrArg Prod.snd h)⟩

variable {X : Type u} (H : FlagHypermap X)

/-- The medial `0`-involution `(x, c) ↦ (H.tau1 x, c)` on `X × Bool`. -/
def medialTau0 : Equiv.Perm (X × Bool) where
  toFun p := (H.tau1 p.1, p.2)
  invFun p := (H.tau1 p.1, p.2)
  left_inv p := Prod.ext (H.tau1_apply_tau1 p.1) rfl
  right_inv p := Prod.ext (H.tau1_apply_tau1 p.1) rfl

@[simp] theorem medialTau0_apply (p : X × Bool) : H.medialTau0 p = (H.tau1 p.1, p.2) := (rfl)

@[simp] theorem medialTau0_inv : H.medialTau0⁻¹ = H.medialTau0 := (rfl)

/-- `H.medialTau0` is a fixed-point-free involution on `X × Bool`. -/
theorem isPerfectMatching_medialTau0 : IsPerfectMatching H.medialTau0 :=
  isPerfectMatching_iff.mpr
    ⟨fun ⟨x, c⟩ ↦ by simp, fun ⟨x, c⟩ h ↦ H.tau1_ne x (congrArg Prod.fst h)⟩

/-- The medial `1`-involution on `X × Bool`, acting as `H.tau2` on the black layer (`true`) and
as `H.tau0` on the white layer (`false`). -/
def medialTau1 : Equiv.Perm (X × Bool) where
  toFun p := (if p.2 then H.tau2 p.1 else H.tau0 p.1, p.2)
  invFun p := (if p.2 then H.tau2 p.1 else H.tau0 p.1, p.2)
  left_inv p := by rcases p with ⟨x, b⟩; cases b <;> simp
  right_inv p := by rcases p with ⟨x, b⟩; cases b <;> simp

theorem medialTau1_apply (p : X × Bool) :
    H.medialTau1 p = (if p.2 then H.tau2 p.1 else H.tau0 p.1, p.2) := (rfl)

@[simp] theorem medialTau1_true (x : X) : H.medialTau1 (x, true) = (H.tau2 x, true) := (rfl)

@[simp] theorem medialTau1_false (x : X) : H.medialTau1 (x, false) = (H.tau0 x, false) := (rfl)

@[simp] theorem medialTau1_snd (p : X × Bool) : (H.medialTau1 p).2 = p.2 := (rfl)

@[simp] theorem medialTau1_inv : H.medialTau1⁻¹ = H.medialTau1 := (rfl)

/-- `H.medialTau1` is a fixed-point-free involution on `X × Bool`. -/
theorem isPerfectMatching_medialTau1 : IsPerfectMatching H.medialTau1 := by
  refine isPerfectMatching_iff.mpr ⟨fun ⟨x, c⟩ ↦ by cases c <;> simp, fun ⟨x, c⟩ h ↦ ?_⟩
  cases c
  · exact H.tau0_ne x (congrArg Prod.fst h)
  · exact H.tau2_ne x (congrArg Prod.fst h)

/-- The medial flag-model hypermap `M(H)` on `X × Bool`, with `true` as the black layer and
`false` as the white layer. -/
def medial : FlagHypermap (X × Bool) where
  tau0 := H.medialTau0
  tau1 := H.medialTau1
  tau2 := medialTau2 X
  isPerfectMatching_tau0 := H.isPerfectMatching_medialTau0
  isPerfectMatching_tau1 := H.isPerfectMatching_medialTau1
  isPerfectMatching_tau2 := isPerfectMatching_medialTau2 X

@[simp] theorem medial_tau0 : H.medial.tau0 = H.medialTau0 := (rfl)

@[simp] theorem medial_tau1 : H.medial.tau1 = H.medialTau1 := (rfl)

@[simp] theorem medial_tau2 : H.medial.tau2 = medialTau2 X := (rfl)

end MedialDef

/-! ### Half-edge bijection and medial orbit structure -/

section Structure

variable {X : Type u} (H : FlagHypermap X)

private theorem closure_invariant {α β : Type*} {S : Set (Equiv.Perm α)} (q : α → β)
    (hq : ∀ f ∈ S, ∀ x : α, q (f x) = q x) {g : Equiv.Perm α}
    (hg : g ∈ Subgroup.closure S) (x : α) : q (g x) = q x := by
  induction hg using Subgroup.closure_induction generalizing x with
  | mem f hf => exact hq f hf x
  | one => rfl
  | mul a b _ _ iha ihb => exact (iha (b x)).trans (ihb x)
  | inv a _ iha => simpa using (iha (a⁻¹ x)).symm

/-- The canonical half-edge bijection `X ≃ H.medial.Tau2Edge` sending a flag `x` to the medial
`2`-edge `{(x, true), (x, false)}`. -/
def medialHalfEdgeEquiv : X ≃ H.medial.Tau2Edge where
  toFun x := H.medial.tau2EdgeOf (x, true)
  invFun := Quotient.lift (fun p : X × Bool ↦ p.1) fun p q h ↦ by
    rcases (H.medial.involutive_tau2.sameCycle_iff p q).mp h with rfl | rfl
    · rfl
    · simp
  left_inv _ := rfl
  right_inv e := by
    obtain ⟨⟨x, c⟩, rfl⟩ := H.medial.tau2EdgeOf_surjective e
    cases c
    · exact H.medial.tau2EdgeOf_tau2 (x, false)
    · rfl

@[simp] theorem medialHalfEdgeEquiv_apply (x : X) :
    H.medialHalfEdgeEquiv x = H.medial.tau2EdgeOf (x, true) := (rfl)

@[simp] theorem medialHalfEdgeEquiv_symm_tau2EdgeOf (p : X × Bool) :
    H.medialHalfEdgeEquiv.symm (H.medial.tau2EdgeOf p) = p.1 := (rfl)

private theorem medial_vertexOf_snd (x : X) (b c : Bool) :
    H.medial.vertexOf (x, b) = H.medial.vertexOf (x, c) := by
  cases b <;> cases c
  · rfl
  · exact (H.medial.vertexOf_tau2 (x, false)).symm
  · exact H.medial.vertexOf_tau2 (x, false)
  · rfl

/-- Two medial flags share a medial vertex iff their first coordinates share a hyperedge in `H`. -/
theorem medial_vertexOf_eq_iff {x y : X} {b c : Bool} :
    H.medial.vertexOf (x, b) = H.medial.vertexOf (y, c) ↔ H.hyperedgeOf x = H.hyperedgeOf y := by
  constructor
  · intro h
    rw [H.medial.vertexOf_eq_iff_orbitRel, _root_.MulAction.orbitRel_apply,
      _root_.MulAction.mem_orbit_iff] at h
    rcases h with ⟨⟨g, hg⟩, hgx⟩
    rw [H.medial.vertexGroup_def] at hg
    have hinv := closure_invariant (fun p : X × Bool ↦ H.hyperedgeOf p.1) (fun f hf p ↦ by
      rcases Set.mem_insert_iff.mp hf with rfl | hf
      · rcases p with ⟨z, d⟩; cases d <;> simp
      · rw [Set.mem_singleton_iff.mp hf]; simp) hg (y, c)
    have hgx' : g (y, c) = (x, b) := hgx
    simpa [hgx'] using hinv
  · intro h
    rw [H.hyperedgeOf_eq_iff_orbitRel, _root_.MulAction.orbitRel_apply,
      _root_.MulAction.mem_orbit_iff] at h
    rcases h with ⟨⟨g, hg⟩, hgx⟩
    rw [H.edgeGroup_def] at hg
    have hinv := closure_invariant (fun z : X ↦ H.medial.vertexOf (z, true)) (fun f hf z ↦ by
      rcases Set.mem_insert_iff.mp hf with rfl | hf
      · rw [medial_vertexOf_snd H (H.tau0 z) true false]
        simpa [← H.medial.vertexOf_tau1 (z, false)] using medial_vertexOf_snd H z false true
      · rw [Set.mem_singleton_iff.mp hf]
        simpa using H.medial.vertexOf_tau1 (z, true)) hg y
    have hgx' : g y = x := hgx
    rw [hgx'] at hinv
    exact (medial_vertexOf_snd H x b true).trans (hinv.trans (medial_vertexOf_snd H y true c))

private theorem medial_hyperedgeOf_snd (x : X) (b c : Bool) :
    H.medial.hyperedgeOf (x, b) = H.medial.hyperedgeOf (x, c) := by
  cases b <;> cases c
  · rfl
  · exact (H.medial.hyperedgeOf_tau2 (x, false)).symm
  · exact H.medial.hyperedgeOf_tau2 (x, false)
  · rfl

/-- Two medial flags share a medial hyperedge iff their first coordinates share a `1`-edge in
`H`. -/
theorem medial_hyperedgeOf_eq_iff {x y : X} {b c : Bool} :
    H.medial.hyperedgeOf (x, b) = H.medial.hyperedgeOf (y, c) ↔
      H.tau1EdgeOf x = H.tau1EdgeOf y := by
  constructor
  · intro h
    rw [H.medial.hyperedgeOf_eq_iff_orbitRel, _root_.MulAction.orbitRel_apply,
      _root_.MulAction.mem_orbit_iff] at h
    rcases h with ⟨⟨g, hg⟩, hgx⟩
    rw [H.medial.edgeGroup_def] at hg
    have hinv := closure_invariant (fun p : X × Bool ↦ H.tau1EdgeOf p.1) (fun f hf p ↦ by
      rcases Set.mem_insert_iff.mp hf with rfl | hf
      · simp
      · rw [Set.mem_singleton_iff.mp hf]; simp) hg (y, c)
    have hgx' : g (y, c) = (x, b) := hgx
    simpa [hgx'] using hinv
  · intro h
    rw [H.tau1EdgeOf_eq_tau1EdgeOf_iff] at h
    rcases h with rfl | rfl
    · exact medial_hyperedgeOf_snd H x b c
    · have h0 : H.medial.hyperedgeOf (H.tau1 y, b) = H.medial.hyperedgeOf (y, b) :=
        H.medial.hyperedgeOf_tau0 (y, b)
      exact h0.trans (medial_hyperedgeOf_snd H y b c)

/-- Two medial flags share a medial face iff they lie on the same `Bool` layer and their first
coordinates share a vertex in `H` (when `true`, black layer) or a face in `H` (when `false`,
white layer). -/
theorem medial_faceOf_eq_iff {x y : X} {b c : Bool} :
    H.medial.faceOf (x, b) = H.medial.faceOf (y, c) ↔
      b = c ∧ (if b then H.vertexOf x = H.vertexOf y else H.faceOf x = H.faceOf y) := by
  constructor
  · intro h
    rw [H.medial.faceOf_eq_iff_orbitRel, _root_.MulAction.orbitRel_apply,
      _root_.MulAction.mem_orbit_iff] at h
    rcases h with ⟨⟨g, hg⟩, hgx⟩
    rw [H.medial.faceGroup_def] at hg
    let q : X × Bool → H.Vertex ⊕ H.Face := fun p ↦
      if p.2 then .inl (H.vertexOf p.1) else .inr (H.faceOf p.1)
    have hinv := closure_invariant q (fun f hf p ↦ by
      rcases Set.mem_insert_iff.mp hf with rfl | hf
      · rcases p with ⟨z, d⟩; cases d <;> simp [q]
      · rw [Set.mem_singleton_iff.mp hf]; rcases p with ⟨z, d⟩; cases d <;> simp [q]) hg (y, c)
    have hgx' : g (y, c) = (x, b) := hgx
    change q (g (y, c)) = q (y, c) at hinv
    rw [hgx'] at hinv
    cases b <;> cases c
    · simp only [q, Bool.false_eq_true, ↓reduceIte, Sum.inr.injEq] at hinv
      exact ⟨rfl, by simp only [Bool.false_eq_true, ↓reduceIte, hinv]⟩
    · simp only [q, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at hinv
    · simp only [q, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at hinv
    · simp only [q, ↓reduceIte, Sum.inl.injEq] at hinv
      exact ⟨rfl, by simp only [↓reduceIte, hinv]⟩
  · rintro ⟨rfl, h⟩
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte] at h
      rw [H.faceOf_eq_iff_orbitRel, _root_.MulAction.orbitRel_apply,
        _root_.MulAction.mem_orbit_iff] at h
      rcases h with ⟨⟨g, hg⟩, hgx⟩
      rw [H.faceGroup_def] at hg
      have hinv := closure_invariant (fun z : X ↦ H.medial.faceOf (z, false)) (fun f hf z ↦ by
        rcases Set.mem_insert_iff.mp hf with rfl | hf
        · simpa using H.medial.faceOf_tau1 (z, false)
        · rw [Set.mem_singleton_iff.mp hf]; simpa using H.medial.faceOf_tau0 (z, false)) hg y
      have hgx' : g y = x := hgx
      simpa [hgx'] using hinv
    · simp only [↓reduceIte] at h
      rw [H.vertexOf_eq_iff_orbitRel, _root_.MulAction.orbitRel_apply,
        _root_.MulAction.mem_orbit_iff] at h
      rcases h with ⟨⟨g, hg⟩, hgx⟩
      rw [H.vertexGroup_def] at hg
      have hinv := closure_invariant (fun z : X ↦ H.medial.faceOf (z, true)) (fun f hf z ↦ by
        rcases Set.mem_insert_iff.mp hf with rfl | hf
        · simpa using H.medial.faceOf_tau0 (z, true)
        · rw [Set.mem_singleton_iff.mp hf]; simpa using H.medial.faceOf_tau1 (z, true)) hg y
      have hgx' : g y = x := hgx
      simpa [hgx'] using hinv

@[simp] theorem medial_faceOf_true_eq_iff {x y : X} :
    H.medial.faceOf (x, true) = H.medial.faceOf (y, true) ↔ H.vertexOf x = H.vertexOf y := by
  simp [H.medial_faceOf_eq_iff]

@[simp] theorem medial_faceOf_false_eq_iff {x y : X} :
    H.medial.faceOf (x, false) = H.medial.faceOf (y, false) ↔ H.faceOf x = H.faceOf y := by
  simp [H.medial_faceOf_eq_iff]

@[simp] theorem medial_faceOf_true_ne_false (x y : X) :
    H.medial.faceOf (x, true) ≠ H.medial.faceOf (y, false) := by
  simp [H.medial_faceOf_eq_iff]

@[simp] theorem medial_faceOf_false_ne_true (x y : X) :
    H.medial.faceOf (x, false) ≠ H.medial.faceOf (y, true) := by
  simp [H.medial_faceOf_eq_iff]

/-- The medial involutions `tau0` and `tau2` commute. -/
theorem commute_medial_tau0_tau2 : Commute H.medial.tau0 H.medial.tau2 :=
  Equiv.ext fun ⟨x, c⟩ ↦ by simp

/-- The medial involutions `tau0` and `tau2` disagree on every flag. -/
theorem medial_tau0_ne_tau2 (y : X × Bool) : H.medial.tau0 y ≠ H.medial.tau2 y := by
  intro h
  exact Bool.not_ne_self y.2 (congrArg Prod.snd h).symm

/-- Every hyperedge of a finite medial map contains exactly `4` flags. -/
@[simp] theorem hyperedgeFlagCount_medial_eq_four [Fintype X] (e : H.medial.Hyperedge) :
    H.medial.hyperedgeFlagCount e = 4 := by
  classical
  obtain ⟨⟨x, b⟩, rfl⟩ := H.medial.hyperedgeOf_surjective e
  rw [H.medial.hyperedgeFlagCount_def]
  have hfilt : (Finset.univ.filter fun p : X × Bool ↦
      H.medial.hyperedgeOf p = H.medial.hyperedgeOf (x, b)) =
      ({x, H.tau1 x} : Finset X) ×ˢ (Finset.univ : Finset Bool) := by
    ext ⟨y, c⟩
    simp [H.medial_hyperedgeOf_eq_iff, H.tau1EdgeOf_eq_tau1EdgeOf_iff]
  rw [hfilt, Finset.card_product, Finset.card_pair (H.tau1_ne x).symm, Finset.card_univ,
    Fintype.card_bool]

/-- Every hyperedge of a finite medial map has valence `2` (so `H.medial` is a surface map). -/
@[simp] theorem hyperedgeValence_medial_eq_two [Fintype X] (e : H.medial.Hyperedge) :
    H.medial.hyperedgeValence e = 2 := by
  rw [H.medial.hyperedgeValence_def, H.hyperedgeFlagCount_medial_eq_four e]

/-- The medial map `H.medial` is connected iff `H` is connected. -/
theorem isConnected_medial_iff : H.medial.IsConnected ↔ H.IsConnected := by
  rw [H.medial.isConnected_iff, H.isConnected_iff]
  constructor
  · intro hm x y
    obtain ⟨g, hg, hxy⟩ := hm (x, true) (y, true)
    rw [H.medial.monodromyGroup_def] at hg
    have hinv := closure_invariant
      (fun p : X × Bool ↦
        (Quotient.mk'' p.1 : _root_.MulAction.orbitRel.Quotient H.monodromyGroup X))
      (fun f hf p ↦ by
        rcases Set.mem_insert_iff.mp hf with rfl | hf
        · exact Quotient.sound' ⟨⟨H.tau1, H.tau1_mem_monodromyGroup⟩, rfl⟩
        · rcases Set.mem_insert_iff.mp hf with rfl | hf
          · rcases p with ⟨z, d⟩
            cases d
            · exact Quotient.sound' ⟨⟨H.tau0, H.tau0_mem_monodromyGroup⟩, rfl⟩
            · exact Quotient.sound' ⟨⟨H.tau2, H.tau2_mem_monodromyGroup⟩, rfl⟩
          · rw [Set.mem_singleton_iff.mp hf]; rfl) hg (x, true)
    have hxy' : g (x, true) = (y, true) := hxy
    rw [hxy'] at hinv
    have horb : _root_.MulAction.orbitRel H.monodromyGroup X y x := Quotient.exact' hinv
    rw [_root_.MulAction.orbitRel_apply, _root_.MulAction.mem_orbit_iff] at horb
    rcases horb with ⟨⟨k, hk⟩, hkx⟩
    exact ⟨k, hk, hkx⟩
  · intro h p q
    obtain ⟨k, hk, hkx⟩ := h p.1 q.1
    rw [H.monodromyGroup_def] at hk
    let m : X → _root_.MulAction.orbitRel.Quotient H.medial.monodromyGroup (X × Bool) :=
      fun z ↦ Quotient.mk'' (z, true)
    have hlayer (z : X) (b : Bool) :
        (Quotient.mk'' (z, b) :
          _root_.MulAction.orbitRel.Quotient H.medial.monodromyGroup (X × Bool)) = m z := by
      cases b
      · exact Quotient.sound' ⟨⟨H.medial.tau2, H.medial.tau2_mem_monodromyGroup⟩, rfl⟩
      · rfl
    have hinv := closure_invariant m (fun f hf z ↦ by
      rcases Set.mem_insert_iff.mp hf with rfl | hf
      · exact Quotient.sound' ⟨⟨H.medial.tau2 * H.medial.tau1 * H.medial.tau2,
          mul_mem (mul_mem H.medial.tau2_mem_monodromyGroup H.medial.tau1_mem_monodromyGroup)
            H.medial.tau2_mem_monodromyGroup⟩, by simp⟩
      · rcases Set.mem_insert_iff.mp hf with rfl | hf
        · exact Quotient.sound' ⟨⟨H.medial.tau0, H.medial.tau0_mem_monodromyGroup⟩, rfl⟩
        · rw [Set.mem_singleton_iff.mp hf]
          exact Quotient.sound' ⟨⟨H.medial.tau1, H.medial.tau1_mem_monodromyGroup⟩, rfl⟩) hk p.1
    have hkx' : k p.1 = q.1 := hkx
    rw [hkx'] at hinv
    have hrel : (Quotient.mk'' q :
        _root_.MulAction.orbitRel.Quotient H.medial.monodromyGroup (X × Bool)) =
          Quotient.mk'' p := by
      rw [hlayer q.1 q.2, hlayer p.1 p.2, hinv]
    have horb : _root_.MulAction.orbitRel H.medial.monodromyGroup (X × Bool) q p :=
      Quotient.exact' hrel
    rw [_root_.MulAction.orbitRel_apply, _root_.MulAction.mem_orbit_iff] at horb
    rcases horb with ⟨⟨g, hg⟩, hgp⟩
    exact ⟨g, hg, hgp⟩

end Structure

/-! ### Cell correspondences, checkerboard face coloring, and Euler characteristic -/

section Cells

variable {X : Type u} (H : FlagHypermap X)

/-- The canonical bijection `H.Hyperedge ≃ H.medial.Vertex` sending `H.hyperedgeOf x` to
`H.medial.vertexOf (x, true)`. -/
def medialVertexEquiv : H.Hyperedge ≃ H.medial.Vertex where
  toFun := Quotient.lift (fun x ↦ H.medial.vertexOf (x, true)) fun _ _ h ↦
    H.medial_vertexOf_eq_iff.mpr (H.hyperedgeOf_eq_iff_orbitRel.mpr h)
  invFun := Quotient.lift (fun p ↦ H.hyperedgeOf p.1) fun _ _ h ↦
    H.medial_vertexOf_eq_iff.mp (H.medial.vertexOf_eq_iff_orbitRel.mpr h)
  left_inv e := by
    obtain ⟨x, rfl⟩ := H.hyperedgeOf_surjective e
    rfl
  right_inv v := by
    obtain ⟨⟨x, c⟩, rfl⟩ := H.medial.vertexOf_surjective v
    exact H.medial_vertexOf_eq_iff.mpr rfl

@[simp] theorem medialVertexEquiv_hyperedgeOf (x : X) :
    H.medialVertexEquiv (H.hyperedgeOf x) = H.medial.vertexOf (x, true) := (rfl)

@[simp] theorem medialVertexEquiv_symm_vertexOf (p : X × Bool) :
    H.medialVertexEquiv.symm (H.medial.vertexOf p) = H.hyperedgeOf p.1 := (rfl)

/-- A medial vertex corresponding to a hyperedge `e` has twice as many flags as `e`. -/
theorem vertexFlagCount_medialVertexEquiv [Fintype X] (e : H.Hyperedge) :
    H.medial.vertexFlagCount (H.medialVertexEquiv e) = 2 * H.hyperedgeFlagCount e := by
  classical
  obtain ⟨x, rfl⟩ := H.hyperedgeOf_surjective e
  rw [H.medial.vertexFlagCount_def, H.hyperedgeFlagCount_def, H.medialVertexEquiv_hyperedgeOf]
  have hfilt : (Finset.univ.filter fun p : X × Bool ↦
      H.medial.vertexOf p = H.medial.vertexOf (x, true)) =
      (Finset.univ.filter fun y : X ↦ H.hyperedgeOf y = H.hyperedgeOf x) ×ˢ
        (Finset.univ : Finset Bool) := by
    ext ⟨y, c⟩
    simp [H.medial_vertexOf_eq_iff]
  rw [hfilt, Finset.card_product, Finset.card_univ, Fintype.card_bool, mul_comm]

/-- A medial vertex corresponding to a hyperedge `e` has valence `2 * H.hyperedgeValence e`. -/
theorem vertexValence_medialVertexEquiv [Fintype X] (e : H.Hyperedge) :
    H.medial.vertexValence (H.medialVertexEquiv e) = 2 * H.hyperedgeValence e := by
  have hfc := H.vertexFlagCount_medialVertexEquiv e
  rw [← H.medial.two_mul_vertexValence, ← H.two_mul_hyperedgeValence] at hfc
  omega

/-- Every finite medial map is Eulerian (every medial vertex has even valence). -/
theorem isEulerian_medial [Fintype X] : H.medial.IsEulerian := by
  rw [H.medial.isEulerian_def]
  intro v
  obtain ⟨e, rfl⟩ := H.medialVertexEquiv.surjective v
  rw [H.vertexValence_medialVertexEquiv e]
  exact even_two_mul _

/-- The canonical bijection `H.Tau1Edge ≃ H.medial.Hyperedge` sending `H.tau1EdgeOf x` to
`H.medial.hyperedgeOf (x, true)`. -/
def medialEdgeEquiv : H.Tau1Edge ≃ H.medial.Hyperedge where
  toFun := Quotient.lift (fun x ↦ H.medial.hyperedgeOf (x, true)) fun x y h ↦
    H.medial_hyperedgeOf_eq_iff.mpr
      (H.tau1EdgeOf_eq_tau1EdgeOf_iff.mpr ((H.involutive_tau1.sameCycle_iff x y).mp h))
  invFun := Quotient.lift (fun p ↦ H.tau1EdgeOf p.1) fun _ _ h ↦
    H.medial_hyperedgeOf_eq_iff.mp (H.medial.hyperedgeOf_eq_iff_orbitRel.mpr h)
  left_inv e := by
    obtain ⟨x, rfl⟩ := H.tau1EdgeOf_surjective e
    rfl
  right_inv e := by
    obtain ⟨⟨x, c⟩, rfl⟩ := H.medial.hyperedgeOf_surjective e
    exact H.medial_hyperedgeOf_eq_iff.mpr rfl

@[simp] theorem medialEdgeEquiv_tau1EdgeOf (x : X) :
    H.medialEdgeEquiv (H.tau1EdgeOf x) = H.medial.hyperedgeOf (x, true) := (rfl)

@[simp] theorem medialEdgeEquiv_symm_hyperedgeOf (p : X × Bool) :
    H.medialEdgeEquiv.symm (H.medial.hyperedgeOf p) = H.tau1EdgeOf p.1 := (rfl)

/-- The canonical bijection `H.Vertex ⊕ H.Face ≃ H.medial.Face` sending `Sum.inl (H.vertexOf x)`
to the black face `H.medial.faceOf (x, true)` and `Sum.inr (H.faceOf x)` to the white face
`H.medial.faceOf (x, false)`. -/
def medialFaceEquiv : H.Vertex ⊕ H.Face ≃ H.medial.Face where
  toFun := Sum.elim
    (Quotient.lift (fun x ↦ H.medial.faceOf (x, true)) fun _ _ h ↦
      H.medial_faceOf_true_eq_iff.mpr (H.vertexOf_eq_iff_orbitRel.mpr h))
    (Quotient.lift (fun x ↦ H.medial.faceOf (x, false)) fun _ _ h ↦
      H.medial_faceOf_false_eq_iff.mpr (H.faceOf_eq_iff_orbitRel.mpr h))
  invFun := Quotient.lift
    (fun p : X × Bool ↦ if p.2 then .inl (H.vertexOf p.1) else .inr (H.faceOf p.1))
    fun ⟨x, b⟩ ⟨y, c⟩ h ↦ by
      have heq := H.medial_faceOf_eq_iff.mp (H.medial.faceOf_eq_iff_orbitRel.mpr h)
      rcases heq with ⟨rfl, h'⟩
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte] at h' ⊢
        exact congrArg Sum.inr h'
      · simp only [↓reduceIte] at h' ⊢
        exact congrArg Sum.inl h'
  left_inv q := by
    rcases q with v | f
    · obtain ⟨x, rfl⟩ := H.vertexOf_surjective v; rfl
    · obtain ⟨x, rfl⟩ := H.faceOf_surjective f; rfl
  right_inv f := by
    obtain ⟨⟨x, c⟩, rfl⟩ := H.medial.faceOf_surjective f
    cases c <;> rfl

@[simp] theorem medialFaceEquiv_inl_vertexOf (x : X) :
    H.medialFaceEquiv (.inl (H.vertexOf x)) = H.medial.faceOf (x, true) := (rfl)

@[simp] theorem medialFaceEquiv_inr_faceOf (x : X) :
    H.medialFaceEquiv (.inr (H.faceOf x)) = H.medial.faceOf (x, false) := (rfl)

@[simp] theorem medialFaceEquiv_symm_faceOf_true (x : X) :
    H.medialFaceEquiv.symm (H.medial.faceOf (x, true)) = .inl (H.vertexOf x) := (rfl)

@[simp] theorem medialFaceEquiv_symm_faceOf_false (x : X) :
    H.medialFaceEquiv.symm (H.medial.faceOf (x, false)) = .inr (H.faceOf x) := (rfl)

theorem medialFaceEquiv_symm_faceOf (p : X × Bool) :
    H.medialFaceEquiv.symm (H.medial.faceOf p) =
      if p.2 then .inl (H.vertexOf p.1) else .inr (H.faceOf p.1) := by
  rcases p with ⟨x, c⟩; cases c <;> rfl

@[simp] theorem isLeft_medialFaceEquiv_symm_faceOf (p : X × Bool) :
    (H.medialFaceEquiv.symm (H.medial.faceOf p)).isLeft = p.2 := by
  rcases p with ⟨x, c⟩; cases c <;> rfl

@[simp] theorem isRight_medialFaceEquiv_symm_faceOf (p : X × Bool) :
    (H.medialFaceEquiv.symm (H.medial.faceOf p)).isRight = !p.2 := by
  rcases p with ⟨x, c⟩; cases c <;> rfl

/-- Applying `H.medial.tau2` swaps black (`true`) and white (`false`) medial faces. -/
theorem isLeft_medialFaceEquiv_symm_faceOf_tau2 (p : X × Bool) :
    (H.medialFaceEquiv.symm (H.medial.faceOf (H.medial.tau2 p))).isLeft =
      !(H.medialFaceEquiv.symm (H.medial.faceOf p)).isLeft := by
  simp

/-- The involution `H.medial.tau2` never preserves the incident medial face. -/
theorem medial_faceOf_tau2_ne (p : X × Bool) :
    H.medial.faceOf (H.medial.tau2 p) ≠ H.medial.faceOf p := by
  intro h
  have hcolor := congrArg (fun f ↦ (H.medialFaceEquiv.symm f).isLeft) h
  rw [H.isLeft_medialFaceEquiv_symm_faceOf_tau2] at hcolor
  exact Bool.not_ne_self _ hcolor

/-- Every medial face carries a checkerboard sign (`+1` for black faces, `-1` for white faces)
reversed across every `H.medial.tau2`-pair of flags. -/
theorem exists_face_sign_medial :
    ∃ χ : H.medial.Face → ℤˣ,
      ∀ p : X × Bool, χ (H.medial.faceOf (H.medial.tau2 p)) = -χ (H.medial.faceOf p) := by
  refine ⟨fun f ↦ if (H.medialFaceEquiv.symm f).isLeft then 1 else -1, fun ⟨x, c⟩ ↦ ?_⟩
  cases c <;> simp

/-- The medial map preserves the Euler characteristic of any finite flag hypermap. -/
theorem eulerChar_medial [Fintype X] : H.medial.eulerChar = H.eulerChar := by
  classical
  rw [H.medial.eulerChar_def, H.eulerChar_def,
    Fintype.card_congr H.medialVertexEquiv.symm, Fintype.card_congr H.medialEdgeEquiv.symm,
    Fintype.card_congr H.medialFaceEquiv.symm, Fintype.card_sum]
  have hm0 := H.medial.two_mul_card_tau0Edge
  rw [Fintype.card_prod, Fintype.card_bool] at hm0
  have h0 := H.two_mul_card_tau0Edge
  have h1 := H.two_mul_card_tau1Edge
  omega

end Cells

/-! ### Underlying Serre graph of the medial map -/

section Serre

variable {X : Type u} (H : FlagHypermap X)

/-- The underlying Serre graph of `H.medial`, with vertex set `H.medial.Vertex`, dart set
`H.medial.Tau2Edge` (half-edges), source map given by the incident medial vertex, and edge
reversal induced by `H.medial.tau0`. -/
@[expose] def medialSerreGraph : TauCeti.SerreGraph.{u, u} where
  V := H.medial.Vertex
  E := H.medial.Tau2Edge
  src := Quotient.lift H.medial.vertexOf fun _ q h ↦ by
    rcases (H.medial.involutive_tau2.sameCycle_iff _ q).mp h with rfl | rfl
    · rfl
    · exact H.medial.vertexOf_tau2 q
  rev := Quotient.map' H.medial.tau0 fun p q (h : H.medial.tau2.SameCycle p q) ↦ by
    change H.medial.tau2.SameCycle (H.medial.tau0 p) (H.medial.tau0 q)
    rw [H.medial.involutive_tau2.sameCycle_iff] at h ⊢
    rcases h with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (DFunLike.congr_fun H.commute_medial_tau0_tau2 q)
  rev_rev e := by
    obtain ⟨p, rfl⟩ := H.medial.tau2EdgeOf_surjective e
    exact congrArg H.medial.tau2EdgeOf (H.medial.tau0_apply_tau0 p)
  rev_ne e he := by
    obtain ⟨p, rfl⟩ := H.medial.tau2EdgeOf_surjective e
    rcases H.medial.tau2EdgeOf_eq_tau2EdgeOf_iff.mp he with h | h
    · exact H.medial.tau0_ne p h
    · exact H.medial_tau0_ne_tau2 p h

theorem medialSerreGraph_src_tau2EdgeOf (p : X × Bool) :
    H.medialSerreGraph.src (H.medial.tau2EdgeOf p) = H.medial.vertexOf p := (rfl)

theorem medialSerreGraph_rev_tau2EdgeOf (p : X × Bool) :
    H.medialSerreGraph.rev (H.medial.tau2EdgeOf p) = H.medial.tau2EdgeOf (H.medial.tau0 p) := (rfl)

theorem medialSerreGraph_tgt_tau2EdgeOf (p : X × Bool) :
    H.medialSerreGraph.tgt (H.medial.tau2EdgeOf p) = H.medial.vertexOf (H.medial.tau0 p) :=
  (SerreGraph.tgt_def H.medialSerreGraph _).trans rfl

@[simp↓]
theorem medialSerreGraph_src_medialHalfEdgeEquiv (x : X) :
    H.medialSerreGraph.src (H.medialHalfEdgeEquiv x) = H.medial.vertexOf (x, true) := (rfl)

@[simp↓]
theorem medialSerreGraph_rev_medialHalfEdgeEquiv (x : X) :
    H.medialSerreGraph.rev (H.medialHalfEdgeEquiv x) = H.medialHalfEdgeEquiv (H.tau1 x) := (rfl)

@[simp↓]
theorem medialSerreGraph_tgt_medialHalfEdgeEquiv (x : X) :
    H.medialSerreGraph.tgt (H.medialHalfEdgeEquiv x) = H.medial.vertexOf (H.tau1 x, true) :=
  (SerreGraph.tgt_def H.medialSerreGraph _).trans rfl

/-- An orientation of `H.medialSerreGraph` is a subset of medial half-edges containing exactly
one representative from each `{x, H.tau1 x}` pair. -/
theorem isOrientation_medialSerreGraph_iff (O : Set H.medialSerreGraph.E) :
    H.medialSerreGraph.IsOrientation O ↔
      ∀ x : X, H.medialHalfEdgeEquiv x ∈ O ↔ H.medialHalfEdgeEquiv (H.tau1 x) ∉ O := by
  rw [SerreGraph.isOrientation_iff]
  refine (H.medialHalfEdgeEquiv.forall_congr fun x ↦ ?_).symm
  rw [H.medialSerreGraph_rev_medialHalfEdgeEquiv]
  exact Iff.rfl

/-- The image of `S : Set X` under `H.medialHalfEdgeEquiv` is an orientation of
`H.medialSerreGraph` iff `S` selects exactly one flag from every `H.tau1`-pair. -/
theorem isOrientation_medialSerreGraph_image_iff (S : Set X) :
    H.medialSerreGraph.IsOrientation (H.medialHalfEdgeEquiv '' S) ↔
      ∀ x : X, x ∈ S ↔ H.tau1 x ∉ S := by
  rw [H.isOrientation_medialSerreGraph_iff]
  refine forall_congr' fun x ↦ ?_
  have hmem (y : X) :
      H.medialHalfEdgeEquiv y ∈ (H.medialHalfEdgeEquiv '' S : Set H.medialSerreGraph.E) ↔
        y ∈ S :=
    H.medialHalfEdgeEquiv.injective.mem_set_image
  rw [hmem x, hmem (H.tau1 x)]

end Serre

/-! ### Non-vacuity and concrete medial witnesses -/

section Witnesses

/-- Concrete non-vacuity checks on medial maps of `projectiveLoop` and
`disconnectedMonogonPair`: medial Eulerianness, Euler characteristic preservation, connectivity
transfer, and an explicit orientation of `projectiveLoop.medialSerreGraph`. -/
theorem medial_witness_properties :
    projectiveLoop.medial.IsConnected ∧ projectiveLoop.medial.IsEulerian ∧
      projectiveLoop.medial.eulerChar = projectiveLoop.eulerChar ∧
      ¬disconnectedMonogonPair.medial.IsConnected ∧
      projectiveLoop.medialSerreGraph.IsOrientation
        (projectiveLoop.medialHalfEdgeEquiv '' ({0, 1} : Set (Fin 4))) := by
  refine ⟨projectiveLoop.isConnected_medial_iff.mpr four_flag_witness_properties.1.1,
    isEulerian_medial projectiveLoop, eulerChar_medial projectiveLoop,
    fun h ↦ four_flag_witness_properties.2.2 (disconnectedMonogonPair.isConnected_medial_iff.mp h),
    ?_⟩
  rw [isOrientation_medialSerreGraph_image_iff]
  intro x
  fin_cases x <;> decide

end Witnesses

end PaperLib.FlagHypermap
