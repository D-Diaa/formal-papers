module

public import PaperLib.Combinatorics.RibbonGraph.CleanMap.DegreeFormula
public import PaperLib.Combinatorics.SurfaceEmbedding.SurfaceGenus
public import PaperLib.Topology.Surface.SimpleEmbedding

import PaperLib.Combinatorics.RibbonGraph.CleanMap.Subdivision
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Ribbon-Graph Face-First Construction, Surface-Model Bridge, and Triangulation Necessity

Bridges finite uncolored ribbon graphs (`PaperLib.RibbonGraph`) with closed orientable polygonal
surface models (`TauCeti.SurfaceModel`) and proves the combinatorial necessity criterion for
closed orientable vertex-regular triangulations: face-first construction (`ofFaceEdgeRev`),
canonical closed orientable surface model `toSurfaceModel` preserving vertex degrees, Euler
characteristic, and genus, the relation `2 ≤ k` and `|V| * (6 - k) = 12 * (1 - g)`, and
explicit examples for `k = 2, g = 0` and `k = 6, g = 1`.

## Main declarations

* `RibbonGraphTriangulation.ofFaceEdgeRev`, `rot_ofFaceEdgeRev`, `edgeRev_ofFaceEdgeRev`,
  `facePerm_ofFaceEdgeRev`, `ofFaceEdgeRev_facePerm_edgeRev`
* `PaperLib.RibbonGraph.toSerreGraph_connected`, `toPolygonalComplex`,
  `hasSurfaceLink_toPolygonalComplex`, `toSurfaceModel`, `graph_toSurfaceModel`,
  `sides_toSurfaceModel`, `side_toSurfaceModel`, `toSerreGraph_vertexDegree_eq`,
  `sideCount_toSurfaceModel`, `linkDegree_toSurfaceModel`, `isClosed_toSurfaceModel`,
  `isOrientable_toSurfaceModel`, `eulerChar_toSurfaceModel`, `genus_toSurfaceModel`
* `TauCeti.SurfaceModel.IsClosed.two_le_vertexDegree_of_triangulation`,
  `card_V_mul_six_sub_eq_of_regular_triangulation`, `regular_triangulation_genus_relation`
* `PaperLib.RibbonGraph.IsConnected.regular_triangulation_genus_relation`
* `RibbonGraphTriangulation.triangleSphereMap`, `isConnected_triangleSphereMap`,
  `triangleSphereMap_regular_triangulation`, `exists_regular_triangulation_witnesses`
-/

public section
open PaperLib TauCeti

universe u v w

/-! ### Face-first ribbon-graph construction -/

namespace RibbonGraphTriangulation
open PaperLib

open TauCeti

/-- Construct a finite uncolored ribbon graph from its dart set `D`, face permutation `facePerm`,
and fixed-point-free edge-reversal involution `edgeRev`, setting `rot := edgeRev * facePerm⁻¹`. -/
@[expose] def ofFaceEdgeRev (D : Type u) [Fintype D] [DecidableEq D]
    (facePerm edgeRev : Equiv.Perm D) (hmatch : IsPerfectMatching edgeRev) :
    PaperLib.RibbonGraph.{u} where
  D := D
  fintypeD := inferInstance
  decidableEqD := inferInstance
  rot := edgeRev * facePerm⁻¹
  edgeRev := edgeRev
  isPerfectMatching_edgeRev := hmatch

/-- The vertex rotation of `ofFaceEdgeRev D facePerm edgeRev hmatch` is `edgeRev * facePerm⁻¹`. -/
@[simp, grind =]
theorem rot_ofFaceEdgeRev (D : Type u) [Fintype D] [DecidableEq D]
    (facePerm edgeRev : Equiv.Perm D) (hmatch : IsPerfectMatching edgeRev) :
    (ofFaceEdgeRev D facePerm edgeRev hmatch).rot = edgeRev * facePerm⁻¹ := (rfl)

/-- The edge reversal of `ofFaceEdgeRev D facePerm edgeRev hmatch` is `edgeRev`. -/
@[simp, grind =]
theorem edgeRev_ofFaceEdgeRev (D : Type u) [Fintype D] [DecidableEq D]
    (facePerm edgeRev : Equiv.Perm D) (hmatch : IsPerfectMatching edgeRev) :
    (ofFaceEdgeRev D facePerm edgeRev hmatch).edgeRev = edgeRev := (rfl)

/-- The face permutation of `ofFaceEdgeRev D facePerm edgeRev hmatch` recovers `facePerm`. -/
@[simp, grind =]
theorem facePerm_ofFaceEdgeRev (D : Type u) [Fintype D] [DecidableEq D]
    (facePerm edgeRev : Equiv.Perm D) (hmatch : IsPerfectMatching edgeRev) :
    (ofFaceEdgeRev D facePerm edgeRev hmatch).facePerm = facePerm := by
  have hmul : edgeRev * edgeRev = 1 := Equiv.ext hmatch.apply_apply
  rw [RibbonGraph.facePerm_def]
  change (edgeRev * (edgeRev * facePerm⁻¹))⁻¹ = facePerm
  rw [← mul_assoc, hmul, one_mul, inv_inv]

/-- Reconstructing a ribbon graph from `M.facePerm` and `M.edgeRev` recovers `M` on the nose. -/
theorem ofFaceEdgeRev_facePerm_edgeRev (M : PaperLib.RibbonGraph.{u}) :
    ofFaceEdgeRev M.D M.facePerm M.edgeRev M.isPerfectMatching_edgeRev = M := by
  have hrot : M.edgeRev * M.facePerm⁻¹ = M.rot := by
    rw [M.facePerm_def, inv_inv, ← mul_assoc, M.edgeRev_mul_self, one_mul]
  cases M
  simpa [ofFaceEdgeRev] using hrot

end RibbonGraphTriangulation

/-! ### Canonical `RibbonGraph → SurfaceModel` bridge -/

namespace PaperLib.RibbonGraph

open PolygonalComplex SurfaceModel

section SurfaceBridge

variable (M : RibbonGraph.{u})

private theorem faceDegree_eq_minimalPeriod_out (f : M.Face) :
    M.faceDegree f = Function.minimalPeriod M.facePerm (Quotient.out f) := by
  conv_lhs => rw [← Quotient.out_eq f]
  exact M.faceDegree_faceOf_eq_minimalPeriod (Quotient.out f)

private theorem pow_facePerm_out_eq_self (f : M.Face) :
    (M.facePerm ^ M.faceDegree f) (Quotient.out f) = Quotient.out f := by
  rw [Equiv.Perm.coe_pow, M.faceDegree_eq_minimalPeriod_out f]
  exact Function.iterate_minimalPeriod

private theorem pow_facePerm_finRotate (f : M.Face) (i : Fin (M.faceDegree f)) :
    (M.facePerm ^ (finRotate (M.faceDegree f) i).1) (Quotient.out f) =
      M.facePerm ((M.facePerm ^ i.1) (Quotient.out f)) := by
  have _ : NeZero (M.faceDegree f) := ⟨(M.faceDegree_pos f).ne'⟩
  have hrot : (finRotate (M.faceDegree f) i).1 = (i.1 + 1) % M.faceDegree f := by
    simp [finRotate_apply, Fin.val_add]
  rw [hrot]
  by_cases hlt : i.1 + 1 < M.faceDegree f
  · rw [Nat.mod_eq_of_lt hlt, pow_succ', Equiv.Perm.mul_apply]
  · have heq : i.1 + 1 = M.faceDegree f := by omega
    rw [heq, Nat.mod_self, pow_zero, Equiv.Perm.one_apply, ← Equiv.Perm.mul_apply, ← pow_succ',
      heq, M.pow_facePerm_out_eq_self f]

private theorem vertexOf_facePerm (d : M.D) :
    M.vertexOf (M.facePerm d) = M.vertexOf (M.edgeRev d) := by
  rw [M.facePerm_eq_rot_inv_mul_edgeRev, Equiv.Perm.mul_apply]
  simpa using (M.vertexOf_rot (M.rot⁻¹ (M.edgeRev d))).symm

private theorem zpow_faceOf_eq (n : ℤ) (d : M.D) :
    M.faceOf ((M.facePerm ^ n) d) = M.faceOf d := by
  symm; exact Quotient.sound ⟨n, rfl⟩

private theorem vertexOf_rot_zpow (n : ℤ) (d : M.D) :
    M.vertexOf ((M.rot ^ n) d) = M.vertexOf d :=
  (M.vertexOf_eq_vertexOf_iff.mpr ⟨n, rfl⟩).symm

private theorem sameCycle_iff_exists_fin_pow_facePerm (f : M.Face) (d : M.D) :
    M.facePerm.SameCycle (Quotient.out f) d ↔
      ∃ i : Fin (M.faceDegree f), (M.facePerm ^ i.1) (Quotient.out f) = d := by
  constructor
  · rintro ⟨k, hk⟩
    set m : ℕ := M.faceDegree f
    have hm : 0 < m := M.faceDegree_pos f
    have hret : (M.facePerm ^ (m : ℤ)) (Quotient.out f) = Quotient.out f := by
      rw [zpow_natCast]; exact M.pow_facePerm_out_eq_self f
    have hfix : ∀ q : ℤ, ((M.facePerm ^ (m : ℤ)) ^ q) (Quotient.out f) = Quotient.out f := by
      intro q; induction q using Int.induction_on with
      | zero => simp
      | succ _ ih => rwa [zpow_add, zpow_one, Equiv.Perm.mul_apply, hret]
      | pred _ ih =>
        rwa [zpow_sub, zpow_one, Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq.mpr hret.symm]
    have h0 : 0 ≤ k % (m : ℤ) := Int.emod_nonneg k (by positivity)
    have hlt : k % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos k (by positivity)
    refine ⟨⟨(k % (m : ℤ)).toNat, by omega⟩, ?_⟩
    rw [← hk, ← zpow_natCast, Int.toNat_of_nonneg h0]
    conv_rhs =>
      rw [← Int.emod_add_mul_ediv k (m : ℤ), zpow_add, Equiv.Perm.mul_apply, zpow_mul,
        hfix (k / (m : ℤ))]
  · rintro ⟨i, rfl⟩; exact ⟨i.1, rfl⟩

/-- The underlying Serre graph `M.toSerreGraph` of a connected ribbon graph is connected. -/
theorem toSerreGraph_connected (hconn : M.IsConnected) : M.toSerreGraph.Connected := by
  obtain ⟨⟨d₀⟩, htrans⟩ := M.isConnected_iff.mp hconn
  rw [M.toSerreGraph.connected_iff, M.toSerreGraph.preconnected_iff]
  refine ⟨⟨M.vertexOf d₀⟩, fun u v ↦ ?_⟩
  obtain ⟨du, rfl⟩ := M.vertexOf_surjective u
  obtain ⟨dv, rfl⟩ := M.vertexOf_surjective v
  obtain ⟨g, hg⟩ := htrans.exists_smul_eq du dv
  have hmem : ∀ (σ : Equiv.Perm M.D), σ ∈ M.monodromyGroup →
      ∀ x : M.D, Nonempty (M.toSerreGraph.Path (M.vertexOf x) (M.vertexOf (σ x))) := by
    intro σ hσ; rw [M.monodromyGroup_def] at hσ
    induction hσ using Subgroup.closure_induction with
    | mem x hx =>
      intro d; rcases hx with rfl | rfl
      · rw [M.vertexOf_rot d]; exact ⟨.nil⟩
      · exact ⟨(M.toSerreGraph.dart d).toPath⟩
    | one => intro _; exact ⟨.nil⟩
    | mul f g _ _ ihf ihg =>
      intro d; obtain ⟨p⟩ := ihg d; obtain ⟨q⟩ := ihf (g d); exact ⟨p.comp q⟩
    | inv f _ ihf =>
      intro d; obtain ⟨p⟩ := ihf (f⁻¹ d)
      rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply] at p
      exact ⟨p.reverse⟩
  obtain ⟨p⟩ := hmem g.1 g.2 du
  change g.1 du = dv at hg; rw [hg] at p; exact ⟨p⟩

/-- The polygonal complex associated to a ribbon graph `M`: its one-skeleton is `M.toSerreGraph`,
its faces are `M.Face`, and each face `f` has `M.faceDegree f` sides traversed cyclically via
`M.facePerm` from `Quotient.out f`. -/
noncomputable abbrev toPolygonalComplex : PolygonalComplex.{u, u, u} where
  graph := M.toSerreGraph
  Face := M.Face
  sides := M.faceDegree
  sides_pos := M.faceDegree_pos
  side f i := (M.facePerm ^ i.1) (Quotient.out f)
  tgt_side f i := by
    rw [M.toSerreGraph_tgt, M.toSerreGraph_src, M.pow_facePerm_finRotate, M.vertexOf_facePerm]

private theorem outgoing_toPolygonalComplex_bijective :
    Function.Bijective M.toPolygonalComplex.outgoing := by
  constructor
  · rintro ⟨f₁, i₁⟩ ⟨f₂, i₂⟩ heq
    rw [PolygonalComplex.outgoing_def, PolygonalComplex.outgoing_def] at heq
    change (M.facePerm ^ i₁.1) (Quotient.out f₁) = (M.facePerm ^ i₂.1) (Quotient.out f₂) at heq
    have hface : ∀ (f : M.Face) (k : ℕ), M.faceOf ((M.facePerm ^ k) (Quotient.out f)) = f :=
      fun f k ↦ by
        have hz := M.zpow_faceOf_eq k (Quotient.out f)
        rw [zpow_natCast] at hz; exact hz.trans (Quotient.out_eq f)
    have hf : f₁ = f₂ := by rw [← hface f₁ i₁.1, ← hface f₂ i₂.1, heq]
    subst hf
    have hper := M.faceDegree_eq_minimalPeriod_out f₁
    have hlt : ∀ {a b : ℕ}, a < b → b < Function.minimalPeriod M.facePerm (Quotient.out f₁) →
        (M.facePerm ^ a) (Quotient.out f₁) ≠ (M.facePerm ^ b) (Quotient.out f₁) := by
      intro a b hab hb hpow
      have hcomm : (M.facePerm ^ a) ((M.facePerm ^ (b - a)) (Quotient.out f₁)) =
          (M.facePerm ^ a) (Quotient.out f₁) := by
        rw [← Equiv.Perm.mul_apply, ← pow_add, show a + (b - a) = b by omega, hpow]
      have hfix : Function.IsPeriodicPt M.facePerm (b - a) (Quotient.out f₁) := by
        rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Equiv.Perm.coe_pow]
        exact (M.facePerm ^ a).injective hcomm
      have hle := hfix.minimalPeriod_le (by omega); omega
    have hi : i₁.1 = i₂.1 := by
      rcases lt_trichotomy i₁.1 i₂.1 with h | h | h
      · exact absurd heq (hlt h (hper ▸ i₂.2))
      · exact h
      · exact absurd heq.symm (hlt h (hper ▸ i₁.2))
    exact Sigma.ext rfl (heq_of_eq (Fin.ext hi))
  · intro d
    have hsc : M.facePerm.SameCycle (Quotient.out (M.faceOf d)) d :=
      M.faceOf_eq_faceOf_iff.mp (Quotient.out_eq (M.faceOf d))
    obtain ⟨i, hi⟩ := (M.sameCycle_iff_exists_fin_pow_facePerm (M.faceOf d) d).mp hsc
    exact ⟨⟨M.faceOf d, i⟩, (M.toPolygonalComplex.outgoing_def ⟨M.faceOf d, i⟩).trans hi⟩

private theorem rev_incoming_toPolygonalComplex (c : M.toPolygonalComplex.Corner) :
    M.toSerreGraph.rev (M.toPolygonalComplex.incoming c) =
      M.rot (M.toPolygonalComplex.outgoing c) := by
  rw [PolygonalComplex.incoming_def, PolygonalComplex.outgoing_def]
  rcases c with ⟨f, i⟩
  have hfp : M.facePerm
      ((M.facePerm ^ ((finRotate (M.faceDegree f)).symm i).1) (Quotient.out f)) =
      (M.facePerm ^ i.1) (Quotient.out f) := by
    have h := M.pow_facePerm_finRotate f ((finRotate (M.faceDegree f)).symm i)
    rw [Equiv.apply_symm_apply] at h; exact h.symm
  have hinv : (M.facePerm ^ ((finRotate (M.faceDegree f)).symm i).1) (Quotient.out f) =
      M.facePerm⁻¹ ((M.facePerm ^ i.1) (Quotient.out f)) := by
    apply M.facePerm.injective
    refine hfp.trans ?_
    rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
  have hid : M.edgeRev * M.facePerm⁻¹ = M.rot := by
    rw [M.facePerm_def, inv_inv, ← mul_assoc, M.edgeRev_mul_self, one_mul]
  change M.toSerreGraph.rev
      ((M.facePerm ^ ((finRotate (M.faceDegree f)).symm i).1) (Quotient.out f)) =
    M.rot ((M.facePerm ^ i.1) (Quotient.out f))
  rw [M.toSerreGraph_rev, hinv, ← Equiv.Perm.mul_apply, hid]

/-- Every vertex of `M.toPolygonalComplex` has a circular surface link. -/
theorem hasSurfaceLink_toPolygonalComplex (v : M.Vertex) :
    M.toPolygonalComplex.HasSurfaceLink v := by
  let C := M.toPolygonalComplex
  have hbij := M.outgoing_toPolygonalComplex_bijective
  have hsc : ∀ e : C.graph.E, C.sideCount e = 1 := fun e ↦ by
    obtain ⟨c₀, hc₀⟩ := hbij.2 e
    have _ : Unique {c : C.Corner // C.outgoing c = e} :=
      ⟨⟨⟨c₀, hc₀⟩⟩, fun c ↦ Subtype.ext (hbij.1 (c.2.trans hc₀.symm))⟩
    rw [PolygonalComplex.sideCount_def, Nat.card_unique]
  have _ : Finite C.Face := M.instFintypeFace.finite
  have hfinE : Finite (C.vertexLink v).E :=
    inferInstanceAs (Finite ({c : C.Corner // C.cornerVertex c = v} × Bool))
  refine (C.hasSurfaceLink_iff v).mpr ⟨hfinE, ?_, .inl fun e _ ↦ ?_⟩
  · obtain ⟨d₀, hd₀⟩ := M.vertexOf_surjective v
    have hstep : ∀ (d : M.D) (hd : M.vertexOf d = v), Nonempty ((C.vertexLink v).Path
        ⟨d, hd⟩ ⟨M.rot d, (M.vertexOf_rot d).trans hd⟩) := fun d hd ↦ by
      obtain ⟨c, hc⟩ := hbij.2 d
      have hcV : C.cornerVertex c = v := by rw [← C.src_outgoing, hc]; exact hd
      have hrev : C.graph.rev (C.incoming c) = M.rot d := by
        rw [← hc]; exact M.rev_incoming_toPolygonalComplex c
      exact C.nonempty_vertexLink_path ⟨c, hcV⟩ hc.symm hrev.symm
    have hcast : ∀ {a b b' : (C.vertexLink v).V}, b.1 = b'.1 →
        (C.vertexLink v).Path a b → (C.vertexLink v).Path a b' := fun h p ↦ Subtype.ext h ▸ p
    have hpow : ∀ (n : ℤ) (d : M.D) (hd : M.vertexOf d = v), Nonempty ((C.vertexLink v).Path
        ⟨d, hd⟩ ⟨(M.rot ^ n) d, (M.vertexOf_rot_zpow n d).trans hd⟩) := by
      intro n d hd
      induction n using Int.induction_on with
      | zero => simp only [zpow_zero, Equiv.Perm.one_apply]; exact ⟨.nil⟩
      | succ m ih =>
        obtain ⟨p⟩ := ih
        obtain ⟨q⟩ := hstep ((M.rot ^ (m : ℤ)) d) ((M.vertexOf_rot_zpow m d).trans hd)
        exact ⟨p.comp (hcast (by
          dsimp only; rw [add_comm (m : ℤ) 1, zpow_add, zpow_one, Equiv.Perm.mul_apply]) q)⟩
      | pred m ih =>
        obtain ⟨p⟩ := ih
        obtain ⟨q⟩ := hstep ((M.rot ^ (-m - 1 : ℤ)) d) ((M.vertexOf_rot_zpow (-m - 1) d).trans hd)
        exact ⟨p.comp (hcast (by
          dsimp only
          rw [← Equiv.Perm.mul_apply, ← zpow_one_add, show (1 : ℤ) + (-m - 1) = -m by omega])
          q).reverse⟩
    rw [(C.vertexLink v).connected_iff, (C.vertexLink v).preconnected_iff]
    refine ⟨⟨⟨d₀, hd₀⟩⟩, fun a b ↦ ?_⟩
    obtain ⟨n, hn⟩ := M.vertexOf_eq_vertexOf_iff.mp (a.2.trans b.2.symm)
    obtain ⟨p⟩ := hpow n a.1 a.2
    exact ⟨hcast hn p⟩
  · rw [C.linkDegree_eq_sideCount_rev_add_sideCount, hsc _, hsc _]

/-- The canonical closed orientable polygonal surface model `M.toSurfaceModel hconn` associated to
a connected ribbon graph `M`. -/
@[expose] noncomputable def toSurfaceModel (hconn : M.IsConnected) : SurfaceModel.{u, u, u} where
  toPolygonalComplex := M.toPolygonalComplex
  finite_face := M.instFintypeFace.finite
  connected := M.toSerreGraph_connected hconn
  hasSurfaceLink := M.hasSurfaceLink_toPolygonalComplex

/-- The one-skeleton of `M.toSurfaceModel hconn` is `M.toSerreGraph`. -/
@[simp, grind =]
theorem graph_toSurfaceModel (hconn : M.IsConnected) :
    (M.toSurfaceModel hconn).graph = M.toSerreGraph := (rfl)

/-- Each face `f` of `M.toSurfaceModel hconn` has `M.faceDegree f` sides. -/
@[simp, grind =]
theorem sides_toSurfaceModel (hconn : M.IsConnected) (f : M.Face) :
    (M.toSurfaceModel hconn).sides f = M.faceDegree f := (rfl)

/-- The `i`-th side of face `f` in `M.toSurfaceModel hconn` is
`(M.facePerm ^ i.1) (Quotient.out f)`. -/
theorem side_toSurfaceModel (hconn : M.IsConnected) (f : M.Face) (i : Fin (M.faceDegree f)) :
    (M.toSurfaceModel hconn).side f i = (M.facePerm ^ i.1) (Quotient.out f) := (rfl)

/-- Vertex degrees in `M.toSerreGraph` agree with `M.vertexDegree`. -/
@[simp, grind =]
theorem toSerreGraph_vertexDegree_eq (v : M.Vertex) :
    M.toSerreGraph.vertexDegree v = M.vertexDegree v := by
  rw [M.toSerreGraph.vertexDegree_def v, M.vertexDegree_def v]
  change Nat.card {d : M.D // M.vertexOf d = v} =
    (Finset.univ.filter fun d : M.D ↦ M.vertexOf d = v).card
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Every dart has side count `1` in `M.toSurfaceModel hconn`. -/
@[simp, grind =]
theorem sideCount_toSurfaceModel (hconn : M.IsConnected) (d : M.D) :
    (M.toSurfaceModel hconn).sideCount d = 1 := by
  have hbij := M.outgoing_toPolygonalComplex_bijective
  obtain ⟨c₀, hc₀⟩ := hbij.2 d
  have _ : Unique {c : M.toPolygonalComplex.Corner // M.toPolygonalComplex.outgoing c = d} :=
    ⟨⟨⟨c₀, hc₀⟩⟩, fun c ↦ Subtype.ext (hbij.1 (c.2.trans hc₀.symm))⟩
  change M.toPolygonalComplex.sideCount d = 1
  rw [M.toPolygonalComplex.sideCount_def d, Nat.card_unique]

/-- Every dart has link degree `2` in `M.toSurfaceModel hconn`. -/
@[simp, grind =]
theorem linkDegree_toSurfaceModel (hconn : M.IsConnected) (d : M.D) :
    (M.toSurfaceModel hconn).linkDegree d = 2 := by
  change M.toPolygonalComplex.linkDegree d = 2
  rw [M.toPolygonalComplex.linkDegree_eq_sideCount_rev_add_sideCount d]
  exact congrArg₂ (· + ·) (M.sideCount_toSurfaceModel hconn (M.edgeRev d))
    (M.sideCount_toSurfaceModel hconn d)

/-- The canonical surface model `M.toSurfaceModel hconn` is closed. -/
theorem isClosed_toSurfaceModel (hconn : M.IsConnected) : (M.toSurfaceModel hconn).IsClosed := by
  rw [isClosed_iff_forall_sideCount_eq_two]
  intro d
  have h1 : (M.toSurfaceModel hconn).sideCount ((M.toSurfaceModel hconn).graph.rev d) = 1 :=
    M.sideCount_toSurfaceModel hconn (M.edgeRev d)
  rw [h1, M.sideCount_toSurfaceModel hconn d]

/-- The canonical surface model `M.toSurfaceModel hconn` is orientable. -/
theorem isOrientable_toSurfaceModel (hconn : M.IsConnected) :
    (M.toSurfaceModel hconn).IsOrientable := by
  rw [PolygonalComplex.isOrientable_iff]
  refine ⟨fun _ ↦ true, fun c c' hne hgeom ↦ ?_⟩
  rw [PolygonalComplex.orientedSide_of_eq_true _ rfl,
    PolygonalComplex.orientedSide_of_eq_true _ rfl]
  have hout_ne : M.toPolygonalComplex.outgoing c' ≠ M.toPolygonalComplex.outgoing c :=
    fun h ↦ hne (M.outgoing_toPolygonalComplex_bijective.1 h).symm
  exact (M.toSerreGraph.toGeomEdge_eq_toGeomEdge_iff.mp hgeom).resolve_left hout_ne

/-- The Euler characteristic of `M.toSurfaceModel hconn` agrees with `M.eulerChar`. -/
@[simp, grind =]
theorem eulerChar_toSurfaceModel (hconn : M.IsConnected) :
    (M.toSurfaceModel hconn).eulerChar = M.eulerChar := by
  have hV : Nat.card (M.toSurfaceModel hconn).graph.V = M.vertexCount := by
    change Nat.card M.Vertex = M.vertexCount; rw [Nat.card_eq_fintype_card, M.vertexCount_def]
  have hF : Nat.card (M.toSurfaceModel hconn).Face = M.faceCount := by
    change Nat.card M.Face = M.faceCount; rw [Nat.card_eq_fintype_card, M.faceCount_def]
  have hE : Nat.card (M.toSurfaceModel hconn).graph.GeomEdge = M.edgeCount := by
    have h1 := (M.toSurfaceModel hconn).graph.natCard_dart_eq_two_mul_geomEdge
    have h2 : Nat.card (M.toSurfaceModel hconn).graph.E = Fintype.card M.D := by
      change Nat.card M.D = Fintype.card M.D; exact Nat.card_eq_fintype_card
    have h3 := M.two_mul_edgeCount; omega
  rw [PolygonalComplex.eulerChar_def, M.eulerChar_def, hV, hE, hF]

/-- The combinatorial genus of `M.toSurfaceModel hconn` agrees with `M.genus`. -/
@[simp, grind =]
theorem genus_toSurfaceModel (hconn : M.IsConnected) :
    (M.toSurfaceModel hconn).genus = M.genus := by
  have hS := SurfaceModel.eulerChar_eq_two_sub_two_mul_genus
    (M.isClosed_toSurfaceModel hconn) (M.isOrientable_toSurfaceModel hconn)
  have hM := hconn.two_sub_two_mul_genus
  rw [M.eulerChar_toSurfaceModel hconn] at hS; omega

end SurfaceBridge

end PaperLib.RibbonGraph

/-! ### Necessity criterion for closed orientable regular triangulations -/

namespace TauCeti.SurfaceModel

section RegularTriangulation

private theorem finRotate_three_cube {n : ℕ} (hn : n = 3) (i : Fin n) :
    finRotate n (finRotate n (finRotate n i)) = i := by
  subst hn; fin_cases i <;> decide

/-- In any closed vertex-regular triangulation of degree `k`, every vertex has degree at least `2`:
degree `0` contradicts nonemptiness of vertex links, and degree `1` forces every incident walk to
alternate across a single edge and fail to close a `3`-sided face. -/
theorem IsClosed.two_le_vertexDegree_of_triangulation {S : SurfaceModel.{u, v, w}} {k : ℕ}
    (hS : S.IsClosed) (htri : ∀ f : S.Face, S.sides f = 3)
    (hreg : ∀ v : S.graph.V, S.graph.vertexDegree v = k) : 2 ≤ k := by
  by_contra hlt
  obtain ⟨v₀⟩ := (S.graph.connected_iff.mp S.connected).1
  obtain ⟨_, hlink_conn, _⟩ := (S.hasSurfaceLink_iff v₀).mp (S.hasSurfaceLink v₀)
  obtain ⟨⟨e₀, he₀⟩, _⟩ := (S.vertexLink v₀).connected_iff.mp hlink_conn
  have hpos : 0 < S.graph.vertexDegree v₀ := by
    rw [SerreGraph.vertexDegree_def]; exact @Nat.card_pos _ ⟨⟨e₀, he₀⟩⟩ _
  have hk1 : k = 1 := by have := hreg v₀; omega
  have hcorners : Nat.card (S.cornersAt v₀) = 1 := by
    rw [hS.natCard_cornersAt_eq_vertexDegree v₀, hreg v₀, hk1]
  obtain ⟨⟨⟨f, i₀⟩, hc₀⟩, -⟩ := Nat.card_eq_one_iff_exists.mp hcorners
  set d₀ : S.graph.E := S.side f i₀
  have hsrc₀ : S.graph.src d₀ = v₀ := by
    change S.graph.src (S.side f i₀) = v₀; rwa [← S.outgoing_def ⟨f, i₀⟩]
  have huniq : ∀ {v : S.graph.V} {d₁ d₂ : S.graph.E},
      S.graph.src d₁ = v → S.graph.src d₂ = v → d₁ = d₂ := by
    intro v d₁ d₂ h₁ h₂
    have hcard : Nat.card {d : S.graph.E // S.graph.src d = v} = 1 := by
      rw [← SerreGraph.vertexDegree_def, hreg v, hk1]
    obtain ⟨_, hmem⟩ := Nat.card_eq_one_iff_exists.mp hcard
    exact congrArg Subtype.val ((hmem ⟨d₁, h₁⟩).trans (hmem ⟨d₂, h₂⟩).symm)
  set w : S.graph.V := S.graph.tgt d₀
  have hne : v₀ ≠ w := fun heq ↦
    S.graph.rev_ne d₀ (huniq (by rw [S.graph.src_rev]; exact heq.symm) hsrc₀)
  let i₁ := finRotate (S.sides f) i₀
  let i₂ := finRotate (S.sides f) i₁
  let i₃ := finRotate (S.sides f) i₂
  have hd₁ : S.side f i₁ = S.graph.rev d₀ :=
    huniq (S.tgt_side f i₀).symm (by rw [S.graph.src_rev])
  have hd₂ : S.side f i₂ = d₀ :=
    huniq (by rw [← S.tgt_side f i₁, hd₁, S.graph.tgt_rev, hsrc₀]) hsrc₀
  have hsrc₃ : S.graph.src (S.side f i₃) = w := by rw [← S.tgt_side f i₂, hd₂]
  dsimp only [i₁, i₂, i₃] at hsrc₃
  rw [finRotate_three_cube (htri f) i₀, hsrc₀] at hsrc₃
  exact hne hsrc₃

/-- For any closed orientable `k`-regular triangulation `S`,
`(Nat.card S.graph.V : ℤ) * (6 - k) = 12 * (1 - S.genus)`. -/
theorem IsClosed.card_V_mul_six_sub_eq_of_regular_triangulation
    {S : SurfaceModel.{u, v, w}} {k : ℕ}
    (hS : S.IsClosed) (ho : S.IsOrientable) (htri : ∀ f : S.Face, S.sides f = 3)
    (hreg : ∀ v : S.graph.V, S.graph.vertexDegree v = k) :
    (Nat.card S.graph.V : ℤ) * (6 - (k : ℤ)) = 12 * (1 - (S.genus : ℤ)) := by
  classical
  cases nonempty_fintype S.graph.V; cases nonempty_fintype S.Face
  have heul := hS.sum_vertexDegree_sub_six_add_sum_two_mul_sides_sub_six
  have hf : ∑ f : S.Face, (2 * (S.sides f : ℤ) - 6) = 0 :=
    Finset.sum_eq_zero fun f _ ↦ by rw [htri f]; norm_num
  have hv : ∑ v : S.graph.V, ((S.graph.vertexDegree v : ℤ) - 6) =
      (Fintype.card S.graph.V : ℤ) * ((k : ℤ) - 6) := by
    rw [Finset.sum_congr rfl fun v _ ↦ by rw [hreg v], Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
  rw [hf, add_zero, hv, S.eulerChar_eq_two_sub_two_mul_genus hS ho] at heul
  rw [Nat.card_eq_fintype_card]; linarith

/-- **Necessity criterion for closed orientable regular triangulations**: if every face of `S` has
`3` sides and every vertex has degree `k`, then `2 ≤ k`; either `k = 6` and `S.genus = 1`, or
`k ≠ 6`, `(k - 6) ∣ 12 * (S.genus - 1)`, and `0 < 12 * (1 - S.genus) / (6 - k)`. -/
theorem IsClosed.regular_triangulation_genus_relation
    {S : SurfaceModel.{u, v, w}} {k : ℕ}
    (hS : S.IsClosed) (ho : S.IsOrientable) (htri : ∀ f : S.Face, S.sides f = 3)
    (hreg : ∀ v : S.graph.V, S.graph.vertexDegree v = k) :
    2 ≤ k ∧ ((k = 6 ∧ S.genus = 1) ∨
      (k ≠ 6 ∧ ((k : ℤ) - 6) ∣ 12 * ((S.genus : ℤ) - 1) ∧
        0 < 12 * (1 - (S.genus : ℤ)) / (6 - (k : ℤ)))) := by
  have hk2 := hS.two_le_vertexDegree_of_triangulation htri hreg
  have hrel := hS.card_V_mul_six_sub_eq_of_regular_triangulation ho htri hreg
  obtain ⟨v₀⟩ := (S.graph.connected_iff.mp S.connected).1
  have hVpos : (0 : ℤ) < (Nat.card S.graph.V : ℤ) := by exact_mod_cast @Nat.card_pos _ ⟨v₀⟩ _
  refine ⟨hk2, ?_⟩
  by_cases hk6 : k = 6
  · left; exact ⟨hk6, by rw [hk6] at hrel; omega⟩
  · right
    have hne : (6 : ℤ) - (k : ℤ) ≠ 0 := by omega
    have hdvd : ((k : ℤ) - 6) ∣ 12 * ((S.genus : ℤ) - 1) :=
      ⟨(Nat.card S.graph.V : ℤ), by linarith⟩
    have hdiv : 12 * (1 - (S.genus : ℤ)) / (6 - (k : ℤ)) = (Nat.card S.graph.V : ℤ) := by
      rw [← hrel]; exact Int.mul_ediv_cancel (Nat.card S.graph.V : ℤ) hne
    exact ⟨hk6, hdvd, hdiv.symm ▸ hVpos⟩

end RegularTriangulation

end TauCeti.SurfaceModel

namespace PaperLib.RibbonGraph

/-- **Ribbon-graph necessity criterion for vertex-regular triangulations**: for any connected
`k`-regular ribbon-graph triangulation `M`, `2 ≤ k`, and either `k = 6` and `M.genus = 1`, or
`k ≠ 6`, `(k - 6) ∣ 12 * (M.genus - 1)`, and `0 < 12 * (1 - M.genus) / (6 - k)`. -/
theorem IsConnected.regular_triangulation_genus_relation {M : RibbonGraph.{u}} {k : ℕ}
    (hconn : M.IsConnected) (htri : M.IsTriangulation)
    (hreg : ∀ v : M.Vertex, M.vertexDegree v = k) :
    2 ≤ k ∧ ((k = 6 ∧ M.genus = 1) ∨
      (k ≠ 6 ∧ ((k : ℤ) - 6) ∣ 12 * ((M.genus : ℤ) - 1) ∧
        0 < 12 * (1 - (M.genus : ℤ)) / (6 - (k : ℤ)))) := by
  have h := (M.isClosed_toSurfaceModel hconn).regular_triangulation_genus_relation
    (M.isOrientable_toSurfaceModel hconn)
    (fun f ↦ (M.sides_toSurfaceModel hconn f).trans (M.isTriangulation_iff.mp htri f))
    (fun v ↦ (M.toSerreGraph_vertexDegree_eq v).trans (hreg v))
  simpa only [M.genus_toSurfaceModel hconn] using h

end PaperLib.RibbonGraph

/-! ### Concrete regular-triangulation examples via `ofFaceEdgeRev` and `toSurfaceModel` -/

namespace RibbonGraphTriangulation

open TauCeti PaperLib.RibbonGraph

private abbrev triangleSphereFacePerm : Equiv.Perm (Fin 6) :=
  Equiv.mk (![1, 2, 0, 4, 5, 3] : Fin 6 → Fin 6) ![2, 0, 1, 5, 3, 4] (by decide) (by decide)

private abbrev triangleSphereEdgeRev : Equiv.Perm (Fin 6) :=
  Equiv.swap 0 5 * Equiv.swap 1 4 * Equiv.swap 2 3

private theorem isPerfectMatching_triangleSphereEdgeRev :
    IsPerfectMatching triangleSphereEdgeRev := by
  rw [isPerfectMatching_iff]; decide

private abbrev triangleSphereMapRaw : PaperLib.RibbonGraph.{0} :=
  { D := Fin 6
    fintypeD := inferInstance
    decidableEqD := inferInstance
    rot := triangleSphereEdgeRev * triangleSphereFacePerm⁻¹
    edgeRev := triangleSphereEdgeRev
    isPerfectMatching_edgeRev := isPerfectMatching_triangleSphereEdgeRev }

/-- The `3`-vertex, `2`-face spherical triangle map on `Fin 6` constructed face-first via
`ofFaceEdgeRev`, with two `3`-cycles `(0 1 2)` and `(3 4 5)` glued along `(0 5)(1 4)(2 3)`. -/
def triangleSphereMap : PaperLib.RibbonGraph.{0} :=
  ofFaceEdgeRev (Fin 6) triangleSphereFacePerm triangleSphereEdgeRev
    isPerfectMatching_triangleSphereEdgeRev

private theorem triangleSphereMap_eq_raw : triangleSphereMap = triangleSphereMapRaw := rfl

/-- `triangleSphereMap` is connected. -/
theorem isConnected_triangleSphereMap : triangleSphereMap.IsConnected := by
  rw [triangleSphereMap_eq_raw, triangleSphereMapRaw.isConnected_iff]
  refine ⟨⟨(0 : Fin 6)⟩, ?_⟩
  let g : Fin 6 → triangleSphereMapRaw.monodromyGroup := fun x ↦ match x with
    | 0 => 1
    | 1 => ⟨triangleSphereMapRaw.rot * triangleSphereMapRaw.edgeRev,
        mul_mem triangleSphereMapRaw.rot_mem_monodromyGroup
          triangleSphereMapRaw.edgeRev_mem_monodromyGroup⟩
    | 2 => ⟨triangleSphereMapRaw.edgeRev * triangleSphereMapRaw.rot,
        mul_mem triangleSphereMapRaw.edgeRev_mem_monodromyGroup
          triangleSphereMapRaw.rot_mem_monodromyGroup⟩
    | 3 => ⟨triangleSphereMapRaw.rot, triangleSphereMapRaw.rot_mem_monodromyGroup⟩
    | 4 => ⟨triangleSphereMapRaw.rot * triangleSphereMapRaw.edgeRev * triangleSphereMapRaw.rot,
        mul_mem (mul_mem triangleSphereMapRaw.rot_mem_monodromyGroup
          triangleSphereMapRaw.edgeRev_mem_monodromyGroup)
          triangleSphereMapRaw.rot_mem_monodromyGroup⟩
    | 5 => ⟨triangleSphereMapRaw.edgeRev, triangleSphereMapRaw.edgeRev_mem_monodromyGroup⟩
  have h0 : ∀ z : Fin 6, g z • (0 : Fin 6) = z := fun z ↦ by fin_cases z <;> decide
  refine ⟨fun x y ↦ ⟨g y * (g x)⁻¹, ?_⟩⟩
  calc (g y * (g x)⁻¹) • x
      = g y • ((g x)⁻¹ • (g x • (0 : Fin 6))) := by rw [mul_smul, h0 x]
    _ = y := by rw [inv_smul_smul, h0 y]

/-- `triangleSphereMap` is a `2`-regular triangulation of genus `0`. -/
theorem triangleSphereMap_regular_triangulation :
    triangleSphereMap.IsTriangulation ∧
      (∀ v : triangleSphereMap.Vertex, triangleSphereMap.vertexDegree v = 2) ∧
      triangleSphereMap.genus = 0 := by
  rw [triangleSphereMap_eq_raw]
  refine ⟨?_, ?_, ?_⟩
  · rw [triangleSphereMapRaw.isTriangulation_iff]
    intro f; obtain ⟨d, rfl⟩ := triangleSphereMapRaw.faceOf_surjective f
    rw [triangleSphereMapRaw.faceDegree_def]; fin_cases d <;> decide
  · intro v; obtain ⟨d, rfl⟩ := triangleSphereMapRaw.vertexOf_surjective v
    rw [triangleSphereMapRaw.vertexDegree_def]; fin_cases d <;> decide
  · have hcardV : triangleSphereMapRaw.vertexCount = 3 := by
      have hbij : Function.Bijective (fun i : Fin 3 ↦
          triangleSphereMapRaw.vertexOf ((![0, 1, 2] : Fin 3 → Fin 6) i)) := by
        refine ⟨by decide, fun v ↦ ?_⟩
        obtain ⟨d, rfl⟩ := triangleSphereMapRaw.vertexOf_surjective v
        fin_cases d <;> first | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩ | exact ⟨2, by decide⟩
      simpa [triangleSphereMapRaw.vertexCount_def] using (Fintype.card_of_bijective hbij).symm
    have hcardF : triangleSphereMapRaw.faceCount = 2 := by
      have hbij : Function.Bijective (fun i : Fin 2 ↦
          triangleSphereMapRaw.faceOf ((![0, 3] : Fin 2 → Fin 6) i)) := by
        refine ⟨by decide, fun f ↦ ?_⟩
        obtain ⟨d, rfl⟩ := triangleSphereMapRaw.faceOf_surjective f
        fin_cases d <;> first | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩
      simpa [triangleSphereMapRaw.faceCount_def] using (Fintype.card_of_bijective hbij).symm
    have hcardE : triangleSphereMapRaw.edgeCount = 3 := by
      have h := triangleSphereMapRaw.two_mul_edgeCount
      have hD : Fintype.card triangleSphereMapRaw.D = 6 := Fintype.card_fin 6
      omega
    have hχ : triangleSphereMapRaw.eulerChar = 2 := by
      rw [triangleSphereMapRaw.eulerChar_def, hcardV, hcardE, hcardF]; norm_num
    rw [triangleSphereMapRaw.genus_def, hχ]; rfl

/-- Explicit examples of closed orientable regular triangulations realizing both the
`k = 2, g = 0` spherical case and the `k = 6, g = 1` toroidal case. -/
theorem exists_regular_triangulation_witnesses :
    (∃ S : TauCeti.SurfaceModel.{0, 0, 0},
        Nontrivial S.graph.V ∧ S.IsClosed ∧ S.IsOrientable ∧
        (∀ f : S.Face, S.sides f = 3) ∧ (∀ v : S.graph.V, S.graph.vertexDegree v = 2) ∧
        S.genus = 0) ∧
      (∃ M : PaperLib.RibbonGraph.{0},
        Nontrivial M.D ∧ M.IsConnected ∧ M.IsTriangulation ∧
        (∀ v : M.Vertex, M.vertexDegree v = 6) ∧ M.genus = 1) := by
  have hneV : triangleSphereMapRaw.vertexOf (0 : Fin 6) ≠
      triangleSphereMapRaw.vertexOf (1 : Fin 6) :=
    mt triangleSphereMapRaw.vertexOf_eq_vertexOf_iff.mp (by decide)
  have hntV : Nontrivial triangleSphereMap.Vertex := by
    rw [triangleSphereMap_eq_raw]; exact ⟨⟨_, _, hneV⟩⟩
  refine ⟨⟨triangleSphereMap.toSurfaceModel isConnected_triangleSphereMap, hntV,
      triangleSphereMap.isClosed_toSurfaceModel isConnected_triangleSphereMap,
      triangleSphereMap.isOrientable_toSurfaceModel isConnected_triangleSphereMap,
      fun f ↦ (triangleSphereMap.sides_toSurfaceModel isConnected_triangleSphereMap f).trans
        ((triangleSphereMap.isTriangulation_iff.mp triangleSphereMap_regular_triangulation.1) f),
      fun v ↦ (triangleSphereMap.toSerreGraph_vertexDegree_eq v).trans
        (triangleSphereMap_regular_triangulation.2.1 v),
      (triangleSphereMap.genus_toSurfaceModel isConnected_triangleSphereMap).trans
        triangleSphereMap_regular_triangulation.2.2⟩,
    ⟨torusTriangulation1, Fintype.one_lt_card_iff_nontrivial.mp (by change 1 < 6; decide),
      isConnected_torusTriangulation1, isTriangulation_torusTriangulation1,
      vertexDegree_torusTriangulation1, ?_⟩⟩
  have h := isConnected_torusTriangulation1.two_sub_two_mul_genus
  rw [eulerChar_torusTriangulation1] at h; omega

end RibbonGraphTriangulation
