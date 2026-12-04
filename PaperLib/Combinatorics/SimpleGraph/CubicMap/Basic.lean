module

public import PaperLib.Combinatorics.RibbonGraph.CleanMap.SimpleEmbedding
public import PaperLib.Combinatorics.RibbonGraph.EdgeDeletion

/-!
# Cubic Ribbon Maps, Factors, and Tait Three-Edge-Colorings

This module develops cubic, loopless, and face-bridgeless uncolored finite ribbon graphs on
`PaperLib.RibbonGraph`, proper face `k`-colorings and Tait proper `3`-edge-colorings, `1`-factors,
`2`-factors, even `2`-factors, cycle components of `2`-factors, Tait's equivalence between proper
`3`-edge-colorability of cubic ribbon graphs and the existence of an even `2`-factor, and concrete
spherical witnesses (`PaperLib.CubicMap.thetaMap`, `PaperLib.CubicMap.tetrahedronMap`, and
`PaperLib.CubicMap.lollipopMap`).

## Main definitions

* `PaperLib.CubicMap.IsCubic`, `PaperLib.CubicMap.IsLoopless`,
  `PaperLib.CubicMap.IsFaceBridgeless`: cubic, loopless, and face-bridgeless predicates on
  `PaperLib.RibbonGraph`.
* `PaperLib.CubicMap.IsProperFaceKColoring`, `PaperLib.CubicMap.IsFaceColorable`,
  `PaperLib.CubicMap.IsProperThreeEdgeColoring`, `PaperLib.CubicMap.IsTaitColorable`: proper
  face `k`-colorings and proper `3`-edge-colorings (Tait colorings).
* `PaperLib.CubicMap.IsOneFactor`, `PaperLib.CubicMap.IsTwoFactor`,
  `PaperLib.CubicMap.TwoFactorDart`, `PaperLib.CubicMap.twoFactorEdgeRev`,
  `PaperLib.CubicMap.IsTwoFactor.vertexMate`, `PaperLib.CubicMap.IsTwoFactor.cycleStep`,
  `PaperLib.CubicMap.IsTwoFactor.cycleGroup`, `PaperLib.CubicMap.IsTwoFactor.CycleComponent`,
  `PaperLib.CubicMap.IsTwoFactor.cycleComponentOf`,
  `PaperLib.CubicMap.IsTwoFactor.SameCycleEdge`, `PaperLib.CubicMap.IsEvenTwoFactor`:
  `1`-factors, `2`-factors, fixed-point-free involution dynamics, unoriented cycle components,
  and even `2`-factors.
* `PaperLib.CubicMap.twoFactorOfColor`, `PaperLib.CubicMap.threeEdgeColoringOfBool`,
  `PaperLib.CubicMap.IsTwoFactor.alternatingEdgeColoring`,
  `PaperLib.CubicMap.IsTwoFactor.alternatingEdgeColoringEquiv`: constructive conversions between
  Tait `3`-edge-colorings, even `2`-factors, and component-indexed alternating `Bool`-colorings.
* `PaperLib.CubicMap.thetaMap`, `PaperLib.CubicMap.tetrahedronMap`,
  `PaperLib.CubicMap.lollipopMap`: explicit spherical cubic ribbon-graph witnesses.

## Main results

* `PaperLib.CubicMap.Iso.isCubic_iff`, `PaperLib.CubicMap.Iso.isLoopless_iff`,
  `PaperLib.CubicMap.Iso.isFaceBridgeless_iff`, `PaperLib.CubicMap.Iso.isFaceColorable_iff`,
  `PaperLib.CubicMap.Iso.isTaitColorable_iff`: isomorphism invariance of map regularity and
  coloring predicates.
* `PaperLib.CubicMap.IsCubic.three_mul_vertexCount_eq_card_D`,
  `PaperLib.CubicMap.IsCubic.three_mul_vertexCount_eq_two_mul_edgeCount`,
  `PaperLib.CubicMap.IsCubic.even_vertexCount`, `PaperLib.CubicMap.isFaceBridgeless_dual_iff`,
  `PaperLib.CubicMap.isLoopless_dual_iff`, `PaperLib.CubicMap.IsFaceBridgeless.two_le_vertexDegree`,
  `PaperLib.CubicMap.IsCubic.isLoopless_of_isFaceBridgeless`,
  `PaperLib.CubicMap.IsPlanar.isFaceBridgeless_iff_forall_isConnected_deleteEdge`,
  `PaperLib.CubicMap.IsCubic.isFaceBridgeless_iff_forall_isConnected_deleteEdge`: cubic handshake
  identities, Poincaré duality exchange, minimum degree `≥ 2`, looplessness of cubic
  face-bridgeless maps, and the planar edge-deletion bridge criterion.
* `PaperLib.CubicMap.IsFaceColorable.isFaceBridgeless`,
  `PaperLib.CubicMap.IsProperThreeEdgeColoring.isLoopless`,
  `PaperLib.CubicMap.IsProperThreeEdgeColoring.exists_dart_of_color`: face-bridgelessness and
  looplessness consequences of colorings, and unique color incidence at cubic vertices.
* `PaperLib.CubicMap.IsCubic.isTwoFactor_iff_isOneFactor_compl`,
  `PaperLib.CubicMap.IsTwoFactor.not_sameCycle_cycleStep_twoFactorEdgeRev`,
  `PaperLib.CubicMap.IsTwoFactor.orbitRel_cycleGroup_iff`,
  `PaperLib.CubicMap.IsTwoFactor.sameCycleEdge_edgeOf_iff`: complementation between `1`- and
  `2`-factors, orientation separation of `cycleStep` and `twoFactorEdgeRev`, and unoriented cycle
  component characterizations.
* `PaperLib.CubicMap.IsProperThreeEdgeColoring.isEvenTwoFactor_twoFactorOfColor`,
  `PaperLib.CubicMap.IsTwoFactor.isProperThreeEdgeColoring_threeEdgeColoringOfBool`,
  `PaperLib.CubicMap.IsTwoFactor.card_alternatingEdgeColorings`,
  `PaperLib.CubicMap.IsCubic.isTaitColorable_iff_exists_isEvenTwoFactor`: Tait's equivalence
  between `3`-edge-colorability of cubic ribbon graphs and existence of an even `2`-factor, with
  `2 ^ Fintype.card hS.CycleComponent` alternating edge colorings per even `2`-factor.

## Implementation notes

tex`, and bibliographic metadata live in
  `annotations/PaperLib/Combinatorics/SimpleGraph/CubicMap/Basic.jsonl`.
* All definitions and proofs work under standard Lean axioms (`propext`, `Classical.choice`,
  `Quot.sound`) on the finite dart-level ribbon graph carrier `PaperLib.RibbonGraph`.

## References

* P. G. Tait, *4. On the Colouring of Maps*, Proc. R. Soc. Edinb. **10** (1880), 501–503,
  `doi:10.1017/s0370164600044229`.
* S. Chmutov, *Generalized duality for graphs on surfaces and the signed Bollobás–Riordan
  polynomial*, J. Combin. Theory Ser. B **99** (2009), no. 3, 617–638,
  `doi:10.1016/j.jctb.2008.09.007`.
* J. A. Ellis-Monaghan and I. Moffatt, *Graphs on Surfaces*, Springer, 2013,
  `doi:10.1007/978-1-4614-6971-1`.
-/

public section

namespace PaperLib.CubicMap

open Equiv Equiv.Perm Finset TauCeti

universe u

/-! ### 1. Cubic, Loopless, and Face-Bridgeless Ribbon Graphs -/

section CubicAndBridgeless

variable (M : RibbonGraph.{u})

/-- A ribbon graph is **cubic** (`3`-regular) when every vertex has dart degree `3`. -/
def IsCubic : Prop := ∀ v : M.Vertex, M.vertexDegree v = 3

theorem isCubic_def : IsCubic M = ∀ v : M.Vertex, M.vertexDegree v = 3 := (rfl)

@[grind =]
theorem isCubic_iff : IsCubic M ↔ ∀ v : M.Vertex, M.vertexDegree v = 3 := Iff.rfl

/-- Computable decidability of `PaperLib.CubicMap.IsCubic`. -/
instance instDecidableIsCubic : Decidable (IsCubic M) :=
  inferInstanceAs (Decidable (∀ v : M.Vertex, M.vertexDegree v = 3))

/-- A ribbon graph is **loopless** when the two darts of every edge have distinct incident
vertices. -/
def IsLoopless : Prop := ∀ d : M.D, M.vertexOf d ≠ M.vertexOf (M.edgeRev d)

theorem isLoopless_def :
    IsLoopless M = ∀ d : M.D, M.vertexOf d ≠ M.vertexOf (M.edgeRev d) := (rfl)

@[grind =]
theorem isLoopless_iff :
    IsLoopless M ↔ ∀ d : M.D, M.vertexOf d ≠ M.vertexOf (M.edgeRev d) := Iff.rfl

/-- Computable decidability of `PaperLib.CubicMap.IsLoopless`. -/
instance instDecidableIsLoopless : Decidable (IsLoopless M) :=
  inferInstanceAs (Decidable (∀ d : M.D, M.vertexOf d ≠ M.vertexOf (M.edgeRev d)))

/-- A ribbon graph is **face-bridgeless** (dual-loopless) when the two darts of every edge lie on
distinct faces. -/
def IsFaceBridgeless : Prop := ∀ d : M.D, M.faceOf d ≠ M.faceOf (M.edgeRev d)

theorem isFaceBridgeless_def :
    IsFaceBridgeless M = ∀ d : M.D, M.faceOf d ≠ M.faceOf (M.edgeRev d) := (rfl)

@[grind =]
theorem isFaceBridgeless_iff :
    IsFaceBridgeless M ↔ ∀ d : M.D, M.faceOf d ≠ M.faceOf (M.edgeRev d) := Iff.rfl

/-- Computable decidability of `PaperLib.CubicMap.IsFaceBridgeless`. -/
instance instDecidableIsFaceBridgeless : Decidable (IsFaceBridgeless M) :=
  inferInstanceAs (Decidable (∀ d : M.D, M.faceOf d ≠ M.faceOf (M.edgeRev d)))

end CubicAndBridgeless

section CubicAndBridgelessProps

/-- Isomorphisms of ribbon graphs preserve cubicity. -/
theorem Iso.isCubic_iff {M N : RibbonGraph.{u}} (f : M.Iso N) : IsCubic M ↔ IsCubic N := by
  rw [CubicMap.isCubic_iff M, CubicMap.isCubic_iff N]
  exact ⟨fun h w ↦ by rw [← f.vertexEquiv.apply_symm_apply w, f.vertexDegree_eq]; exact h _,
    fun h v ↦ by rw [← f.vertexDegree_eq]; exact h _⟩

/-- Isomorphisms of ribbon graphs preserve looplessness. -/
theorem Iso.isLoopless_iff {M N : RibbonGraph.{u}} (f : M.Iso N) :
    IsLoopless M ↔ IsLoopless N := by
  have hmp : ∀ {A B : RibbonGraph.{u}}, A.Iso B → IsLoopless A → IsLoopless B :=
    fun g h d hd ↦ h (g.dart.symm d) <| g.vertexEquiv.injective <| by
      rw [g.vertexEquiv_vertexOf, g.vertexEquiv_vertexOf, g.map_edgeRev, g.dart.apply_symm_apply]
      exact hd
  exact ⟨hmp f, hmp f.symm⟩

/-- Isomorphisms of ribbon graphs preserve face-bridgelessness. -/
theorem Iso.isFaceBridgeless_iff {M N : RibbonGraph.{u}} (f : M.Iso N) :
    IsFaceBridgeless M ↔ IsFaceBridgeless N := by
  have hmp : ∀ {A B : RibbonGraph.{u}}, A.Iso B → IsFaceBridgeless A → IsFaceBridgeless B :=
    fun g h d hd ↦ h (g.dart.symm d) <| g.faceEquiv.injective <| by
      rw [g.faceEquiv_faceOf, g.faceEquiv_faceOf, g.map_edgeRev, g.dart.apply_symm_apply]
      exact hd
  exact ⟨hmp f, hmp f.symm⟩

/-- Every simple ribbon graph is loopless. -/
theorem IsSimple.isLoopless {M : RibbonGraph.{u}} (hM : M.IsSimple) : IsLoopless M :=
  (M.isSimple_iff.mp hM).1

/-- In any cubic ribbon graph, `3 * vertexCount = card D`. -/
theorem IsCubic.three_mul_vertexCount_eq_card_D {M : RibbonGraph.{u}} (hM : IsCubic M) :
    3 * M.vertexCount = Fintype.card M.D := by
  have hsum := M.sum_vertexDegree
  rwa [Finset.sum_congr rfl fun v _ ↦ hM v, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    ← M.vertexCount_def, mul_comm] at hsum

/-- In any cubic ribbon graph, `3 * vertexCount = 2 * edgeCount`. -/
theorem IsCubic.three_mul_vertexCount_eq_two_mul_edgeCount {M : RibbonGraph.{u}} (hM : IsCubic M) :
    3 * M.vertexCount = 2 * M.edgeCount := by
  rw [hM.three_mul_vertexCount_eq_card_D, ← M.two_mul_edgeCount]

/-- Every cubic ribbon graph has an even number of vertices. -/
theorem IsCubic.even_vertexCount {M : RibbonGraph.{u}} (hM : IsCubic M) : Even M.vertexCount := by
  have h := hM.three_mul_vertexCount_eq_two_mul_edgeCount
  rw [Nat.even_iff]; omega

/-- The Poincaré dual `M.dual` is face-bridgeless if and only if `M` is loopless. -/
@[simp]
theorem isFaceBridgeless_dual_iff (M : RibbonGraph.{u}) :
    IsFaceBridgeless M.dual ↔ IsLoopless M := by
  rw [isFaceBridgeless_iff M.dual, isLoopless_iff M]
  change (∀ d : M.D, M.dual.faceOf d ≠ M.dual.faceOf (M.edgeRev d)) ↔ _
  refine forall_congr' fun d ↦ not_congr ?_
  rw [← M.dualFaceEquivVertex.apply_eq_iff_eq, M.dualFaceEquivVertex_faceOf,
    M.dualFaceEquivVertex_faceOf, M.edgeRev_apply_apply, eq_comm]

/-- The Poincaré dual `M.dual` is loopless if and only if `M` is face-bridgeless. -/
@[simp]
theorem isLoopless_dual_iff (M : RibbonGraph.{u}) :
    IsLoopless M.dual ↔ IsFaceBridgeless M := Iff.rfl

/-- Every vertex of a face-bridgeless ribbon graph has degree at least `2`. -/
theorem IsFaceBridgeless.two_le_vertexDegree {M : RibbonGraph.{u}} (hM : IsFaceBridgeless M)
    (v : M.Vertex) : 2 ≤ M.vertexDegree v := by
  obtain ⟨d, rfl⟩ := M.vertexOf_surjective v
  have h1 := M.one_le_vertexDegree (M.vertexOf d)
  by_contra hlt
  have hdeg1 : M.vertexDegree (M.vertexOf d) = 1 := by omega
  have hrot : M.rot d = d := by simpa [hdeg1] using M.rot_pow_vertexDegree d
  have hfp : M.facePerm (M.edgeRev d) = d := by
    rw [M.facePerm_eq_rot_inv_mul_edgeRev, Perm.mul_apply, M.edgeRev_apply_apply,
      Perm.inv_def, Equiv.symm_apply_eq]
    exact hrot.symm
  exact hM d ((congrArg M.faceOf hfp.symm).trans (M.faceOf_facePerm _))

/-- Every cubic face-bridgeless ribbon graph is loopless: a self-loop at a degree-`3` vertex forces
its third incident edge to be a face-bridge (`(facePerm ^ 2) (edgeRev g) = g`). -/
theorem IsCubic.isLoopless_of_isFaceBridgeless {M : RibbonGraph.{u}} (hcub : IsCubic M)
    (hbr : IsFaceBridgeless M) : IsLoopless M := by
  rw [isLoopless_iff]
  have hcase : ∀ x : M.D, M.rot x = M.edgeRev x → False := fun x hx ↦ by
    let g : M.D := M.rot (M.edgeRev x)
    have h3 : (M.rot ^ 3) x = x := by simpa [hcub (M.vertexOf x)] using M.rot_pow_vertexDegree x
    have hrot_g : M.rot g = x := by simpa [g, hx, pow_succ, Perm.mul_apply] using h3
    have hfp1 : M.facePerm (M.edgeRev g) = M.edgeRev x := by
      rw [M.facePerm_eq_rot_inv_mul_edgeRev, Perm.mul_apply, M.edgeRev_apply_apply,
        Perm.inv_def, Equiv.symm_apply_eq]
    have hfp2 : M.facePerm (M.edgeRev x) = g := by
      rw [M.facePerm_eq_rot_inv_mul_edgeRev, Perm.mul_apply, M.edgeRev_apply_apply,
        Perm.inv_def, Equiv.symm_apply_eq]
      exact hrot_g.symm
    have hface : M.faceOf g = M.faceOf (M.edgeRev g) :=
      (congrArg M.faceOf hfp2.symm).trans
        ((M.faceOf_facePerm _).trans
          ((congrArg M.faceOf hfp1.symm).trans (M.faceOf_facePerm _)))
    exact hbr g hface
  intro d hv
  let idx := (M.vertexCycleEquiv d).symm ⟨M.edgeRev d, hv.symm⟩
  have hpow : (M.rot ^ idx.val) d = M.edgeRev d := by
    have happ := congrArg Subtype.val
      ((M.vertexCycleEquiv d).apply_symm_apply ⟨M.edgeRev d, hv.symm⟩)
    rwa [M.vertexCycleEquiv_apply_val] at happ
  have hlt3 : idx.val < 3 := by simpa [hcub (M.vertexOf d)] using idx.isLt
  rcases (by omega : idx.val = 0 ∨ idx.val = 1 ∨ idx.val = 2) with h0 | h1 | h2
  · rw [h0, pow_zero, Perm.one_apply] at hpow; exact M.edgeRev_ne d hpow.symm
  · rw [h1, pow_one] at hpow; exact hcase d hpow
  · rw [h2] at hpow
    have h3 : (M.rot ^ 3) d = d := by simpa [hcub (M.vertexOf d)] using M.rot_pow_vertexDegree d
    refine hcase (M.edgeRev d) ?_
    rw [M.edgeRev_apply_apply, ← hpow]
    simpa [pow_succ, Perm.mul_apply] using h3

/-- **Planar face-bridgelessness via edge deletion (leafless maps with `≥ 2` edges).** For a planar
ribbon graph `M` with `2 ≤ M.edgeCount` and minimum vertex degree `∀ v, 2 ≤ M.vertexDegree v`,
`M` is face-bridgeless if and only if deleting any edge leaves a connected ribbon graph. -/
theorem IsPlanar.isFaceBridgeless_iff_forall_isConnected_deleteEdge {M : RibbonGraph.{u}}
    (hplan : M.IsPlanar) (hE : 2 ≤ M.edgeCount) (hdeg : ∀ v : M.Vertex, 2 ≤ M.vertexDegree v) :
    IsFaceBridgeless M ↔ ∀ d : M.D, (M.deleteEdge d).IsConnected := by
  have hconn : M.IsConnected := (M.isPlanar_iff.mp hplan).1
  have hnot_leaf : ∀ x : M.D, M.rot x ≠ x := fun x hx ↦ by
    have h1 : M.vertexDegree (M.vertexOf x) = 1 := by
      rwa [M.vertexDegree_vertexOf_eq_minimalPeriod, Function.minimalPeriod_eq_one_iff_isFixedPt]
    have h2 := hdeg (M.vertexOf x); omega
  rw [isFaceBridgeless_iff]
  refine ⟨fun hbr d ↦ hconn.isConnected_deleteEdge_of_faceOf_ne hE (hbr d), fun hdel d hface ↦ ?_⟩
  have hcc2 := hplan.componentCount_deleteEdge_of_bridge hE hface (hnot_leaf d)
    (hnot_leaf (M.edgeRev d))
  have hcc1 := ((M.deleteEdge d).isConnected_iff_componentCount_eq_one).mp (hdel d)
  omega

/-- **Planar face-bridgelessness via edge deletion (cubic maps).** A cubic planar ribbon graph is
face-bridgeless if and only if deleting any edge leaves a connected ribbon graph. -/
theorem IsCubic.isFaceBridgeless_iff_forall_isConnected_deleteEdge {M : RibbonGraph.{u}}
    (hcub : IsCubic M) (hplan : M.IsPlanar) :
    IsFaceBridgeless M ↔ ∀ d : M.D, (M.deleteEdge d).IsConnected := by
  obtain ⟨⟨d₀⟩, _⟩ := M.isConnected_iff.mp (M.isPlanar_iff.mp hplan).1
  have hv_pos : 0 < M.vertexCount := M.vertexCount_def ▸ Fintype.card_pos_iff.mpr ⟨M.vertexOf d₀⟩
  obtain ⟨m, hm⟩ := hcub.even_vertexCount
  have h3 := hcub.three_mul_vertexCount_eq_two_mul_edgeCount
  exact IsPlanar.isFaceBridgeless_iff_forall_isConnected_deleteEdge hplan (by omega)
    fun v ↦ by rw [hcub v]; decide

end CubicAndBridgelessProps

/-! ### 2. Proper Face Colorings and Tait `3`-Edge-Colorings -/

section Colorings

variable (M : RibbonGraph.{u})

/-- A map `c : M.Face → Fin k` is a **proper face `k`-coloring** when the two faces across every
edge receive distinct colors. -/
def IsProperFaceKColoring {k : ℕ} (c : M.Face → Fin k) : Prop :=
  ∀ d : M.D, c (M.faceOf d) ≠ c (M.faceOf (M.edgeRev d))

theorem isProperFaceKColoring_def {k : ℕ} (c : M.Face → Fin k) :
    IsProperFaceKColoring M c = ∀ d : M.D, c (M.faceOf d) ≠ c (M.faceOf (M.edgeRev d)) := (rfl)

@[grind =]
theorem isProperFaceKColoring_iff {k : ℕ} (c : M.Face → Fin k) :
    IsProperFaceKColoring M c ↔ ∀ d : M.D, c (M.faceOf d) ≠ c (M.faceOf (M.edgeRev d)) := Iff.rfl

/-- Computable decidability of `PaperLib.CubicMap.IsProperFaceKColoring`. -/
instance instDecidableIsProperFaceKColoring {k : ℕ} (c : M.Face → Fin k) :
    Decidable (IsProperFaceKColoring M c) :=
  inferInstanceAs (Decidable (∀ d : M.D, c (M.faceOf d) ≠ c (M.faceOf (M.edgeRev d))))

/-- A ribbon graph is **face `k`-colorable** when it admits a proper face `k`-coloring. -/
def IsFaceColorable (k : ℕ) : Prop := ∃ c : M.Face → Fin k, IsProperFaceKColoring M c

theorem isFaceColorable_def (k : ℕ) :
    IsFaceColorable M k = ∃ c : M.Face → Fin k, IsProperFaceKColoring M c := (rfl)

@[grind =]
theorem isFaceColorable_iff (k : ℕ) :
    IsFaceColorable M k ↔ ∃ c : M.Face → Fin k, IsProperFaceKColoring M c := Iff.rfl

/-- Computable decidability of `PaperLib.CubicMap.IsFaceColorable`. -/
instance instDecidableIsFaceColorable (k : ℕ) : Decidable (IsFaceColorable M k) :=
  inferInstanceAs (Decidable (∃ c : M.Face → Fin k, IsProperFaceKColoring M c))

/-- A map `c : M.Edge → Fin 3` is a **proper `3`-edge-coloring** (Tait coloring) when distinct
darts incident to the same vertex always carry distinct edge colors. -/
def IsProperThreeEdgeColoring (c : M.Edge → Fin 3) : Prop :=
  ∀ d₁ d₂ : M.D, M.vertexOf d₁ = M.vertexOf d₂ → c (M.edgeOf d₁) = c (M.edgeOf d₂) → d₁ = d₂

theorem isProperThreeEdgeColoring_def (c : M.Edge → Fin 3) :
    IsProperThreeEdgeColoring M c =
      ∀ d₁ d₂ : M.D, M.vertexOf d₁ = M.vertexOf d₂ →
        c (M.edgeOf d₁) = c (M.edgeOf d₂) → d₁ = d₂ := (rfl)

@[grind =]
theorem isProperThreeEdgeColoring_iff (c : M.Edge → Fin 3) :
    IsProperThreeEdgeColoring M c ↔
      ∀ d₁ d₂ : M.D, M.vertexOf d₁ = M.vertexOf d₂ →
        c (M.edgeOf d₁) = c (M.edgeOf d₂) → d₁ = d₂ := Iff.rfl

/-- Computable decidability of `PaperLib.CubicMap.IsProperThreeEdgeColoring`. -/
instance instDecidableIsProperThreeEdgeColoring (c : M.Edge → Fin 3) :
    Decidable (IsProperThreeEdgeColoring M c) :=
  inferInstanceAs
    (Decidable (∀ d₁ d₂ : M.D, M.vertexOf d₁ = M.vertexOf d₂ →
      c (M.edgeOf d₁) = c (M.edgeOf d₂) → d₁ = d₂))

/-- A ribbon graph is **Tait-colorable** when it admits a proper `3`-edge-coloring. -/
def IsTaitColorable : Prop := ∃ c : M.Edge → Fin 3, IsProperThreeEdgeColoring M c

theorem isTaitColorable_def :
    IsTaitColorable M = ∃ c : M.Edge → Fin 3, IsProperThreeEdgeColoring M c := (rfl)

@[grind =]
theorem isTaitColorable_iff :
    IsTaitColorable M ↔ ∃ c : M.Edge → Fin 3, IsProperThreeEdgeColoring M c := Iff.rfl

/-- Computable decidability of `PaperLib.CubicMap.IsTaitColorable`. -/
instance instDecidableIsTaitColorable : Decidable (IsTaitColorable M) :=
  inferInstanceAs (Decidable (∃ c : M.Edge → Fin 3, IsProperThreeEdgeColoring M c))

end Colorings

section ColoringProps

/-- Isomorphisms of ribbon graphs preserve `k`-face-colorability. -/
theorem Iso.isFaceColorable_iff {M N : RibbonGraph.{u}} (f : M.Iso N) (k : ℕ) :
    IsFaceColorable M k ↔ IsFaceColorable N k := by
  have hmp : ∀ {A B : RibbonGraph.{u}}, A.Iso B →
      IsFaceColorable A k → IsFaceColorable B k := by
    rintro A B g ⟨c, hc⟩
    refine ⟨fun q ↦ c (g.faceEquiv.symm q), fun d ↦ ?_⟩
    dsimp only
    rw [g.faceEquiv_symm_faceOf, g.faceEquiv_symm_faceOf, ← g.symm_dart_apply,
      ← g.symm_dart_apply, g.symm.map_edgeRev, g.symm_dart_apply]
    exact hc (g.dart.symm d)
  exact ⟨hmp f, hmp f.symm⟩

/-- Any ribbon graph admitting a proper face `k`-coloring is face-bridgeless. -/
theorem IsProperFaceKColoring.isFaceBridgeless {M : RibbonGraph.{u}} {k : ℕ}
    {c : M.Face → Fin k} (hc : IsProperFaceKColoring M c) : IsFaceBridgeless M :=
  fun d h ↦ hc d (congrArg c h)

/-- Any face `k`-colorable ribbon graph is face-bridgeless. -/
theorem IsFaceColorable.isFaceBridgeless {M : RibbonGraph.{u}} {k : ℕ}
    (h : IsFaceColorable M k) : IsFaceBridgeless M :=
  let ⟨_, hc⟩ := h; hc.isFaceBridgeless

/-- Monotonicity of `IsFaceColorable` in the number of colors `k ≤ l`. -/
theorem IsFaceColorable.mono {M : RibbonGraph.{u}} {k l : ℕ} (hkl : k ≤ l)
    (h : IsFaceColorable M k) : IsFaceColorable M l :=
  let ⟨c, hc⟩ := h
  ⟨fun q ↦ Fin.castLE hkl (c q), fun d hd ↦ hc d (Fin.castLE_inj.mp hd)⟩

/-- Isomorphisms of ribbon graphs preserve Tait `3`-edge-colorability. -/
theorem Iso.isTaitColorable_iff {M N : RibbonGraph.{u}} (f : M.Iso N) :
    IsTaitColorable M ↔ IsTaitColorable N := by
  have hmp : ∀ {A B : RibbonGraph.{u}}, A.Iso B →
      IsTaitColorable A → IsTaitColorable B := by
    rintro A B g ⟨c, hc⟩
    refine ⟨fun e ↦ c (g.edgeEquiv.symm e), fun d₁ d₂ hv hcol ↦ ?_⟩
    dsimp only at hcol
    rw [g.edgeEquiv_symm_edgeOf, g.edgeEquiv_symm_edgeOf] at hcol
    refine g.dart.symm.injective (hc _ _ ?_ hcol)
    rw [← g.vertexEquiv_symm_vertexOf, ← g.vertexEquiv_symm_vertexOf, hv]
  exact ⟨hmp f, hmp f.symm⟩

/-- Every ribbon graph admitting a proper `3`-edge-coloring is loopless. -/
theorem IsProperThreeEdgeColoring.isLoopless {M : RibbonGraph.{u}} {c : M.Edge → Fin 3}
    (hc : IsProperThreeEdgeColoring M c) : IsLoopless M :=
  fun d hv ↦ M.edgeRev_ne d (hc d (M.edgeRev d) hv (by rw [M.edgeOf_edgeRev])).symm

/-- Every Tait-colorable ribbon graph is loopless. -/
theorem IsTaitColorable.isLoopless {M : RibbonGraph.{u}} (h : IsTaitColorable M) :
    IsLoopless M :=
  let ⟨_, hc⟩ := h; hc.isLoopless

/-- At every vertex `v` of a cubic ribbon graph equipped with a proper `3`-edge-coloring `c`, each
color `i : Fin 3` appears on a unique dart incident to `v`. -/
theorem IsProperThreeEdgeColoring.exists_dart_of_color {M : RibbonGraph.{u}} {c : M.Edge → Fin 3}
    (hcub : IsCubic M) (hc : IsProperThreeEdgeColoring M c) (v : M.Vertex) (i : Fin 3) :
    ∃! d : M.D, M.vertexOf d = v ∧ c (M.edgeOf d) = i := by
  let φ : {d : M.D // M.vertexOf d = v} → Fin 3 := fun d ↦ c (M.edgeOf d.1)
  have hinj : Function.Injective φ := fun d₁ d₂ hcol ↦
    Subtype.ext (hc d₁.1 d₂.1 (d₁.2.trans d₂.2.symm) hcol)
  have hbij : Function.Bijective φ :=
    (Fintype.bijective_iff_injective_and_card φ).mpr
      ⟨hinj, by rw [Fintype.card_subtype, ← M.vertexDegree_def, hcub v, Fintype.card_fin]⟩
  obtain ⟨⟨d₀, hd₀v⟩, hd₀c⟩ := hbij.2 i
  exact ⟨d₀, ⟨hd₀v, hd₀c⟩,
    fun d' ⟨hd'v, hd'c⟩ ↦ hc d' d₀ (hd'v.trans hd₀v.symm) (hd'c.trans hd₀c.symm)⟩

end ColoringProps

/-! ### 3. `1`-Factors, `2`-Factors, Even `2`-Factors, and Cycle Components -/

section FactorsAndCycles

variable (M : RibbonGraph.{u})

/-- An edge subset `S : Finset M.Edge` is a **`1`-factor** (perfect matching) of `M` when every
vertex is incident to exactly `1` dart whose underlying edge lies in `S`. -/
def IsOneFactor (S : Finset M.Edge) : Prop :=
  ∀ v : M.Vertex, (Finset.univ.filter fun d : M.D ↦ M.vertexOf d = v ∧ M.edgeOf d ∈ S).card = 1

theorem isOneFactor_def (S : Finset M.Edge) :
    IsOneFactor M S =
      ∀ v : M.Vertex,
        (Finset.univ.filter fun d : M.D ↦ M.vertexOf d = v ∧ M.edgeOf d ∈ S).card = 1 := (rfl)

@[grind =]
theorem isOneFactor_iff (S : Finset M.Edge) :
    IsOneFactor M S ↔
      ∀ v : M.Vertex,
        (Finset.univ.filter fun d : M.D ↦ M.vertexOf d = v ∧ M.edgeOf d ∈ S).card = 1 := Iff.rfl

/-- Computable decidability of `PaperLib.CubicMap.IsOneFactor`. -/
instance instDecidableIsOneFactor (S : Finset M.Edge) : Decidable (IsOneFactor M S) :=
  inferInstanceAs
    (Decidable (∀ v : M.Vertex,
      (Finset.univ.filter fun d : M.D ↦ M.vertexOf d = v ∧ M.edgeOf d ∈ S).card = 1))

/-- An edge subset `S : Finset M.Edge` is a **`2`-factor** of `M` when every vertex is incident to
exactly `2` darts whose underlying edges lie in `S`. -/
def IsTwoFactor (S : Finset M.Edge) : Prop :=
  ∀ v : M.Vertex, (Finset.univ.filter fun d : M.D ↦ M.vertexOf d = v ∧ M.edgeOf d ∈ S).card = 2

theorem isTwoFactor_def (S : Finset M.Edge) :
    IsTwoFactor M S =
      ∀ v : M.Vertex,
        (Finset.univ.filter fun d : M.D ↦ M.vertexOf d = v ∧ M.edgeOf d ∈ S).card = 2 := (rfl)

@[grind =]
theorem isTwoFactor_iff (S : Finset M.Edge) :
    IsTwoFactor M S ↔
      ∀ v : M.Vertex,
        (Finset.univ.filter fun d : M.D ↦ M.vertexOf d = v ∧ M.edgeOf d ∈ S).card = 2 := Iff.rfl

/-- Computable decidability of `PaperLib.CubicMap.IsTwoFactor`. -/
instance instDecidableIsTwoFactor (S : Finset M.Edge) : Decidable (IsTwoFactor M S) :=
  inferInstanceAs
    (Decidable (∀ v : M.Vertex,
      (Finset.univ.filter fun d : M.D ↦ M.vertexOf d = v ∧ M.edgeOf d ∈ S).card = 2))

/-- In a cubic ribbon graph, an edge set `S` is a `2`-factor if and only if its complement `Sᶜ` is
a `1`-factor. -/
theorem IsCubic.isTwoFactor_iff_isOneFactor_compl {M : RibbonGraph.{u}} (hcub : IsCubic M)
    (S : Finset M.Edge) : IsTwoFactor M S ↔ IsOneFactor M Sᶜ := by
  rw [isTwoFactor_iff M, isOneFactor_iff M]
  refine forall_congr' fun v ↦ ?_
  let fv : Finset M.D := Finset.univ.filter fun d : M.D ↦ M.vertexOf d = v
  have hS_eq : (Finset.univ.filter fun d : M.D ↦ M.vertexOf d = v ∧ M.edgeOf d ∈ S) =
      fv.filter fun d ↦ M.edgeOf d ∈ S := (Finset.filter_filter _ _ _).symm
  have hSc_eq : (Finset.univ.filter fun d : M.D ↦ M.vertexOf d = v ∧ M.edgeOf d ∈ Sᶜ) =
      fv.filter fun d ↦ ¬ M.edgeOf d ∈ S := by ext d; simp [fv]
  have hsum := Finset.card_filter_add_card_filter_not (s := fv) (fun d ↦ M.edgeOf d ∈ S)
  have hfv : fv.card = 3 := by rw [← M.vertexDegree_def, hcub v]
  rw [hS_eq, hSc_eq]; omega

/-- The subtype of darts whose underlying unoriented edge belongs to `S : Finset M.Edge`. -/
abbrev TwoFactorDart (S : Finset M.Edge) : Type u := {d : M.D // M.edgeOf d ∈ S}

/-- Restriction of the fixed-point-free edge-reversal involution `M.edgeRev` to
`TwoFactorDart M S`. -/
def twoFactorEdgeRev (S : Finset M.Edge) : Perm (TwoFactorDart M S) :=
  M.edgeRev.subtypePerm fun d ↦ by rw [M.edgeOf_edgeRev]

@[simp, grind =]
theorem twoFactorEdgeRev_apply_val (S : Finset M.Edge) (d : TwoFactorDart M S) :
    (twoFactorEdgeRev M S d).1 = M.edgeRev d.1 := (rfl)

@[simp, grind =]
theorem twoFactorEdgeRev_apply_apply (S : Finset M.Edge) (d : TwoFactorDart M S) :
    twoFactorEdgeRev M S (twoFactorEdgeRev M S d) = d :=
  Subtype.ext (M.edgeRev_apply_apply d.1)

/-- `Function.Involutive` form of `twoFactorEdgeRev_apply_apply`. -/
theorem involutive_twoFactorEdgeRev (S : Finset M.Edge) :
    Function.Involutive (twoFactorEdgeRev M S) := twoFactorEdgeRev_apply_apply M S

@[simp]
theorem twoFactorEdgeRev_ne (S : Finset M.Edge) (d : TwoFactorDart M S) :
    twoFactorEdgeRev M S d ≠ d :=
  fun h ↦ M.edgeRev_ne d.1 (congrArg Subtype.val h)

/-- `twoFactorEdgeRev` is a fixed-point-free involution (`TauCeti.IsPerfectMatching`). -/
theorem isPerfectMatching_twoFactorEdgeRev (S : Finset M.Edge) :
    IsPerfectMatching (twoFactorEdgeRev M S) :=
  isPerfectMatching_iff.mpr ⟨involutive_twoFactorEdgeRev M S, twoFactorEdgeRev_ne M S⟩

@[simp]
theorem twoFactorEdgeRev_inv (S : Finset M.Edge) :
    (twoFactorEdgeRev M S)⁻¹ = twoFactorEdgeRev M S :=
  inv_eq_iff_mul_eq_one.mpr (Equiv.ext (twoFactorEdgeRev_apply_apply M S))

end FactorsAndCycles

namespace IsTwoFactor

section Dynamics

variable {M : RibbonGraph.{u}} {S : Finset M.Edge} (hS : IsTwoFactor M S)

include hS in
/-- At every dart `d : TwoFactorDart M S` of a `2`-factor, there is a unique other dart in
`TwoFactorDart M S` sharing the same incident vertex `M.vertexOf d.1`. -/
theorem existsUnique_vertexMate_dart (d : TwoFactorDart M S) :
    ∃! d' : TwoFactorDart M S, M.vertexOf d'.1 = M.vertexOf d.1 ∧ d' ≠ d := by
  let fiber : Finset (TwoFactorDart M S) :=
    Finset.univ.filter fun x : TwoFactorDart M S ↦ M.vertexOf x.1 = M.vertexOf d.1
  have hfiber_card : fiber.card = 2 := by
    rw [← hS (M.vertexOf d.1)]
    refine Finset.card_bij (fun x _ ↦ x.1)
      (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2, x.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h) fun y hy ↦
        ⟨⟨y, (Finset.mem_filter.mp hy).2.2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2.1⟩, rfl⟩
  have hd_mem : d ∈ fiber := Finset.mem_filter.mpr ⟨Finset.mem_univ d, rfl⟩
  have herase_card : (fiber.erase d).card = 1 := by
    have h := Finset.card_erase_add_one hd_mem; omega
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp herase_card
  have hmem_a : ∀ x : TwoFactorDart M S,
      (M.vertexOf x.1 = M.vertexOf d.1 ∧ x ≠ d) ↔ x = a := fun x ↦ by
    have hsing : x = a ↔ x ∈ ({a} : Finset (TwoFactorDart M S)) := Finset.mem_singleton.symm
    rw [hsing, ← ha, Finset.mem_erase, Finset.mem_filter]
    exact ⟨fun ⟨hv, hne⟩ ↦ ⟨hne, Finset.mem_univ _, hv⟩, fun ⟨hne, _, hv⟩ ↦ ⟨hv, hne⟩⟩
  exact ⟨a, (hmem_a a).mpr rfl, fun x hx ↦ (hmem_a x).mp hx⟩

private theorem mateChoose_involutive :
    Function.Involutive (fun d : TwoFactorDart M S ↦
      Fintype.choose _ (hS.existsUnique_vertexMate_dart d)) := fun d ↦ by
  let d' := Fintype.choose _ (hS.existsUnique_vertexMate_dart d)
  have hd' := Fintype.choose_spec _ (hS.existsUnique_vertexMate_dart d)
  have hd'' := Fintype.choose_spec _ (hS.existsUnique_vertexMate_dart d')
  exact (hS.existsUnique_vertexMate_dart d').unique hd'' ⟨hd'.1.symm, hd'.2.symm⟩

/-- Computable fixed-point-free involution on `TwoFactorDart M S` mapping each dart `d` of a
`2`-factor to the unique other dart of `S` incident to `M.vertexOf d.1`. -/
def vertexMate : Perm (TwoFactorDart M S) where
  toFun d := Fintype.choose _ (hS.existsUnique_vertexMate_dart d)
  invFun d := Fintype.choose _ (hS.existsUnique_vertexMate_dart d)
  left_inv := mateChoose_involutive hS
  right_inv := mateChoose_involutive hS

@[simp, grind =]
theorem vertexOf_vertexMate (d : TwoFactorDart M S) :
    M.vertexOf (hS.vertexMate d).1 = M.vertexOf d.1 :=
  (Fintype.choose_spec _ (hS.existsUnique_vertexMate_dart d)).1

@[simp]
theorem vertexMate_ne (d : TwoFactorDart M S) : hS.vertexMate d ≠ d :=
  (Fintype.choose_spec _ (hS.existsUnique_vertexMate_dart d)).2

@[simp, grind =]
theorem vertexMate_apply_apply (d : TwoFactorDart M S) :
    hS.vertexMate (hS.vertexMate d) = d := hS.vertexMate.left_inv d

/-- `Function.Involutive` form of `vertexMate_apply_apply`. -/
theorem involutive_vertexMate : Function.Involutive hS.vertexMate := hS.vertexMate_apply_apply

/-- `vertexMate` is a fixed-point-free involution (`TauCeti.IsPerfectMatching`). -/
theorem isPerfectMatching_vertexMate : IsPerfectMatching hS.vertexMate :=
  isPerfectMatching_iff.mpr ⟨hS.involutive_vertexMate, hS.vertexMate_ne⟩

@[simp]
theorem vertexMate_inv : hS.vertexMate⁻¹ = hS.vertexMate :=
  inv_eq_iff_mul_eq_one.mpr (Equiv.ext hS.vertexMate_apply_apply)

/-- Characterization of `hS.vertexMate d = d'` as the unique other dart of `S` at `vertexOf d.1`. -/
theorem vertexMate_eq_iff {d d' : TwoFactorDart M S} :
    hS.vertexMate d = d' ↔ M.vertexOf d'.1 = M.vertexOf d.1 ∧ d' ≠ d :=
  ⟨fun h ↦ h ▸ ⟨hS.vertexOf_vertexMate d, hS.vertexMate_ne d⟩,
   fun h ↦ (hS.existsUnique_vertexMate_dart d).unique
     ⟨hS.vertexOf_vertexMate d, hS.vertexMate_ne d⟩ h⟩

/-- Directed cycle-traversal permutation `vertexMate * twoFactorEdgeRev` on `TwoFactorDart M S`. -/
def cycleStep : Perm (TwoFactorDart M S) := hS.vertexMate * twoFactorEdgeRev M S

theorem cycleStep_def : hS.cycleStep = hS.vertexMate * twoFactorEdgeRev M S := (rfl)

@[simp, grind =]
theorem cycleStep_apply (d : TwoFactorDart M S) :
    hS.cycleStep d = hS.vertexMate (twoFactorEdgeRev M S d) := (rfl)

/-- Conjugating `cycleStep` by `twoFactorEdgeRev` inverts `cycleStep`. -/
theorem twoFactorEdgeRev_cycleStep (d : TwoFactorDart M S) :
    twoFactorEdgeRev M S (hS.cycleStep d) = hS.cycleStep⁻¹ (twoFactorEdgeRev M S d) := by
  have hinv : hS.cycleStep⁻¹ = twoFactorEdgeRev M S * hS.vertexMate := by
    rw [hS.cycleStep_def, mul_inv_rev, twoFactorEdgeRev_inv M S, hS.vertexMate_inv]
  rw [hinv, Perm.mul_apply, hS.cycleStep_apply]

private theorem twoFactorEdgeRev_cycleStep_pow (n : ℕ) (y : TwoFactorDart M S) :
    twoFactorEdgeRev M S ((hS.cycleStep ^ n) y) =
      (hS.cycleStep⁻¹ ^ n) (twoFactorEdgeRev M S y) := by
  induction n generalizing y with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply, hS.twoFactorEdgeRev_cycleStep, ih, ← Perm.mul_apply,
      ← pow_succ']

private theorem twoFactorEdgeRev_cycleStep_zpow (m : ℤ) (y : TwoFactorDart M S) :
    twoFactorEdgeRev M S ((hS.cycleStep ^ m) y) =
      (hS.cycleStep ^ (-m)) (twoFactorEdgeRev M S y) := by
  cases m with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, hS.twoFactorEdgeRev_cycleStep_pow, zpow_neg,
      zpow_natCast, inv_pow]
  | negSucc n =>
    rw [zpow_negSucc, Int.neg_negSucc, zpow_natCast]
    let z := (hS.cycleStep ^ (n + 1))⁻¹ y
    have hz : (hS.cycleStep ^ (n + 1)) z = y := by
      dsimp only [z]; rw [Perm.inv_def, Equiv.apply_symm_apply]
    have h1 := hS.twoFactorEdgeRev_cycleStep_pow (n + 1) z
    rw [hz] at h1
    change twoFactorEdgeRev M S z = _
    rw [h1, inv_pow, Perm.inv_def, Equiv.apply_symm_apply]

/-- **Disjointness of opposite orientation cycles.** For any `2`-factor `S` and dart
`d : TwoFactorDart M S`, `d` and `twoFactorEdgeRev M S d` never lie in the same directed cycle of
`hS.cycleStep`. -/
theorem not_sameCycle_cycleStep_twoFactorEdgeRev (d : TwoFactorDart M S) :
    ¬ hS.cycleStep.SameCycle d (twoFactorEdgeRev M S d) := by
  intro hsc
  obtain ⟨k, -, hk⟩ := hsc.exists_pos_pow_eq_of_mem_periodicPts
    (hS.cycleStep.injective.mem_periodicPts d)
  let q := k / 2
  have hrhs := (hS.twoFactorEdgeRev_cycleStep_pow q d).symm
  rcases (by omega : k = 2 * q ∨ k = 2 * q + 1) with heven | hodd
  · have hpow : (hS.cycleStep⁻¹ ^ q) ((hS.cycleStep ^ (2 * q)) d) = (hS.cycleStep ^ q) d := by
      rw [two_mul, pow_add, Perm.mul_apply, inv_pow, Perm.inv_def, Equiv.symm_apply_apply]
    rw [heven] at hk
    exact twoFactorEdgeRev_ne M S _ (by rw [← hrhs, ← hk, hpow])
  · have h2q1 : 2 * q + 1 = q + (q + 1) := by omega
    have hpow : (hS.cycleStep⁻¹ ^ q) ((hS.cycleStep ^ (2 * q + 1)) d) =
        hS.vertexMate (twoFactorEdgeRev M S ((hS.cycleStep ^ q) d)) := by
      rw [h2q1, pow_add, Perm.mul_apply, inv_pow, Perm.inv_def, Equiv.symm_apply_apply,
        pow_succ', Perm.mul_apply, hS.cycleStep_apply]
    rw [hodd] at hk
    exact hS.vertexMate_ne _ (by rw [← hpow, hk, hrhs])

/-- The unoriented cycle subgroup of `Perm (TwoFactorDart M S)` generated by `twoFactorEdgeRev`
and `vertexMate`. -/
def cycleGroup : Subgroup (Perm (TwoFactorDart M S)) :=
  Subgroup.closure {twoFactorEdgeRev M S, hS.vertexMate}

theorem cycleGroup_def :
    hS.cycleGroup = Subgroup.closure {twoFactorEdgeRev M S, hS.vertexMate} := (rfl)

@[simp]
theorem twoFactorEdgeRev_mem_cycleGroup : twoFactorEdgeRev M S ∈ hS.cycleGroup :=
  Subgroup.subset_closure (by simp)

@[simp]
theorem vertexMate_mem_cycleGroup : hS.vertexMate ∈ hS.cycleGroup :=
  Subgroup.subset_closure (by simp)

@[simp]
theorem cycleStep_mem_cycleGroup : hS.cycleStep ∈ hS.cycleGroup :=
  mul_mem hS.vertexMate_mem_cycleGroup hS.twoFactorEdgeRev_mem_cycleGroup

/-- Two darts of a `2`-factor lie in the same unoriented `cycleGroup`-orbit if and only if they lie
in the same directed `cycleStep`-cycle up to `twoFactorEdgeRev`. -/
theorem orbitRel_cycleGroup_iff (d₁ d₂ : TwoFactorDart M S) :
    _root_.MulAction.orbitRel hS.cycleGroup (TwoFactorDart M S) d₁ d₂ ↔
      hS.cycleStep.SameCycle d₁ d₂ ∨ hS.cycleStep.SameCycle d₁ (twoFactorEdgeRev M S d₂) := by
  have hα_comm : ∀ x y : TwoFactorDart M S,
      hS.cycleStep.SameCycle (twoFactorEdgeRev M S x) y ↔
        hS.cycleStep.SameCycle x (twoFactorEdgeRev M S y) := fun x y ↦
    ⟨fun ⟨m, hm⟩ ↦ ⟨-m, by
      have h := congrArg (twoFactorEdgeRev M S) hm
      rwa [hS.twoFactorEdgeRev_cycleStep_zpow, twoFactorEdgeRev_apply_apply M S] at h⟩,
     fun ⟨m, hm⟩ ↦ ⟨-m, by
      have h := congrArg (twoFactorEdgeRev M S) hm
      rwa [hS.twoFactorEdgeRev_cycleStep_zpow, twoFactorEdgeRev_apply_apply M S] at h⟩⟩
  let R (x y : TwoFactorDart M S) : Prop :=
    hS.cycleStep.SameCycle x y ∨ hS.cycleStep.SameCycle x (twoFactorEdgeRev M S y)
  have hR_α : ∀ x y, R (twoFactorEdgeRev M S x) y ↔ R x y := fun x y ↦ by
    dsimp only [R]; rw [hα_comm, hα_comm, twoFactorEdgeRev_apply_apply M S, or_comm]
  have hR_β : ∀ x y, R (hS.vertexMate x) y ↔ R x y := fun x y ↦ by
    have hβx : hS.vertexMate x = hS.cycleStep (twoFactorEdgeRev M S x) := by
      rw [hS.cycleStep_apply, twoFactorEdgeRev_apply_apply M S]
    dsimp only [R]; rw [hβx, sameCycle_apply_left, sameCycle_apply_left]; exact hR_α x y
  constructor
  · rintro ⟨g, hg⟩
    have hinv : ∀ σ ∈ Subgroup.closure {twoFactorEdgeRev M S, hS.vertexMate},
        ∀ x y, R (σ x) y ↔ R x y := fun _ hmem ↦
      Subgroup.closure_induction
        (fun τ hτ x y ↦ by rcases hτ with rfl | rfl; exacts [hR_α x y, hR_β x y])
        (fun _ _ ↦ Iff.rfl)
        (fun _ _ _ _ h₁ h₂ x y ↦ (h₁ _ y).trans (h₂ x y))
        (fun τ _ hτ x y ↦ (hτ (τ⁻¹ x) y).symm.trans (by rw [Perm.inv_def, τ.apply_symm_apply]))
        hmem
    have hg' : (g : Perm (TwoFactorDart M S)) d₂ = d₁ := hg
    exact hg' ▸ (hinv g.1 g.2 d₂ d₂).mpr (Or.inl (SameCycle.refl _ d₂))
  · rintro (⟨m, hm⟩ | ⟨m, hm⟩)
    · refine ⟨⟨hS.cycleStep ^ (-m), zpow_mem hS.cycleStep_mem_cycleGroup (-m)⟩, ?_⟩
      change (hS.cycleStep ^ (-m)) d₂ = d₁
      rw [← hm, ← Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, Perm.one_apply]
    · refine ⟨⟨hS.cycleStep ^ (-m) * twoFactorEdgeRev M S,
        mul_mem (zpow_mem hS.cycleStep_mem_cycleGroup (-m)) hS.twoFactorEdgeRev_mem_cycleGroup⟩, ?_⟩
      change (hS.cycleStep ^ (-m)) (twoFactorEdgeRev M S d₂) = d₁
      rw [← hm, ← Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, Perm.one_apply]

/-- Computable decidability of the `cycleGroup` orbit relation on `TwoFactorDart M S`. -/
instance instDecidableRelOrbitRelCycleGroup :
    DecidableRel (_root_.MulAction.orbitRel hS.cycleGroup (TwoFactorDart M S)) := fun d₁ d₂ ↦
  decidable_of_iff _ (hS.orbitRel_cycleGroup_iff d₁ d₂).symm

/-- An unoriented **cycle component** of a `2`-factor `S`, defined as an orbit of `hS.cycleGroup`
on `TwoFactorDart M S`. -/
abbrev CycleComponent : Type u :=
  _root_.MulAction.orbitRel.Quotient hS.cycleGroup (TwoFactorDart M S)

/-- Computable finiteness of `IsTwoFactor.CycleComponent`. -/
instance instFintypeCycleComponent : Fintype hS.CycleComponent :=
  @Quotient.fintype _ _ _ hS.instDecidableRelOrbitRelCycleGroup

/-- Computable decidable equality on `IsTwoFactor.CycleComponent`. -/
instance instDecidableEqCycleComponent : DecidableEq hS.CycleComponent :=
  @Quotient.decidableEq _ _ hS.instDecidableRelOrbitRelCycleGroup

/-- The unoriented cycle component containing a dart `d : TwoFactorDart M S`. -/
def cycleComponentOf (d : TwoFactorDart M S) : hS.CycleComponent :=
  Quotient.mk (_root_.MulAction.orbitRel hS.cycleGroup (TwoFactorDart M S)) d

@[simp, grind =]
theorem cycleComponentOf_twoFactorEdgeRev (d : TwoFactorDart M S) :
    hS.cycleComponentOf (twoFactorEdgeRev M S d) = hS.cycleComponentOf d :=
  Quotient.sound ⟨⟨twoFactorEdgeRev M S, hS.twoFactorEdgeRev_mem_cycleGroup⟩, rfl⟩

@[simp, grind =]
theorem cycleComponentOf_vertexMate (d : TwoFactorDart M S) :
    hS.cycleComponentOf (hS.vertexMate d) = hS.cycleComponentOf d :=
  Quotient.sound ⟨⟨hS.vertexMate, hS.vertexMate_mem_cycleGroup⟩, rfl⟩

@[grind =]
theorem cycleComponentOf_cycleStep (d : TwoFactorDart M S) :
    hS.cycleComponentOf (hS.cycleStep d) = hS.cycleComponentOf d :=
  Quotient.sound ⟨⟨hS.cycleStep, hS.cycleStep_mem_cycleGroup⟩, rfl⟩

/-- Relation on `M.Edge` expressing that `e₁` and `e₂` belong to `S` and lie in the same
unoriented cycle component of the `2`-factor `S`. -/
def SameCycleEdge (e₁ e₂ : M.Edge) : Prop :=
  ∃ d₁ d₂ : TwoFactorDart M S,
    M.edgeOf d₁.1 = e₁ ∧ M.edgeOf d₂.1 = e₂ ∧
      (hS.cycleStep.SameCycle d₁ d₂ ∨ hS.cycleStep.SameCycle d₁ (twoFactorEdgeRev M S d₂))

theorem sameCycleEdge_def (e₁ e₂ : M.Edge) :
    hS.SameCycleEdge e₁ e₂ =
      ∃ d₁ d₂ : TwoFactorDart M S,
        M.edgeOf d₁.1 = e₁ ∧ M.edgeOf d₂.1 = e₂ ∧
          (hS.cycleStep.SameCycle d₁ d₂ ∨
            hS.cycleStep.SameCycle d₁ (twoFactorEdgeRev M S d₂)) := (rfl)

/-- Computable decidability of `IsTwoFactor.SameCycleEdge`. -/
instance instDecidableRelSameCycleEdge : DecidableRel hS.SameCycleEdge := fun e₁ e₂ ↦
  inferInstanceAs
    (Decidable (∃ d₁ d₂ : TwoFactorDart M S,
      M.edgeOf d₁.1 = e₁ ∧ M.edgeOf d₂.1 = e₂ ∧
        (hS.cycleStep.SameCycle d₁ d₂ ∨ hS.cycleStep.SameCycle d₁ (twoFactorEdgeRev M S d₂))))

/-- Two edges in `S` satisfy `SameCycleEdge` iff representing darts map to the same
`CycleComponent`. -/
theorem sameCycleEdge_edgeOf_iff (d₁ d₂ : TwoFactorDart M S) :
    hS.SameCycleEdge (M.edgeOf d₁.1) (M.edgeOf d₂.1) ↔
      hS.cycleComponentOf d₁ = hS.cycleComponentOf d₂ := by
  have hcomp_eq : ∀ x y : TwoFactorDart M S,
      M.edgeOf x.1 = M.edgeOf y.1 → hS.cycleComponentOf x = hS.cycleComponentOf y := fun x y h ↦
    (M.edgeOf_eq_edgeOf_iff.mp h).elim (fun hv ↦ congrArg hS.cycleComponentOf (Subtype.ext hv))
      fun hr ↦ (show x = twoFactorEdgeRev M S y from Subtype.ext hr) ▸
        hS.cycleComponentOf_twoFactorEdgeRev y
  exact ⟨fun ⟨x₁, x₂, hx₁, hx₂, hor⟩ ↦
      (hcomp_eq d₁ x₁ hx₁.symm).trans
        ((Quotient.sound ((hS.orbitRel_cycleGroup_iff x₁ x₂).mpr hor)).trans (hcomp_eq x₂ d₂ hx₂)),
    fun hc ↦ ⟨d₁, d₂, rfl, rfl, (hS.orbitRel_cycleGroup_iff d₁ d₂).mp (Quotient.exact hc)⟩⟩

/-- `SameCycleEdge` restricts to an equivalence relation on `{e : M.Edge // e ∈ S}`. -/
theorem equivalence_sameCycleEdge :
    Equivalence (fun e₁ e₂ : {e : M.Edge // e ∈ S} ↦ hS.SameCycleEdge e₁.1 e₂.1) where
  refl e := by
    obtain ⟨d, hd⟩ := M.edgeOf_surjective e.1
    exact ⟨⟨d, hd ▸ e.2⟩, ⟨d, hd ▸ e.2⟩, hd, hd, Or.inl (SameCycle.refl _ _)⟩
  symm := by
    rintro e₁ e₂ ⟨d₁, d₂, h1, h2, hor⟩
    rw [← h1, ← h2]
    exact (hS.sameCycleEdge_edgeOf_iff d₂ d₁).mpr
      ((hS.sameCycleEdge_edgeOf_iff d₁ d₂).mp ⟨d₁, d₂, rfl, rfl, hor⟩).symm
  trans := by
    rintro e₁ e₂ e₃ ⟨d₁, d₂, h1, h2, hor12⟩ ⟨d₂', d₃, h2', h3, hor23⟩
    rw [← h1, ← h3]
    have hc12 := (hS.sameCycleEdge_edgeOf_iff d₁ d₂).mp ⟨d₁, d₂, rfl, rfl, hor12⟩
    have hc22' : hS.cycleComponentOf d₂ = hS.cycleComponentOf d₂' :=
      (M.edgeOf_eq_edgeOf_iff.mp (h2.trans h2'.symm)).elim
        (fun hv ↦ congrArg hS.cycleComponentOf (Subtype.ext hv))
        fun hr ↦ (show d₂ = twoFactorEdgeRev M S d₂' from Subtype.ext hr) ▸
          hS.cycleComponentOf_twoFactorEdgeRev d₂'
    have hc2'3 := (hS.sameCycleEdge_edgeOf_iff d₂' d₃).mp ⟨d₂', d₃, rfl, rfl, hor23⟩
    exact (hS.sameCycleEdge_edgeOf_iff d₁ d₃).mpr (hc12.trans (hc22'.trans hc2'3))

end Dynamics

end IsTwoFactor

section EvenTwoFactorAndTait

private theorem decide_odd_succ (m : ℕ) : decide (Odd (m + 1)) = !decide (Odd m) := by
  cases hm : decide (Odd m) with
  | false => exact decide_eq_true (Nat.not_odd_iff_even.mp (of_decide_eq_false hm)).add_one
  | true => exact decide_eq_false (Nat.not_odd_iff_even.mpr (of_decide_eq_true hm).add_one)

private theorem card_filter_sameCycle_eq_minimalPeriod {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Perm α) (x : α) :
    (Finset.univ.filter fun y : α ↦ σ.SameCycle x y).card = Function.minimalPeriod σ x := by
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
    ← Set.ncard_ofPred, σ.ncard_setOf_sameCycle x]

/-- An edge subset `S : Finset M.Edge` is an **even `2`-factor** of `M` when it is a `2`-factor
whose directed cycle-step permutation `hS.cycleStep` has even minimal period at every dart of `S`.
-/
def IsEvenTwoFactor (M : RibbonGraph.{u}) (S : Finset M.Edge) : Prop :=
  ∃ hS : IsTwoFactor M S, ∀ d : TwoFactorDart M S, Even (Function.minimalPeriod hS.cycleStep d)

theorem isEvenTwoFactor_def (M : RibbonGraph.{u}) (S : Finset M.Edge) :
    IsEvenTwoFactor M S =
      ∃ hS : IsTwoFactor M S,
        ∀ d : TwoFactorDart M S, Even (Function.minimalPeriod hS.cycleStep d) := (rfl)

@[grind =]
theorem isEvenTwoFactor_iff (M : RibbonGraph.{u}) (S : Finset M.Edge) :
    IsEvenTwoFactor M S ↔
      ∃ hS : IsTwoFactor M S,
        ∀ d : TwoFactorDart M S, Even (Function.minimalPeriod hS.cycleStep d) := Iff.rfl

/-- Computable decidability of `PaperLib.CubicMap.IsEvenTwoFactor`. -/
instance instDecidableIsEvenTwoFactor (M : RibbonGraph.{u}) (S : Finset M.Edge) :
    Decidable (IsEvenTwoFactor M S) :=
  decidable_of_iff
    (∃ hS : IsTwoFactor M S,
      ∀ d : TwoFactorDart M S,
        Even (Finset.univ.filter fun y : TwoFactorDart M S ↦ hS.cycleStep.SameCycle d y).card) <|
    by
    rw [isEvenTwoFactor_iff]
    exact exists_congr fun hS ↦ forall_congr' fun d ↦ by rw [card_filter_sameCycle_eq_minimalPeriod]

private theorem even_minimalPeriod_of_bool_alt {α : Type*} (σ : Perm α)
    (c : α → Bool) (hc : ∀ x : α, c (σ x) ≠ c x) (x : α) :
    Even (Function.minimalPeriod σ x) := by
  have hstep : ∀ y : α, c (σ y) = !c y := fun y ↦ by
    have h := hc y; cases hc1 : c (σ y) <;> cases hc2 : c y <;> simp_all
  have hiter : ∀ n : ℕ, c (σ^[n] x) = xor (c x) (decide (Odd n)) := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', hstep, ih, decide_odd_succ]
      cases c x <;> cases decide (Odd n) <;> rfl
  have hceq := congrArg c (Function.iterate_minimalPeriod (f := σ) (x := x))
  rw [hiter] at hceq
  by_contra hnot
  rw [decide_eq_true (Nat.not_even_iff_odd.mp hnot)] at hceq
  cases c x <;> simp at hceq

/-- Given a `3`-edge-coloring `c : M.Edge → Fin 3` and an omitted color `i : Fin 3`, the
complementary edge subset `{e | c e ≠ i}`. -/
def twoFactorOfColor (M : RibbonGraph.{u}) (c : M.Edge → Fin 3) (i : Fin 3) : Finset M.Edge :=
  Finset.univ.filter fun e ↦ c e ≠ i

@[simp, grind =]
theorem mem_twoFactorOfColor (M : RibbonGraph.{u}) (c : M.Edge → Fin 3) (i : Fin 3) (e : M.Edge) :
    e ∈ twoFactorOfColor M c i ↔ c e ≠ i := by simp [twoFactorOfColor]

/-- Each color class `{e | c e = i}` of a proper `3`-edge-coloring of a cubic ribbon graph is a
`1`-factor. -/
theorem IsProperThreeEdgeColoring.isOneFactor_filter_eq {M : RibbonGraph.{u}} {c : M.Edge → Fin 3}
    (hcub : IsCubic M) (hc : IsProperThreeEdgeColoring M c) (i : Fin 3) :
    IsOneFactor M (Finset.univ.filter fun e ↦ c e = i) := by
  rw [isOneFactor_iff]; intro v
  obtain ⟨d₀, ⟨hd₀v, hd₀c⟩, huniq⟩ := hc.exists_dart_of_color hcub v i
  have hEq : (Finset.univ.filter fun d : M.D ↦
      M.vertexOf d = v ∧ M.edgeOf d ∈ Finset.univ.filter fun e ↦ c e = i) = {d₀} := by
    ext d; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hd ↦ huniq d hd, fun h ↦ h ▸ ⟨hd₀v, hd₀c⟩⟩
  rw [hEq, Finset.card_singleton]

/-- Omitting any single color `i : Fin 3` from a proper `3`-edge-coloring of a cubic ribbon graph
yields a `2`-factor `twoFactorOfColor M c i`. -/
theorem IsProperThreeEdgeColoring.isTwoFactor_twoFactorOfColor {M : RibbonGraph.{u}}
    {c : M.Edge → Fin 3} (hcub : IsCubic M) (hc : IsProperThreeEdgeColoring M c) (i : Fin 3) :
    IsTwoFactor M (twoFactorOfColor M c i) := by
  rw [hcub.isTwoFactor_iff_isOneFactor_compl]
  convert hc.isOneFactor_filter_eq hcub i using 2
  ext e; simp [twoFactorOfColor]

/-- **Constructive Tait-to-even-`2`-factor helper.** Omitting any color `i : Fin 3` from a proper
`3`-edge-coloring `c` of a cubic ribbon graph produces an even `2`-factor `twoFactorOfColor M c i`.
-/
theorem IsProperThreeEdgeColoring.isEvenTwoFactor_twoFactorOfColor {M : RibbonGraph.{u}}
    {c : M.Edge → Fin 3} (hcub : IsCubic M) (hc : IsProperThreeEdgeColoring M c) (i : Fin 3) :
    IsEvenTwoFactor M (twoFactorOfColor M c i) := by
  let hS := hc.isTwoFactor_twoFactorOfColor hcub i
  refine ⟨hS, even_minimalPeriod_of_bool_alt hS.cycleStep
    (fun x ↦ decide (c (M.edgeOf x.1) = i + 1)) fun x ↦ ?_⟩
  let y := twoFactorEdgeRev M (twoFactorOfColor M c i) x
  let z := hS.vertexMate y
  have hy_col : c (M.edgeOf y.1) = c (M.edgeOf x.1) := congrArg c (M.edgeOf_edgeRev x.1)
  have hz_ne_y : c (M.edgeOf z.1) ≠ c (M.edgeOf y.1) := fun hcol ↦
    hS.vertexMate_ne y (Subtype.ext (hc z.1 y.1 (hS.vertexOf_vertexMate y) hcol))
  have hfin3 : ∀ p a b : Fin 3, a ≠ p → b ≠ p → b ≠ a →
      decide (b = p + 1) ≠ decide (a = p + 1) := by decide
  change decide (c (M.edgeOf z.1) = i + 1) ≠ decide (c (M.edgeOf x.1) = i + 1)
  rw [← hy_col]
  exact hfin3 i _ _ ((mem_twoFactorOfColor M c i _).mp y.2)
    ((mem_twoFactorOfColor M c i _).mp z.2) hz_ne_y

/-- Edge `3`-coloring assembled from an edge subset `S : Finset M.Edge` and a `Bool`-coloring `b`
by assigning `0`/`1` on `S` according to `b` and `2` on `Sᶜ`. -/
def threeEdgeColoringOfBool (M : RibbonGraph.{u}) (S : Finset M.Edge) (b : M.Edge → Bool)
    (e : M.Edge) : Fin 3 :=
  if e ∈ S then (if b e then 1 else 0) else 2

@[simp, grind =]
theorem threeEdgeColoringOfBool_apply (M : RibbonGraph.{u}) (S : Finset M.Edge)
    (b : M.Edge → Bool) (e : M.Edge) :
    threeEdgeColoringOfBool M S b e = if e ∈ S then (if b e then 1 else 0) else 2 := (rfl)

/-- **Constructive `2`-factor-to-Tait helper.** Given a `2`-factor `S` of a cubic ribbon graph `M`
and any `Bool`-coloring `b : M.Edge → Bool` whose values flip across `hS.vertexMate` on `S`,
`threeEdgeColoringOfBool M S b` is a proper `3`-edge-coloring of `M`. -/
theorem IsTwoFactor.isProperThreeEdgeColoring_threeEdgeColoringOfBool {M : RibbonGraph.{u}}
    {S : Finset M.Edge} (hcub : IsCubic M) (hS : IsTwoFactor M S) {b : M.Edge → Bool}
    (hb : ∀ d : TwoFactorDart M S, b (M.edgeOf (hS.vertexMate d).1) = !b (M.edgeOf d.1)) :
    IsProperThreeEdgeColoring M (threeEdgeColoringOfBool M S b) := by
  have h1S : IsOneFactor M Sᶜ := (hcub.isTwoFactor_iff_isOneFactor_compl S).mp hS
  intro d₁ d₂ hv hcol
  rw [threeEdgeColoringOfBool_apply, threeEdgeColoringOfBool_apply] at hcol
  by_cases h₁ : M.edgeOf d₁ ∈ S <;> by_cases h₂ : M.edgeOf d₂ ∈ S
  · simp only [h₁, h₂, ↓reduceIte] at hcol
    have hb_eq : b (M.edgeOf d₁) = b (M.edgeOf d₂) := by
      cases hb1 : b (M.edgeOf d₁) <;> cases hb2 : b (M.edgeOf d₂) <;> simp_all
    by_contra hne
    have hmate : hS.vertexMate ⟨d₁, h₁⟩ = ⟨d₂, h₂⟩ :=
      hS.vertexMate_eq_iff.mpr ⟨hv.symm, fun h ↦ hne (congrArg Subtype.val h).symm⟩
    have hflip := hb ⟨d₁, h₁⟩
    rw [hmate] at hflip
    change b (M.edgeOf d₂) = !b (M.edgeOf d₁) at hflip
    rw [hb_eq] at hflip; cases b (M.edgeOf d₂) <;> simp at hflip
  · simp only [h₁, h₂, ↓reduceIte] at hcol; cases hb1 : b (M.edgeOf d₁) <;> simp_all
  · simp only [h₁, h₂, ↓reduceIte] at hcol; cases hb2 : b (M.edgeOf d₂) <;> simp_all
  · let fsc := Finset.univ.filter (fun d : M.D ↦ M.vertexOf d = M.vertexOf d₁ ∧ M.edgeOf d ∈ Sᶜ)
    have hle : fsc.card ≤ 1 := Nat.le_of_eq (h1S (M.vertexOf d₁))
    exact Finset.card_le_one.mp hle
      d₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, Finset.mem_compl.mpr h₁⟩)
      d₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv.symm, Finset.mem_compl.mpr h₂⟩)

namespace IsTwoFactor

section AlternatingColorings

variable {M : RibbonGraph.{u}} {S : Finset M.Edge} (hS : IsTwoFactor M S)

private def stepParity (x y : TwoFactorDart M S) : Bool :=
  decide (∃ k < Fintype.card (TwoFactorDart M S), (hS.cycleStep ^ k) x = y ∧ Odd k)

private theorem stepParity_pow_of_even {x : TwoFactorDart M S}
    (heven : Even (Function.minimalPeriod hS.cycleStep x)) {y : TwoFactorDart M S} {m : ℕ}
    (hm : (hS.cycleStep ^ m) x = y) :
    stepParity hS x y = decide (Odd m) := by
  let p := Function.minimalPeriod hS.cycleStep x
  have hp_pos : 0 < p :=
    Function.minimalPeriod_pos_of_mem_periodicPts (hS.cycleStep.injective.mem_periodicPts x)
  have hp_le : p ≤ Fintype.card (TwoFactorDart M S) := by
    dsimp only [p]
    rw [← card_filter_sameCycle_eq_minimalPeriod]
    exact (Finset.card_filter_le _ _).trans (by rw [Finset.card_univ])
  have hdvd_diff : ∀ a b : ℕ, a ≤ b → (hS.cycleStep ^ a) x = (hS.cycleStep ^ b) x →
      p ∣ b - a := fun a b hab heq ↦ by
    refine Function.IsPeriodicPt.minimalPeriod_dvd (x := x) ?_
    change (hS.cycleStep ^ (b - a)) x = x
    have h1 : (hS.cycleStep⁻¹ ^ a) ((hS.cycleStep ^ (b - a + a)) x) =
        (hS.cycleStep ^ (b - a)) x := by
      rw [add_comm, pow_add, Perm.mul_apply, inv_pow, Perm.inv_def, Equiv.symm_apply_apply]
    rw [Nat.sub_add_cancel hab, ← heq, inv_pow, Perm.inv_def, Equiv.symm_apply_apply] at h1
    exact h1.symm
  have hodd_iff : ∀ k : ℕ, (hS.cycleStep ^ k) x = y → (Odd k ↔ Odd m) := fun k hk ↦ by
    obtain ⟨q, hq⟩ := heven
    rcases le_total k m with hkm | hmk
    · obtain ⟨t, ht⟩ := hdvd_diff k m hkm (hk.trans hm.symm)
      obtain ⟨s, hs⟩ : Even (m - k) := ⟨q * t, by change p = q + q at hq; rw [ht, hq]; ring⟩
      rw [Nat.odd_iff, Nat.odd_iff]; omega
    · obtain ⟨t, ht⟩ := hdvd_diff m k hmk (hm.trans hk.symm)
      obtain ⟨s, hs⟩ : Even (k - m) := ⟨q * t, by change p = q + q at hq; rw [ht, hq]; ring⟩
      rw [Nat.odd_iff, Nat.odd_iff]; omega
  dsimp only [stepParity]
  cases h : decide (Odd m) with
  | false =>
    exact decide_eq_false fun ⟨k, _, hk_eq, hk_odd⟩ ↦
      of_decide_eq_false h ((hodd_iff k hk_eq).mp hk_odd)
  | true =>
    let r := m % p
    have hr_eq : (hS.cycleStep ^ r) x = y := by
      dsimp only [r, p]
      rw [Perm.coe_pow, Function.iterate_mod_minimalPeriod_eq, ← Perm.coe_pow, hm]
    exact decide_eq_true ⟨r, (Nat.mod_lt m hp_pos).trans_le hp_le, hr_eq,
      (hodd_iff r hr_eq).mpr (of_decide_eq_true h)⟩

private noncomputable def dartAltAux (choice : hS.CycleComponent → Bool) (c : hS.CycleComponent)
    (d : TwoFactorDart M S) : Bool :=
  if hS.cycleStep.SameCycle (Quotient.out c) d then
    xor (choice c) (stepParity hS (Quotient.out c) d)
  else
    xor (choice c) (stepParity hS (Quotient.out c) (twoFactorEdgeRev M S d))

private noncomputable def dartAltColor
    (choice : hS.CycleComponent → Bool) (d : TwoFactorDart M S) : Bool :=
  dartAltAux hS choice (hS.cycleComponentOf d) d

private theorem dartAltColor_twoFactorEdgeRev
    (choice : hS.CycleComponent → Bool) (d : TwoFactorDart M S) :
    dartAltColor hS choice (twoFactorEdgeRev M S d) = dartAltColor hS choice d := by
  let c := hS.cycleComponentOf d
  let r := Quotient.out c
  have hor : hS.cycleStep.SameCycle r d ∨ hS.cycleStep.SameCycle r (twoFactorEdgeRev M S d) :=
    (hS.orbitRel_cycleGroup_iff r d).mp (Quotient.exact (Quotient.out_eq c))
  have hnb : ¬ (hS.cycleStep.SameCycle r d ∧ hS.cycleStep.SameCycle r (twoFactorEdgeRev M S d)) :=
    fun ⟨h1, h2⟩ ↦ hS.not_sameCycle_cycleStep_twoFactorEdgeRev d (h1.symm.trans h2)
  dsimp only [dartAltColor]
  rw [hS.cycleComponentOf_twoFactorEdgeRev]
  dsimp only [dartAltAux]
  rw [twoFactorEdgeRev_apply_apply M S]
  by_cases hrd : hS.cycleStep.SameCycle r d
  · have hn : ¬ hS.cycleStep.SameCycle r (twoFactorEdgeRev M S d) := fun h ↦ hnb ⟨hrd, h⟩
    simp [r, c, hrd, hn]
  · simp [r, c, hrd, hor.resolve_left hrd]

private theorem dartAltColor_cycleStep
    (heven : ∀ x : TwoFactorDart M S, Even (Function.minimalPeriod hS.cycleStep x))
    (choice : hS.CycleComponent → Bool) (d : TwoFactorDart M S) :
    dartAltColor hS choice (hS.cycleStep d) = !dartAltColor hS choice d := by
  let c := hS.cycleComponentOf d
  let r := Quotient.out c
  have hor : hS.cycleStep.SameCycle r d ∨ hS.cycleStep.SameCycle r (twoFactorEdgeRev M S d) :=
    (hS.orbitRel_cycleGroup_iff r d).mp (Quotient.exact (Quotient.out_eq c))
  dsimp only [dartAltColor]
  rw [hS.cycleComponentOf_cycleStep]
  dsimp only [dartAltAux]
  by_cases hrd : hS.cycleStep.SameCycle r d
  · have hrd' : hS.cycleStep.SameCycle r (hS.cycleStep d) := sameCycle_apply_right.mpr hrd
    obtain ⟨m, -, hm⟩ := hrd.exists_pos_pow_eq_of_mem_periodicPts
      (hS.cycleStep.injective.mem_periodicPts r)
    have hm1 : (hS.cycleStep ^ (m + 1)) r = hS.cycleStep d := by rw [pow_succ', Perm.mul_apply, hm]
    simp only [r, c, hrd', hrd, ↓reduceIte, stepParity_pow_of_even hS (heven r) hm,
      stepParity_pow_of_even hS (heven r) hm1, decide_odd_succ]
    cases choice c <;> cases decide (Odd m) <;> rfl
  · have hrd' : ¬ hS.cycleStep.SameCycle r (hS.cycleStep d) :=
      fun h ↦ hrd (sameCycle_apply_right.mp h)
    have hrev_step : hS.cycleStep.SameCycle r (hS.cycleStep⁻¹ (twoFactorEdgeRev M S d)) := by
      obtain ⟨z, hz⟩ := hor.resolve_left hrd
      exact ⟨z - 1, by rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Perm.mul_apply, hz]⟩
    obtain ⟨m, -, hm⟩ := hrev_step.exists_pos_pow_eq_of_mem_periodicPts
      (hS.cycleStep.injective.mem_periodicPts r)
    have hm1 : (hS.cycleStep ^ (m + 1)) r = twoFactorEdgeRev M S d := by
      rw [pow_succ', Perm.mul_apply, hm, Perm.inv_def, Equiv.apply_symm_apply]
    simp only [r, c, hrd', hrd, ↓reduceIte, hS.twoFactorEdgeRev_cycleStep,
      stepParity_pow_of_even hS (heven r) hm, stepParity_pow_of_even hS (heven r) hm1,
      decide_odd_succ]
    cases choice c <;> cases decide (Odd m) <;> rfl

/-- Canonical `Bool` edge coloring associated to an even `2`-factor `S` and an arbitrary parity
choice `choice : hS.CycleComponent → Bool` on each unoriented cycle component (extended by `false`
outside `S`). -/
noncomputable def alternatingEdgeColoring (choice : hS.CycleComponent → Bool) (e : M.Edge) : Bool :=
  Quotient.lift
    (fun d : M.D ↦ if hd : M.edgeOf d ∈ S then dartAltColor hS choice ⟨d, hd⟩ else false)
    (fun d₁ d₂ hsc ↦ by
      rcases (M.involutive_edgeRev.sameCycle_iff d₁ d₂).mp hsc with rfl | rfl
      · rfl
      · by_cases hd₂ : M.edgeOf d₂ ∈ S
        · have hd₁ : M.edgeOf (M.edgeRev d₂) ∈ S := by rwa [M.edgeOf_edgeRev]
          simp only [hd₁, hd₂, ↓reduceDIte]
          exact dartAltColor_twoFactorEdgeRev hS choice ⟨d₂, hd₂⟩
        · have hd₁ : M.edgeOf (M.edgeRev d₂) ∉ S := by rwa [M.edgeOf_edgeRev]
          simp only [hd₁, hd₂, ↓reduceDIte])
    e

private theorem alternatingEdgeColoring_edgeOf_mem (choice : hS.CycleComponent → Bool)
    (d : TwoFactorDart M S) :
    hS.alternatingEdgeColoring choice (M.edgeOf d.1) = dartAltColor hS choice d := by
  change (if hd : M.edgeOf d.1 ∈ S then dartAltColor hS choice ⟨d.1, hd⟩ else false) = _
  simp only [d.2, ↓reduceDIte]

@[simp]
theorem alternatingEdgeColoring_notMem (choice : hS.CycleComponent → Bool) {e : M.Edge}
    (he : e ∉ S) : hS.alternatingEdgeColoring choice e = false := by
  obtain ⟨d, rfl⟩ := M.edgeOf_surjective e
  change (if hd : M.edgeOf d ∈ S then dartAltColor hS choice ⟨d, hd⟩ else false) = false
  simp only [he, ↓reduceDIte]

/-- When every cycle of `hS.cycleStep` has even length, `hS.alternatingEdgeColoring choice`
alternates across `hS.vertexMate` at every vertex for every `choice : hS.CycleComponent → Bool`. -/
theorem alternatingEdgeColoring_vertexMate
    (heven : ∀ d : TwoFactorDart M S, Even (Function.minimalPeriod hS.cycleStep d))
    (choice : hS.CycleComponent → Bool) (d : TwoFactorDart M S) :
    hS.alternatingEdgeColoring choice (M.edgeOf (hS.vertexMate d).1) =
      !hS.alternatingEdgeColoring choice (M.edgeOf d.1) := by
  rw [hS.alternatingEdgeColoring_edgeOf_mem, hS.alternatingEdgeColoring_edgeOf_mem]
  have hmate_eq : hS.vertexMate d = hS.cycleStep (twoFactorEdgeRev M S d) := by
    rw [hS.cycleStep_apply, twoFactorEdgeRev_apply_apply M S]
  rw [hmate_eq, dartAltColor_cycleStep hS heven, dartAltColor_twoFactorEdgeRev]

@[simp]
theorem alternatingEdgeColoring_out
    (heven : ∀ d : TwoFactorDart M S, Even (Function.minimalPeriod hS.cycleStep d))
    (choice : hS.CycleComponent → Bool) (c : hS.CycleComponent) :
    hS.alternatingEdgeColoring choice (M.edgeOf (Quotient.out c).1) = choice c := by
  rw [hS.alternatingEdgeColoring_edgeOf_mem]
  have hout : hS.cycleComponentOf (Quotient.out c) = c := Quotient.out_eq c
  dsimp only [dartAltColor]
  rw [hout]
  dsimp only [dartAltAux]
  have hp0 : stepParity hS (Quotient.out c) (Quotient.out c) = false :=
    stepParity_pow_of_even hS (heven (Quotient.out c)) (y := Quotient.out c) (m := 0) (by simp)
  simp only [SameCycle.refl, ↓reduceIte, hp0]
  cases choice c <;> rfl

/-- Distinct component choices `choice : hS.CycleComponent → Bool` produce distinct alternating
edge colorings on `S`. -/
theorem injective_alternatingEdgeColoring
    (heven : ∀ d : TwoFactorDart M S, Even (Function.minimalPeriod hS.cycleStep d)) :
    Function.Injective hS.alternatingEdgeColoring := fun c₁ c₂ hEq ↦ by
  ext c
  rw [← hS.alternatingEdgeColoring_out heven c₁ c, ← hS.alternatingEdgeColoring_out heven c₂ c, hEq]

/-- **Bijection with component choices (`2 ^ card CycleComponent` alternating colorings).** For an
even `2`-factor `S`, `hS.alternatingEdgeColoring` gives a bijection between
`hS.CycleComponent → Bool` and the subtype of edge `Bool`-colorings supported in `S` that alternate
across `hS.vertexMate`. -/
noncomputable def alternatingEdgeColoringEquiv
    (heven : ∀ d : TwoFactorDart M S, Even (Function.minimalPeriod hS.cycleStep d)) :
    (hS.CycleComponent → Bool) ≃
      {b : M.Edge → Bool //
        (∀ e ∉ S, b e = false) ∧
          ∀ d : TwoFactorDart M S, b (M.edgeOf (hS.vertexMate d).1) = !b (M.edgeOf d.1)} where
  toFun choice :=
    ⟨hS.alternatingEdgeColoring choice,
     ⟨fun _ he ↦ hS.alternatingEdgeColoring_notMem choice he,
      hS.alternatingEdgeColoring_vertexMate heven choice⟩⟩
  invFun b c := b.1 (M.edgeOf (Quotient.out c).1)
  left_inv choice := funext (hS.alternatingEdgeColoring_out heven choice)
  right_inv := by
    rintro ⟨b, hb_out, hb_alt⟩; ext e
    by_cases he : e ∈ S
    · obtain ⟨d₀, rfl⟩ := M.edgeOf_surjective e
      let d : TwoFactorDart M S := ⟨d₀, he⟩
      let choice : hS.CycleComponent → Bool := fun c ↦ b (M.edgeOf (Quotient.out c).1)
      change hS.alternatingEdgeColoring choice (M.edgeOf d.1) = b (M.edgeOf d.1)
      rw [hS.alternatingEdgeColoring_edgeOf_mem]
      have hB_rev : ∀ x : TwoFactorDart M S,
          b (M.edgeOf (twoFactorEdgeRev M S x).1) = b (M.edgeOf x.1) :=
        fun x ↦ congrArg b (M.edgeOf_edgeRev x.1)
      have hB_pow : ∀ (x : TwoFactorDart M S) (k : ℕ),
          b (M.edgeOf ((hS.cycleStep ^ k) x).1) = xor (b (M.edgeOf x.1)) (decide (Odd k)) :=
        fun x k ↦ by
          induction k with
          | zero => simp
          | succ k ih =>
            rw [pow_succ', Perm.mul_apply, hS.cycleStep_apply, hb_alt, hB_rev, ih, decide_odd_succ]
            cases b (M.edgeOf x.1) <;> cases decide (Odd k) <;> rfl
      let c := hS.cycleComponentOf d
      let r := Quotient.out c
      have hor : hS.cycleStep.SameCycle r d ∨
          hS.cycleStep.SameCycle r (twoFactorEdgeRev M S d) :=
        (hS.orbitRel_cycleGroup_iff r d).mp (Quotient.exact (Quotient.out_eq c))
      change dartAltAux hS choice c d = b (M.edgeOf d.1)
      by_cases hrd : hS.cycleStep.SameCycle r d
      · obtain ⟨k, -, hk⟩ := hrd.exists_pos_pow_eq_of_mem_periodicPts
          (hS.cycleStep.injective.mem_periodicPts r)
        have hite : dartAltAux hS choice c d = xor (choice c) (stepParity hS r d) := by
          dsimp only [dartAltAux]; simp only [r, hrd, ↓reduceIte]
        rw [hite, stepParity_pow_of_even hS (heven r) hk, ← hk, hB_pow]
      · obtain ⟨k, -, hk⟩ := (hor.resolve_left hrd).exists_pos_pow_eq_of_mem_periodicPts
          (hS.cycleStep.injective.mem_periodicPts r)
        have hite : dartAltAux hS choice c d =
            xor (choice c) (stepParity hS r (twoFactorEdgeRev M S d)) := by
          dsimp only [dartAltAux]; simp only [r, hrd, ↓reduceIte]
        rw [hite, stepParity_pow_of_even hS (heven r) hk, ← hB_rev d, ← hk, hB_pow]
    · exact (hS.alternatingEdgeColoring_notMem _ he).trans (hb_out e he).symm

/-- For an even `2`-factor `S`, the number of `Bool`-colorings supported in `S` that alternate
across `hS.vertexMate` equals `2 ^ Fintype.card hS.CycleComponent`. -/
theorem card_alternatingEdgeColorings
    (heven : ∀ d : TwoFactorDart M S, Even (Function.minimalPeriod hS.cycleStep d)) :
    Fintype.card
      {b : M.Edge → Bool //
        (∀ e ∉ S, b e = false) ∧
          ∀ d : TwoFactorDart M S, b (M.edgeOf (hS.vertexMate d).1) = !b (M.edgeOf d.1)} =
      2 ^ Fintype.card hS.CycleComponent := by
  classical
  rw [← Fintype.card_congr (hS.alternatingEdgeColoringEquiv heven), Fintype.card_fun,
    Fintype.card_bool]

end AlternatingColorings

end IsTwoFactor

/-- **Tait's even `2`-factor characterization of `3`-edge-colorability.** A cubic ribbon graph `M`
is Tait-colorable if and only if it admits an even `2`-factor. -/
theorem IsCubic.isTaitColorable_iff_exists_isEvenTwoFactor {M : RibbonGraph.{u}}
    (hcub : IsCubic M) :
    IsTaitColorable M ↔ ∃ S : Finset M.Edge, IsEvenTwoFactor M S :=
  ⟨fun ⟨c, hc⟩ ↦ ⟨twoFactorOfColor M c 0, hc.isEvenTwoFactor_twoFactorOfColor hcub 0⟩,
   fun ⟨S, hS, heven⟩ ↦
    ⟨threeEdgeColoringOfBool M S (hS.alternatingEdgeColoring fun _ ↦ false),
      hS.isProperThreeEdgeColoring_threeEdgeColoringOfBool hcub
        (hS.alternatingEdgeColoring_vertexMate heven fun _ ↦ false)⟩⟩

end EvenTwoFactorAndTait

/-! ### 4. Concrete Nontrivial Spherical Cubic Map Witnesses -/

section Witnesses

private theorem isConnected_of_fin_steps {n : ℕ} [NeZero n]
    {rot edgeRev : Perm (Fin n)} (hpm : IsPerfectMatching edgeRev)
    (steps : Fin n → List Bool)
    (hsteps : ∀ x : Fin n,
      (steps x).foldl (fun d b ↦ if b then rot d else edgeRev d) (0 : Fin n) = x) :
    ({ D := Fin n, fintypeD := inferInstance, decidableEqD := inferInstance,
       rot := rot, edgeRev := edgeRev, isPerfectMatching_edgeRev := hpm } :
      RibbonGraph.{0}).IsConnected := by
  let M : RibbonGraph.{0} :=
    { D := Fin n, fintypeD := inferInstance, decidableEqD := inferInstance,
      rot := rot, edgeRev := edgeRev, isPerfectMatching_edgeRev := hpm }
  change M.IsConnected; rw [M.isConnected_iff]
  have hfold : ∀ (l : List Bool) (d₀ : Fin n),
      ∃ g : M.monodromyGroup,
        g • d₀ = l.foldl (fun d b ↦ if b then rot d else edgeRev d) d₀ := fun l ↦ by
    induction l with
    | nil => intro d₀; exact ⟨1, one_smul _ _⟩
    | cons b bs ih =>
      intro d₀
      obtain ⟨g, hg⟩ := ih (if b then rot d₀ else edgeRev d₀)
      let s : M.monodromyGroup :=
        if b then ⟨rot, M.rot_mem_monodromyGroup⟩ else ⟨edgeRev, M.edgeRev_mem_monodromyGroup⟩
      refine ⟨g * s, ?_⟩
      rw [mul_smul, show s • d₀ = if b then rot d₀ else edgeRev d₀ from by cases b <;> rfl, hg]
      rfl
  refine ⟨⟨(0 : Fin n)⟩, ⟨fun x y ↦ ?_⟩⟩
  obtain ⟨gx, hgx⟩ := hfold (steps x) 0; obtain ⟨gy, hgy⟩ := hfold (steps y) 0
  exact ⟨gy * gx⁻¹, by rw [mul_smul, ← hsteps x, ← hgx, inv_smul_smul, hgy, hsteps y]⟩

private theorem vertexCount_eq_of_fin_reps (M : RibbonGraph.{0}) {k : ℕ} (reps : Fin k → M.D)
    (hcover : ∀ x : M.D, ∃ i : Fin k, M.vertexOf (reps i) = M.vertexOf x)
    (hdisj : ∀ i j : Fin k, M.vertexOf (reps i) = M.vertexOf (reps j) → i = j) :
    M.vertexCount = k := by
  have hbij : Function.Bijective (fun i : Fin k ↦ M.vertexOf (reps i)) :=
    ⟨hdisj, fun v ↦ let ⟨x, hx⟩ := M.vertexOf_surjective v; hx ▸ hcover x⟩
  simpa [M.vertexCount_def] using (Fintype.card_of_bijective hbij).symm

private theorem faceCount_eq_of_fin_reps (M : RibbonGraph.{0}) {k : ℕ} (reps : Fin k → M.D)
    (hcover : ∀ x : M.D, ∃ i : Fin k, M.faceOf (reps i) = M.faceOf x)
    (hdisj : ∀ i j : Fin k, M.faceOf (reps i) = M.faceOf (reps j) → i = j) :
    M.faceCount = k := by
  have hbij : Function.Bijective (fun i : Fin k ↦ M.faceOf (reps i)) :=
    ⟨hdisj, fun f ↦ let ⟨x, hx⟩ := M.faceOf_surjective f; hx ▸ hcover x⟩
  simpa [M.faceCount_def] using (Fintype.card_of_bijective hbij).symm

private theorem isCubic_of_forall_dart {M : RibbonGraph.{0}}
    (h : ∀ d : M.D, (Finset.univ.filter fun d' : M.D ↦ M.vertexOf d' = M.vertexOf d).card = 3) :
    IsCubic M := fun v ↦ let ⟨d, hd⟩ := M.vertexOf_surjective v; hd ▸ h d

private theorem edgeCount_eq_of_fin_card (M : RibbonGraph.{0}) {e : ℕ}
    (hD : Fintype.card M.D = 2 * e) : M.edgeCount = e := by
  have h := M.two_mul_edgeCount; omega

/-- **Planar theta map (`thetaMap`)** on `Fin 6` darts: two degree-`3` vertices joined by `3`
parallel edges (`rot = (0 2 4)(1 5 3)`, `edgeRev = (0 1)(2 3)(4 5)`, `3` digon faces). -/
@[expose] def thetaMap : RibbonGraph.{0} where
  D := Fin 6
  fintypeD := inferInstance
  decidableEqD := inferInstance
  rot := Equiv.mk (![2, 5, 4, 1, 0, 3] : Fin 6 → Fin 6) ![4, 3, 0, 5, 2, 1]
    (by decide) (by decide)
  edgeRev := Equiv.swap 0 1 * Equiv.swap 2 3 * Equiv.swap 4 5
  isPerfectMatching_edgeRev := by rw [isPerfectMatching_iff]; decide

@[simp] theorem isConnected_thetaMap : thetaMap.IsConnected :=
  isConnected_of_fin_steps thetaMap.isPerfectMatching_edgeRev
    ![[], [false], [true], [true, false], [true, true], [true, true, false]] (by decide)

@[simp] theorem vertexCount_thetaMap : thetaMap.vertexCount = 2 :=
  vertexCount_eq_of_fin_reps thetaMap (![0, 1] : Fin 2 → Fin 6) (by decide) (by decide)

@[simp] theorem edgeCount_thetaMap : thetaMap.edgeCount = 3 :=
  edgeCount_eq_of_fin_card thetaMap (Fintype.card_fin 6)

@[simp] theorem faceCount_thetaMap : thetaMap.faceCount = 3 :=
  faceCount_eq_of_fin_reps thetaMap (![0, 2, 4] : Fin 3 → Fin 6) (by decide) (by decide)

@[simp] theorem eulerChar_thetaMap : thetaMap.eulerChar = 2 := by
  rw [thetaMap.eulerChar_def, vertexCount_thetaMap, edgeCount_thetaMap, faceCount_thetaMap]; rfl

@[simp] theorem isPlanar_thetaMap : thetaMap.IsPlanar :=
  thetaMap.isPlanar_iff_eulerChar_eq_two.mpr ⟨isConnected_thetaMap, eulerChar_thetaMap⟩

/-- `thetaMap` is cubic. -/
theorem isCubic_thetaMap : IsCubic thetaMap := isCubic_of_forall_dart (by decide)

@[simp] theorem isFaceBridgeless_thetaMap : IsFaceBridgeless thetaMap := by
  rw [isFaceBridgeless_iff]; decide

@[simp] theorem isLoopless_thetaMap : IsLoopless thetaMap :=
  isCubic_thetaMap.isLoopless_of_isFaceBridgeless isFaceBridgeless_thetaMap

/-- `thetaMap` is Tait `3`-edge-colorable. -/
theorem isTaitColorable_thetaMap : IsTaitColorable thetaMap :=
  ⟨fun e ↦ if e = thetaMap.edgeOf (0 : Fin 6) then 0
      else if e = thetaMap.edgeOf (2 : Fin 6) then 1 else 2,
   by rw [isProperThreeEdgeColoring_iff]; decide⟩

/-- **Spherical tetrahedron map (`tetrahedronMap`)** on `Fin 12` darts ($K_4$ embedded on the
sphere with `V = 4`, `E = 6`, `F = 4` triangular faces). -/
@[expose] def tetrahedronMap : RibbonGraph.{0} where
  D := Fin 12
  fintypeD := inferInstance
  decidableEqD := inferInstance
  rot := Equiv.mk (![1, 2, 0, 4, 5, 3, 7, 8, 6, 10, 11, 9] : Fin 12 → Fin 12)
    ![2, 0, 1, 5, 3, 4, 8, 6, 7, 11, 9, 10] (by decide) (by decide)
  edgeRev := Equiv.mk (![3, 6, 9, 0, 11, 7, 1, 5, 10, 2, 8, 4] : Fin 12 → Fin 12)
    ![3, 6, 9, 0, 11, 7, 1, 5, 10, 2, 8, 4] (by decide) (by decide)
  isPerfectMatching_edgeRev := by rw [isPerfectMatching_iff]; decide

@[simp] theorem isConnected_tetrahedronMap : tetrahedronMap.IsConnected :=
  isConnected_of_fin_steps tetrahedronMap.isPerfectMatching_edgeRev
    ![[], [true], [true, true], [false], [false, true], [false, true, true],
      [true, false], [true, false, true], [true, false, true, true],
      [true, true, false], [true, true, false, true], [true, true, false, true, true]]
    (by decide)

@[simp] theorem vertexCount_tetrahedronMap : tetrahedronMap.vertexCount = 4 :=
  vertexCount_eq_of_fin_reps tetrahedronMap (![0, 3, 6, 9] : Fin 4 → Fin 12) (by decide) (by decide)

@[simp] theorem edgeCount_tetrahedronMap : tetrahedronMap.edgeCount = 6 :=
  edgeCount_eq_of_fin_card tetrahedronMap (Fintype.card_fin 12)

@[simp] theorem faceCount_tetrahedronMap : tetrahedronMap.faceCount = 4 :=
  faceCount_eq_of_fin_reps tetrahedronMap (![0, 1, 2, 4] : Fin 4 → Fin 12) (by decide) (by decide)

@[simp] theorem eulerChar_tetrahedronMap : tetrahedronMap.eulerChar = 2 := by
  rw [tetrahedronMap.eulerChar_def, vertexCount_tetrahedronMap, edgeCount_tetrahedronMap,
    faceCount_tetrahedronMap]; rfl

@[simp] theorem isPlanar_tetrahedronMap : tetrahedronMap.IsPlanar :=
  tetrahedronMap.isPlanar_iff_eulerChar_eq_two.mpr
    ⟨isConnected_tetrahedronMap, eulerChar_tetrahedronMap⟩

/-- `tetrahedronMap` is cubic. -/
theorem isCubic_tetrahedronMap : IsCubic tetrahedronMap := isCubic_of_forall_dart (by decide)

@[simp] theorem isFaceBridgeless_tetrahedronMap : IsFaceBridgeless tetrahedronMap := by
  rw [isFaceBridgeless_iff]; decide

/-- `tetrahedronMap` is simple (`IsSimple`). -/
theorem isSimple_tetrahedronMap : tetrahedronMap.IsSimple :=
  tetrahedronMap.isSimple_iff.mpr ⟨by decide, by decide⟩

/-- `tetrahedronMap` is Tait `3`-edge-colorable. -/
theorem isTaitColorable_tetrahedronMap : IsTaitColorable tetrahedronMap :=
  ⟨fun e ↦ if e = tetrahedronMap.edgeOf (0 : Fin 12) ∨
        e = tetrahedronMap.edgeOf (8 : Fin 12) then 0
      else if e = tetrahedronMap.edgeOf (1 : Fin 12) ∨
        e = tetrahedronMap.edgeOf (4 : Fin 12) then 1 else 2,
   by rw [isProperThreeEdgeColoring_iff]; decide⟩

/-- **Double-loop bridge witness (`lollipopMap`)** on `Fin 6` darts: two degree-`3` vertices
`{0, 1, 4}` and `{2, 3, 5}` carrying self-loops `{0, 1}` and `{2, 3}` joined by the bridge
`{4, 5}`. -/
@[expose] def lollipopMap : RibbonGraph.{0} where
  D := Fin 6
  fintypeD := inferInstance
  decidableEqD := inferInstance
  rot := Equiv.mk (![1, 4, 3, 5, 0, 2] : Fin 6 → Fin 6) ![4, 0, 5, 2, 1, 3]
    (by decide) (by decide)
  edgeRev := Equiv.swap 0 1 * Equiv.swap 2 3 * Equiv.swap 4 5
  isPerfectMatching_edgeRev := by rw [isPerfectMatching_iff]; decide

@[simp] theorem isConnected_lollipopMap : lollipopMap.IsConnected :=
  isConnected_of_fin_steps lollipopMap.isPerfectMatching_edgeRev
    ![[], [true], [true, true, false, true], [true, true, false, true, true],
      [true, true], [true, true, false]] (by decide)

@[simp] theorem vertexCount_lollipopMap : lollipopMap.vertexCount = 2 :=
  vertexCount_eq_of_fin_reps lollipopMap (![0, 2] : Fin 2 → Fin 6) (by decide) (by decide)

@[simp] theorem edgeCount_lollipopMap : lollipopMap.edgeCount = 3 :=
  edgeCount_eq_of_fin_card lollipopMap (Fintype.card_fin 6)

@[simp] theorem faceCount_lollipopMap : lollipopMap.faceCount = 3 :=
  faceCount_eq_of_fin_reps lollipopMap (![0, 2, 4] : Fin 3 → Fin 6) (by decide) (by decide)

@[simp] theorem eulerChar_lollipopMap : lollipopMap.eulerChar = 2 := by
  rw [lollipopMap.eulerChar_def, vertexCount_lollipopMap, edgeCount_lollipopMap,
    faceCount_lollipopMap]; rfl

@[simp] theorem isPlanar_lollipopMap : lollipopMap.IsPlanar :=
  lollipopMap.isPlanar_iff_eulerChar_eq_two.mpr ⟨isConnected_lollipopMap, eulerChar_lollipopMap⟩

/-- `lollipopMap` is cubic. -/
theorem isCubic_lollipopMap : IsCubic lollipopMap := isCubic_of_forall_dart (by decide)

/-- `lollipopMap` is not face-bridgeless (the bridge `{4, 5}` has the outer face on both sides). -/
theorem not_isFaceBridgeless_lollipopMap : ¬ IsFaceBridgeless lollipopMap := by
  rw [isFaceBridgeless_iff]; decide

/-- `lollipopMap` is not loopless (`{0, 1}` and `{2, 3}` are self-loops). -/
theorem not_isLoopless_lollipopMap : ¬ IsLoopless lollipopMap := by
  rw [isLoopless_iff]; decide

/-- `lollipopMap` is not Tait `3`-edge-colorable, showing that cubic planarity without
bridgelessness does not imply Tait colorability. -/
theorem not_isTaitColorable_lollipopMap : ¬ IsTaitColorable lollipopMap :=
  fun h ↦ not_isLoopless_lollipopMap h.isLoopless

end Witnesses

end PaperLib.CubicMap
