module

public import PaperLib.Combinatorics.RibbonGraph.CleanMap.CoupledColoring
public import PaperLib.Combinatorics.RibbonGraph.EdgeDeletion
public import PaperLib.GroupTheory.Perm.FirstReturn.Basic

/-!
# Edge Subdivision, Bigon Duplication, and Edge-Subset Restriction

This module develops elementary edge subdivision, edge duplication (bigon insertion), and
edge-subset restriction on finite uncolored ribbon graphs (`PaperLib.RibbonGraph`), together with
the coupled list-coloring invariance theorem for subdivisions and bigon duplications:

1. **Single-edge subdivision (`PaperLib.RibbonGraph.subdivideEdge`)**: subdividing the edge
   `{d₀, M.edgeRev d₀}` inserts a degree-`2` vertex (`Bool` darts) with rotation
   `Equiv.swap false true`, adding `1` vertex and `1` edge while preserving faces
   (`subdivideEdgeFaceEquiv`), Euler characteristic, connectedness, and planarity.
2. **Subdivision relation and subdivision coloring lemma (`PaperLib.RibbonGraph.IsSubdivisionStep`,
   `PaperLib.RibbonGraph.IsSubdivisionOf`)**: transitive closure of single-edge subdivisions up to
   ribbon-graph isomorphism preserves connectedness and planarity, and every subdivision of a
   coupled `k`-choosable ribbon graph is coupled `max 5 k`-choosable
   (`IsSubdivisionOf.isCoupledChoosable`).
3. **Edge duplication / bigons (`PaperLib.RibbonGraph.duplicateEdge`,
   `PaperLib.RibbonGraph.IsBigonDuplicationOf`)**: Poincaré dual of edge subdivision, inserting a
   parallel edge bounding a degree-`2` face (bigon), preserving vertices, Euler characteristic,
   connectedness, and planarity, and yielding `max 5 k`-coupled-choosability by duality
   (`IsBigonDuplicationOf.isCoupledChoosable`).
4. **Edge-subset restriction (`PaperLib.RibbonGraph.restrictEdges`)**: restricting a ribbon graph
   to edges satisfying a decidable predicate `P : M.Edge → Prop` using the first-return
   permutation `Equiv.Perm.firstReturn`, identifying surviving vertices
   (`restrictEdgesVertexEquiv`), matching `deleteEdge` on single-edge complements
   (`restrictEdgesDeleteEdgeIso`), and inducing an injective `SimpleGraph` homomorphism
   (`restrictEdgesToSimpleGraphCopy`).
5. **Non-vacuity witnesses**: subdividing and duplicating edge `0` of `planarBouquet` yield
   planar `3`-edge ribbon graphs that are coupled `5`-choosable.

## Main declarations

* `PaperLib.RibbonGraph.subdivideEdge`, `PaperLib.RibbonGraph.subdivideEdgeVertexEquiv`,
  `PaperLib.RibbonGraph.subdivideEdgeFaceEquiv`, `PaperLib.RibbonGraph.Iso.subdivideEdge`,
  `PaperLib.RibbonGraph.Iso.dual`: single-edge subdivision, canonical vertex/face equivalences,
  and isomorphism functoriality.
* `PaperLib.RibbonGraph.IsSubdivisionStep`, `PaperLib.RibbonGraph.IsSubdivisionOf`,
  `PaperLib.RibbonGraph.isCoupledChoosable_subdivideEdge`,
  `PaperLib.RibbonGraph.IsSubdivisionOf.isCoupledChoosable`,
  `PaperLib.RibbonGraph.IsSubdivisionOf.isCoupledChoosable_max`:
  subdivision relation and coupled `max 5 k`-choosability theorem.
* `PaperLib.RibbonGraph.duplicateEdge`, `PaperLib.RibbonGraph.IsBigonDuplicationOf`,
  `PaperLib.RibbonGraph.IsBigonDuplicationOf.isCoupledChoosable`,
  `PaperLib.RibbonGraph.IsBigonDuplicationOf.isCoupledChoosable_max`:
  dual bigon duplication and coupled `max 5 k`-choosability corollary.
* `PaperLib.RibbonGraph.restrictEdges`, `PaperLib.RibbonGraph.restrictEdgesVertexEquiv`,
  `PaperLib.RibbonGraph.restrictEdgesDeleteEdgeIso`,
  `PaperLib.RibbonGraph.restrictEdgesToSimpleGraphCopy`:
  first-return edge-subset restriction and `1`-skeleton copy homomorphism.
* `PaperLib.RibbonGraph.isPlanar_subdivideEdge_planarBouquet`,
  `PaperLib.RibbonGraph.edgeCount_subdivideEdge_planarBouquet`,
  `PaperLib.RibbonGraph.isCoupledChoosable_subdivideEdge_planarBouquet`,
  `PaperLib.RibbonGraph.isPlanar_duplicateEdge_planarBouquet`,
  `PaperLib.RibbonGraph.edgeCount_duplicateEdge_planarBouquet`,
  `PaperLib.RibbonGraph.isCoupledChoosable_duplicateEdge_planarBouquet`:
  non-vacuity witnesses on `planarBouquet`.
-/

public section

namespace PaperLib.RibbonGraph
open TauCeti

universe u

/-! ### Part 1: Single-Edge Subdivision -/

section SubdivideEdge

variable (M : RibbonGraph.{u})

/-- **Single-edge subdivision** `M.subdivideEdge d₀`: replaces the edge `{d₀, M.edgeRev d₀}` by
a `2`-path passing through a new degree-`2` vertex carrying the darts `.inr false` and
`.inr true`. -/
@[expose] def subdivideEdge (d₀ : M.D) : RibbonGraph.{u} :=
  let f : M.D ⊕ Bool → M.D ⊕ Bool
    | .inl d =>
      if d = d₀ then .inr false
      else if d = M.edgeRev d₀ then .inr true
      else .inl (M.edgeRev d)
    | .inr false => .inl d₀
    | .inr true => .inl (M.edgeRev d₀)
  have hinvol : ∀ x, f (f x) = x := by
    intro x
    rcases x with d | b
    · dsimp only [f]
      by_cases h1 : d = d₀
      · subst h1; simp
      · by_cases h2 : d = M.edgeRev d₀
        · subst h2; simp [M.edgeRev_ne d₀]
        · have h3 : M.edgeRev d ≠ d₀ := fun h ↦ h2 (by rw [← h, M.edgeRev_apply_apply])
          have h4 : M.edgeRev d ≠ M.edgeRev d₀ := fun h ↦ h1 (M.edgeRev.injective h)
          simp [h1, h2, h3, h4, M.edgeRev_apply_apply]
    · cases b <;> simp [f, M.edgeRev_ne d₀]
  { D := M.D ⊕ Bool
    fintypeD := inferInstance
    decidableEqD := inferInstance
    rot := Equiv.Perm.sumCongr M.rot (Equiv.swap false true)
    edgeRev := ⟨f, f, hinvol, hinvol⟩
    isPerfectMatching_edgeRev := by
      rw [isPerfectMatching_iff]
      refine ⟨hinvol, fun x h ↦ ?_⟩
      change f x = x at h
      rcases x with d | b
      · dsimp only [f] at h
        split_ifs at h
        exact M.edgeRev_ne d (Sum.inl.inj h)
      · cases b <;> simp [f] at h }

/-- Vertex rotation on an original dart `Sum.inl d` in `M.subdivideEdge d₀`. -/
@[simp, grind =]
theorem subdivideEdge_rot_inl (d₀ d : M.D) :
    (M.subdivideEdge d₀).rot (.inl d) = .inl (M.rot d) := (rfl)

/-- Vertex rotation on a subdivision dart `Sum.inr b` in `M.subdivideEdge d₀`. -/
@[simp, grind =]
theorem subdivideEdge_rot_inr (d₀ : M.D) (b : Bool) :
    (M.subdivideEdge d₀).rot (.inr b) = .inr (!b) := by
  cases b <;> rfl

/-- Edge reversal of `Sum.inl d₀` in `M.subdivideEdge d₀`. -/
@[simp, grind =]
theorem subdivideEdge_edgeRev_inl_left (d₀ : M.D) :
    (M.subdivideEdge d₀).edgeRev (.inl d₀) = .inr false := by
  change (if d₀ = d₀ then Sum.inr false else _) = _
  simp

/-- Edge reversal of `Sum.inl (M.edgeRev d₀)` in `M.subdivideEdge d₀`. -/
@[simp, grind =]
theorem subdivideEdge_edgeRev_inl_right (d₀ : M.D) :
    (M.subdivideEdge d₀).edgeRev (.inl (M.edgeRev d₀)) = .inr true := by
  change (if M.edgeRev d₀ = d₀ then Sum.inr false
    else if M.edgeRev d₀ = M.edgeRev d₀ then Sum.inr true else _) = _
  simp [M.edgeRev_ne d₀]

/-- Edge reversal of `Sum.inl d` outside `{d₀, M.edgeRev d₀}` in `M.subdivideEdge d₀`. -/
@[simp, grind =]
theorem subdivideEdge_edgeRev_inl_of_ne (d₀ : M.D) {d : M.D}
    (h₁ : d ≠ d₀) (h₂ : d ≠ M.edgeRev d₀) :
    (M.subdivideEdge d₀).edgeRev (.inl d) = .inl (M.edgeRev d) := by
  change (if d = d₀ then Sum.inr false
    else if d = M.edgeRev d₀ then Sum.inr true else Sum.inl (M.edgeRev d)) = _
  simp [h₁, h₂]

/-- Edge reversal of `Sum.inr false` in `M.subdivideEdge d₀`. -/
@[simp, grind =]
theorem subdivideEdge_edgeRev_inr_false (d₀ : M.D) :
    (M.subdivideEdge d₀).edgeRev (.inr false) = .inl d₀ := (rfl)

/-- Edge reversal of `Sum.inr true` in `M.subdivideEdge d₀`. -/
@[simp, grind =]
theorem subdivideEdge_edgeRev_inr_true (d₀ : M.D) :
    (M.subdivideEdge d₀).edgeRev (.inr true) = .inl (M.edgeRev d₀) := (rfl)

private theorem subdivideEdge_rot_inv_inl (d₀ d : M.D) :
    (M.subdivideEdge d₀).rot⁻¹ (.inl d) = .inl (M.rot⁻¹ d) := by
  have h : (M.subdivideEdge d₀).rot (.inl (M.rot⁻¹ d)) = (.inl d : M.D ⊕ Bool) := by
    change Sum.inl (M.rot (M.rot⁻¹ d)) = Sum.inl d
    simp
  exact ((M.subdivideEdge d₀).rot.symm_apply_eq).mpr h.symm

private theorem subdivideEdge_rot_inv_inr (d₀ : M.D) (b : Bool) :
    (M.subdivideEdge d₀).rot⁻¹ (.inr b) = .inr (!b) := by
  have h : (M.subdivideEdge d₀).rot (.inr (!b)) = (.inr b : M.D ⊕ Bool) := by
    cases b <;> rfl
  exact ((M.subdivideEdge d₀).rot.symm_apply_eq).mpr h.symm

private theorem subdivideEdge_facePerm_apply (d₀ : M.D) (x : (M.subdivideEdge d₀).D) :
    (M.subdivideEdge d₀).facePerm x =
      (M.subdivideEdge d₀).rot⁻¹ ((M.subdivideEdge d₀).edgeRev x) := by
  rw [(M.subdivideEdge d₀).facePerm_eq_rot_inv_mul_edgeRev, Equiv.Perm.mul_apply]

/-- Face permutation of `M.subdivideEdge d₀` at `Sum.inl d₀`. -/
@[simp, grind =]
theorem subdivideEdge_facePerm_inl_left (d₀ : M.D) :
    (M.subdivideEdge d₀).facePerm (.inl d₀) = .inr true :=
  (subdivideEdge_facePerm_apply M d₀ (.inl d₀)).trans <|
    (congrArg (fun z ↦ (M.subdivideEdge d₀).rot⁻¹ z)
      (subdivideEdge_edgeRev_inl_left M d₀)).trans
      (subdivideEdge_rot_inv_inr M d₀ false)

/-- Face permutation of `M.subdivideEdge d₀` at `Sum.inl (M.edgeRev d₀)`. -/
@[simp, grind =]
theorem subdivideEdge_facePerm_inl_right (d₀ : M.D) :
    (M.subdivideEdge d₀).facePerm (.inl (M.edgeRev d₀)) = .inr false :=
  (subdivideEdge_facePerm_apply M d₀ (.inl (M.edgeRev d₀))).trans <|
    (congrArg (fun z ↦ (M.subdivideEdge d₀).rot⁻¹ z)
      (subdivideEdge_edgeRev_inl_right M d₀)).trans
      (subdivideEdge_rot_inv_inr M d₀ true)

/-- Face permutation of `M.subdivideEdge d₀` at `Sum.inl d` for `d ∉ {d₀, M.edgeRev d₀}`. -/
@[simp, grind =]
theorem subdivideEdge_facePerm_inl_of_ne (d₀ : M.D) {d : M.D}
    (h₁ : d ≠ d₀) (h₂ : d ≠ M.edgeRev d₀) :
    (M.subdivideEdge d₀).facePerm (.inl d) = .inl (M.facePerm d) := by
  have h : M.rot⁻¹ (M.edgeRev d) = M.facePerm d := by
    rw [M.facePerm_eq_rot_inv_mul_edgeRev, Equiv.Perm.mul_apply]
  exact (subdivideEdge_facePerm_apply M d₀ (.inl d)).trans <|
    (congrArg (fun z ↦ (M.subdivideEdge d₀).rot⁻¹ z)
      (subdivideEdge_edgeRev_inl_of_ne M d₀ h₁ h₂)).trans <|
      (subdivideEdge_rot_inv_inl M d₀ (M.edgeRev d)).trans (congrArg Sum.inl h)

/-- Face permutation of `M.subdivideEdge d₀` at `Sum.inr true`. -/
@[simp, grind =]
theorem subdivideEdge_facePerm_inr_true (d₀ : M.D) :
    (M.subdivideEdge d₀).facePerm (.inr true) = .inl (M.facePerm d₀) := by
  have h : M.rot⁻¹ (M.edgeRev d₀) = M.facePerm d₀ := by
    rw [M.facePerm_eq_rot_inv_mul_edgeRev, Equiv.Perm.mul_apply]
  exact (subdivideEdge_facePerm_apply M d₀ (.inr true)).trans <|
    (congrArg (fun z ↦ (M.subdivideEdge d₀).rot⁻¹ z)
      (subdivideEdge_edgeRev_inr_true M d₀)).trans <|
      (subdivideEdge_rot_inv_inl M d₀ (M.edgeRev d₀)).trans (congrArg Sum.inl h)

/-- Face permutation of `M.subdivideEdge d₀` at `Sum.inr false`. -/
@[simp, grind =]
theorem subdivideEdge_facePerm_inr_false (d₀ : M.D) :
    (M.subdivideEdge d₀).facePerm (.inr false) = .inl (M.facePerm (M.edgeRev d₀)) := by
  have h : M.rot⁻¹ d₀ = M.facePerm (M.edgeRev d₀) := by
    rw [M.facePerm_eq_rot_inv_mul_edgeRev, Equiv.Perm.mul_apply, M.edgeRev_apply_apply]
  exact (subdivideEdge_facePerm_apply M d₀ (.inr false)).trans <|
    (congrArg (fun z ↦ (M.subdivideEdge d₀).rot⁻¹ z)
      (subdivideEdge_edgeRev_inr_false M d₀)).trans <|
      (subdivideEdge_rot_inv_inl M d₀ d₀).trans (congrArg Sum.inl h)

/-- Explicit piecewise formula for `(M.subdivideEdge d₀).facePerm` on every dart. -/
theorem subdivideEdge_facePerm (d₀ : M.D) (x : (M.subdivideEdge d₀).D) :
    (M.subdivideEdge d₀).facePerm x =
      match x with
      | .inl d =>
        if d = d₀ then .inr true
        else if d = M.edgeRev d₀ then .inr false
        else .inl (M.facePerm d)
      | .inr true => .inl (M.facePerm d₀)
      | .inr false => .inl (M.facePerm (M.edgeRev d₀)) := by
  rcases x with d | b
  · by_cases h1 : d = d₀
    · subst h1
      rw [subdivideEdge_facePerm_inl_left]
      dsimp only
      exact (ite_eq_left_iff.mpr fun h ↦ absurd rfl h).symm
    · by_cases h2 : d = M.edgeRev d₀
      · subst h2
        have hr : (if M.edgeRev d₀ = d₀ then Sum.inr true
            else if M.edgeRev d₀ = M.edgeRev d₀ then Sum.inr false
            else Sum.inl (M.facePerm (M.edgeRev d₀))) = (Sum.inr false : M.D ⊕ Bool) := by
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h (M.edgeRev_ne d₀)]
          exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h
        exact (subdivideEdge_facePerm_inl_right M d₀).trans hr.symm
      · have hr : (if d = d₀ then Sum.inr true
            else if d = M.edgeRev d₀ then Sum.inr false
            else Sum.inl (M.facePerm d)) = (Sum.inl (M.facePerm d) : M.D ⊕ Bool) := by
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, ite_eq_right_iff.mpr fun h ↦ absurd h h2]
        exact (subdivideEdge_facePerm_inl_of_ne M d₀ h1 h2).trans hr.symm
  · cases b
    · exact subdivideEdge_facePerm_inr_false M d₀
    · exact subdivideEdge_facePerm_inr_true M d₀

private theorem subdivideEdge_rot_sameCycle_inl {d₀ d₁ d₂ : M.D} :
    (M.subdivideEdge d₀).rot.SameCycle (.inl d₁) (.inl d₂) ↔ M.rot.SameCycle d₁ d₂ := by
  have hp : ∀ (σ : Equiv.Perm M.D) (τ : Equiv.Perm Bool) (k : ℤ) (d : M.D),
      ((Equiv.Perm.sumCongr σ τ) ^ k) (.inl d) = .inl ((σ ^ k) d) := by
    intro σ τ k d
    induction k using Int.induction_on with
    | zero => rfl
    | succ k ih =>
      rw [add_comm (k : ℤ) 1, zpow_add, zpow_add, zpow_one, zpow_one, Equiv.Perm.mul_apply,
        Equiv.Perm.mul_apply, ih]
      rfl
    | pred k ih =>
      rw [sub_eq_add_neg, add_comm (-k : ℤ) (-1), zpow_add, zpow_add, zpow_neg_one, zpow_neg_one,
        Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih]
      rfl
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, @Sum.inl.inj M.D Bool _ _ ?_⟩
    rw [← hp M.rot (Equiv.swap false true) k d₁]
    exact hk
  · rintro ⟨k, rfl⟩
    exact ⟨k, hp M.rot (Equiv.swap false true) k d₁⟩

private def subdivideEdgeVertexFun (M : RibbonGraph.{u}) : M.D ⊕ Bool → Option M.Vertex
  | .inl d => some (M.vertexOf d)
  | .inr _ => none

/-- Canonical bijection between the vertices of `M.subdivideEdge d₀` and `Option M.Vertex`,
sending original vertices to `some v` and the new degree-`2` subdivision vertex to `none`. -/
def subdivideEdgeVertexEquiv (d₀ : M.D) : (M.subdivideEdge d₀).Vertex ≃ Option M.Vertex where
  toFun := Quotient.lift (subdivideEdgeVertexFun M) fun _ _ hab ↦
    hab.apply_eq_of_apply_eq (f := subdivideEdgeVertexFun M) fun z ↦ by
      rcases z with d | b'
      · exact congrArg some (M.vertexOf_rot d)
      · cases b' <;> rfl
  invFun
    | some v => Quotient.liftOn v
        (fun d ↦ (M.subdivideEdge d₀).vertexOf (.inl d))
        fun _ _ h ↦ Quotient.sound (M.subdivideEdge_rot_sameCycle_inl.mpr h)
    | none => (M.subdivideEdge d₀).vertexOf (.inr false)
  left_inv v := by
    induction v using Quotient.inductionOn with
    | h x =>
      rcases x with d | b
      · rfl
      · cases b
        · rfl
        · exact ((M.subdivideEdge d₀).vertexOf_rot (.inr false)).symm
  right_inv v := by
    rcases v with _ | v
    · rfl
    · induction v using Quotient.inductionOn with
      | h d => rfl

/-- Evaluation of `subdivideEdgeVertexEquiv` on an original dart `Sum.inl d`. -/
@[simp, grind =]
theorem subdivideEdgeVertexEquiv_vertexOf_inl (d₀ d : M.D) :
    M.subdivideEdgeVertexEquiv d₀ ((M.subdivideEdge d₀).vertexOf (.inl d)) =
      some (M.vertexOf d) := (rfl)

/-- Evaluation of `subdivideEdgeVertexEquiv` on a subdivision dart `Sum.inr b`. -/
@[simp, grind =]
theorem subdivideEdgeVertexEquiv_vertexOf_inr (d₀ : M.D) (b : Bool) :
    M.subdivideEdgeVertexEquiv d₀ ((M.subdivideEdge d₀).vertexOf (.inr b)) = none := (rfl)

/-- Evaluation of `(subdivideEdgeVertexEquiv d₀).symm` on `some (M.vertexOf d)`. -/
@[simp, grind =]
theorem subdivideEdgeVertexEquiv_symm_some (d₀ d : M.D) :
    (M.subdivideEdgeVertexEquiv d₀).symm (some (M.vertexOf d)) =
      (M.subdivideEdge d₀).vertexOf (.inl d) := (rfl)

/-- Evaluation of `(subdivideEdgeVertexEquiv d₀).symm` on `none`. -/
@[simp, grind =]
theorem subdivideEdgeVertexEquiv_symm_none (d₀ : M.D) :
    (M.subdivideEdgeVertexEquiv d₀).symm none =
      (M.subdivideEdge d₀).vertexOf (.inr false) := (rfl)

/-- Both subdivision darts `.inr true` and `.inr false` share the new vertex. -/
@[simp]
theorem vertexOf_subdivideEdge_inr_true (d₀ : M.D) :
    (M.subdivideEdge d₀).vertexOf (.inr true) = (M.subdivideEdge d₀).vertexOf (.inr false) :=
  (M.subdivideEdge d₀).vertexOf_rot (.inr false)

/-- Single-edge subdivision increases `vertexCount` by `1`. -/
@[simp]
theorem vertexCount_subdivideEdge (d₀ : M.D) :
    (M.subdivideEdge d₀).vertexCount = M.vertexCount + 1 := by
  rw [(M.subdivideEdge d₀).vertexCount_def, M.vertexCount_def,
    Fintype.card_congr (M.subdivideEdgeVertexEquiv d₀), Fintype.card_option]

/-- Single-edge subdivision increases `edgeCount` by `1`. -/
@[simp]
theorem edgeCount_subdivideEdge (d₀ : M.D) :
    (M.subdivideEdge d₀).edgeCount = M.edgeCount + 1 := by
  have h1 := (M.subdivideEdge d₀).two_mul_edgeCount
  have h2 := M.two_mul_edgeCount
  have h3 : Fintype.card (M.subdivideEdge d₀).D = Fintype.card M.D + 2 := by
    change Fintype.card (M.D ⊕ Bool) = Fintype.card M.D + 2
    rw [Fintype.card_sum, Fintype.card_bool]
  omega

private def leftDartEquiv (M : RibbonGraph.{u}) :
    M.D ≃ {x : M.D ⊕ Bool // x.isLeft = true} where
  toFun d := ⟨.inl d, rfl⟩
  invFun x := match x.1, x.2 with | .inl d, _ => d
  left_inv _ := rfl
  right_inv x := by rcases x with ⟨d | b, h⟩ <;> [rfl; simp at h]

private theorem subdivideEdge_facePerm_firstReturn (d₀ : M.D) :
    (leftDartEquiv M).permCongr M.facePerm =
      Equiv.Perm.firstReturn (α := M.D ⊕ Bool) (M.subdivideEdge d₀).facePerm
        (fun x ↦ x.isLeft = true) := by
  let φ : Equiv.Perm (M.D ⊕ Bool) := (M.subdivideEdge d₀).facePerm
  change (leftDartEquiv M).permCongr M.facePerm = φ.firstReturn (fun x ↦ x.isLeft = true)
  ext x
  obtain ⟨d, rfl⟩ := (leftDartEquiv M).surjective x
  simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply]
  by_cases h1 : d = d₀
  · subst h1
    have hφ1 : (φ ^ 1) (.inl d) = (.inr true : M.D ⊕ Bool) := by
      rw [pow_one]
      exact subdivideEdge_facePerm_inl_left M d
    have hφ2 : (φ ^ 2) (.inl d) = (.inl (M.facePerm d) : M.D ⊕ Bool) := by
      rw [pow_two, Equiv.Perm.mul_apply]
      change (M.subdivideEdge d).facePerm ((M.subdivideEdge d).facePerm (.inl d)) = _
      rw [subdivideEdge_facePerm_inl_left, subdivideEdge_facePerm_inr_true]
    have htime : φ.firstReturnTime (fun x ↦ x.isLeft = true) (leftDartEquiv M d) = 2 := by
      rw [Equiv.Perm.firstReturnTime_eq_iff]
      refine ⟨by omega, ?_, fun k hk₀ hk ↦ ?_⟩
      · change ((φ ^ 2) (.inl d)).isLeft = true
        rw [hφ2]
        rfl
      · obtain rfl : k = 1 := by omega
        change ¬ ((φ ^ 1) (.inl d)).isLeft = true
        rw [hφ1]
        simp
    rw [Equiv.Perm.coe_firstReturn_apply, htime]
    exact hφ2.symm
  · by_cases h2 : d = M.edgeRev d₀
    · subst h2
      have hφ1 : (φ ^ 1) (.inl (M.edgeRev d₀)) = (.inr false : M.D ⊕ Bool) := by
        rw [pow_one]
        exact subdivideEdge_facePerm_inl_right M d₀
      have hφ2 : (φ ^ 2) (.inl (M.edgeRev d₀)) =
          (.inl (M.facePerm (M.edgeRev d₀)) : M.D ⊕ Bool) := by
        rw [pow_two, Equiv.Perm.mul_apply]
        change (M.subdivideEdge d₀).facePerm
          ((M.subdivideEdge d₀).facePerm (.inl (M.edgeRev d₀))) = _
        rw [subdivideEdge_facePerm_inl_right, subdivideEdge_facePerm_inr_false]
      have htime :
          φ.firstReturnTime (fun x ↦ x.isLeft = true) (leftDartEquiv M (M.edgeRev d₀)) = 2 := by
        rw [Equiv.Perm.firstReturnTime_eq_iff]
        refine ⟨by omega, ?_, fun k hk₀ hk ↦ ?_⟩
        · change ((φ ^ 2) (.inl (M.edgeRev d₀))).isLeft = true
          rw [hφ2]
          rfl
        · obtain rfl : k = 1 := by omega
          change ¬ ((φ ^ 1) (.inl (M.edgeRev d₀))).isLeft = true
          rw [hφ1]
          simp
      rw [Equiv.Perm.coe_firstReturn_apply, htime]
      exact hφ2.symm
    · have hφ1 : φ (.inl d) = (.inl (M.facePerm d) : M.D ⊕ Bool) :=
        subdivideEdge_facePerm_inl_of_ne M d₀ h1 h2
      have hp : (φ (leftDartEquiv M d).1).isLeft = true := by
        change (φ (.inl d)).isLeft = true
        rw [hφ1]
        rfl
      rw [Equiv.Perm.firstReturn_apply_of_apply _ _ hp]
      exact hφ1.symm

private theorem subdivideEdge_facePerm_sameCycle_inl {d₀ d₁ d₂ : M.D} :
    (M.subdivideEdge d₀).facePerm.SameCycle (.inl d₁) (.inl d₂) ↔
      M.facePerm.SameCycle d₁ d₂ := by
  let φ : Equiv.Perm (M.D ⊕ Bool) := (M.subdivideEdge d₀).facePerm
  have hconj := M.subdivideEdge_facePerm_firstReturn d₀
  calc
    φ.SameCycle (.inl d₁) (.inl d₂)
      ↔ (φ.firstReturn (fun x ↦ x.isLeft = true)).SameCycle
          (leftDartEquiv M d₁) (leftDartEquiv M d₂) :=
        (φ.sameCycle_firstReturn_iff (fun x ↦ x.isLeft = true)
          (x := leftDartEquiv M d₁) (y := leftDartEquiv M d₂)).symm
    _ ↔ ((leftDartEquiv M).permCongr M.facePerm).SameCycle
          (leftDartEquiv M d₁) (leftDartEquiv M d₂) := by rw [← hconj]
    _ ↔ M.facePerm.SameCycle d₁ d₂ := by
      rw [Equiv.Perm.sameCycle_permCongr_iff, (leftDartEquiv M).symm_apply_apply,
        (leftDartEquiv M).symm_apply_apply]

private def subdivideEdgeFaceFun (M : RibbonGraph.{u}) (d₀ : M.D) : M.D ⊕ Bool → M.Face
  | .inl d => M.faceOf d
  | .inr true => M.faceOf d₀
  | .inr false => M.faceOf (M.edgeRev d₀)

/-- Canonical bijection between the faces of `M.subdivideEdge d₀` and `M.Face`, sending
`faceOf (.inl d)` to `M.faceOf d`, `faceOf (.inr true)` to `M.faceOf d₀`, and
`faceOf (.inr false)` to `M.faceOf (M.edgeRev d₀)`. -/
def subdivideEdgeFaceEquiv (d₀ : M.D) : (M.subdivideEdge d₀).Face ≃ M.Face where
  toFun := Quotient.lift (subdivideEdgeFaceFun M d₀) fun _ _ hab ↦
    hab.apply_eq_of_apply_eq (f := subdivideEdgeFaceFun M d₀) fun z ↦ by
      rcases z with d | b'
      · by_cases h1 : d = d₀
        · subst h1
          exact (congrArg (subdivideEdgeFaceFun M d)
            (subdivideEdge_facePerm_inl_left M d)).trans rfl
        · by_cases h2 : d = M.edgeRev d₀
          · subst h2
            exact (congrArg (subdivideEdgeFaceFun M d₀)
              (subdivideEdge_facePerm_inl_right M d₀)).trans rfl
          · exact (congrArg (subdivideEdgeFaceFun M d₀)
              (subdivideEdge_facePerm_inl_of_ne M d₀ h1 h2)).trans (M.faceOf_facePerm d)
      · cases b'
        · exact (congrArg (subdivideEdgeFaceFun M d₀)
            (subdivideEdge_facePerm_inr_false M d₀)).trans (M.faceOf_facePerm (M.edgeRev d₀))
        · exact (congrArg (subdivideEdgeFaceFun M d₀)
            (subdivideEdge_facePerm_inr_true M d₀)).trans (M.faceOf_facePerm d₀)
  invFun := Quotient.lift
    (fun d ↦ (M.subdivideEdge d₀).faceOf (.inl d))
    fun _ _ h ↦ Quotient.sound (M.subdivideEdge_facePerm_sameCycle_inl.mpr h)
  left_inv f := by
    induction f using Quotient.inductionOn with
    | h x =>
      rcases x with d | b
      · rfl
      · cases b
        · have hstep := (M.subdivideEdge d₀).faceOf_facePerm (.inl (M.edgeRev d₀))
          rw [subdivideEdge_facePerm_inl_right] at hstep
          exact hstep.symm
        · have hstep := (M.subdivideEdge d₀).faceOf_facePerm (.inl d₀)
          rw [subdivideEdge_facePerm_inl_left] at hstep
          exact hstep.symm
  right_inv f := by
    induction f using Quotient.inductionOn with
    | h d => rfl

/-- Evaluation of `subdivideEdgeFaceEquiv` on `faceOf (.inl d)`. -/
@[simp, grind =]
theorem subdivideEdgeFaceEquiv_faceOf_inl (d₀ d : M.D) :
    M.subdivideEdgeFaceEquiv d₀ ((M.subdivideEdge d₀).faceOf (.inl d)) = M.faceOf d := (rfl)

/-- Evaluation of `subdivideEdgeFaceEquiv` on `faceOf (.inr true)`. -/
@[simp, grind =]
theorem subdivideEdgeFaceEquiv_faceOf_inr_true (d₀ : M.D) :
    M.subdivideEdgeFaceEquiv d₀ ((M.subdivideEdge d₀).faceOf (.inr true)) = M.faceOf d₀ := (rfl)

/-- Evaluation of `subdivideEdgeFaceEquiv` on `faceOf (.inr false)`. -/
@[simp, grind =]
theorem subdivideEdgeFaceEquiv_faceOf_inr_false (d₀ : M.D) :
    M.subdivideEdgeFaceEquiv d₀ ((M.subdivideEdge d₀).faceOf (.inr false)) =
      M.faceOf (M.edgeRev d₀) := (rfl)

/-- Evaluation of `(subdivideEdgeFaceEquiv d₀).symm` on `M.faceOf d`. -/
@[simp, grind =]
theorem subdivideEdgeFaceEquiv_symm_faceOf (d₀ d : M.D) :
    (M.subdivideEdgeFaceEquiv d₀).symm (M.faceOf d) =
      (M.subdivideEdge d₀).faceOf (.inl d) := (rfl)

/-- Single-edge subdivision preserves `faceCount`. -/
@[simp]
theorem faceCount_subdivideEdge (d₀ : M.D) :
    (M.subdivideEdge d₀).faceCount = M.faceCount :=
  Fintype.card_congr (M.subdivideEdgeFaceEquiv d₀)

/-- Single-edge subdivision preserves `eulerChar`. -/
@[simp]
theorem eulerChar_subdivideEdge (d₀ : M.D) :
    (M.subdivideEdge d₀).eulerChar = M.eulerChar := by
  rw [(M.subdivideEdge d₀).eulerChar_def, M.eulerChar_def, M.vertexCount_subdivideEdge,
    M.edgeCount_subdivideEdge, M.faceCount_subdivideEdge]
  push_cast
  ring

/-- Single-edge subdivision preserves and reflects connectedness. -/
@[simp]
theorem isConnected_subdivideEdge_iff (d₀ : M.D) :
    (M.subdivideEdge d₀).IsConnected ↔ M.IsConnected := by
  constructor
  · intro hM'
    rw [M.isConnected_iff]
    refine ⟨⟨d₀⟩, ⟨fun d₁ d₂ ↦ ?_⟩⟩
    obtain ⟨h, hh⟩ := ((M.subdivideEdge d₀).isConnected_iff.mp hM').2.exists_smul_eq
      (.inl d₁) (.inl d₂)
    let c : (M.subdivideEdge d₀).D → M.ConnectedComponent := fun
      | .inl d => M.componentOf d
      | .inr _ => M.componentOf d₀
    let τh : Equiv.Perm (M.subdivideEdge d₀).D := h.1
    have hmem : τh ∈ (M.subdivideEdge d₀).monodromyGroup := h.2
    rw [(M.subdivideEdge d₀).monodromyGroup_def] at hmem
    have hc : ∀ x, c (τh x) = c x := by
      refine Subgroup.closure_induction (fun τ _ x ↦ ?_) (fun _ ↦ rfl)
        (fun _ _ _ _ h1 h2 x ↦ (h1 _).trans (h2 _))
        (fun τ _ hτ x ↦ (hτ (τ⁻¹ x)).symm.trans (by rw [Equiv.Perm.inv_def, τ.apply_symm_apply]))
        hmem
      · rename_i hτ
        rcases hτ with rfl | rfl
        · rcases x with d | b
          · exact M.componentOf_rot d
          · cases b <;> rfl
        · rcases x with d | b
          · by_cases h1 : d = d₀
            · subst h1; exact congrArg c (subdivideEdge_edgeRev_inl_left M d)
            · by_cases h2 : d = M.edgeRev d₀
              · subst h2
                exact (congrArg c (subdivideEdge_edgeRev_inl_right M d₀)).trans
                  (M.componentOf_edgeRev d₀).symm
              · exact (congrArg c (subdivideEdge_edgeRev_inl_of_ne M d₀ h1 h2)).trans
                  (M.componentOf_edgeRev d)
          · cases b
            · exact congrArg c (subdivideEdge_edgeRev_inr_false M d₀)
            · exact (congrArg c (subdivideEdge_edgeRev_inr_true M d₀)).trans
                (M.componentOf_edgeRev d₀)
    have hhh : c (τh (.inl d₁)) = c (.inl d₂) := congrArg c hh
    rw [hc (.inl d₁)] at hhh
    exact M.componentOf_eq_componentOf_iff.mp hhh.symm
  · intro hM
    rw [(M.subdivideEdge d₀).isConnected_iff]
    refine ⟨⟨.inl d₀⟩, ?_⟩
    let Sim (d₁ d₂ : M.D) : Prop :=
      ∃ g : (M.subdivideEdge d₀).monodromyGroup,
        g.1 (.inl d₁) = (.inl d₂ : (M.subdivideEdge d₀).D)
    have hSim : ∀ g ∈ M.monodromyGroup, ∀ d, Sim d (g d) := by
      intro g hg
      rw [M.monodromyGroup_def] at hg
      refine Subgroup.closure_induction (fun ρ hρ d ↦ ?_) (fun d ↦ ⟨1, rfl⟩)
        (fun τ₁ τ₂ _ _ h₁ h₂ d ↦ ?_) (fun τ _ hτ d ↦ ?_) hg
      · rcases hρ with rfl | rfl
        · exact ⟨⟨(M.subdivideEdge d₀).rot, (M.subdivideEdge d₀).rot_mem_monodromyGroup⟩, rfl⟩
        · by_cases h1 : d = d₀
          · subst h1
            refine ⟨⟨(M.subdivideEdge d).edgeRev * (M.subdivideEdge d).rot *
                (M.subdivideEdge d).edgeRev, mul_mem (mul_mem
                (M.subdivideEdge d).edgeRev_mem_monodromyGroup
                (M.subdivideEdge d).rot_mem_monodromyGroup)
                (M.subdivideEdge d).edgeRev_mem_monodromyGroup⟩, ?_⟩
            change (M.subdivideEdge d).edgeRev ((M.subdivideEdge d).rot
              ((M.subdivideEdge d).edgeRev (.inl d))) = .inl (M.edgeRev d)
            exact (congrArg (fun z ↦ (M.subdivideEdge d).edgeRev ((M.subdivideEdge d).rot z))
              (subdivideEdge_edgeRev_inl_left M d)).trans <|
              (congrArg (M.subdivideEdge d).edgeRev (subdivideEdge_rot_inr M d false)).trans
              (subdivideEdge_edgeRev_inr_true M d)
          · by_cases h2 : d = M.edgeRev d₀
            · subst h2
              refine ⟨⟨(M.subdivideEdge d₀).edgeRev * (M.subdivideEdge d₀).rot *
                  (M.subdivideEdge d₀).edgeRev, mul_mem (mul_mem
                  (M.subdivideEdge d₀).edgeRev_mem_monodromyGroup
                  (M.subdivideEdge d₀).rot_mem_monodromyGroup)
                  (M.subdivideEdge d₀).edgeRev_mem_monodromyGroup⟩, ?_⟩
              change (M.subdivideEdge d₀).edgeRev ((M.subdivideEdge d₀).rot
                ((M.subdivideEdge d₀).edgeRev (.inl (M.edgeRev d₀)))) =
                .inl (M.edgeRev (M.edgeRev d₀))
              exact (congrArg (fun z ↦ (M.subdivideEdge d₀).edgeRev ((M.subdivideEdge d₀).rot z))
                (subdivideEdge_edgeRev_inl_right M d₀)).trans <|
                (congrArg (M.subdivideEdge d₀).edgeRev (subdivideEdge_rot_inr M d₀ true)).trans
                ((subdivideEdge_edgeRev_inr_false M d₀).trans
                  (congrArg Sum.inl (M.edgeRev_apply_apply d₀).symm))
            · exact ⟨⟨(M.subdivideEdge d₀).edgeRev,
                (M.subdivideEdge d₀).edgeRev_mem_monodromyGroup⟩,
                subdivideEdge_edgeRev_inl_of_ne M d₀ h1 h2⟩
      · obtain ⟨g₂, hg₂⟩ := h₂ d
        obtain ⟨g₁, hg₁⟩ := h₁ (τ₂ d)
        exact ⟨g₁ * g₂, (congrArg g₁.1 hg₂).trans hg₁⟩
      · obtain ⟨g, hg⟩ := hτ (τ⁻¹ d)
        refine ⟨g⁻¹, ?_⟩
        let x : (M.subdivideEdge d₀).D := .inl (τ⁻¹ d)
        let y : (M.subdivideEdge d₀).D := .inl d
        have hxy : g.1 x = y := by simpa [x, y, Equiv.Perm.inv_def] using hg
        change (g.1)⁻¹ y = x
        rw [← hxy, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
    have hreach : ∀ x : (M.subdivideEdge d₀).D,
        ∃ g : (M.subdivideEdge d₀).monodromyGroup,
          g.1 (.inl d₀) = x := by
      rintro (d | b)
      · obtain ⟨g, hg⟩ := (M.isConnected_iff.mp hM).2.exists_smul_eq d₀ d
        obtain ⟨g', hg'⟩ := hSim g.1 g.2 d₀
        exact ⟨g', by rwa [show g.1 d₀ = d from hg] at hg'⟩
      · cases b
        · exact ⟨⟨(M.subdivideEdge d₀).edgeRev,
            (M.subdivideEdge d₀).edgeRev_mem_monodromyGroup⟩,
            subdivideEdge_edgeRev_inl_left M d₀⟩
        · refine ⟨⟨(M.subdivideEdge d₀).rot * (M.subdivideEdge d₀).edgeRev,
            mul_mem (M.subdivideEdge d₀).rot_mem_monodromyGroup
              (M.subdivideEdge d₀).edgeRev_mem_monodromyGroup⟩, ?_⟩
          change (M.subdivideEdge d₀).rot ((M.subdivideEdge d₀).edgeRev (.inl d₀)) = .inr true
          exact (congrArg (M.subdivideEdge d₀).rot (subdivideEdge_edgeRev_inl_left M d₀)).trans
            (subdivideEdge_rot_inr M d₀ false)
    refine MulAction.IsPretransitive.mk fun x y ↦ ?_
    obtain ⟨gx, hgx⟩ := hreach x
    obtain ⟨gy, hgy⟩ := hreach y
    refine ⟨gy * gx⁻¹, ?_⟩
    let d0' : (M.subdivideEdge d₀).D := .inl d₀
    have hgx0 : gx.1 d0' = x := hgx
    have hgx' : (gx⁻¹ : (M.subdivideEdge d₀).monodromyGroup).1 x = d0' := by
      change (gx.1)⁻¹ x = d0'
      rw [← hgx0, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
    change gy.1 ((gx⁻¹ : (M.subdivideEdge d₀).monodromyGroup).1 x) = y
    rw [hgx']
    exact hgy

/-- Single-edge subdivision preserves and reflects planarity. -/
@[simp]
theorem isPlanar_subdivideEdge_iff (d₀ : M.D) :
    (M.subdivideEdge d₀).IsPlanar ↔ M.IsPlanar := by
  rw [(M.subdivideEdge d₀).isPlanar_iff_eulerChar_eq_two, M.isPlanar_iff_eulerChar_eq_two,
    M.isConnected_subdivideEdge_iff, M.eulerChar_subdivideEdge]

end SubdivideEdge

/-- Functoriality of `subdivideEdge` under ribbon-graph isomorphisms. -/
def Iso.subdivideEdge {M N : RibbonGraph.{u}} (e : M.Iso N) (d₀ : M.D) :
    (M.subdivideEdge d₀).Iso (N.subdivideEdge (e.dart d₀)) where
  dart := Equiv.sumCongr e.dart (Equiv.refl Bool)
  map_rot x := by
    rcases x with d | b
    · change Sum.inl (e.dart (M.rot d)) = (N.subdivideEdge (e.dart d₀)).rot (.inl (e.dart d))
      rw [subdivideEdge_rot_inl, e.map_rot]
    · cases b <;> rfl
  map_edgeRev x := by
    rcases x with d | b
    · by_cases h1 : d = d₀
      · subst h1
        change Sum.map e.dart id ((M.subdivideEdge d).edgeRev (.inl d)) =
          (N.subdivideEdge (e.dart d)).edgeRev (.inl (e.dart d))
        exact (congrArg (Sum.map e.dart id) (subdivideEdge_edgeRev_inl_left M d)).trans
          (subdivideEdge_edgeRev_inl_left N (e.dart d)).symm
      · by_cases h2 : d = M.edgeRev d₀
        · subst h2
          change Sum.map e.dart id ((M.subdivideEdge d₀).edgeRev (.inl (M.edgeRev d₀))) =
            (N.subdivideEdge (e.dart d₀)).edgeRev (.inl (e.dart (M.edgeRev d₀)))
          rw [subdivideEdge_edgeRev_inl_right, e.map_edgeRev, subdivideEdge_edgeRev_inl_right]
          rfl
        · have h1' : e.dart d ≠ e.dart d₀ := fun h ↦ h1 (e.dart.injective h)
          have h2' : e.dart d ≠ N.edgeRev (e.dart d₀) :=
            fun h ↦ h2 (e.dart.injective (h.trans (e.map_edgeRev d₀).symm))
          change Sum.map e.dart id ((M.subdivideEdge d₀).edgeRev (.inl d)) =
            (N.subdivideEdge (e.dart d₀)).edgeRev (.inl (e.dart d))
          exact (congrArg (Sum.map e.dart id) (subdivideEdge_edgeRev_inl_of_ne M d₀ h1 h2)).trans
            ((congrArg Sum.inl (e.map_edgeRev d)).trans
              (subdivideEdge_edgeRev_inl_of_ne N (e.dart d₀) h1' h2').symm)
    · cases b
      · change Sum.map e.dart id ((M.subdivideEdge d₀).edgeRev (.inr false)) =
          (N.subdivideEdge (e.dart d₀)).edgeRev (.inr false)
        exact (congrArg (Sum.map e.dart id) (subdivideEdge_edgeRev_inr_false M d₀)).trans
          (subdivideEdge_edgeRev_inr_false N (e.dart d₀)).symm
      · change Sum.map e.dart id ((M.subdivideEdge d₀).edgeRev (.inr true)) =
          (N.subdivideEdge (e.dart d₀)).edgeRev (.inr true)
        exact (congrArg (Sum.map e.dart id) (subdivideEdge_edgeRev_inr_true M d₀)).trans
          ((congrArg Sum.inl (e.map_edgeRev d₀)).trans
            (subdivideEdge_edgeRev_inr_true N (e.dart d₀)).symm)

/-- Action of `Iso.subdivideEdge` on original darts. -/
@[simp, grind =]
theorem Iso.subdivideEdge_dart_inl {M N : RibbonGraph.{u}} (e : M.Iso N) (d₀ d : M.D) :
    (e.subdivideEdge d₀).dart (.inl d) = .inl (e.dart d) := (rfl)

/-- Action of `Iso.subdivideEdge` on subdivision darts. -/
@[simp, grind =]
theorem Iso.subdivideEdge_dart_inr {M N : RibbonGraph.{u}} (e : M.Iso N) (d₀ : M.D) (b : Bool) :
    (e.subdivideEdge d₀).dart (.inr b) = .inr b := (rfl)

/-- Poincaré duality functoriality for ribbon-graph isomorphisms. -/
def Iso.dual {M N : RibbonGraph.{u}} (e : M.Iso N) : M.dual.Iso N.dual where
  dart := e.dart
  map_rot d := e.map_facePerm d
  map_edgeRev d := e.map_edgeRev d

/-- Action of `Iso.dual` on darts. -/
@[simp, grind =]
theorem Iso.dual_dart_apply {M N : RibbonGraph.{u}} (e : M.Iso N) (d : M.D) :
    e.dual.dart d = e.dart d := (rfl)

/-! ### Part 2: Subdivision Relation and Coupled Choosability Theorem -/

section SubdivisionRelation

/-- `H.IsSubdivisionStep M` holds when `H` is isomorphic to a single-edge subdivision of `M`. -/
def IsSubdivisionStep (H M : RibbonGraph.{u}) : Prop :=
  ∃ d₀ : M.D, Nonempty (H.Iso (M.subdivideEdge d₀))

/-- Definitional expansion of `RibbonGraph.IsSubdivisionStep`. -/
theorem isSubdivisionStep_def (H M : RibbonGraph.{u}) :
    H.IsSubdivisionStep M = ∃ d₀ : M.D, Nonempty (H.Iso (M.subdivideEdge d₀)) := (rfl)

/-- Logical characterization of `RibbonGraph.IsSubdivisionStep`. -/
@[grind =]
theorem isSubdivisionStep_iff (H M : RibbonGraph.{u}) :
    H.IsSubdivisionStep M ↔ ∃ d₀ : M.D, Nonempty (H.Iso (M.subdivideEdge d₀)) := Iff.rfl

/-- Every `M.subdivideEdge d₀` is a single-step subdivision of `M`. -/
theorem IsSubdivisionStep.subdivideEdge (M : RibbonGraph.{u}) (d₀ : M.D) :
    (M.subdivideEdge d₀).IsSubdivisionStep M :=
  ⟨d₀, ⟨Iso.refl _⟩⟩

/-- Left isomorphism invariance for `RibbonGraph.IsSubdivisionStep`. -/
theorem IsSubdivisionStep.of_iso_left {H' H M : RibbonGraph.{u}}
    (hIso : Nonempty (H'.Iso H)) (hHM : H.IsSubdivisionStep M) :
    H'.IsSubdivisionStep M := by
  obtain ⟨e'⟩ := hIso
  obtain ⟨d₀, ⟨e⟩⟩ := hHM
  exact ⟨d₀, ⟨e'.trans e⟩⟩

/-- Right isomorphism invariance for `RibbonGraph.IsSubdivisionStep`. -/
theorem IsSubdivisionStep.of_iso_right {H M M' : RibbonGraph.{u}}
    (hHM : H.IsSubdivisionStep M) (hIso : Nonempty (M.Iso M')) :
    H.IsSubdivisionStep M' := by
  obtain ⟨e'⟩ := hIso
  obtain ⟨d₀, ⟨e⟩⟩ := hHM
  exact ⟨e'.dart d₀, ⟨e.trans (e'.subdivideEdge d₀)⟩⟩

/-- Single-step subdivisions preserve and reflect connectedness. -/
theorem IsSubdivisionStep.isConnected_iff {H M : RibbonGraph.{u}} (hHM : H.IsSubdivisionStep M) :
    H.IsConnected ↔ M.IsConnected := by
  obtain ⟨d₀, ⟨e⟩⟩ := hHM
  rw [e.isConnected_iff, M.isConnected_subdivideEdge_iff]

/-- Single-step subdivisions preserve and reflect planarity. -/
theorem IsSubdivisionStep.isPlanar_iff {H M : RibbonGraph.{u}} (hHM : H.IsSubdivisionStep M) :
    H.IsPlanar ↔ M.IsPlanar := by
  obtain ⟨d₀, ⟨e⟩⟩ := hHM
  rw [e.isPlanar_iff, M.isPlanar_subdivideEdge_iff]

/-- `H.IsSubdivisionOf M` holds when `H` is obtained from `M` by a finite sequence of
ribbon-graph isomorphisms and single-edge subdivisions. -/
def IsSubdivisionOf (H M : RibbonGraph.{u}) : Prop :=
  Relation.ReflTransGen (fun A B ↦ Nonempty (B.Iso A) ∨ IsSubdivisionStep B A) M H

/-- Definitional expansion of `RibbonGraph.IsSubdivisionOf`. -/
theorem isSubdivisionOf_def (H M : RibbonGraph.{u}) :
    H.IsSubdivisionOf M =
      Relation.ReflTransGen (fun A B ↦ Nonempty (B.Iso A) ∨ IsSubdivisionStep B A) M H := (rfl)

/-- Every ribbon graph is a subdivision of itself. -/
theorem IsSubdivisionOf.refl (M : RibbonGraph.{u}) : M.IsSubdivisionOf M :=
  Relation.ReflTransGen.refl

/-- Every single-edge subdivision of `M` is a subdivision of `M`. -/
theorem IsSubdivisionOf.subdivideEdge (M : RibbonGraph.{u}) (d₀ : M.D) :
    (M.subdivideEdge d₀).IsSubdivisionOf M :=
  Relation.ReflTransGen.single (Or.inr (IsSubdivisionStep.subdivideEdge M d₀))

/-- Every single-step subdivision is a subdivision. -/
theorem IsSubdivisionOf.step {H M : RibbonGraph.{u}} (h : H.IsSubdivisionStep M) :
    H.IsSubdivisionOf M :=
  Relation.ReflTransGen.single (Or.inr h)

/-- Transitivity of `RibbonGraph.IsSubdivisionOf`. -/
theorem IsSubdivisionOf.trans {H N M : RibbonGraph.{u}}
    (hHN : H.IsSubdivisionOf N) (hNM : N.IsSubdivisionOf M) : H.IsSubdivisionOf M :=
  Relation.ReflTransGen.trans hNM hHN

/-- Left isomorphism invariance for `RibbonGraph.IsSubdivisionOf`. -/
theorem IsSubdivisionOf.of_iso_left {H' H M : RibbonGraph.{u}}
    (hIso : Nonempty (H'.Iso H)) (hHM : H.IsSubdivisionOf M) : H'.IsSubdivisionOf M :=
  Relation.ReflTransGen.tail hHM (Or.inl hIso)

/-- Right isomorphism invariance for `RibbonGraph.IsSubdivisionOf`. -/
theorem IsSubdivisionOf.of_iso_right {H M M' : RibbonGraph.{u}}
    (hHM : H.IsSubdivisionOf M) (hIso : Nonempty (M.Iso M')) : H.IsSubdivisionOf M' :=
  Relation.ReflTransGen.head (Or.inl hIso) hHM

/-- Subdivisions preserve and reflect connectedness. -/
theorem IsSubdivisionOf.isConnected_iff {H M : RibbonGraph.{u}} (hHM : H.IsSubdivisionOf M) :
    H.IsConnected ↔ M.IsConnected := by
  induction hHM with
  | refl => exact Iff.rfl
  | @tail B C _ hBC ih =>
    rcases hBC with ⟨⟨e⟩⟩ | hstep
    · exact e.isConnected_iff.trans ih
    · exact hstep.isConnected_iff.trans ih

/-- Subdivisions preserve and reflect planarity. -/
theorem IsSubdivisionOf.isPlanar_iff {H M : RibbonGraph.{u}} (hHM : H.IsSubdivisionOf M) :
    H.IsPlanar ↔ M.IsPlanar := by
  induction hHM with
  | refl => exact Iff.rfl
  | @tail B C _ hBC ih =>
    rcases hBC with ⟨⟨e⟩⟩ | hstep
    · exact e.isPlanar_iff.trans ih
    · exact hstep.isPlanar_iff.trans ih

private def subdivideEdgeCoupledIncl (M : RibbonGraph.{u}) (d₀ : M.D) :
    M.Vertex ⊕ M.Face → (M.subdivideEdge d₀).Vertex ⊕ (M.subdivideEdge d₀).Face
  | .inl v => .inl ((M.subdivideEdgeVertexEquiv d₀).symm (some v))
  | .inr f => .inr ((M.subdivideEdgeFaceEquiv d₀).symm f)

private theorem subdivideEdgeCoupledIncl_adj (M : RibbonGraph.{u}) (d₀ : M.D)
    {x y : M.Vertex ⊕ M.Face}
    (hadj : (M.subdivideEdge d₀).coupledGraph.Adj
      (subdivideEdgeCoupledIncl M d₀ x) (subdivideEdgeCoupledIncl M d₀ y)) :
    M.coupledGraph.Adj x y := by
  rcases x with u | f₁ <;> rcases y with v | f₂
  · dsimp only [subdivideEdgeCoupledIncl] at hadj
    rw [coupledGraph_adj_inl_inl, toSimpleGraph_adj] at hadj ⊢
    rcases hadj with ⟨hne, z, hz1, hz2⟩
    refine ⟨fun heq ↦ hne (heq ▸ rfl), ?_⟩
    rcases z with d | b
    · have hu := congrArg (M.subdivideEdgeVertexEquiv d₀) hz1
      have hv := congrArg (M.subdivideEdgeVertexEquiv d₀) hz2
      simp only [Equiv.apply_symm_apply] at hu hv
      by_cases h1 : d = d₀
      · subst h1; simp at hv
      · by_cases h2 : d = M.edgeRev d₀
        · subst h2; simp at hv
        · simp only [subdivideEdge_edgeRev_inl_of_ne M d₀ h1 h2,
            subdivideEdgeVertexEquiv_vertexOf_inl, Option.some.injEq] at hu hv
          exact ⟨d, hu, hv⟩
    · have hu := congrArg (M.subdivideEdgeVertexEquiv d₀) hz1
      simp at hu
  · dsimp only [subdivideEdgeCoupledIncl] at hadj
    rw [coupledGraph_adj_inl_inr, incidentVertexFace_iff] at hadj ⊢
    rcases hadj with ⟨z, hz1, hz2⟩
    rcases z with d | b
    · have hu := congrArg (M.subdivideEdgeVertexEquiv d₀) hz1
      have hf := congrArg (M.subdivideEdgeFaceEquiv d₀) hz2
      simp only [subdivideEdgeVertexEquiv_vertexOf_inl, Equiv.apply_symm_apply,
        Option.some.injEq, subdivideEdgeFaceEquiv_faceOf_inl] at hu hf
      exact ⟨d, hu, hf⟩
    · have hu := congrArg (M.subdivideEdgeVertexEquiv d₀) hz1
      simp at hu
  · dsimp only [subdivideEdgeCoupledIncl] at hadj
    rw [coupledGraph_adj_inr_inl, incidentVertexFace_iff] at hadj ⊢
    rcases hadj with ⟨z, hz1, hz2⟩
    rcases z with d | b
    · have hv := congrArg (M.subdivideEdgeVertexEquiv d₀) hz1
      have hf := congrArg (M.subdivideEdgeFaceEquiv d₀) hz2
      simp only [subdivideEdgeVertexEquiv_vertexOf_inl, Equiv.apply_symm_apply,
        Option.some.injEq, subdivideEdgeFaceEquiv_faceOf_inl] at hv hf
      exact ⟨d, hv, hf⟩
    · have hv := congrArg (M.subdivideEdgeVertexEquiv d₀) hz1
      simp at hv
  · dsimp only [subdivideEdgeCoupledIncl] at hadj
    rw [coupledGraph_adj_inr_inr] at hadj ⊢
    rcases hadj with ⟨hne, z, hz1, hz2⟩
    refine ⟨fun heq ↦ hne (heq ▸ rfl), ?_⟩
    have hf1 := congrArg (M.subdivideEdgeFaceEquiv d₀) hz1
    have hf2 := congrArg (M.subdivideEdgeFaceEquiv d₀) hz2
    simp only [Equiv.apply_symm_apply] at hf1 hf2
    rcases z with d | b
    · by_cases h1 : d = d₀
      · subst h1
        simp only [subdivideEdge_edgeRev_inl_left, subdivideEdgeFaceEquiv_faceOf_inl,
          subdivideEdgeFaceEquiv_faceOf_inr_false] at hf1 hf2
        exact ⟨d, hf1, hf2⟩
      · by_cases h2 : d = M.edgeRev d₀
        · subst h2
          simp only [subdivideEdge_edgeRev_inl_right, subdivideEdgeFaceEquiv_faceOf_inl,
            subdivideEdgeFaceEquiv_faceOf_inr_true] at hf1 hf2
          exact ⟨M.edgeRev d₀, hf1, by rw [M.edgeRev_apply_apply]; exact hf2⟩
        · simp only [subdivideEdge_edgeRev_inl_of_ne M d₀ h1 h2,
            subdivideEdgeFaceEquiv_faceOf_inl] at hf1 hf2
          exact ⟨d, hf1, hf2⟩
    · cases b
      · simp only [subdivideEdge_edgeRev_inr_false, subdivideEdgeFaceEquiv_faceOf_inr_false,
          subdivideEdgeFaceEquiv_faceOf_inl] at hf1 hf2
        exact ⟨M.edgeRev d₀, hf1, by rw [M.edgeRev_apply_apply]; exact hf2⟩
      · simp only [subdivideEdge_edgeRev_inr_true, subdivideEdgeFaceEquiv_faceOf_inr_true,
          subdivideEdgeFaceEquiv_faceOf_inl] at hf1 hf2
        exact ⟨d₀, hf1, hf2⟩

private theorem subdivideEdge_adj_new_mem (M : RibbonGraph.{u}) (d₀ : M.D)
    {y : (M.subdivideEdge d₀).Vertex ⊕ (M.subdivideEdge d₀).Face}
    (hadj : (M.subdivideEdge d₀).coupledGraph.Adj
      (.inl ((M.subdivideEdgeVertexEquiv d₀).symm none)) y) :
    ∃ x ∈ ({.inl (M.vertexOf d₀), .inl (M.vertexOf (M.edgeRev d₀)),
        .inr (M.faceOf d₀), .inr (M.faceOf (M.edgeRev d₀))} :
        Finset (M.Vertex ⊕ M.Face)),
      subdivideEdgeCoupledIncl M d₀ x = y := by
  rcases y with w | f
  · rw [coupledGraph_adj_inl_inl, toSimpleGraph_adj] at hadj
    rcases hadj with ⟨_, z, hz1, hz2⟩
    rcases z with d | b
    · have hd := congrArg (M.subdivideEdgeVertexEquiv d₀) hz1
      simp at hd
    · cases b
      · refine ⟨.inl (M.vertexOf d₀), by simp, ?_⟩
        simp only [subdivideEdgeCoupledIncl, subdivideEdgeVertexEquiv_symm_some]
        simpa using hz2
      · refine ⟨.inl (M.vertexOf (M.edgeRev d₀)), by simp, ?_⟩
        simp only [subdivideEdgeCoupledIncl, subdivideEdgeVertexEquiv_symm_some]
        simpa using hz2
  · rw [coupledGraph_adj_inl_inr, incidentVertexFace_iff] at hadj
    rcases hadj with ⟨z, hz1, hz2⟩
    rcases z with d | b
    · have hd := congrArg (M.subdivideEdgeVertexEquiv d₀) hz1
      simp at hd
    · cases b
      · refine ⟨.inr (M.faceOf (M.edgeRev d₀)), by simp, ?_⟩
        simp only [subdivideEdgeCoupledIncl, subdivideEdgeFaceEquiv_symm_faceOf]
        have hstep := (M.subdivideEdge d₀).faceOf_facePerm (.inl (M.edgeRev d₀))
        rw [subdivideEdge_facePerm_inl_right] at hstep
        exact congrArg Sum.inr (hstep.symm.trans hz2)
      · refine ⟨.inr (M.faceOf d₀), by simp, ?_⟩
        simp only [subdivideEdgeCoupledIncl, subdivideEdgeFaceEquiv_symm_faceOf]
        have hstep := (M.subdivideEdge d₀).faceOf_facePerm (.inl d₀)
        rw [subdivideEdge_facePerm_inl_left] at hstep
        exact congrArg Sum.inr (hstep.symm.trans hz2)

/-- **Single-step subdivision coloring lemma**: subdividing any edge of a coupled
`k`-choosable ribbon graph yields a coupled `max 5 k`-choosable ribbon graph. -/
theorem isCoupledChoosable_subdivideEdge {M : RibbonGraph.{u}} {k : ℕ}
    (hM : M.IsCoupledChoosable k) (d₀ : M.D) :
    (M.subdivideEdge d₀).IsCoupledChoosable (max 5 k) := by
  classical
  rw [isCoupledChoosable_iff] at hM ⊢
  intro L hL
  let xNew : (M.subdivideEdge d₀).Vertex ⊕ (M.subdivideEdge d₀).Face :=
    .inl ((M.subdivideEdgeVertexEquiv d₀).symm none)
  let LM : M.Vertex ⊕ M.Face → Finset ℕ := fun x ↦ L (subdivideEdgeCoupledIncl M d₀ x)
  have hLM : ∀ x, k ≤ (LM x).card := fun x ↦ (le_max_right 5 k).trans (hL _)
  obtain ⟨cM, hcM⟩ := (M.hasCoupledListColoring_iff).mp (hM LM hLM)
  let S : Finset (M.Vertex ⊕ M.Face) :=
    {.inl (M.vertexOf d₀), .inl (M.vertexOf (M.edgeRev d₀)),
      .inr (M.faceOf d₀), .inr (M.faceOf (M.edgeRev d₀))}
  have hScard : S.card ≤ 4 := by
    refine (Finset.card_insert_le _ _).trans ?_
    refine Nat.succ_le_succ ((Finset.card_insert_le _ _).trans ?_)
    refine Nat.succ_le_succ ((Finset.card_insert_le _ _).trans ?_)
    simp
  have hlt : (S.image cM).card < (L xNew).card :=
    lt_of_le_of_lt (Finset.card_image_le.trans hScard)
      (lt_of_lt_of_le (by decide) ((le_max_left 5 k).trans (hL xNew)))
  obtain ⟨colNew, hcolNew_mem, hcolNew_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  let col : (M.subdivideEdge d₀).Vertex ⊕ (M.subdivideEdge d₀).Face → ℕ
    | .inl v => match M.subdivideEdgeVertexEquiv d₀ v with
      | some u => cM (.inl u)
      | none => colNew
    | .inr f => cM (.inr (M.subdivideEdgeFaceEquiv d₀ f))
  have hcol_incl : ∀ x, col (subdivideEdgeCoupledIncl M d₀ x) = cM x := by
    rintro (u | f) <;> simp [col, subdivideEdgeCoupledIncl]
  have hcol_new : col xNew = colNew := by simp [col, xNew]
  have hcol_mem : ∀ y, col y ∈ L y := by
    rintro (v | f)
    · cases h : M.subdivideEdgeVertexEquiv d₀ v with
      | none =>
        have hv : Sum.inl v = xNew := congrArg Sum.inl
          ((M.subdivideEdgeVertexEquiv d₀).symm_apply_eq.mpr h.symm).symm
        rw [hv, hcol_new]
        exact hcolNew_mem
      | some u =>
        have hv : Sum.inl v = subdivideEdgeCoupledIncl M d₀ (.inl u) := congrArg Sum.inl
          ((M.subdivideEdgeVertexEquiv d₀).symm_apply_eq.mpr h.symm).symm
        rw [hv, hcol_incl]
        exact hcM (.inl u)
    · have hf : Sum.inr f = subdivideEdgeCoupledIncl M d₀ (.inr (M.subdivideEdgeFaceEquiv d₀ f)) :=
        by simp [subdivideEdgeCoupledIncl]
      rw [hf, hcol_incl]
      exact hcM (.inr _)
  refine ((M.subdivideEdge d₀).hasCoupledListColoring_iff).mpr
    ⟨SimpleGraph.Coloring.mk col fun {y₁ y₂} hadj ↦ ?_, hcol_mem⟩
  by_cases hy1 : y₁ = xNew
  · subst hy1
    obtain ⟨x₂, hx₂, rfl⟩ := M.subdivideEdge_adj_new_mem d₀ hadj
    rw [hcol_new, hcol_incl]
    exact fun h ↦ hcolNew_not (Finset.mem_image.mpr ⟨x₂, hx₂, h.symm⟩)
  · by_cases hy2 : y₂ = xNew
    · subst hy2
      obtain ⟨x₁, hx₁, rfl⟩ := M.subdivideEdge_adj_new_mem d₀ hadj.symm
      rw [hcol_new, hcol_incl]
      exact fun h ↦ hcolNew_not (Finset.mem_image.mpr ⟨x₁, hx₁, h⟩)
    · have hex : ∀ y, y ≠ xNew → ∃ x, subdivideEdgeCoupledIncl M d₀ x = y := by
        rintro (v | f) hne
        · cases h : M.subdivideEdgeVertexEquiv d₀ v with
          | none =>
            exact False.elim <| hne <| congrArg Sum.inl
              ((M.subdivideEdgeVertexEquiv d₀).symm_apply_eq.mpr h.symm).symm
          | some u =>
            exact ⟨.inl u, congrArg Sum.inl
              ((M.subdivideEdgeVertexEquiv d₀).symm_apply_eq.mpr h.symm)⟩
        · exact ⟨.inr (M.subdivideEdgeFaceEquiv d₀ f), by simp [subdivideEdgeCoupledIncl]⟩
      obtain ⟨x₁, rfl⟩ := hex y₁ hy1
      obtain ⟨x₂, rfl⟩ := hex y₂ hy2
      rw [hcol_incl, hcol_incl]
      exact cM.valid (M.subdivideEdgeCoupledIncl_adj d₀ hadj)

/-- **Subdivision lemma for coupled list coloring**: every subdivision of a coupled
`k`-choosable ribbon graph is coupled `max 5 k`-choosable. -/
theorem IsSubdivisionOf.isCoupledChoosable {H M : RibbonGraph.{u}} (hHM : H.IsSubdivisionOf M)
    {k : ℕ} (hM : M.IsCoupledChoosable k) : H.IsCoupledChoosable (max 5 k) := by
  induction hHM with
  | refl => exact hM.mono (le_max_right 5 k)
  | @tail B C _ hBC ih =>
    rcases hBC with ⟨⟨e⟩⟩ | ⟨d₀, ⟨e⟩⟩
    · exact (e.isCoupledChoosable_iff (max 5 k)).mpr ih
    · have hsub := B.isCoupledChoosable_subdivideEdge ih d₀
      have hmax : max 5 (max 5 k) = max 5 k := by omega
      rw [hmax] at hsub
      exact (e.isCoupledChoosable_iff (max 5 k)).mpr hsub

/-- Coupled choosability of a subdivision in terms of `M.coupledChromaticNumber`. -/
theorem IsSubdivisionOf.isCoupledChoosable_max {H M : RibbonGraph.{u}}
    (hHM : H.IsSubdivisionOf M) : H.IsCoupledChoosable (max 5 M.coupledChromaticNumber) :=
  hHM.isCoupledChoosable M.isCoupledChoosable_coupledChromaticNumber

end SubdivisionRelation

/-! ### Part 3: Edge Duplication (Bigon Insertion) and Corollary -/

section DuplicateEdge

variable (M : RibbonGraph.{u})

/-- **Single-edge duplication (bigon insertion)** `M.duplicateEdge d₀`: the Poincaré dual of
subdividing `d₀` in `M.dual`, inserting a parallel edge bounding a new degree-`2` face. -/
@[expose] def duplicateEdge (d₀ : M.D) : RibbonGraph.{u} :=
  (M.dual.subdivideEdge d₀).dual

/-- Definitional expansion of `RibbonGraph.duplicateEdge`. -/
theorem duplicateEdge_def (d₀ : M.D) :
    M.duplicateEdge d₀ = (M.dual.subdivideEdge d₀).dual := (rfl)

/-- Single-edge duplication preserves `vertexCount`. -/
@[simp]
theorem vertexCount_duplicateEdge (d₀ : M.D) :
    (M.duplicateEdge d₀).vertexCount = M.vertexCount :=
  (vertexCount_dual _).trans ((M.dual.faceCount_subdivideEdge d₀).trans M.faceCount_dual)

/-- Single-edge duplication increases `edgeCount` by `1`. -/
@[simp]
theorem edgeCount_duplicateEdge (d₀ : M.D) :
    (M.duplicateEdge d₀).edgeCount = M.edgeCount + 1 :=
  (edgeCount_dual _).trans
    ((M.dual.edgeCount_subdivideEdge d₀).trans (congrArg (· + 1) M.edgeCount_dual))

/-- Single-edge duplication increases `faceCount` by `1`. -/
@[simp]
theorem faceCount_duplicateEdge (d₀ : M.D) :
    (M.duplicateEdge d₀).faceCount = M.faceCount + 1 :=
  (faceCount_dual _).trans
    ((M.dual.vertexCount_subdivideEdge d₀).trans (congrArg (· + 1) M.vertexCount_dual))

/-- Single-edge duplication preserves `eulerChar`. -/
@[simp]
theorem eulerChar_duplicateEdge (d₀ : M.D) :
    (M.duplicateEdge d₀).eulerChar = M.eulerChar :=
  (eulerChar_dual _).trans ((M.dual.eulerChar_subdivideEdge d₀).trans M.eulerChar_dual)

/-- Single-edge duplication preserves and reflects connectedness. -/
@[simp]
theorem isConnected_duplicateEdge_iff (d₀ : M.D) :
    (M.duplicateEdge d₀).IsConnected ↔ M.IsConnected :=
  (isConnected_dual_iff _).trans
    ((M.dual.isConnected_subdivideEdge_iff d₀).trans M.isConnected_dual_iff)

/-- Single-edge duplication preserves and reflects planarity. -/
@[simp]
theorem isPlanar_duplicateEdge_iff (d₀ : M.D) :
    (M.duplicateEdge d₀).IsPlanar ↔ M.IsPlanar :=
  (isPlanar_dual_iff _).trans
    ((M.dual.isPlanar_subdivideEdge_iff d₀).trans M.isPlanar_dual_iff)

/-- Duplicating any edge of a coupled `k`-choosable ribbon graph yields a coupled
`max 5 k`-choosable ribbon graph. -/
theorem isCoupledChoosable_duplicateEdge {M : RibbonGraph.{u}} {k : ℕ}
    (hM : M.IsCoupledChoosable k) (d₀ : M.D) :
    (M.duplicateEdge d₀).IsCoupledChoosable (max 5 k) :=
  (isCoupledChoosable_dual_iff _ _).mpr
    (M.dual.isCoupledChoosable_subdivideEdge ((M.isCoupledChoosable_dual_iff k).mpr hM) d₀)

/-- `H.IsBigonDuplicationOf M` holds when `H.dual` is a subdivision of `M.dual` (equivalently,
`H` is obtained from `M` by repeated edge duplication and ribbon-graph isomorphism). -/
def IsBigonDuplicationOf (H M : RibbonGraph.{u}) : Prop :=
  H.dual.IsSubdivisionOf M.dual

/-- Definitional expansion of `RibbonGraph.IsBigonDuplicationOf`. -/
theorem isBigonDuplicationOf_def (H M : RibbonGraph.{u}) :
    H.IsBigonDuplicationOf M = H.dual.IsSubdivisionOf M.dual := (rfl)

/-- Logical characterization of `RibbonGraph.IsBigonDuplicationOf`. -/
@[grind =]
theorem isBigonDuplicationOf_iff (H M : RibbonGraph.{u}) :
    H.IsBigonDuplicationOf M ↔ H.dual.IsSubdivisionOf M.dual := Iff.rfl

/-- Every ribbon graph is a bigon duplication of itself. -/
theorem IsBigonDuplicationOf.refl (M : RibbonGraph.{u}) : M.IsBigonDuplicationOf M :=
  IsSubdivisionOf.refl M.dual

/-- Every single-edge duplication of `M` is a bigon duplication of `M`. -/
theorem IsBigonDuplicationOf.duplicateEdge (M : RibbonGraph.{u}) (d₀ : M.D) :
    (M.duplicateEdge d₀).IsBigonDuplicationOf M :=
  (IsSubdivisionOf.subdivideEdge M.dual (d₀ : M.dual.D)).of_iso_left
    ⟨(M.dual.subdivideEdge (d₀ : M.dual.D)).dualDualIso⟩

/-- Transitivity of `RibbonGraph.IsBigonDuplicationOf`. -/
theorem IsBigonDuplicationOf.trans {H N M : RibbonGraph.{u}}
    (hHN : H.IsBigonDuplicationOf N) (hNM : N.IsBigonDuplicationOf M) :
    H.IsBigonDuplicationOf M :=
  IsSubdivisionOf.trans hHN hNM

/-- Left isomorphism invariance for `RibbonGraph.IsBigonDuplicationOf`. -/
theorem IsBigonDuplicationOf.of_iso_left {H' H M : RibbonGraph.{u}}
    (hIso : Nonempty (H'.Iso H)) (hHM : H.IsBigonDuplicationOf M) :
    H'.IsBigonDuplicationOf M :=
  let ⟨e⟩ := hIso
  IsSubdivisionOf.of_iso_left ⟨e.dual⟩ hHM

/-- Right isomorphism invariance for `RibbonGraph.IsBigonDuplicationOf`. -/
theorem IsBigonDuplicationOf.of_iso_right {H M M' : RibbonGraph.{u}}
    (hHM : H.IsBigonDuplicationOf M) (hIso : Nonempty (M.Iso M')) :
    H.IsBigonDuplicationOf M' :=
  let ⟨e⟩ := hIso
  IsSubdivisionOf.of_iso_right hHM ⟨e.dual⟩

/-- Bigon duplications preserve and reflect connectedness. -/
theorem IsBigonDuplicationOf.isConnected_iff {H M : RibbonGraph.{u}}
    (hHM : H.IsBigonDuplicationOf M) : H.IsConnected ↔ M.IsConnected := by
  rw [← H.isConnected_dual_iff, ← M.isConnected_dual_iff]
  exact IsSubdivisionOf.isConnected_iff hHM

/-- Bigon duplications preserve and reflect planarity. -/
theorem IsBigonDuplicationOf.isPlanar_iff {H M : RibbonGraph.{u}}
    (hHM : H.IsBigonDuplicationOf M) : H.IsPlanar ↔ M.IsPlanar := by
  rw [← H.isPlanar_dual_iff, ← M.isPlanar_dual_iff]
  exact IsSubdivisionOf.isPlanar_iff hHM

/-- **Bigon duplication corollary for coupled list coloring**: every bigon duplication of a
coupled `k`-choosable ribbon graph is coupled `max 5 k`-choosable. -/
theorem IsBigonDuplicationOf.isCoupledChoosable {H M : RibbonGraph.{u}}
    (hHM : H.IsBigonDuplicationOf M) {k : ℕ} (hM : M.IsCoupledChoosable k) :
    H.IsCoupledChoosable (max 5 k) := by
  rw [← H.isCoupledChoosable_dual_iff]
  exact IsSubdivisionOf.isCoupledChoosable hHM ((M.isCoupledChoosable_dual_iff k).mpr hM)

/-- Coupled choosability of a bigon duplication in terms of `M.coupledChromaticNumber`. -/
theorem IsBigonDuplicationOf.isCoupledChoosable_max {H M : RibbonGraph.{u}}
    (hHM : H.IsBigonDuplicationOf M) :
    H.IsCoupledChoosable (max 5 M.coupledChromaticNumber) :=
  hHM.isCoupledChoosable M.isCoupledChoosable_coupledChromaticNumber

end DuplicateEdge

/-! ### Part 4: Edge-Subset Restriction via First Return -/

section RestrictEdges

variable (M : RibbonGraph.{u})

/-- **Edge-subset restriction** `M.restrictEdges P`: keeps the darts whose edges satisfy `P`,
with vertex rotation given by `Equiv.Perm.firstReturn` of `M.rot` and edge reversal restricted
from `M.edgeRev`. -/
@[expose] def restrictEdges (P : M.Edge → Prop) [DecidablePred P] : RibbonGraph.{u} where
  D := {d : M.D // P (M.edgeOf d)}
  fintypeD := inferInstance
  decidableEqD := inferInstance
  rot := M.rot.firstReturn (fun d ↦ P (M.edgeOf d))
  edgeRev := M.edgeRev.subtypePerm fun d ↦ by rw [M.edgeOf_edgeRev]
  isPerfectMatching_edgeRev := by
    rw [isPerfectMatching_iff]
    exact ⟨fun d ↦ Subtype.ext (M.edgeRev_apply_apply d.1),
      fun d h ↦ M.edgeRev_ne d.1 (congrArg Subtype.val h)⟩

/-- Vertex rotation of `M.restrictEdges P` is the first-return permutation of `M.rot`. -/
@[simp, grind =]
theorem restrictEdges_rot (P : M.Edge → Prop) [DecidablePred P] :
    (M.restrictEdges P).rot = M.rot.firstReturn (fun d ↦ P (M.edgeOf d)) := (rfl)

/-- Edge reversal of `M.restrictEdges P` restricts `M.edgeRev` to surviving darts. -/
@[simp, grind =]
theorem restrictEdges_edgeRev_apply (P : M.Edge → Prop) [DecidablePred P]
    (d : (M.restrictEdges P).D) :
    ((M.restrictEdges P).edgeRev d).1 = M.edgeRev d.1 := (rfl)

/-- Canonical bijection identifying the vertices of `M.restrictEdges P` with the vertices of `M`
incident to at least one surviving dart. -/
noncomputable def restrictEdgesVertexEquiv (P : M.Edge → Prop) [DecidablePred P] :
    (M.restrictEdges P).Vertex ≃
      {v : M.Vertex // ∃ d : M.D, M.vertexOf d = v ∧ P (M.edgeOf d)} where
  toFun := Quotient.lift
    (fun d : (M.restrictEdges P).D ↦ ⟨M.vertexOf d.1, d.1, rfl, d.2⟩)
    fun _ _ hab ↦ Subtype.ext (M.vertexOf_eq_vertexOf_iff.mpr
      ((M.rot.sameCycle_firstReturn_iff (fun d ↦ P (M.edgeOf d))).mp hab))
  invFun v := (M.restrictEdges P).vertexOf ⟨v.2.choose, v.2.choose_spec.2⟩
  left_inv v := by
    induction v using Quotient.inductionOn with
    | h d =>
      apply Quotient.sound
      exact (M.rot.sameCycle_firstReturn_iff (fun d ↦ P (M.edgeOf d))).mpr
        (M.vertexOf_eq_vertexOf_iff.mp (Exists.choose_spec (⟨d.1, rfl, d.2⟩ :
          ∃ d' : M.D, M.vertexOf d' = M.vertexOf d.1 ∧ P (M.edgeOf d'))).1)
  right_inv v := Subtype.ext v.2.choose_spec.1

/-- Evaluation of `restrictEdgesVertexEquiv` on `(M.restrictEdges P).vertexOf d`. -/
@[simp, grind =]
theorem restrictEdgesVertexEquiv_vertexOf (P : M.Edge → Prop) [DecidablePred P]
    (d : (M.restrictEdges P).D) :
    M.restrictEdgesVertexEquiv P ((M.restrictEdges P).vertexOf d) =
      ⟨M.vertexOf d.1, d.1, rfl, d.2⟩ := (rfl)

/-- Evaluation of `(restrictEdgesVertexEquiv P).symm` on an incident vertex. -/
@[simp, grind =]
theorem restrictEdgesVertexEquiv_symm_mk (P : M.Edge → Prop) [DecidablePred P]
    (d : (M.restrictEdges P).D) :
    (M.restrictEdgesVertexEquiv P).symm ⟨M.vertexOf d.1, d.1, rfl, d.2⟩ =
      (M.restrictEdges P).vertexOf d :=
  (M.restrictEdgesVertexEquiv P).injective (by simp)

/-- Deleting a single edge `{d₀, M.edgeRev d₀}` via `deleteEdge` is canonically isomorphic to
restricting to edges `e ≠ M.edgeOf d₀`. -/
def restrictEdgesDeleteEdgeIso (d₀ : M.D) :
    (M.restrictEdges (· ≠ M.edgeOf d₀)).Iso (M.deleteEdge d₀) where
  dart := Equiv.subtypeEquivRight fun _ ↦ M.edgeOf_eq_edgeOf_iff.not.trans not_or
  map_rot x := Subtype.ext <| by
    let p : M.D → Prop := fun d ↦ M.edgeOf d ≠ M.edgeOf d₀
    have hp_iff : ∀ d : M.D, p d ↔ d ≠ d₀ ∧ d ≠ M.edgeRev d₀ := fun d ↦
      M.edgeOf_eq_edgeOf_iff.not.trans not_or
    let x' : {a : M.D // p a} := ⟨x.1, x.2⟩
    change ((M.rot.firstReturn p x').1) = skipStep M.rot d₀ (M.edgeRev d₀) x'.1
    rw [Equiv.Perm.coe_firstReturn_apply, skipStep_def]
    have hx : x'.1 ≠ d₀ ∧ x'.1 ≠ M.edgeRev d₀ := (hp_iff x'.1).mp x'.2
    split_ifs with h1 h2
    · have ht : M.rot.firstReturnTime p x' = 1 := by
        rw [Equiv.Perm.firstReturnTime_eq_iff]
        exact ⟨by omega, by simpa [hp_iff] using h1, fun k hk₀ hk ↦ by omega⟩
      rw [ht, pow_one]
    · have ht : M.rot.firstReturnTime p x' = 2 := by
        rw [Equiv.Perm.firstReturnTime_eq_iff]
        refine ⟨by omega, ?_, fun k hk₀ hk ↦ ?_⟩
        · simpa [pow_two, Equiv.Perm.mul_apply, hp_iff] using h2
        · obtain rfl : k = 1 := by omega
          simpa [hp_iff] using h1
      rw [ht, pow_two, Equiv.Perm.mul_apply]
    · have h3 : M.rot (M.rot (M.rot x'.1)) ≠ d₀ ∧ M.rot (M.rot (M.rot x'.1)) ≠ M.edgeRev d₀ := by
        have hs := skipStep_ne M.rot d₀ (M.edgeRev d₀) hx
        rw [skipStep_def] at hs
        split_ifs at hs
        exact hs
      have ht : M.rot.firstReturnTime p x' = 3 := by
        rw [Equiv.Perm.firstReturnTime_eq_iff]
        refine ⟨by omega, ?_, fun k hk₀ hk ↦ ?_⟩
        · simpa [pow_succ, Equiv.Perm.mul_apply, hp_iff] using h3
        · rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl
          · simpa [hp_iff] using h1
          · simpa [pow_two, Equiv.Perm.mul_apply, hp_iff] using h2
      rw [ht, show (3 : ℕ) = 1 + 1 + 1 from rfl, pow_add, pow_add, pow_one,
        Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
  map_edgeRev _ := Subtype.ext rfl

/-- Action of `restrictEdgesDeleteEdgeIso` on surviving darts. -/
@[simp, grind =]
theorem restrictEdgesDeleteEdgeIso_dart_apply (d₀ : M.D)
    (x : (M.restrictEdges (· ≠ M.edgeOf d₀)).D) :
    ((M.restrictEdgesDeleteEdgeIso d₀).dart x).1 = x.1 := (rfl)

/-- Every edge-subset restriction `M.restrictEdges P` embeds into the `1`-skeleton
`M.toSimpleGraph` via an injective `SimpleGraph.Hom` sending each surviving vertex to its
underlying vertex in `M`. -/
noncomputable def restrictEdgesToSimpleGraphCopy (P : M.Edge → Prop) [DecidablePred P] :
    (M.restrictEdges P).toSimpleGraph →g M.toSimpleGraph where
  toFun v := (M.restrictEdgesVertexEquiv P v).1
  map_rel' {u v} huv := by
    rw [toSimpleGraph_adj] at huv ⊢
    rcases huv with ⟨hne, d, rfl, rfl⟩
    refine ⟨fun heq ↦ hne ((M.restrictEdgesVertexEquiv P).injective (Subtype.ext heq)),
      d.1, rfl, rfl⟩

/-- `restrictEdgesToSimpleGraphCopy` is injective. -/
theorem restrictEdgesToSimpleGraphCopy_injective (P : M.Edge → Prop) [DecidablePred P] :
    Function.Injective (M.restrictEdgesToSimpleGraphCopy P) :=
  Subtype.val_injective.comp (M.restrictEdgesVertexEquiv P).injective

/-- Action of `restrictEdgesToSimpleGraphCopy` on vertices. -/
@[simp, grind =]
theorem restrictEdgesToSimpleGraphCopy_apply (P : M.Edge → Prop) [DecidablePred P]
    (v : (M.restrictEdges P).Vertex) :
    M.restrictEdgesToSimpleGraphCopy P v = (M.restrictEdgesVertexEquiv P v).1 := (rfl)

/-- Action of `restrictEdgesToSimpleGraphCopy` on `(M.restrictEdges P).vertexOf d`. -/
@[grind =]
theorem restrictEdgesToSimpleGraphCopy_vertexOf (P : M.Edge → Prop) [DecidablePred P]
    (d : (M.restrictEdges P).D) :
    M.restrictEdgesToSimpleGraphCopy P ((M.restrictEdges P).vertexOf d) = M.vertexOf d.1 :=
  (rfl)

end RestrictEdges

/-! ### Part 5: Concrete Non-Vacuity Witnesses on `planarBouquet` -/

section Witnesses

/-- Subdividing edge `0` of `planarBouquet` preserves planarity. -/
theorem isPlanar_subdivideEdge_planarBouquet :
    (planarBouquet.subdivideEdge (0 : Fin 4)).IsPlanar :=
  (planarBouquet.isPlanar_subdivideEdge_iff (0 : Fin 4)).mpr isPlanar_planarBouquet

/-- Subdividing edge `0` of `planarBouquet` yields a `3`-edge ribbon graph. -/
theorem edgeCount_subdivideEdge_planarBouquet :
    (planarBouquet.subdivideEdge (0 : Fin 4)).edgeCount = 3 :=
  (planarBouquet.edgeCount_subdivideEdge (0 : Fin 4)).trans
    (congrArg (· + 1) edgeCount_planarBouquet)

/-- Subdividing edge `0` of `planarBouquet` yields a coupled `5`-choosable ribbon graph. -/
theorem isCoupledChoosable_subdivideEdge_planarBouquet :
    (planarBouquet.subdivideEdge (0 : Fin 4)).IsCoupledChoosable 5 := by
  simpa using planarBouquet.isCoupledChoosable_subdivideEdge
    isCoupledChoosable_planarBouquet_three (0 : Fin 4)

/-- Duplicating edge `0` of `planarBouquet` preserves planarity. -/
theorem isPlanar_duplicateEdge_planarBouquet :
    (planarBouquet.duplicateEdge (0 : Fin 4)).IsPlanar :=
  (planarBouquet.isPlanar_duplicateEdge_iff (0 : Fin 4)).mpr isPlanar_planarBouquet

/-- Duplicating edge `0` of `planarBouquet` yields a `3`-edge ribbon graph. -/
theorem edgeCount_duplicateEdge_planarBouquet :
    (planarBouquet.duplicateEdge (0 : Fin 4)).edgeCount = 3 :=
  (planarBouquet.edgeCount_duplicateEdge (0 : Fin 4)).trans
    (congrArg (· + 1) edgeCount_planarBouquet)

/-- Duplicating edge `0` of `planarBouquet` yields a coupled `5`-choosable ribbon graph. -/
theorem isCoupledChoosable_duplicateEdge_planarBouquet :
    (planarBouquet.duplicateEdge (0 : Fin 4)).IsCoupledChoosable 5 := by
  simpa using planarBouquet.isCoupledChoosable_duplicateEdge
    isCoupledChoosable_planarBouquet_three (0 : Fin 4)

end Witnesses

end PaperLib.RibbonGraph
