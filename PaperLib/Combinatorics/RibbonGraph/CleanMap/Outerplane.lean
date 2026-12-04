module

public import PaperLib.Combinatorics.RibbonGraph.CleanMap.CoupledColoring
public import PaperLib.Combinatorics.RibbonGraph.EdgeDeletion
public import PaperLib.Combinatorics.SimpleGraph.Outerplanar.Basic
public import PaperLib.Combinatorics.GraphMinor.InfiniteQuasiTransitive.JordanCurve

/-!
# Outerplane Ribbon Graphs, Chartrand–Harary Stellation, and Inner Face Structure

This module develops the theory of **outerplane** finite ribbon graphs (`PaperLib.RibbonGraph`):
planar ribbon graphs possessing a distinguished outer face incident to every vertex.

1. **Definitions and invariants** (`IsOuterplaneAt`, `IsOuterplane`, `Iso.isOuterplaneAt_iff`,
   `Iso.isOuterplane_iff`, `IsOuterplaneAt.vertexCount_le_faceDegree`).
2. **Chartrand–Harary stellation** (`IsOuterplane.isOuterplanar_toSimpleGraph`): every outerplane
   ribbon graph has outerplanar `M.toSimpleGraph`, via `SimpleGraph.CombMap` stellation of `f₀`
   and `SimpleGraph.isOuterplanar_iff_isWagnerPlanar_join_bot`.
3. **Structure theorems**: `IsOuterplane.not_selfLoop_of_two_le_faceDegree`, edge-peeling
   (`isOuterplaneAt_deleteEdge_of_faceOf_ne`, `faceOf_eq_of_rot_eq`,
   `isOuterplaneAt_deleteEdge_of_rot_eq`), and `exists_inner_bigon_or_monogon_of_not_isSimple`.
4. **Witnesses**: `planarBouquet` (outerplane, non-simple, monogon) and `planarTetrahedron`
   (simple, planar, non-outerplanar `K₄`, not outerplane).
-/

public section

namespace PaperLib.RibbonGraph
open TauCeti

universe u

private theorem perm_apply_inv {α : Type*} (σ : Equiv.Perm α) (x : α) : σ (σ⁻¹ x) = x :=
  σ.apply_symm_apply x

private theorem perm_inv_apply {α : Type*} (σ : Equiv.Perm α) (x : α) : σ⁻¹ (σ x) = x :=
  σ.symm_apply_apply x

private theorem rot_inv_edgeRev (M : RibbonGraph.{u}) (d : M.D) :
    M.rot⁻¹ (M.edgeRev d) = M.facePerm d := by
  rw [M.facePerm_eq_rot_inv_mul_edgeRev, Equiv.Perm.mul_apply]

private theorem rot_facePerm (M : RibbonGraph.{u}) (d : M.D) :
    M.rot (M.facePerm d) = M.edgeRev d := by
  rw [← rot_inv_edgeRev, perm_apply_inv]

private theorem facePerm_edgeRev (M : RibbonGraph.{u}) (d : M.D) :
    M.facePerm (M.edgeRev d) = M.rot⁻¹ d := by
  rw [← rot_inv_edgeRev, M.edgeRev_apply_apply]

private theorem exists_univ_pair_of_card_two {α : Type*} [Fintype α] [DecidableEq α]
    (hcard : Fintype.card α = 2) (a : α) :
    ∃ b, b ≠ a ∧ ({a, b} : Finset α) = Finset.univ := by
  obtain ⟨b, hb⟩ := Fintype.exists_ne_of_one_lt_card (by omega) a
  exact ⟨b, hb, Finset.eq_univ_of_card _ (by rw [Finset.card_pair hb.symm, hcard])⟩

/-! ### Part 1: Outerplane Ribbon Graphs and Basic Invariants -/

section OuterplaneBasic

variable (M : RibbonGraph.{u})

/-- A ribbon graph `M` is **outerplane with outer face `f₀`** (`IsOuterplaneAt M f₀`) if `M` is
planar and every vertex of `M` is incident to `f₀`. -/
def IsOuterplaneAt (f₀ : M.Face) : Prop :=
  M.IsPlanar ∧ ∀ v : M.Vertex, M.IncidentVertexFace v f₀

/-- Definitional expansion of `RibbonGraph.IsOuterplaneAt`. -/
theorem isOuterplaneAt_def (f₀ : M.Face) :
    M.IsOuterplaneAt f₀ = (M.IsPlanar ∧ ∀ v : M.Vertex, M.IncidentVertexFace v f₀) := (rfl)

/-- Logical characterization of `RibbonGraph.IsOuterplaneAt`. -/
@[simp, grind =]
theorem isOuterplaneAt_iff (f₀ : M.Face) :
    M.IsOuterplaneAt f₀ ↔ M.IsPlanar ∧ ∀ v : M.Vertex, M.IncidentVertexFace v f₀ := Iff.rfl

/-- A ribbon graph `M` is **outerplane** (`IsOuterplane`) if it is planar and admits a face `f₀`
incident to every vertex of `M`. -/
def IsOuterplane : Prop :=
  M.IsPlanar ∧ ∃ f₀ : M.Face, ∀ v : M.Vertex, M.IncidentVertexFace v f₀

/-- Definitional expansion of `RibbonGraph.IsOuterplane`. -/
theorem isOuterplane_def :
    M.IsOuterplane = (M.IsPlanar ∧ ∃ f₀ : M.Face, ∀ v : M.Vertex, M.IncidentVertexFace v f₀) :=
  (rfl)

/-- Logical characterization of `RibbonGraph.IsOuterplane`. -/
@[simp, grind =]
theorem isOuterplane_iff :
    M.IsOuterplane ↔ M.IsPlanar ∧ ∃ f₀ : M.Face, ∀ v : M.Vertex, M.IncidentVertexFace v f₀ :=
  Iff.rfl

/-- `M` is outerplane if and only if it is outerplane at some face `f₀`. -/
theorem isOuterplane_iff_exists_isOuterplaneAt :
    M.IsOuterplane ↔ ∃ f₀ : M.Face, M.IsOuterplaneAt f₀ :=
  ⟨fun ⟨hpl, f₀, hinc⟩ ↦ ⟨f₀, hpl, hinc⟩, fun ⟨f₀, hpl, hinc⟩ ↦ ⟨hpl, f₀, hinc⟩⟩

/-- Every ribbon graph outerplane at `f₀` is outerplane. -/
theorem IsOuterplaneAt.isOuterplane {M : RibbonGraph.{u}} {f₀ : M.Face}
    (hM : M.IsOuterplaneAt f₀) : M.IsOuterplane :=
  ⟨hM.1, f₀, hM.2⟩

/-- In an outerplane ribbon graph with outer face `f₀`, `M.vertexCount ≤ M.faceDegree f₀`. -/
theorem IsOuterplaneAt.vertexCount_le_faceDegree {M : RibbonGraph.{u}} {f₀ : M.Face}
    (hM : M.IsOuterplaneAt f₀) : M.vertexCount ≤ M.faceDegree f₀ := by
  let g : {d : M.D // M.faceOf d = f₀} → M.Vertex := fun d ↦ M.vertexOf d.1
  have hsurj : Function.Surjective g := fun v ↦ by
    obtain ⟨d, hdv, hdf⟩ := M.incidentVertexFace_iff.mp (hM.2 v); exact ⟨⟨d, hdf⟩, hdv⟩
  have hle := Fintype.card_le_of_surjective g hsurj
  rwa [Fintype.card_subtype, ← M.faceDegree_def, ← M.vertexCount_def] at hle

end OuterplaneBasic

/-- Ribbon-graph isomorphisms preserve and reflect outerplanarity at corresponding outer faces. -/
theorem Iso.isOuterplaneAt_iff {M N : RibbonGraph.{u}} (e : M.Iso N) (f₀ : M.Face) :
    M.IsOuterplaneAt f₀ ↔ N.IsOuterplaneAt (e.faceEquiv f₀) := by
  have hmp : ∀ {A B : RibbonGraph.{u}} (φ : A.Iso B) (f : A.Face),
      A.IsOuterplaneAt f → B.IsOuterplaneAt (φ.faceEquiv f) := fun φ f ⟨hpl, hinc⟩ ↦
    ⟨φ.isPlanar_iff.mp hpl, fun v ↦
      let ⟨u, hu⟩ := φ.vertexEquiv.surjective v; hu ▸ φ.incidentVertexFace_iff.mp (hinc u)⟩
  refine ⟨hmp e f₀, fun h ↦ ?_⟩
  obtain ⟨d, rfl⟩ := M.faceOf_surjective f₀
  have hs : e.symm.faceEquiv (e.faceEquiv (M.faceOf d)) = M.faceOf d := by
    rw [e.faceEquiv_faceOf, e.symm.faceEquiv_faceOf, e.symm_dart_apply, e.dart.symm_apply_apply]
  exact hs ▸ hmp e.symm (e.faceEquiv (M.faceOf d)) h

/-- Ribbon-graph isomorphisms preserve and reflect `RibbonGraph.IsOuterplane`. -/
theorem Iso.isOuterplane_iff {M N : RibbonGraph.{u}} (e : M.Iso N) :
    M.IsOuterplane ↔ N.IsOuterplane := by
  rw [M.isOuterplane_iff_exists_isOuterplaneAt, N.isOuterplane_iff_exists_isOuterplaneAt]
  exact ⟨fun ⟨f₀, hf₀⟩ ↦ ⟨e.faceEquiv f₀, (e.isOuterplaneAt_iff f₀).mp hf₀⟩,
    fun ⟨f₀, hf₀⟩ ↦ ⟨e.faceEquiv.symm f₀,
      (e.isOuterplaneAt_iff (e.faceEquiv.symm f₀)).mpr (by simpa using hf₀)⟩⟩

/-! ### Part 2: Chartrand–Harary Stellation Bridge (`isOuterplanar_toSimpleGraph`) -/

section Stellation

private abbrev OuterDart (M : RibbonGraph.{u}) (f₀ : M.Face) : Type u :=
  {d : M.D // M.faceOf d = f₀}

private abbrev StellateDart (M : RibbonGraph.{u}) (f₀ : M.Face) : Type u :=
  M.D ⊕ OuterDart M f₀ ⊕ OuterDart M f₀

private theorem faceOf_facePerm_inv (M : RibbonGraph.{u}) (d : M.D) :
    M.faceOf (M.facePerm⁻¹ d) = M.faceOf d := by
  have h := M.faceOf_facePerm (M.facePerm⁻¹ d); rw [perm_apply_inv] at h; exact h.symm

private theorem vertexOf_rot_inv (M : RibbonGraph.{u}) (d : M.D) :
    M.vertexOf (M.rot⁻¹ d) = M.vertexOf d := by
  have h := M.vertexOf_rot (M.rot⁻¹ d); rw [perm_apply_inv] at h; exact h.symm

private def stellateAlphaFun (M : RibbonGraph.{u}) (f₀ : M.Face) :
    StellateDart M f₀ → StellateDart M f₀
  | .inl d => .inl (M.edgeRev d)
  | .inr (.inl x) => .inr (.inr x)
  | .inr (.inr x) => .inr (.inl x)

private theorem stellateAlphaFun_invol (M : RibbonGraph.{u}) (f₀ : M.Face)
    (z : StellateDart M f₀) : stellateAlphaFun M f₀ (stellateAlphaFun M f₀ z) = z := by
  rcases z with d | x | x <;> first | exact congrArg Sum.inl (M.edgeRev_apply_apply d) | rfl

private def stellateAlpha (M : RibbonGraph.{u}) (f₀ : M.Face) :
    Equiv.Perm (StellateDart M f₀) :=
  ⟨stellateAlphaFun M f₀, stellateAlphaFun M f₀,
    stellateAlphaFun_invol M f₀, stellateAlphaFun_invol M f₀⟩

private def stellateSigma (M : RibbonGraph.{u}) (f₀ : M.Face) :
    Equiv.Perm (StellateDart M f₀) where
  toFun
    | .inl d =>
      if h : M.faceOf (M.rot⁻¹ d) = f₀ then .inr (.inl ⟨M.rot⁻¹ d, h⟩) else .inl (M.rot⁻¹ d)
    | .inr (.inl x) => .inl x.1
    | .inr (.inr x) => .inr (.inr ⟨M.facePerm⁻¹ x.1, (faceOf_facePerm_inv M x.1).trans x.2⟩)
  invFun
    | .inl d => if h : M.faceOf d = f₀ then .inr (.inl ⟨d, h⟩) else .inl (M.rot d)
    | .inr (.inl x) => .inl (M.rot x.1)
    | .inr (.inr x) => .inr (.inr ⟨M.facePerm x.1, (M.faceOf_facePerm x.1).trans x.2⟩)
  left_inv := by
    rintro (d | x | x)
    · dsimp only; split_ifs with h
      · exact congrArg Sum.inl (perm_apply_inv M.rot d)
      · dsimp only; rw [dite_eq_right h]; exact congrArg Sum.inl (perm_apply_inv M.rot d)
    · exact dite_eq_left x.2
    · exact congrArg (fun z ↦ Sum.inr (Sum.inr z)) (Subtype.ext (perm_apply_inv M.facePerm x.1))
  right_inv := by
    rintro (d | x | x)
    · dsimp only; split_ifs with h
      · rfl
      · dsimp only; rw [dite_eq_right (by rw [perm_inv_apply]; exact h)]
        exact congrArg Sum.inl (perm_inv_apply M.rot d)
    · dsimp only; rw [dite_eq_left (by rw [perm_inv_apply]; exact x.2)]
      exact congrArg (fun z ↦ Sum.inr (Sum.inl z)) (Subtype.ext (perm_inv_apply M.rot x.1))
    · exact congrArg (fun z ↦ Sum.inr (Sum.inr z)) (Subtype.ext (perm_inv_apply M.facePerm x.1))

private theorem stellateSigma_inl_of_eq (M : RibbonGraph.{u}) (f₀ : M.Face) (d : M.D)
    (h : M.faceOf (M.rot⁻¹ d) = f₀) :
    stellateSigma M f₀ (.inl d) = .inr (.inl ⟨M.rot⁻¹ d, h⟩) := dite_eq_left h

private theorem stellateSigma_inl_of_ne (M : RibbonGraph.{u}) (f₀ : M.Face) (d : M.D)
    (h : M.faceOf (M.rot⁻¹ d) ≠ f₀) :
    stellateSigma M f₀ (.inl d) = .inl (M.rot⁻¹ d) := dite_eq_right h

private theorem stellateSigma_pow_inl_rot_inv (M : RibbonGraph.{u}) (f₀ : M.Face) :
    ∀ (k : ℕ) (d : M.D), ∃ n : ℕ, (stellateSigma M f₀ ^ n) (.inl d) = .inl ((M.rot⁻¹ ^ k) d)
  | 0, _ => ⟨0, rfl⟩
  | k + 1, d => by
    obtain ⟨n, hn⟩ := stellateSigma_pow_inl_rot_inv M f₀ k d
    by_cases h : M.faceOf (M.rot⁻¹ ((M.rot⁻¹ ^ k) d)) = f₀
    · exact ⟨2 + n, by rw [pow_add, Equiv.Perm.mul_apply, hn, pow_two, Equiv.Perm.mul_apply,
        stellateSigma_inl_of_eq M f₀ _ h, pow_succ', Equiv.Perm.mul_apply]; rfl⟩
    · exact ⟨1 + n, by rw [pow_add, Equiv.Perm.mul_apply, hn, pow_one,
        stellateSigma_inl_of_ne M f₀ _ h, pow_succ', Equiv.Perm.mul_apply]⟩

private theorem stellateSigma_reach_inl (M : RibbonGraph.{u}) (f₀ : M.Face) (a₁ a₂ : M.D)
    (h : M.vertexOf a₁ = M.vertexOf a₂) :
    ∃ n : ℕ, (stellateSigma M f₀ ^ n) (.inl a₁) = .inl a₂ := by
  obtain ⟨k, hk⟩ := (M.vertexOf_eq_vertexOf_iff.mp h).inv.exists_nat_pow_eq
  obtain ⟨n, hn⟩ := stellateSigma_pow_inl_rot_inv M f₀ k a₁
  exact ⟨n, hn.trans (congrArg Sum.inl hk)⟩

private theorem stellateSigma_inl_to_inr_inl (M : RibbonGraph.{u}) (f₀ : M.Face)
    (x : OuterDart M f₀) : stellateSigma M f₀ (.inl (M.rot x.1)) = .inr (.inl x) := by
  have h : M.faceOf (M.rot⁻¹ (M.rot x.1)) = f₀ := by rw [perm_inv_apply]; exact x.2
  rw [stellateSigma_inl_of_eq M f₀ _ h]
  exact congrArg (fun z ↦ Sum.inr (Sum.inl z)) (Subtype.ext (perm_inv_apply M.rot x.1))

private theorem stellateSigma_pow_inr_inr (M : RibbonGraph.{u}) (f₀ : M.Face) :
    ∀ (n : ℕ) (x : OuterDart M f₀),
      ∃ hx, (stellateSigma M f₀ ^ n) (.inr (.inr x)) = .inr (.inr ⟨(M.facePerm⁻¹ ^ n) x.1, hx⟩)
  | 0, x => ⟨x.2, rfl⟩
  | n + 1, x => by
    obtain ⟨hx, ih⟩ := stellateSigma_pow_inr_inr M f₀ n x
    refine ⟨by rw [pow_succ', Equiv.Perm.mul_apply, faceOf_facePerm_inv]; exact hx, ?_⟩
    rw [pow_succ', Equiv.Perm.mul_apply, ih]
    exact congrArg (fun z ↦ Sum.inr (Sum.inr z))
      (Subtype.ext (by dsimp only; rw [pow_succ', Equiv.Perm.mul_apply]))

private def stellateCombMap (M : RibbonGraph.{u}) (f₀ : M.Face) :
    SimpleGraph.CombMap (M.Vertex ⊕ Unit) (StellateDart M f₀) where
  α := stellateAlpha M f₀
  α_invol := stellateAlphaFun_invol M f₀
  α_ne := by rintro (d | x | x) h <;> [exact M.edgeRev_ne d (Sum.inl.inj h); cases h; cases h]
  σ := stellateSigma M f₀
  src
    | .inl d => .inl (M.vertexOf d)
    | .inr (.inl x) => .inl (M.vertexOf x.1)
    | .inr (.inr _) => .inr ()
  src_σ
    | .inl d => by
      by_cases h : M.faceOf (M.rot⁻¹ d) = f₀ <;>
        [rw [stellateSigma_inl_of_eq M f₀ d h]; rw [stellateSigma_inl_of_ne M f₀ d h]] <;>
        exact congrArg Sum.inl (vertexOf_rot_inv M d)
    | .inr (.inl _) | .inr (.inr _) => rfl
  σ_trans d₁ d₂ hsrc := by
    rcases d₁ with a₁ | x₁ | x₁ <;> rcases d₂ with a₂ | x₂ | x₂ <;> try cases hsrc
    · exact stellateSigma_reach_inl M f₀ a₁ a₂ (Sum.inl.inj hsrc)
    · obtain ⟨n, hn⟩ := stellateSigma_reach_inl M f₀ a₁ (M.rot x₂.1)
        ((Sum.inl.inj hsrc).trans (M.vertexOf_rot x₂.1).symm)
      exact ⟨1 + n, by rw [pow_add, pow_one, Equiv.Perm.mul_apply, hn,
        stellateSigma_inl_to_inr_inl]⟩
    · obtain ⟨n, hn⟩ := stellateSigma_reach_inl M f₀ x₁.1 a₂ (Sum.inl.inj hsrc)
      exact ⟨n + 1, by rw [pow_add, pow_one, Equiv.Perm.mul_apply]; exact hn⟩
    · obtain ⟨n, hn⟩ := stellateSigma_reach_inl M f₀ x₁.1 (M.rot x₂.1)
        ((Sum.inl.inj hsrc).trans (M.vertexOf_rot x₂.1).symm)
      exact ⟨1 + (n + 1), by rw [pow_add, pow_add, pow_one, Equiv.Perm.mul_apply,
        Equiv.Perm.mul_apply]; exact (congrArg _ hn).trans (stellateSigma_inl_to_inr_inl M f₀ x₂)⟩
    · obtain ⟨n, hn⟩ := (M.faceOf_eq_faceOf_iff.mp (x₁.2.trans x₂.2.symm)).inv.exists_nat_pow_eq
      obtain ⟨_, hpow⟩ := stellateSigma_pow_inr_inr M f₀ n x₁
      exact ⟨n, hpow.trans (congrArg (fun z ↦ Sum.inr (Sum.inr z)) (Subtype.ext hn))⟩

private abbrev StellateOrbits (M : RibbonGraph.{u}) (f₀ : M.Face) : Type u :=
  {d : M.D // M.faceOf d ≠ f₀} ⊕ (OuterDart M f₀ × Fin 3)

private def stellateOrbitsEquiv (M : RibbonGraph.{u}) (f₀ : M.Face) :
    StellateOrbits M f₀ ≃ StellateDart M f₀ where
  toFun
    | .inl d => .inl d.1
    | .inr (x, ⟨0, _⟩) => .inl x.1
    | .inr (x, ⟨1, _⟩) => .inr (.inl ⟨M.facePerm x.1, (M.faceOf_facePerm x.1).trans x.2⟩)
    | .inr (x, ⟨2, _⟩) => .inr (.inr x)
  invFun
    | .inl d => if h : M.faceOf d = f₀ then .inr (⟨d, h⟩, 0) else .inl ⟨d, h⟩
    | .inr (.inl y) => .inr (⟨M.facePerm⁻¹ y.1, (faceOf_facePerm_inv M y.1).trans y.2⟩, 1)
    | .inr (.inr x) => .inr (x, 2)
  left_inv
    | .inl d => dite_eq_right d.2
    | .inr (x, i) => by
      fin_cases i
      · exact dite_eq_left x.2
      · exact congrArg (fun z ↦ Sum.inr (z, 1)) (Subtype.ext (perm_inv_apply M.facePerm x.1))
      · rfl
  right_inv
    | .inl d => by dsimp only; split_ifs <;> rfl
    | .inr (.inl y) =>
      congrArg (fun z ↦ Sum.inr (Sum.inl z)) (Subtype.ext (perm_apply_inv M.facePerm y.1))
    | .inr (.inr _) => rfl

private def stellateFacePerm (M : RibbonGraph.{u}) (f₀ : M.Face) :
    Equiv.Perm (StellateOrbits M f₀) where
  toFun
    | .inl d => .inl ⟨M.facePerm d.1, by rw [M.faceOf_facePerm]; exact d.2⟩
    | .inr (x, i) => .inr (x, finRotate 3 i)
  invFun
    | .inl d => .inl ⟨M.facePerm⁻¹ d.1, by rw [faceOf_facePerm_inv]; exact d.2⟩
    | .inr (x, i) => .inr (x, (finRotate 3)⁻¹ i)
  left_inv
    | .inl d => congrArg Sum.inl (Subtype.ext (perm_inv_apply M.facePerm d.1))
    | .inr (x, i) => congrArg (fun j ↦ Sum.inr (x, j)) (perm_inv_apply (finRotate 3) i)
  right_inv
    | .inl d => congrArg Sum.inl (Subtype.ext (perm_apply_inv M.facePerm d.1))
    | .inr (x, i) => congrArg (fun j ↦ Sum.inr (x, j)) (perm_apply_inv (finRotate 3) i)

private def stellateOrbitClass (M : RibbonGraph.{u}) (f₀ : M.Face) :
    StellateOrbits M f₀ → {f : M.Face // f ≠ f₀} ⊕ OuterDart M f₀
  | .inl d => .inl ⟨M.faceOf d.1, d.2⟩
  | .inr (x, _) => .inr x

private theorem stellateFacePerm_pow_inl (M : RibbonGraph.{u}) (f₀ : M.Face) (n : ℕ)
    (d : {d : M.D // M.faceOf d ≠ f₀}) :
    ∃ hn, (stellateFacePerm M f₀ ^ n) (.inl d) = .inl ⟨(M.facePerm ^ n) d.1, hn⟩ := by
  induction n with
  | zero => exact ⟨d.2, rfl⟩
  | succ m ih =>
    obtain ⟨hm, him⟩ := ih
    refine ⟨by rw [pow_succ', Equiv.Perm.mul_apply, M.faceOf_facePerm]; exact hm, ?_⟩
    rw [pow_succ', Equiv.Perm.mul_apply, him]
    exact congrArg Sum.inl (Subtype.ext (by dsimp only; rw [pow_succ', Equiv.Perm.mul_apply]))

private theorem stellateFacePerm_pow_inr (M : RibbonGraph.{u}) (f₀ : M.Face) (n : ℕ)
    (x : OuterDart M f₀) (i : Fin 3) :
    (stellateFacePerm M f₀ ^ n) (.inr (x, i)) = .inr (x, (finRotate 3 ^ n) i) := by
  induction n with
  | zero => rfl
  | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ', Equiv.Perm.mul_apply]; rfl

private theorem stellateCombMap_cmPermOrb_phi (M : RibbonGraph.{u}) (f₀ : M.Face) :
    SimpleGraph.cmPermOrb (stellateCombMap M f₀).φ =
      (M.faceCount - 1) + Fintype.card (OuterDart M f₀) := by
  classical
  let e := stellateOrbitsEquiv M f₀; let p := stellateFacePerm M f₀
  have hconj (z : StellateOrbits M f₀) : e (p z) = (stellateCombMap M f₀).φ (e z) := by
    rw [SimpleGraph.CombMap.φ_apply]
    change e (p z) = stellateSigma M f₀ (stellateAlpha M f₀ (e z))
    rcases z with d | ⟨x, i⟩
    · have hne : M.faceOf (M.rot⁻¹ (M.edgeRev d.1)) ≠ f₀ := by
        rw [rot_inv_edgeRev, M.faceOf_facePerm]; exact d.2
      change Sum.inl (M.facePerm d.1) = stellateSigma M f₀ (.inl (M.edgeRev d.1))
      rw [stellateSigma_inl_of_ne M f₀ (M.edgeRev d.1) hne, rot_inv_edgeRev]
    · fin_cases i
      · have heq : M.faceOf (M.rot⁻¹ (M.edgeRev x.1)) = f₀ := by
          rw [rot_inv_edgeRev, M.faceOf_facePerm]; exact x.2
        change Sum.inr (Sum.inl ⟨M.facePerm x.1, _⟩) = stellateSigma M f₀ (.inl (M.edgeRev x.1))
        rw [stellateSigma_inl_of_eq M f₀ (M.edgeRev x.1) heq]
        exact congrArg (fun z ↦ Sum.inr (Sum.inl z)) (Subtype.ext (rot_inv_edgeRev M x.1).symm)
      · exact congrArg (fun z ↦ Sum.inr (Sum.inr z))
          (Subtype.ext (perm_inv_apply M.facePerm x.1).symm)
      · rfl
  let Q := Quotient (Equiv.Perm.SameCycle.setoid p)
  let _ : Fintype Q := Fintype.ofFinite _
  rw [← SimpleGraph.cmPermOrb_congr e p (stellateCombMap M f₀).φ hconj,
    SimpleGraph.permOrbitCount_eq_card p]
  let φ : Q → {f : M.Face // f ≠ f₀} ⊕ OuterDart M f₀ :=
    Quotient.lift (stellateOrbitClass M f₀) fun _ _ hab ↦
      hab.apply_eq_of_apply_eq fun z ↦ match z with
        | .inl d => congrArg Sum.inl (Subtype.ext (M.faceOf_facePerm d.1))
        | .inr _ => rfl
  have hbij : Function.Bijective φ := by
    refine ⟨fun q₁ q₂ hEq ↦ ?_, ?_⟩
    · rcases Quotient.exists_rep q₁ with ⟨a, rfl⟩; rcases Quotient.exists_rep q₂ with ⟨b, rfl⟩
      apply Quotient.sound
      rcases a with d₁ | ⟨x₁, i₁⟩ <;> rcases b with d₂ | ⟨x₂, i₂⟩
      · obtain ⟨n, hn⟩ := (M.faceOf_eq_faceOf_iff.mp
          (congrArg Subtype.val (Sum.inl.inj hEq))).exists_nat_pow_eq
        obtain ⟨_, hpow⟩ := stellateFacePerm_pow_inl M f₀ n d₁
        exact ⟨n, hpow.trans (congrArg Sum.inl (Subtype.ext hn))⟩
      · cases hEq
      · cases hEq
      · obtain rfl : x₁ = x₂ := Sum.inr.inj hEq
        obtain ⟨n, _, hn⟩ := (by decide : ∀ a b : Fin 3,
          ∃ n ∈ ({0, 1, 2} : Finset ℕ), (finRotate 3 ^ n) a = b) i₁ i₂
        exact ⟨n, (stellateFacePerm_pow_inr M f₀ n x₁ i₁).trans
          (congrArg (fun j ↦ Sum.inr (x₁, j)) hn)⟩
    · rintro (⟨f, hf⟩ | x)
      · obtain ⟨d, rfl⟩ := M.faceOf_surjective f; exact ⟨Quotient.mk _ (.inl ⟨d, hf⟩), rfl⟩
      · exact ⟨Quotient.mk _ (.inr (x, 0)), rfl⟩
  rw [Fintype.card_congr (Equiv.ofBijective φ hbij), Fintype.card_sum]
  have hcompl := Fintype.card_subtype_compl (fun f : M.Face ↦ f = f₀)
  simp only [Fintype.card_subtype_eq, ← M.faceCount_def] at hcompl
  change Fintype.card {f : M.Face // ¬ f = f₀} + Fintype.card (OuterDart M f₀) = _
  omega

/-- **Chartrand–Harary stellation bridge**: the underlying simple graph `M.toSimpleGraph` of every
outerplane ribbon graph `M` is outerplanar (`SimpleGraph.IsOuterplanar`). -/
theorem IsOuterplane.isOuterplanar_toSimpleGraph {M : RibbonGraph.{u}} (hM : M.IsOuterplane) :
    M.toSimpleGraph.IsOuterplanar := by
  obtain ⟨hpl, f₀, hinc⟩ := hM
  let C := stellateCombMap M f₀
  obtain ⟨d₀, hd₀⟩ := M.faceOf_surjective f₀
  have hiso : C.numIsolated = 0 := C.numIsolated_eq_zero_of_forall fun x ↦ match x with
    | .inl v => let ⟨d, hd⟩ := M.vertexOf_surjective v; ⟨.inl d, hd ▸ rfl⟩
    | .inr () => ⟨.inr (.inr ⟨d₀, hd₀⟩), rfl⟩
  have hG : C.toSimpleGraph = M.toSimpleGraph.join (⊥ : SimpleGraph Unit) := by
    ext x y; rw [SimpleGraph.CombMap.toSimpleGraph_adj]
    rcases x with u | ⟨⟩ <;> rcases y with v | ⟨⟩
    · rw [SimpleGraph.join_adj_inl, M.toSimpleGraph_adj]
      refine ⟨fun ⟨hne, z, hz1, hz2⟩ ↦ ?_, fun ⟨hne, d, h1, h2⟩ ↦
        ⟨fun h ↦ hne (Sum.inl.inj h), .inl d, congrArg Sum.inl h1, congrArg Sum.inl h2⟩⟩
      rcases z with d | _ | _ <;> [exact ⟨fun h ↦ hne (congrArg Sum.inl h), d,
        Sum.inl.inj hz1, Sum.inl.inj hz2⟩; cases hz2; cases hz1]
    · obtain ⟨d, hdv, hdf⟩ := M.incidentVertexFace_iff.mp (hinc u)
      exact iff_of_true ⟨by simp, .inr (.inl ⟨d, hdf⟩), congrArg Sum.inl hdv, rfl⟩
        (SimpleGraph.join_adj_inl_inr u ())
    · obtain ⟨d, hdv, hdf⟩ := M.incidentVertexFace_iff.mp (hinc v)
      exact iff_of_true ⟨by simp, .inr (.inr ⟨d, hdf⟩), rfl, congrArg Sum.inl hdv⟩
        (SimpleGraph.join_adj_inl_inr v ()).symm
    · simp
  have hconn_C : C.toSimpleGraph.Connected := by
    rw [hG]; have : Nonempty (M.Vertex ⊕ Unit) := ⟨.inr ()⟩
    have hreach : ∀ x, (M.toSimpleGraph.join (⊥ : SimpleGraph Unit)).Reachable x (.inr ())
      | .inl v => (SimpleGraph.join_adj_inl_inr v ()).reachable | .inr () => .refl _
    exact ⟨fun x y ↦ (hreach x).trans (hreach y).symm⟩
  have hedg : C.numEdges = M.edgeCount + Fintype.card (OuterDart M f₀) := by
    have := C.two_mul_numEdges; have := M.two_mul_edgeCount
    have hcard : Fintype.card (StellateDart M f₀) =
        Fintype.card M.D + Fintype.card (OuterDart M f₀) + Fintype.card (OuterDart M f₀) := by
      simp [StellateDart, add_assoc]
    omega
  have hfaces : C.numFaces = (M.faceCount - 1) + Fintype.card (OuterDart M f₀) := by
    change SimpleGraph.cmPermOrb C.φ + C.numIsolated = _
    rw [hiso, add_zero]; exact stellateCombMap_cmPermOrb_phi M f₀
  have hF_pos : 1 ≤ M.faceCount := by rw [M.faceCount_def]; exact Fintype.card_pos_iff.mpr ⟨f₀⟩
  have hχ_M : M.eulerChar = 2 := (M.isPlanar_iff_eulerChar_eq_two.mp hpl).2
  have hχ_C : C.eulerChar = 2 := by
    rw [SimpleGraph.CombMap.eulerChar_def, Fintype.card_sum, Fintype.card_unit,
      ← M.vertexCount_def, hedg, hfaces]
    rw [M.eulerChar_def] at hχ_M; omega
  have hP_C : C.IsPlanar := by
    rw [SimpleGraph.CombMap.isPlanar_iff, C.numComps_eq_one_of_connected hconn_C, hχ_C]; rfl
  exact (SimpleGraph.isOuterplanar_iff_isWagnerPlanar_join_bot M.toSimpleGraph).mpr
    (hG ▸ SimpleGraph.CombMap.isWagnerPlanar_of_isPlanar C hP_C)

end Stellation

/-! ### Part 3: Self-Loop Exclusion, Edge Peeling, and Inner Bigon/Monogon Dichotomy -/

section Structure

private theorem subtypePerm_zpow_val {α : Type*} (σ : Equiv.Perm α) {P : α → Prop}
    (hP : ∀ x, P (σ x) ↔ P x) (x : {a : α // P a}) (m : ℤ) :
    ((σ.subtypePerm hP ^ m) x).1 = (σ ^ m) x.1 := by
  induction m using Int.induction_on with
  | zero => rfl
  | succ m ih =>
    rw [add_comm (m : ℤ) 1, zpow_add, zpow_add, zpow_one, zpow_one,
      Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]; exact congrArg σ ih
  | pred m ih =>
    rw [sub_eq_add_neg, add_comm (-m : ℤ) (-1), zpow_add, zpow_add, zpow_neg_one, zpow_neg_one,
      Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]; exact congrArg (⇑σ⁻¹) ih

private noncomputable def compRG (N : RibbonGraph.{u}) (c : N.ConnectedComponent) :
    RibbonGraph.{u} :=
  N.restrict (fun d ↦ N.componentOf d = c)
    (fun d ↦ by rw [N.componentOf_rot]) (fun d ↦ by rw [N.componentOf_edgeRev])

private theorem compRG_facePerm_eq (N : RibbonGraph.{u}) (c : N.ConnectedComponent) :
    (compRG N c).facePerm = N.facePerm.subtypePerm (p := fun d ↦ N.componentOf d = c)
      (fun d ↦ by rw [N.componentOf_facePerm]) :=
  Equiv.ext fun d ↦ Subtype.ext (N.restrict_facePerm_apply _ _ _ d)

private theorem isConnected_compRG (N : RibbonGraph.{u}) (c : N.ConnectedComponent) :
    (compRG N c).IsConnected := by
  rw [(compRG N c).isConnected_iff]
  obtain ⟨d₀, hd₀⟩ := N.componentOf_surjective c
  refine ⟨⟨⟨d₀, hd₀⟩⟩, ⟨fun x y ↦ ?_⟩⟩
  obtain ⟨g, hg⟩ := N.componentOf_eq_componentOf_iff.mp (y.2.trans x.2.symm)
  have hreach : ∀ τ ∈ Subgroup.closure ({N.rot, N.edgeRev} : Set (Equiv.Perm N.D)),
      ∀ (a : (compRG N c).D) (ha : N.componentOf (τ a.1) = c),
      ∃ h : (compRG N c).monodromyGroup, (h : Equiv.Perm _) a = ⟨τ a.1, ha⟩ := by
    intro τ hτ
    refine Subgroup.closure_induction ?_ (fun _ _ ↦ ⟨1, Subtype.ext rfl⟩)
      (fun ρ₁ ρ₂ _ _ ih₁ ih₂ a ha ↦ ?_) (fun ρ _ ih a ha ↦ ?_) hτ
    · rintro ρ (rfl | rfl) a _
      · exact ⟨⟨(compRG N c).rot, (compRG N c).rot_mem_monodromyGroup⟩, Subtype.ext rfl⟩
      · exact ⟨⟨(compRG N c).edgeRev, (compRG N c).edgeRev_mem_monodromyGroup⟩, Subtype.ext rfl⟩
    · have ha₂ : N.componentOf (ρ₂ a.1) = c :=
        (N.componentOf_eq_componentOf_iff.mpr ⟨⟨ρ₂, by rwa [N.monodromyGroup_def]⟩, rfl⟩).trans a.2
      obtain ⟨h₂, hh₂⟩ := ih₂ a ha₂; obtain ⟨h₁, hh₁⟩ := ih₁ ⟨ρ₂ a.1, ha₂⟩ ha
      exact ⟨h₁ * h₂, by
        change (h₁ : Equiv.Perm _) ((h₂ : Equiv.Perm _) a) = _; rw [hh₂, hh₁]; rfl⟩
    · obtain ⟨h, hh⟩ := ih ⟨ρ⁻¹ a.1, ha⟩ (by simp [a.2])
      let p : Equiv.Perm (compRG N c).D := h
      exact ⟨h⁻¹, (congrArg (⇑p⁻¹) (hh.trans (Subtype.ext (by simp))).symm).trans
        (perm_inv_apply p _)⟩
  obtain ⟨h, hh⟩ :=
    hreach g.1 (by rw [← N.monodromyGroup_def]; exact g.2) x (by rw [hg]; exact y.2)
  exact ⟨h, hh.trans (Subtype.ext hg)⟩

private theorem sameCycle_subtypePerm {α : Type*} (σ : Equiv.Perm α) {P : α → Prop}
    (hP : ∀ x, P (σ x) ↔ P x) {x y : {a : α // P a}} :
    (σ.subtypePerm hP).SameCycle x y ↔ σ.SameCycle x.1 y.1 :=
  ⟨fun ⟨k, hk⟩ ↦ ⟨k, (subtypePerm_zpow_val σ _ x k).symm.trans (congrArg Subtype.val hk)⟩,
   fun ⟨k, hk⟩ ↦ ⟨k, Subtype.ext ((subtypePerm_zpow_val σ _ x k).trans hk)⟩⟩

private theorem orbitCount_eq_sum_fiber {α ι : Type*} [Finite α] [Fintype ι]
    (σ : Equiv.Perm α) (p : α → ι) (hp : ∀ x, p (σ x) = p x) :
    orbitCount σ =
      ∑ i : ι, orbitCount (σ.subtypePerm (p := fun x ↦ p x = i) fun x ↦ by rw [hp x]) := by
  classical
  let τ (i : ι) := σ.subtypePerm (p := fun a ↦ p a = i) fun a ↦ by rw [hp a]
  let _ (i : ι) : Fintype (Quotient (Equiv.Perm.SameCycle.setoid (τ i))) := Fintype.ofFinite _
  let _ : Fintype (Quotient (Equiv.Perm.SameCycle.setoid σ)) := Fintype.ofFinite _
  let φ : (Σ i : ι, Quotient (Equiv.Perm.SameCycle.setoid (τ i))) →
      Quotient (Equiv.Perm.SameCycle.setoid σ) :=
    fun ⟨_, q⟩ ↦ Quotient.map Subtype.val (fun _ _ h ↦ (sameCycle_subtypePerm σ _).mp h) q
  have hbij : Function.Bijective φ := by
    refine ⟨fun ⟨i₁, q₁⟩ ⟨i₂, q₂⟩ h ↦ ?_, fun q ↦
      let ⟨x, hx⟩ := Quotient.exists_rep q; ⟨⟨p x, Quotient.mk _ ⟨x, rfl⟩⟩, hx ▸ rfl⟩⟩
    rcases Quotient.exists_rep q₁ with ⟨x, rfl⟩; rcases Quotient.exists_rep q₂ with ⟨y, rfl⟩
    have hxy : σ.SameCycle x.1 y.1 := Quotient.exact h
    obtain rfl : i₁ = i₂ := x.2.symm.trans ((hxy.apply_eq_of_apply_eq hp).trans y.2)
    exact congrArg (Sigma.mk i₁) (Quotient.sound ((sameCycle_subtypePerm σ _).mpr hxy))
  have hcard := Fintype.card_congr (Equiv.ofBijective φ hbij)
  rw [Fintype.card_sigma] at hcard; simp only [orbitCount_def, Nat.card_eq_fintype_card]
  exact hcard.symm

private theorem faceCount_eq_sum_compRG (N : RibbonGraph.{u}) :
    N.faceCount = ∑ c : N.ConnectedComponent, (compRG N c).faceCount := by
  simp_rw [faceCount_eq_orbitCount, compRG_facePerm_eq]
  exact orbitCount_eq_sum_fiber N.facePerm N.componentOf N.componentOf_facePerm

private theorem eulerChar_eq_sum_compRG (N : RibbonGraph.{u}) :
    N.eulerChar = ∑ c : N.ConnectedComponent, (compRG N c).eulerChar := by
  have hV : N.vertexCount = ∑ c : N.ConnectedComponent, (compRG N c).vertexCount := by
    simp_rw [vertexCount_eq_orbitCount]
    exact orbitCount_eq_sum_fiber N.rot N.componentOf N.componentOf_rot
  have hE : N.edgeCount = ∑ c : N.ConnectedComponent, (compRG N c).edgeCount := by
    simp_rw [edgeCount_eq_orbitCount]
    exact orbitCount_eq_sum_fiber N.edgeRev N.componentOf N.componentOf_edgeRev
  simp_rw [eulerChar_def, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Nat.cast_sum]
  rw [← hV, ← hE, ← faceCount_eq_sum_compRG]

private theorem isPlanar_compRG_deleteEdge_of_bridge {N : RibbonGraph.{u}}
    (hN : N.IsPlanar) {d : N.D} (hE : 2 ≤ N.edgeCount)
    (hface : N.faceOf d = N.faceOf (N.edgeRev d))
    (hd : N.rot d ≠ d) (hd' : N.rot (N.edgeRev d) ≠ N.edgeRev d)
    (c : (N.deleteEdge d).ConnectedComponent) : (compRG (N.deleteEdge d) c).IsPlanar := by
  have hχ4 := hN.eulerChar_deleteEdge_of_bridge hE hface hd hd'
  have hcc2 := hN.componentCount_deleteEdge_of_bridge hE hface hd hd'
  have hsum := eulerChar_eq_sum_compRG (N.deleteEdge d)
  have hle (c' : (N.deleteEdge d).ConnectedComponent) :
      (compRG (N.deleteEdge d) c').eulerChar ≤ 2 :=
    (isConnected_compRG (N.deleteEdge d) c').eulerChar_le_two
  obtain ⟨c', hc', hpair⟩ := exists_univ_pair_of_card_two
    (by rw [← (N.deleteEdge d).componentCount_def, hcc2]) c
  rw [← hpair, Finset.sum_pair hc'.symm] at hsum
  have := hle c; have := hle c'
  exact (compRG (N.deleteEdge d) c).isPlanar_iff_eulerChar_eq_two.mpr
    ⟨isConnected_compRG (N.deleteEdge d) c, by omega⟩

private theorem faceCount_deleteEdge_of_bridge {N : RibbonGraph.{u}} (hN : N.IsPlanar)
    (hE : 2 ≤ N.edgeCount) {d : N.D} (hface : N.faceOf d = N.faceOf (N.edgeRev d))
    (hd : N.rot d ≠ d) (hd' : N.rot (N.edgeRev d) ≠ N.edgeRev d) :
    (N.deleteEdge d).faceCount = N.faceCount + 1 := by
  have hχ4 := hN.eulerChar_deleteEdge_of_bridge hE hface hd hd'
  have hχ2 : N.eulerChar = 2 := (N.isPlanar_iff_eulerChar_eq_two.mp hN).2
  have hdrop := (N.isPlanar_iff.mp hN).1.droppedCycles_eq_zero_of_not_leaf hE hd hd'
  have hV := N.vertexCount_deleteEdge_add_dropped d; rw [hdrop, add_zero] at hV
  have hE1 := N.edgeCount_deleteEdge_add_one d
  rw [(N.deleteEdge d).eulerChar_def] at hχ4; rw [N.eulerChar_def] at hχ2; omega

private theorem vertexOf_deleteEdge_eq_iff (M : RibbonGraph.{u}) (d : M.D)
    (x y : (M.deleteEdge d).D) :
    (M.deleteEdge d).vertexOf x = (M.deleteEdge d).vertexOf y ↔
      M.vertexOf x.1 = M.vertexOf y.1 := by
  rw [(M.deleteEdge d).vertexOf_eq_vertexOf_iff, M.vertexOf_eq_vertexOf_iff]
  exact sameCycle_skipPerm_iff M.rot d (M.edgeRev d) x y

private theorem vertexOf_compRG_eq_iff (N : RibbonGraph.{u}) (c : N.ConnectedComponent)
    (x y : (compRG N c).D) :
    (compRG N c).vertexOf x = (compRG N c).vertexOf y ↔ N.vertexOf x.1 = N.vertexOf y.1 := by
  rw [(compRG N c).vertexOf_eq_vertexOf_iff, N.vertexOf_eq_vertexOf_iff]
  exact sameCycle_subtypePerm N.rot (fun d ↦ by rw [N.componentOf_rot])

private theorem faceOf_compRG_of_faceOf_eq (N : RibbonGraph.{u}) (c : N.ConnectedComponent)
    {x y : (compRG N c).D} (h : N.faceOf x.1 = N.faceOf y.1) :
    (compRG N c).faceOf x = (compRG N c).faceOf y := by
  rw [(compRG N c).faceOf_eq_faceOf_iff, compRG_facePerm_eq]
  exact (sameCycle_subtypePerm N.facePerm _).mpr (N.faceOf_eq_faceOf_iff.mp h)

private theorem rot_ne_of_two_le_vertexDegree {N : RibbonGraph.{u}}
    (hv : ∀ v : N.Vertex, 2 ≤ N.vertexDegree v) (d : N.D) : N.rot d ≠ d := fun hd ↦ by
  have hsub : (Finset.univ.filter fun x : N.D ↦ N.vertexOf x = N.vertexOf d) ⊆ {d} := fun x hx ↦
    Finset.mem_singleton.mpr
      ((N.vertexOf_eq_vertexOf_iff.mp (Finset.mem_filter.mp hx).2).symm.eq_of_left hd).symm
  have hle := Finset.card_le_card hsub; rw [← N.vertexDegree_def, Finset.card_singleton] at hle
  have := hv (N.vertexOf d); omega

private theorem two_le_vertexDegree_of_rot_ne {N : RibbonGraph.{u}} {v : N.Vertex}
    (hrot : ∀ d : N.D, N.vertexOf d = v → N.rot d ≠ d) : 2 ≤ N.vertexDegree v := by
  by_contra hlt; have := N.one_le_vertexDegree v
  obtain ⟨d, hd⟩ := Finset.card_eq_one.mp (show (Finset.univ.filter
    fun d : N.D ↦ N.vertexOf d = v).card = 1 by rw [← N.vertexDegree_def]; omega)
  have h1 : d ∈ Finset.univ.filter (fun x : N.D ↦ N.vertexOf x = v) :=
    hd ▸ Finset.mem_singleton_self d
  have h2 : N.rot d ∈ Finset.univ.filter (fun x : N.D ↦ N.vertexOf x = v) := by
    rw [Finset.mem_filter] at h1 ⊢; exact ⟨Finset.mem_univ _, by rw [N.vertexOf_rot, h1.2]⟩
  rw [hd, Finset.mem_singleton] at h2; exact hrot d (Finset.mem_filter.mp h1).2 h2

private theorem componentOf_deleteEdge_eq_of_sameCycle_rot_aux (M : RibbonGraph.{u}) (d : M.D)
    {x y : (M.deleteEdge d).D} (h : M.rot.SameCycle x.1 y.1) :
    (M.deleteEdge d).componentOf x = (M.deleteEdge d).componentOf y := by
  obtain ⟨k, hk⟩ := (sameCycle_skipPerm_iff M.rot d (M.edgeRev d) x y).mpr h
  exact ((M.deleteEdge d).componentOf_eq_componentOf_iff.mpr
    ⟨⟨(M.deleteEdge d).rot ^ k, zpow_mem (M.deleteEdge d).rot_mem_monodromyGroup k⟩, hk⟩).symm

private theorem exists_rot_neighbor_componentOf_eq_aux {M : RibbonGraph.{u}}
    (hM : M.IsConnected) (d : M.D) (y : (M.deleteEdge d).D) :
    (∃ a : (M.deleteEdge d).D, M.rot.SameCycle a.1 d ∧
        (M.deleteEdge d).componentOf y = (M.deleteEdge d).componentOf a) ∨
      (∃ b : (M.deleteEdge d).D, M.rot.SameCycle b.1 (M.edgeRev d) ∧
        (M.deleteEdge d).componentOf y = (M.deleteEdge d).componentOf b) := by
  let P (z : (M.deleteEdge d).D) : Prop :=
    (∃ a : (M.deleteEdge d).D, M.rot.SameCycle a.1 d ∧
        (M.deleteEdge d).componentOf z = (M.deleteEdge d).componentOf a) ∨
      (∃ b : (M.deleteEdge d).D, M.rot.SameCycle b.1 (M.edgeRev d) ∧
        (M.deleteEdge d).componentOf z = (M.deleteEdge d).componentOf b)
  let R (w : M.D) (z : (M.deleteEdge d).D) : Prop :=
    (∃ h : w ≠ d ∧ w ≠ M.edgeRev d,
      (M.deleteEdge d).componentOf z = (M.deleteEdge d).componentOf ⟨w, h⟩) ∨ P z
  let Q (τ : Equiv.Perm M.D) : Prop := ∀ z, R (τ z.1) z
  have hstep (k : ℤ) (z : (M.deleteEdge d).D) : R ((M.rot ^ k) z.1) z :=
    if h1 : (M.rot ^ k) z.1 = d then Or.inr (Or.inl ⟨z, ⟨k, h1⟩, rfl⟩)
    else if h2 : (M.rot ^ k) z.1 = M.edgeRev d then Or.inr (Or.inr ⟨z, ⟨k, h2⟩, rfl⟩)
    else Or.inl ⟨⟨h1, h2⟩, componentOf_deleteEdge_eq_of_sameCycle_rot_aux M d ⟨k, rfl⟩⟩
  have hQ_mul {τ₁ τ₂} (h₁ : Q τ₁) (h₂ : Q τ₂) : Q (τ₁ * τ₂) := fun z ↦ by
    rcases h₂ z with ⟨h₂z, hc₂⟩ | hPz
    · rcases h₁ ⟨τ₂ z.1, h₂z⟩ with ⟨h₁z, hc₁⟩ | hP₂
      · exact Or.inl ⟨h₁z, hc₂.trans hc₁⟩
      · exact Or.inr (hP₂.elim (fun ⟨a, ha, h⟩ ↦ Or.inl ⟨a, ha, hc₂.trans h⟩)
          (fun ⟨b, hb, h⟩ ↦ Or.inr ⟨b, hb, hc₂.trans h⟩))
    · exact Or.inr hPz
  let H : Subgroup (Equiv.Perm M.D) :=
    { carrier := {τ | Q τ ∧ Q τ⁻¹}
      one_mem' := ⟨fun z ↦ Or.inl ⟨z.2, rfl⟩, fun z ↦ Or.inl ⟨z.2, rfl⟩⟩
      mul_mem' := fun ⟨h1, h1i⟩ ⟨h2, h2i⟩ ↦
        ⟨hQ_mul h1 h2, by rw [mul_inv_rev]; exact hQ_mul h2i h1i⟩
      inv_mem' := fun ⟨h, hi⟩ ↦ ⟨hi, by simpa using h⟩ }
  have hle : M.monodromyGroup ≤ H := by
    rw [M.monodromyGroup_def, Subgroup.closure_le]
    rintro ρ (rfl | rfl)
    · exact ⟨by simpa only [zpow_one] using hstep 1, by simpa only [zpow_neg_one] using hstep (-1)⟩
    · have hse : Q M.edgeRev := fun z ↦
        Or.inl ⟨((M.deleteEdge d).edgeRev z).2, ((M.deleteEdge d).componentOf_edgeRev z).symm⟩
      exact ⟨hse, by rw [M.edgeRev_inv]; exact hse⟩
  obtain ⟨g, hg⟩ := (M.isConnected_iff.mp hM).2.exists_smul_eq y.1 d
  exact ((hle g.2).1 y).elim (fun ⟨hgd, _⟩ ↦ absurd hg hgd.1) id

private theorem not_rot_stabilize_edge_aux {M : RibbonGraph.{u}} (hM : M.IsPlanar)
    (d : M.D) (hE : 2 ≤ M.edgeCount) (hd : M.rot d = d) :
    M.rot (M.edgeRev d) ≠ M.edgeRev d := fun hd' ↦ by
  have hf_rev : M.facePerm (M.edgeRev d) = d :=
    (facePerm_edgeRev M d).trans (Equiv.Perm.inv_eq_iff_eq.mpr hd.symm)
  have hface : M.faceOf d = M.faceOf (M.edgeRev d) :=
    ((M.faceOf_facePerm (M.edgeRev d)).symm.trans (congrArg M.faceOf hf_rev)).symm
  have hχ := M.eulerChar_deleteEdge_add_of_faceOf_eq hface
  have hdrop : droppedCycles M.rot d (M.edgeRev d) = 2 := by
    rw [droppedCycles_def]; split_ifs <;> simp_all
  have hχ2 := (M.isPlanar_iff_eulerChar_eq_two.mp hM).2
  have hχ' := ((M.deleteEdge d).isPlanar_iff_eulerChar_eq_two.mp
    (hM.isPlanar_deleteEdge_of_rot_eq hE hd)).2
  rw [hdrop, hχ2, hχ'] at hχ; omega

private theorem not_componentOf_deleteEdge_eq_of_bridge {N : RibbonGraph.{u}}
    (hN : N.IsPlanar) (hE : 2 ≤ N.edgeCount) {d : N.D}
    (hface : N.faceOf d = N.faceOf (N.edgeRev d))
    (hd : N.rot d ≠ d) (hd' : N.rot (N.edgeRev d) ≠ N.edgeRev d)
    {a b : (N.deleteEdge d).D} (ha : N.rot.SameCycle a.1 d)
    (hb : N.rot.SameCycle b.1 (N.edgeRev d)) :
    (N.deleteEdge d).componentOf a ≠ (N.deleteEdge d).componentOf b := fun hab ↦ by
  have hconn := (N.isPlanar_iff.mp hN).1
  have hcc2 := hN.componentCount_deleteEdge_of_bridge hE hface hd hd'
  have hall (y : (N.deleteEdge d).D) :
      (N.deleteEdge d).componentOf y = (N.deleteEdge d).componentOf a :=
    (exists_rot_neighbor_componentOf_eq_aux hconn d y).elim
      (fun ⟨a', ha', hya⟩ ↦ hya.trans (componentOf_deleteEdge_eq_of_sameCycle_rot_aux N d
        (ha'.trans ha.symm)))
      (fun ⟨b', hb', hyb⟩ ↦ hyb.trans ((componentOf_deleteEdge_eq_of_sameCycle_rot_aux N d
        (hb'.trans hb.symm)).trans hab.symm))
  have h1 : (N.deleteEdge d).componentCount = 1 := by
    rw [(N.deleteEdge d).componentCount_def, ← Nat.card_eq_fintype_card, Nat.card_eq_one_iff_unique]
    exact ⟨⟨fun c₁ c₂ ↦ let ⟨y₁, h1⟩ := (N.deleteEdge d).componentOf_surjective c₁
      let ⟨y₂, h2⟩ := (N.deleteEdge d).componentOf_surjective c₂
      h1 ▸ h2 ▸ (hall y₁).trans (hall y₂).symm⟩, ⟨(N.deleteEdge d).componentOf a⟩⟩
  omega

private theorem not_vertexOf_edgeRev_of_bridge {N : RibbonGraph.{u}}
    (hN : N.IsPlanar) (hE : 2 ≤ N.edgeCount) {d : N.D}
    (hface : N.faceOf d = N.faceOf (N.edgeRev d))
    (hd : N.rot d ≠ d) (hd' : N.rot (N.edgeRev d) ≠ N.edgeRev d) :
    N.vertexOf d ≠ N.vertexOf (N.edgeRev d) := fun heq ↦ by
  have hdrop := (N.isPlanar_iff.mp hN).1.droppedCycles_eq_zero_of_not_leaf hE hd hd'
  have hne_pair : ¬ (N.rot d = N.edgeRev d ∧ N.rot (N.edgeRev d) = d) := fun h2 ↦ by
    rw [droppedCycles_def] at hdrop; simp [h2] at hdrop
  have hsc : N.rot.SameCycle d (N.edgeRev d) := N.vertexOf_eq_vertexOf_iff.mp heq
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : (N.deleteEdge d).D, N.rot.SameCycle a₀.1 d := by
    by_cases h1 : N.rot d = N.edgeRev d
    · exact ⟨⟨N.rot (N.edgeRev d), fun h ↦ hne_pair ⟨h1, h⟩, hd'⟩,
        (Equiv.Perm.SameCycle.apply_left (Equiv.Perm.SameCycle.refl N.rot _)).trans hsc.symm⟩
    · exact ⟨⟨N.rot d, hd, h1⟩, Equiv.Perm.SameCycle.apply_left (Equiv.Perm.SameCycle.refl N.rot d)⟩
  exact not_componentOf_deleteEdge_eq_of_bridge hN hE hface hd hd' ha₀ (ha₀.trans hsc) rfl

private theorem two_le_faceCount_compRG_deleteEdge_of_bridge {N : RibbonGraph.{u}}
    (hN : N.IsPlanar) (hE : 2 ≤ N.edgeCount) (hv2 : ∀ v : N.Vertex, 2 ≤ N.vertexDegree v)
    {d : N.D} (hface : N.faceOf d = N.faceOf (N.edgeRev d))
    (c : (N.deleteEdge d).ConnectedComponent) : 2 ≤ (compRG (N.deleteEdge d) c).faceCount := by
  classical
  have hd := rot_ne_of_two_le_vertexDegree hv2 d
  have hd' := rot_ne_of_two_le_vertexDegree hv2 (N.edgeRev d)
  let N₁ := N.deleteEdge d; let K := compRG N₁ c
  have hKpl := isPlanar_compRG_deleteEdge_of_bridge hN hE hface hd hd' c
  let φ : K.Vertex → N.Vertex := Quotient.lift (fun x : K.D ↦ N.vertexOf x.1.1) fun x y hxy ↦
    (vertexOf_deleteEdge_eq_iff N d x.1 y.1).mp
      ((vertexOf_compRG_eq_iff N₁ c x y).mp (Quotient.sound hxy))
  have hφ_inj : Function.Injective φ := fun v₁ v₂ hv ↦ by
    obtain ⟨x₁, rfl⟩ := K.vertexOf_surjective v₁; obtain ⟨x₂, rfl⟩ := K.vertexOf_surjective v₂
    exact (vertexOf_compRG_eq_iff N₁ c x₁ x₂).mpr
      ((vertexOf_deleteEdge_eq_iff N d x₁.1 x₂.1).mpr hv)
  have hnot_both (v₁ v₂ : K.Vertex)
      (h₁ : φ v₁ = N.vertexOf d ∨ φ v₁ = N.vertexOf (N.edgeRev d))
      (h₂ : φ v₂ = N.vertexOf d ∨ φ v₂ = N.vertexOf (N.edgeRev d)) : v₁ = v₂ := by
    obtain ⟨x₁, rfl⟩ := K.vertexOf_surjective v₁; obtain ⟨x₂, rfl⟩ := K.vertexOf_surjective v₂
    rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;> first
      | exact hφ_inj (h₁.trans h₂.symm)
      | exact absurd (x₁.2.trans x₂.2.symm) (not_componentOf_deleteEdge_eq_of_bridge hN hE hface hd
          hd' (N.vertexOf_eq_vertexOf_iff.mp h₁) (N.vertexOf_eq_vertexOf_iff.mp h₂))
      | exact absurd (x₂.2.trans x₁.2.symm) (not_componentOf_deleteEdge_eq_of_bridge hN hE hface hd
          hd' (N.vertexOf_eq_vertexOf_iff.mp h₂) (N.vertexOf_eq_vertexOf_iff.mp h₁))
  have hdeg_ge (v : K.Vertex) (hv_ok : φ v ≠ N.vertexOf d ∧ φ v ≠ N.vertexOf (N.edgeRev d)) :
      2 ≤ K.vertexDegree v := two_le_vertexDegree_of_rot_ne fun x hx hrx ↦ by
    have h1 : N.rot x.1.1 ≠ d := fun h ↦ hv_ok.1 (hx ▸ h ▸ (N.vertexOf_rot x.1.1).symm)
    have h2 : N.rot x.1.1 ≠ N.edgeRev d := fun h ↦ hv_ok.2 (hx ▸ h ▸ (N.vertexOf_rot x.1.1).symm)
    have hr := congrArg (fun a : K.D ↦ a.1.1) hrx
    change skipStep N.rot d (N.edgeRev d) x.1.1 = x.1.1 at hr
    rw [skipStep_def, ite_eq_left_iff.mpr fun hnp ↦ absurd ⟨h1, h2⟩ hnp] at hr
    exact rot_ne_of_two_le_vertexDegree hv2 x.1.1 hr
  by_contra hlt
  obtain ⟨z₀⟩ := (K.isConnected_iff.mp (K.isPlanar_iff.mp hKpl).1).1
  have hKE_pos : 1 ≤ K.edgeCount := by
    have : 2 ≤ Fintype.card K.D := (Finset.card_pair (K.edgeRev_ne z₀).symm) ▸ Finset.card_le_univ _
    have := K.two_mul_edgeCount; omega
  have hKF1 : K.faceCount = 1 := by
    have : 1 ≤ K.faceCount := K.faceCount_def ▸ Fintype.card_pos_iff.mpr ⟨K.faceOf z₀⟩
    change ¬ 2 ≤ K.faceCount at hlt; omega
  have hχK : K.eulerChar = 2 := (K.isPlanar_iff_eulerChar_eq_two.mp hKpl).2
  rw [K.eulerChar_def, hKF1] at hχK
  have hsumK := K.sum_vertexDegree_eq_two_mul_edgeCount
  let bad (v : K.Vertex) : Prop := φ v = N.vertexOf d ∨ φ v = N.vertexOf (N.edgeRev d)
  have hsum_deg : 2 * K.vertexCount ≤
      ∑ v : K.Vertex, K.vertexDegree v + ∑ v : K.Vertex, if bad v then 1 else 0 := by
    have hV2 : 2 * K.vertexCount = ∑ _v : K.Vertex, 2 := by simp [K.vertexCount_def, mul_comm]
    rw [hV2, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ ↦ ?_
    split_ifs with hv
    · have := K.one_le_vertexDegree v; omega
    · rw [not_or] at hv; have := hdeg_ge v hv; omega
  have hbad_le : (∑ v : K.Vertex, if bad v then 1 else 0) ≤ 1 := by
    rw [← Finset.card_filter, Finset.card_le_one]
    exact fun v₁ hv₁ v₂ hv₂ ↦
      hnot_both v₁ v₂ (Finset.mem_filter.mp hv₁).2 (Finset.mem_filter.mp hv₂).2
  omega

private theorem faceOf_deleteEdge_facePerm_of_bridge {N : RibbonGraph.{u}} {d : N.D}
    (hface : N.faceOf d = N.faceOf (N.edgeRev d)) (x : (N.deleteEdge d).D) :
    N.faceOf ((N.deleteEdge d).facePerm x).1 = N.faceOf x.1 := by
  have hstep (z : N.D) : N.faceOf ((N.facePerm * Equiv.swap d (N.edgeRev d)) z) = N.faceOf z := by
    rw [Equiv.Perm.mul_apply]
    by_cases hzd : z = d
    · rw [hzd, Equiv.swap_apply_left, N.faceOf_facePerm, hface]
    · by_cases hzd' : z = N.edgeRev d
      · rw [hzd', Equiv.swap_apply_right, N.faceOf_facePerm, hface]
      · rw [Equiv.swap_apply_of_ne_of_ne hzd hzd', N.faceOf_facePerm]
  have hfp : ((N.deleteEdge d).facePerm x).1 =
      skipStep (N.facePerm * Equiv.swap d (N.edgeRev d)) d (N.edgeRev d) x.1 :=
    congrArg (fun σ : Equiv.Perm (N.DeleteDart d) ↦ (σ x).1) (N.facePerm_deleteEdge d)
  rw [hfp, skipStep_def]; split_ifs <;> simp only [hstep]

private theorem not_bridge_of_forall_incident {N : RibbonGraph.{u}} (hN : N.IsPlanar)
    (hv2 : ∀ v : N.Vertex, 2 ≤ N.vertexDegree v) (v₀ : N.Vertex)
    (hinc_N : ∀ f : N.Face, ∃ y : N.D, N.vertexOf y = v₀ ∧ N.faceOf y = f)
    (d : N.D) : N.faceOf d ≠ N.faceOf (N.edgeRev d) := by
  classical
  intro hface
  have hE1 : 1 ≤ N.edgeCount := by
    have : 2 ≤ Fintype.card N.D := (Finset.card_pair (N.edgeRev_ne d).symm) ▸ Finset.card_le_univ _
    have := N.two_mul_edgeCount; omega
  by_cases hE2 : 2 ≤ N.edgeCount
  · have hd := rot_ne_of_two_le_vertexDegree hv2 d
    have hd' := rot_ne_of_two_le_vertexDegree hv2 (N.edgeRev d)
    have hnd := not_vertexOf_edgeRev_of_bridge hN hE2 hface hd hd'
    obtain ⟨y₀, hy₀v, hy₀f⟩ := hinc_N (N.faceOf d)
    have hz₀ : ∃ z₀ : (N.deleteEdge d).D, N.vertexOf z₀.1 = v₀ ∧ N.faceOf z₀.1 = N.faceOf d := by
      by_cases h1 : y₀ = d ∨ y₀ = N.edgeRev d
      · have hy (w : N.D) (h : N.rot⁻¹ y₀ = w) : N.rot w = y₀ :=
          (congrArg N.rot h).symm.trans (perm_apply_inv N.rot y₀)
        have hne1 : N.rot⁻¹ y₀ ≠ d := fun h ↦ h1.elim (fun h' ↦ hd ((hy d h).trans h'))
          fun h' ↦ hnd ((N.vertexOf_rot d).symm.trans (congrArg N.vertexOf ((hy d h).trans h')))
        have hne2 : N.rot⁻¹ y₀ ≠ N.edgeRev d := fun h ↦ h1.elim
          (fun h' ↦ hnd ((congrArg N.vertexOf ((hy _ h).trans h')).symm.trans (N.vertexOf_rot _)))
          fun h' ↦ hd' ((hy _ h).trans h')
        have hf_eq : N.faceOf (N.rot⁻¹ y₀) = N.faceOf d := by
          rw [← facePerm_edgeRev, N.faceOf_facePerm]
          exact h1.elim (fun h ↦ by rw [h, hface]) (fun h ↦ by rw [h, N.edgeRev_apply_apply])
        exact ⟨⟨N.rot⁻¹ y₀, hne1, hne2⟩, (vertexOf_rot_inv N y₀).trans hy₀v, hf_eq⟩
      · rw [not_or] at h1; exact ⟨⟨y₀, h1⟩, hy₀v, hy₀f⟩
    obtain ⟨z₀, hz₀v, hz₀f⟩ := hz₀
    let c₀ := (N.deleteEdge d).componentOf z₀; let K₀ := compRG (N.deleteEdge d) c₀
    have hcc2 := hN.componentCount_deleteEdge_of_bridge hE2 hface hd hd'
    obtain ⟨c₁, hc₁ne, hpair_F⟩ := exists_univ_pair_of_card_two
      (by rw [← (N.deleteEdge d).componentCount_def, hcc2]) c₀
    have hstep_K₀ (u : K₀.D) : N.faceOf (K₀.facePerm u).1.1 = N.faceOf u.1.1 :=
      (congrArg (fun x : (N.deleteEdge d).D ↦ N.faceOf x.1)
        ((N.deleteEdge d).restrict_facePerm_apply _ _ _ u)).trans
        (faceOf_deleteEdge_facePerm_of_bridge hface u.1)
    let ψ : K₀.Face → N.Face := Quotient.lift (fun x : K₀.D ↦ N.faceOf x.1.1) fun _ _ hxy ↦
      Equiv.Perm.SameCycle.apply_eq_of_apply_eq (f := fun u : K₀.D ↦ N.faceOf u.1.1) hxy hstep_K₀
    have hψ_surj : Function.Surjective ψ := fun f ↦ by
      by_cases hf : f = N.faceOf d
      · exact ⟨K₀.faceOf ⟨z₀, rfl⟩, hf ▸ hz₀f⟩
      · obtain ⟨y, hyv, hyf⟩ := hinc_N f
        exact ⟨K₀.faceOf ⟨⟨y, fun h ↦ hf (hyf ▸ h ▸ rfl),
          fun h ↦ hf (hyf ▸ h ▸ hface.symm)⟩, componentOf_deleteEdge_eq_of_sameCycle_rot_aux N d
          (N.vertexOf_eq_vertexOf_iff.mp (hyv.trans hz₀v.symm))⟩, hyf⟩
    have hF_le : N.faceCount ≤ K₀.faceCount := by
      rw [N.faceCount_def, K₀.faceCount_def]; exact Fintype.card_le_of_surjective ψ hψ_surj
    have hFN₁ := faceCount_deleteEdge_of_bridge hN hE2 hface hd hd'
    have hsum_F := faceCount_eq_sum_compRG (N.deleteEdge d)
    rw [← hpair_F, Finset.sum_pair hc₁ne.symm] at hsum_F
    have h2_c₁ := two_le_faceCount_compRG_deleteEdge_of_bridge hN hE2 hv2 hface c₁
    dsimp only [K₀] at hF_le; omega
  · have hE1_eq : N.edgeCount = 1 := by omega
    have hcardD : Fintype.card N.D = 2 := by have := N.two_mul_edgeCount; omega
    have hcov : ({d, N.edgeRev d} : Finset N.D) = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [Finset.card_pair (N.edgeRev_ne d).symm, hcardD])
    have hall_f (x : N.D) : N.faceOf x = N.faceOf d := by
      rcases Finset.mem_insert.mp (hcov ▸ Finset.mem_univ x) with rfl | hx
      · rfl
      · rw [Finset.mem_singleton.mp hx]; exact hface.symm
    have hF1 : N.faceCount ≤ 1 := N.faceCount_def ▸ Fintype.card_le_one_iff_subsingleton.mpr
      ⟨fun f₁ f₂ ↦ let ⟨x₁, h1⟩ := N.faceOf_surjective f₁
        let ⟨x₂, h2⟩ := N.faceOf_surjective f₂; h1 ▸ h2 ▸ (hall_f x₁).trans (hall_f x₂).symm⟩
    have h2V : 2 * N.vertexCount ≤ 2 * N.edgeCount := by
      have hV2 : 2 * N.vertexCount = ∑ _v : N.Vertex, 2 := by simp [N.vertexCount_def, mul_comm]
      rw [hV2, ← N.sum_vertexDegree_eq_two_mul_edgeCount]
      exact Finset.sum_le_sum fun v _ ↦ hv2 v
    have hχ2 : N.eulerChar = 2 := (N.isPlanar_iff_eulerChar_eq_two.mp hN).2
    rw [N.eulerChar_def, hE1_eq] at hχ2; omega

/-- **Self-loop exclusion**: if `M` is outerplane and every face has degree at least `2`, then
`M` has no self-loops (`M.vertexOf d ≠ M.vertexOf (M.edgeRev d)` for every dart `d`). -/
theorem IsOuterplane.not_selfLoop_of_two_le_faceDegree {M : RibbonGraph.{u}}
    (hM : M.IsOuterplane) (hf : ∀ f : M.Face, 2 ≤ M.faceDegree f) (d : M.D) :
    M.vertexOf d ≠ M.vertexOf (M.edgeRev d) := by
  have hN : M.dual.IsPlanar := M.isPlanar_dual_iff.mpr hM.1
  have hv2 (v : M.dual.Vertex) : 2 ≤ M.dual.vertexDegree v := by
    rw [M.dual_vertexDegree v]; exact hf (M.dualVertexEquivFace v)
  obtain ⟨_, f₀, hinc_M⟩ := hM
  let v₀ : M.dual.Vertex := M.dualVertexEquivFace.symm f₀
  have hinc_N (f : M.dual.Face) : ∃ y : M.dual.D, M.dual.vertexOf y = v₀ ∧ M.dual.faceOf y = f := by
    obtain ⟨y, hy1, hy2⟩ := M.incidentVertexFace_iff_edgeRev.mp (hinc_M (M.dualFaceEquivVertex f))
    exact ⟨y, M.dualVertexEquivFace.injective (by
      rw [M.dualVertexEquivFace_vertexOf, Equiv.apply_symm_apply]; exact hy2),
      M.dualFaceEquivVertex.injective (by rw [M.dualFaceEquivVertex_faceOf]; exact hy1)⟩
  intro hloop; apply not_bridge_of_forall_incident hN hv2 v₀ hinc_N d
  apply M.dualFaceEquivVertex.injective
  have hrev : (M.dual.edgeRev d : M.D) = M.edgeRev d :=
    congrArg (fun f : Equiv.Perm M.D ↦ f d) M.edgeRev_dual
  rw [M.dualFaceEquivVertex_faceOf d, hrev, M.dualFaceEquivVertex_faceOf (M.edgeRev d),
    M.edgeRev_apply_apply, hloop]

private theorem sameCycle_mul_swap_iff_of_ne {α : Type*} [DecidableEq α] [Finite α]
    (σ : Equiv.Perm α) {a b x y : α} (hab : ¬ σ.SameCycle a b)
    (hx : x ≠ a ∧ x ≠ b) (hy : y ≠ a ∧ y ≠ b) :
    (σ * Equiv.swap a b).SameCycle x y ↔
      σ.SameCycle x y ∨
        ((σ.SameCycle x a ∨ σ.SameCycle x b) ∧ (σ.SameCycle y a ∨ σ.SameCycle y b)) := by
  let sw := Equiv.swap a b; have hsw_inv : sw⁻¹ = sw := Equiv.symm_swap a b
  have hconj : sw * (sw * σ) * sw⁻¹ = σ * sw := by
    rw [← mul_assoc, Equiv.swap_mul_self, one_mul, hsw_inv]
  have hswap_sc : (σ * sw).SameCycle x y ↔ (sw * σ).SameCycle x y := by
    rw [← hconj, Equiv.Perm.sameCycle_conj, hsw_inv,
      Equiv.swap_apply_of_ne_of_ne hx.1 hx.2, Equiv.swap_apply_of_ne_of_ne hy.1 hy.2]
  have hsw_ab : (sw * σ).SameCycle a b :=
    sameCycle_swap_mul_of_mem_periodicPts_of_not_sameCycle (σ.injective.mem_periodicPts b) hab
  rw [hswap_sc]
  refine ⟨fun h ↦ h.sameCycle_or_of_swap_mul, fun h ↦ h.elim
    (Equiv.Perm.SameCycle.swap_mul_of_sameCycle hsw_ab) fun ⟨hu, hv⟩ ↦ ?_⟩
  have hto (z : α) (hz : σ.SameCycle z a ∨ σ.SameCycle z b) : (sw * σ).SameCycle z a :=
    hz.elim (Equiv.Perm.SameCycle.swap_mul_of_sameCycle hsw_ab)
      fun h' ↦ (Equiv.Perm.SameCycle.swap_mul_of_sameCycle hsw_ab h').trans hsw_ab.symm
  exact (hto x hu).trans (hto y hv).symm

private theorem card_deleteDart_filter_add_two {M : RibbonGraph.{u}} (d : M.D)
    (P : (M.deleteEdge d).D → Prop) (Q : M.D → Prop) [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ x : (M.deleteEdge d).D, P x ↔ Q x.1) (hd : Q d) (hd' : Q (M.edgeRev d)) :
    Fintype.card {x : (M.deleteEdge d).D // P x} + 2 = Fintype.card {z : M.D // Q z} := by
  classical
  let e : {x : (M.deleteEdge d).D // P x} ⊕ Bool ≃ {z : M.D // Q z} :=
    { toFun
        | .inl x => ⟨x.1.1, (hPQ x.1).mp x.2⟩
        | .inr true => ⟨d, hd⟩
        | .inr false => ⟨M.edgeRev d, hd'⟩
      invFun z := if h1 : z.1 = d then .inr true
        else if h2 : z.1 = M.edgeRev d then .inr false
        else .inl ⟨⟨z.1, h1, h2⟩, (hPQ ⟨z.1, h1, h2⟩).mpr z.2⟩
      left_inv
        | .inl x => by
          dsimp only; rw [dite_eq_right x.1.2.1, dite_eq_right x.1.2.2]
          exact congrArg Sum.inl (Subtype.ext (Subtype.ext rfl))
        | .inr true => dite_eq_left rfl
        | .inr false => by dsimp only; rw [dite_eq_right (M.edgeRev_ne d), dite_eq_left rfl]
      right_inv z := by
        dsimp only; split_ifs with h1 h2 <;>
          first | exact Subtype.ext h1.symm | exact Subtype.ext h2.symm | rfl }
  have hc := Fintype.card_congr e; rwa [Fintype.card_sum, Fintype.card_bool] at hc

private theorem faceDegree_deleteEdge_eq_of_avoid {M : RibbonGraph.{u}} {d : M.D}
    {x : (M.deleteEdge d).D} (hd1 : M.faceOf x.1 ≠ M.faceOf d)
    (hd2 : M.faceOf x.1 ≠ M.faceOf (M.edgeRev d))
    (heqv : ∀ z : (M.deleteEdge d).D, (M.deleteEdge d).faceOf z = (M.deleteEdge d).faceOf x ↔
      M.faceOf z.1 = M.faceOf x.1) :
    (M.deleteEdge d).faceDegree ((M.deleteEdge d).faceOf x) = M.faceDegree (M.faceOf x.1) := by
  let e : {z : (M.deleteEdge d).D // (M.deleteEdge d).faceOf z = (M.deleteEdge d).faceOf x} ≃
      {z : M.D // M.faceOf z = M.faceOf x.1} :=
    { toFun z := ⟨z.1.1, (heqv z.1).mp z.2⟩
      invFun z := ⟨⟨z.1, fun h ↦ hd1 (z.2.symm.trans (congrArg M.faceOf h)),
          fun h ↦ hd2 (z.2.symm.trans (congrArg M.faceOf h))⟩, (heqv _).mpr z.2⟩
      left_inv _ := Subtype.ext rfl
      right_inv _ := Subtype.ext rfl }
  have hc := Fintype.card_congr e
  rwa [Fintype.card_subtype, Fintype.card_subtype, ← (M.deleteEdge d).faceDegree_def,
    ← M.faceDegree_def] at hc

/-- **Face-merging edge peeling**: deleting a non-leaf edge `{d, M.edgeRev d}` whose two darts
lie on distinct faces from an outerplane ribbon graph `M` with at least `2` edges preserves
outerplanarity and updates all inner face degrees by either leaving non-incident inner faces
unchanged or merging two inner faces incident to `{d, M.edgeRev d}` into one face of degree
`M.faceDegree (M.faceOf d) + M.faceDegree (M.faceOf (M.edgeRev d)) - 2`. -/
theorem IsOuterplaneAt.isOuterplaneAt_deleteEdge_of_faceOf_ne {M : RibbonGraph.{u}}
    {f₀ : M.Face} (hM : M.IsOuterplaneAt f₀) (hE : 2 ≤ M.edgeCount) {d : M.D}
    (hface : M.faceOf d ≠ M.faceOf (M.edgeRev d))
    (hrot1 : M.rot d ≠ d) (hrot2 : M.rot (M.edgeRev d) ≠ M.edgeRev d) :
    ∃ f₀' : (M.deleteEdge d).Face, (M.deleteEdge d).IsOuterplaneAt f₀' ∧
      ∀ f' : (M.deleteEdge d).Face, f' ≠ f₀' →
        (∃ f : M.Face, f ≠ f₀ ∧ f ≠ M.faceOf d ∧ f ≠ M.faceOf (M.edgeRev d) ∧
          (M.deleteEdge d).faceDegree f' = M.faceDegree f) ∨
        (M.faceOf d ≠ f₀ ∧ M.faceOf (M.edgeRev d) ≠ f₀ ∧
          (M.deleteEdge d).faceDegree f' + 2 =
            M.faceDegree (M.faceOf d) + M.faceDegree (M.faceOf (M.edgeRev d))) := by
  classical
  have hconn : M.IsConnected := (M.isPlanar_iff.mp hM.1).1
  have hpl₁ : (M.deleteEdge d).IsPlanar :=
    (hconn.isPlanar_deleteEdge_iff_of_faceOf_ne hE hface).mpr hM.1
  have hne_pair : ¬ (M.rot d = M.edgeRev d ∧ M.rot (M.edgeRev d) = d) := fun h2 ↦ by
    have hdrop := hconn.droppedCycles_eq_zero_of_not_leaf hE hrot1 hrot2
    rw [droppedCycles_def] at hdrop; simp [h2] at hdrop
  have hface_eq (x y : (M.deleteEdge d).D) :
      (M.deleteEdge d).faceOf x = (M.deleteEdge d).faceOf y ↔
        M.faceOf x.1 = M.faceOf y.1 ∨
          ((M.faceOf x.1 = M.faceOf d ∨ M.faceOf x.1 = M.faceOf (M.edgeRev d)) ∧
           (M.faceOf y.1 = M.faceOf d ∨ M.faceOf y.1 = M.faceOf (M.edgeRev d))) := by
    have hns : ¬ M.facePerm.SameCycle d (M.edgeRev d) :=
      fun h ↦ hface (M.faceOf_eq_faceOf_iff.mpr h)
    rw [(M.deleteEdge d).faceOf_eq_faceOf_iff, M.facePerm_deleteEdge d]
    change (skipPerm (M.facePerm * Equiv.swap d (M.edgeRev d)) d (M.edgeRev d)).SameCycle
      (x : M.DeleteDart d) y ↔ _
    rw [sameCycle_skipPerm_iff _ d (M.edgeRev d) (x : M.DeleteDart d) y,
      sameCycle_mul_swap_iff_of_ne M.facePerm hns x.2 y.2]
    simp only [← M.faceOf_eq_faceOf_iff]
  have hsurv : ∀ z : M.D, (z = d ∨ z = M.edgeRev d) →
      ∃ y : (M.deleteEdge d).D, M.vertexOf y.1 = M.vertexOf z ∧
        (M.faceOf y.1 = M.faceOf d ∨ M.faceOf y.1 = M.faceOf (M.edgeRev d)) := by
    let u₁ := M.rot⁻¹ d; let u₂ := M.rot⁻¹ (M.edgeRev d)
    have hu₁ : u₁ ≠ d := fun h ↦ hrot1 ((congrArg M.rot h).symm.trans (perm_apply_inv M.rot d))
    have hu₂ : u₂ ≠ M.edgeRev d := fun h ↦
      hrot2 ((congrArg M.rot h).symm.trans (perm_apply_inv M.rot (M.edgeRev d)))
    have hf1 : M.faceOf u₁ = M.faceOf (M.edgeRev d) := by
      rw [show u₁ = M.facePerm (M.edgeRev d) from (facePerm_edgeRev M d).symm, M.faceOf_facePerm]
    have hf2 : M.faceOf u₂ = M.faceOf d := by
      rw [show u₂ = M.facePerm d from rot_inv_edgeRev M d, M.faceOf_facePerm]
    have hnb : ¬ (u₁ = M.edgeRev d ∧ u₂ = d) := fun ⟨h1, h2⟩ ↦
      hne_pair ⟨(congrArg M.rot h2).symm.trans (perm_apply_inv M.rot (M.edgeRev d)),
        (congrArg M.rot h1).symm.trans (perm_apply_inv M.rot d)⟩
    intro z hz; rcases hz with hzd | hzd <;> rw [hzd]
    · by_cases h1 : u₁ = M.edgeRev d
      · exact ⟨⟨u₂, fun h ↦ hnb ⟨h1, h⟩, hu₂⟩, (vertexOf_rot_inv M (M.edgeRev d)).trans
          ((congrArg M.vertexOf h1.symm).trans (vertexOf_rot_inv M d)), Or.inl hf2⟩
      · exact ⟨⟨u₁, hu₁, h1⟩, vertexOf_rot_inv M d, Or.inr hf1⟩
    · by_cases h2 : u₂ = d
      · exact ⟨⟨u₁, hu₁, fun h ↦ hnb ⟨h, h2⟩⟩, (vertexOf_rot_inv M d).trans
          ((congrArg M.vertexOf h2.symm).trans (vertexOf_rot_inv M (M.edgeRev d))), Or.inr hf1⟩
      · exact ⟨⟨u₂, h2, hu₂⟩, vertexOf_rot_inv M (M.edgeRev d), Or.inl hf2⟩
  obtain ⟨w₀, _, hw₀f⟩ := hsurv d (Or.inl rfl)
  let fm : (M.deleteEdge d).Face := (M.deleteEdge d).faceOf w₀
  have hfm_iff (x : (M.deleteEdge d).D) : (M.deleteEdge d).faceOf x = fm ↔
      M.faceOf x.1 = M.faceOf d ∨ M.faceOf x.1 = M.faceOf (M.edgeRev d) := by
    rw [hface_eq x w₀]
    exact ⟨fun h ↦ h.elim (fun hx ↦ hw₀f.elim (fun hw ↦ Or.inl (hx.trans hw))
      (fun hw ↦ Or.inr (hx.trans hw))) And.left, fun hx ↦ Or.inr ⟨hx, hw₀f⟩⟩
  have hfm_deg : (M.deleteEdge d).faceDegree fm + 2 =
      M.faceDegree (M.faceOf d) + M.faceDegree (M.faceOf (M.edgeRev d)) := by
    have hc1 := card_deleteDart_filter_add_two d (fun x ↦ (M.deleteEdge d).faceOf x = fm)
      (fun z ↦ M.faceOf z = M.faceOf d ∨ M.faceOf z = M.faceOf (M.edgeRev d)) hfm_iff
      (Or.inl rfl) (Or.inr rfl)
    let e₂ : {z : M.D // M.faceOf z = M.faceOf d ∨ M.faceOf z = M.faceOf (M.edgeRev d)} ≃
        {z : M.D // M.faceOf z = M.faceOf d} ⊕ {z : M.D // M.faceOf z = M.faceOf (M.edgeRev d)} :=
      { toFun z := if h : M.faceOf z.1 = M.faceOf d then .inl ⟨z.1, h⟩
          else .inr ⟨z.1, z.2.resolve_left h⟩
        invFun | .inl z => ⟨z.1, Or.inl z.2⟩ | .inr z => ⟨z.1, Or.inr z.2⟩
        left_inv z := by dsimp only; split_ifs <;> rfl
        right_inv
          | .inl z => dite_eq_left z.2
          | .inr z => dite_eq_right fun h ↦ hface (h.symm.trans z.2) }
    have hc2 := Fintype.card_congr e₂
    simp only [Fintype.card_sum, Fintype.card_subtype, ← (M.deleteEdge d).faceDegree_def,
      ← M.faceDegree_def] at hc1 hc2; rw [hc1, hc2]
  have hother_deg (f' : (M.deleteEdge d).Face) (hne : f' ≠ fm) :
      ∃ x : (M.deleteEdge d).D, (M.deleteEdge d).faceOf x = f' ∧
        M.faceOf x.1 ≠ M.faceOf d ∧ M.faceOf x.1 ≠ M.faceOf (M.edgeRev d) ∧
        (M.deleteEdge d).faceDegree f' = M.faceDegree (M.faceOf x.1) := by
    obtain ⟨x, rfl⟩ := (M.deleteEdge d).faceOf_surjective f'
    have hnot : M.faceOf x.1 ≠ M.faceOf d ∧ M.faceOf x.1 ≠ M.faceOf (M.edgeRev d) :=
      not_or.mp fun h ↦ hne ((hfm_iff x).mpr h)
    refine ⟨x, rfl, hnot.1, hnot.2, faceDegree_deleteEdge_eq_of_avoid hnot.1 hnot.2 fun z ↦ ?_⟩
    rw [hface_eq z x]
    exact ⟨fun h ↦ h.elim id fun ⟨_, hx⟩ ↦ absurd hx (not_or.mpr hnot), Or.inl⟩
  by_cases hf0 : M.faceOf d = f₀ ∨ M.faceOf (M.edgeRev d) = f₀
  · refine ⟨fm, ⟨hpl₁, fun v' ↦ ?_⟩, fun f' hf' ↦ ?_⟩
    · obtain ⟨x₀, rfl⟩ := (M.deleteEdge d).vertexOf_surjective v'
      obtain ⟨z, hzv, hzf⟩ := M.incidentVertexFace_iff.mp (hM.2 (M.vertexOf x₀.1))
      by_cases hz : z = d ∨ z = M.edgeRev d
      · obtain ⟨y, hyv, hyf⟩ := hsurv z hz
        exact (M.deleteEdge d).incidentVertexFace_iff.mpr
          ⟨y, (vertexOf_deleteEdge_eq_iff M d y x₀).mpr (hyv.trans hzv), (hfm_iff y).mpr hyf⟩
      · push Not at hz; exact (M.deleteEdge d).incidentVertexFace_iff.mpr
          ⟨⟨z, hz⟩, (vertexOf_deleteEdge_eq_iff M d _ x₀).mpr hzv, (hfm_iff _).mpr
            (hf0.elim (fun h ↦ Or.inl (hzf.trans h.symm)) (fun h ↦ Or.inr (hzf.trans h.symm)))⟩
    · obtain ⟨x, rfl, h1, h2, hdeg⟩ := hother_deg f' hf'
      exact Or.inl ⟨M.faceOf x.1, fun h ↦ hf0.elim (fun h0 ↦ h1 (h.trans h0.symm))
        (fun h0 ↦ h2 (h.trans h0.symm)), h1, h2, hdeg⟩
  · push Not at hf0
    obtain ⟨z₀, hz₀f⟩ := M.faceOf_surjective f₀
    let z₀' : (M.deleteEdge d).D := ⟨z₀, fun h ↦ hf0.1 (hz₀f ▸ congrArg M.faceOf h.symm),
      fun h ↦ hf0.2 (hz₀f ▸ congrArg M.faceOf h.symm)⟩
    let f₀' : (M.deleteEdge d).Face := (M.deleteEdge d).faceOf z₀'
    have hf₀'_iff (x : (M.deleteEdge d).D) :
        (M.deleteEdge d).faceOf x = f₀' ↔ M.faceOf x.1 = f₀ := by
      rw [hface_eq x z₀']
      exact ⟨fun h ↦ h.elim (fun h' ↦ h'.trans hz₀f)
        fun ⟨_, h'⟩ ↦ absurd (hz₀f ▸ h') (not_or.mpr ⟨hf0.1.symm, hf0.2.symm⟩),
        fun h ↦ Or.inl (h.trans hz₀f.symm)⟩
    refine ⟨f₀', ⟨hpl₁, fun v' ↦ ?_⟩, fun f' hf' ↦ ?_⟩
    · obtain ⟨x₀, rfl⟩ := (M.deleteEdge d).vertexOf_surjective v'
      obtain ⟨z, hzv, hzf⟩ := M.incidentVertexFace_iff.mp (hM.2 (M.vertexOf x₀.1))
      exact (M.deleteEdge d).incidentVertexFace_iff.mpr
        ⟨⟨z, fun h ↦ hf0.1 (hzf ▸ congrArg M.faceOf h.symm),
          fun h ↦ hf0.2 (hzf ▸ congrArg M.faceOf h.symm)⟩,
          (vertexOf_deleteEdge_eq_iff M d _ x₀).mpr hzv, (hf₀'_iff _).mpr hzf⟩
    · by_cases hfm' : f' = fm
      · subst hfm'; exact Or.inr ⟨hf0.1, hf0.2, hfm_deg⟩
      · obtain ⟨x, rfl, h1, h2, hdeg⟩ := hother_deg f' hfm'
        exact Or.inl ⟨M.faceOf x.1, fun h ↦ hf' ((hf₀'_iff x).mpr h), h1, h2, hdeg⟩

/-- Every leaf dart (`M.rot d = d`) of an outerplane ribbon graph `M` with outer face `f₀` lies on
`f₀`. -/
theorem IsOuterplaneAt.faceOf_eq_of_rot_eq {M : RibbonGraph.{u}} {f₀ : M.Face}
    (hM : M.IsOuterplaneAt f₀) {d : M.D} (hd : M.rot d = d) : M.faceOf d = f₀ := by
  obtain ⟨x, hxv, hxf⟩ := M.incidentVertexFace_iff.mp (hM.2 (M.vertexOf d))
  exact ((M.vertexOf_eq_vertexOf_iff.mp hxv).symm.eq_of_left hd) ▸ hxf

/-- **Leaf edge peeling**: deleting a leaf edge `{d, M.edgeRev d}` (`M.rot d = d`) from an
outerplane ribbon graph `M` with at least `2` edges preserves outerplanarity, reduces the degree of
the outer face by `2`, and leaves every inner face degree unchanged. -/
theorem IsOuterplaneAt.isOuterplaneAt_deleteEdge_of_rot_eq {M : RibbonGraph.{u}}
    {f₀ : M.Face} (hM : M.IsOuterplaneAt f₀) (hE : 2 ≤ M.edgeCount) {d : M.D}
    (hd : M.rot d = d) :
    ∃ f₀' : (M.deleteEdge d).Face, (M.deleteEdge d).IsOuterplaneAt f₀' ∧
      (M.deleteEdge d).faceDegree f₀' + 2 = M.faceDegree f₀ ∧
      ∀ f' : (M.deleteEdge d).Face, f' ≠ f₀' →
        ∃ f : M.Face, f ≠ f₀ ∧ (M.deleteEdge d).faceDegree f' = M.faceDegree f := by
  classical
  have hpl₁ : (M.deleteEdge d).IsPlanar := hM.1.isPlanar_deleteEdge_of_rot_eq hE hd
  have hnd' : M.rot (M.edgeRev d) ≠ M.edgeRev d := not_rot_stabilize_edge_aux hM.1 d hE hd
  have hfd : M.faceOf d = f₀ := hM.faceOf_eq_of_rot_eq hd
  have hf_rev : M.facePerm (M.edgeRev d) = d :=
    (facePerm_edgeRev M d).trans (Equiv.Perm.inv_eq_iff_eq.mpr hd.symm)
  have hfd' : M.faceOf (M.edgeRev d) = f₀ :=
    (M.faceOf_facePerm (M.edgeRev d)).symm.trans ((congrArg M.faceOf hf_rev).trans hfd)
  let p := M.facePerm d
  have hp_ne_d : p ≠ d := fun h ↦ (M.edgeRev_ne d).symm (M.facePerm.injective (h.trans hf_rev.symm))
  have hp_ne_d' : p ≠ M.edgeRev d := fun h ↦ hnd'
    ((congrArg M.rot ((rot_inv_edgeRev M d).trans h)).symm.trans (perm_apply_inv M.rot _))
  have hfp_eq : (M.deleteEdge d).facePerm = skipPerm M.facePerm d (M.edgeRev d) := by
    ext x; apply Subtype.ext
    have hfp : ((M.deleteEdge d).facePerm x).1 =
        skipStep (M.facePerm * Equiv.swap d (M.edgeRev d)) d (M.edgeRev d) x.1 :=
      congrArg (fun σ : Equiv.Perm (M.DeleteDart d) ↦ (σ x).1) (M.facePerm_deleteEdge d)
    change ((M.deleteEdge d).facePerm x).1 = skipStep M.facePerm d (M.edgeRev d) x.1
    rw [hfp, skipStep_def, skipStep_def, Equiv.Perm.mul_apply,
      Equiv.swap_apply_of_ne_of_ne x.2.1 x.2.2]
    have hfx_ne_d : M.facePerm x.1 ≠ d := fun h ↦ x.2.2 (M.facePerm.injective (h.trans hf_rev.symm))
    by_cases hfx_eq : M.facePerm x.1 = M.edgeRev d
    · have hsw2 : (M.facePerm * Equiv.swap d (M.edgeRev d)) (M.facePerm x.1) = p := by
        rw [hfx_eq, Equiv.Perm.mul_apply, Equiv.swap_apply_right]
      have hffx : M.facePerm (M.facePerm x.1) = d := by rw [hfx_eq, hf_rev]
      rw [hsw2]; split_ifs <;> simp_all [p]
    · split_ifs <;> simp_all
  have hface_eq (x y : (M.deleteEdge d).D) :
      (M.deleteEdge d).faceOf x = (M.deleteEdge d).faceOf y ↔ M.faceOf x.1 = M.faceOf y.1 := by
    rw [(M.deleteEdge d).faceOf_eq_faceOf_iff, hfp_eq, M.faceOf_eq_faceOf_iff]
    exact sameCycle_skipPerm_iff M.facePerm d (M.edgeRev d) (x : M.DeleteDart d) y
  let p' : (M.deleteEdge d).D := ⟨p, hp_ne_d, hp_ne_d'⟩
  have hpf : M.faceOf p'.1 = f₀ := (M.faceOf_facePerm d).trans hfd
  let f₀' : (M.deleteEdge d).Face := (M.deleteEdge d).faceOf p'
  have hf₀'_iff (x : (M.deleteEdge d).D) :
      (M.deleteEdge d).faceOf x = f₀' ↔ M.faceOf x.1 = f₀ := by rw [hface_eq x p', hpf]
  refine ⟨f₀', ⟨hpl₁, fun v' ↦ ?_⟩, ?_, fun f' hf' ↦ ?_⟩
  · obtain ⟨x₀, rfl⟩ := (M.deleteEdge d).vertexOf_surjective v'
    obtain ⟨z, hzv, hzf⟩ := M.incidentVertexFace_iff.mp (hM.2 (M.vertexOf x₀.1))
    have hzd : z ≠ d := fun h ↦ x₀.2.1 ((M.vertexOf_eq_vertexOf_iff.mp
      (hzv.symm.trans (congrArg M.vertexOf h))).symm.eq_of_left hd).symm
    by_cases hzd' : z = M.edgeRev d
    · have hp_v : M.vertexOf p'.1 = M.vertexOf x₀.1 := by
        change M.vertexOf (M.facePerm d) = M.vertexOf x₀.1
        rw [← rot_inv_edgeRev]; exact (vertexOf_rot_inv M (M.edgeRev d)).trans (hzd' ▸ hzv)
      exact (M.deleteEdge d).incidentVertexFace_iff.mpr
        ⟨p', (vertexOf_deleteEdge_eq_iff M d p' x₀).mpr hp_v, rfl⟩
    · exact (M.deleteEdge d).incidentVertexFace_iff.mpr
        ⟨⟨z, hzd, hzd'⟩, (vertexOf_deleteEdge_eq_iff M d _ x₀).mpr hzv, (hf₀'_iff _).mpr hzf⟩
  · have hc := card_deleteDart_filter_add_two d (fun x ↦ (M.deleteEdge d).faceOf x = f₀')
      (fun z ↦ M.faceOf z = f₀) hf₀'_iff hfd hfd'
    rwa [Fintype.card_subtype, Fintype.card_subtype,
      ← (M.deleteEdge d).faceDegree_def, ← M.faceDegree_def] at hc
  · obtain ⟨x, rfl⟩ := (M.deleteEdge d).faceOf_surjective f'
    have hx0 : M.faceOf x.1 ≠ f₀ := fun h ↦ hf' ((hf₀'_iff x).mpr h)
    exact ⟨M.faceOf x.1, hx0, faceDegree_deleteEdge_eq_of_avoid
      (hfd ▸ hx0) (hfd' ▸ hx0) (fun z ↦ hface_eq z x)⟩

private theorem fiber_pigeonhole_add_one {α β : Type*} [Fintype α] [Fintype β]
    (φ : α → β) (hsurj : Function.Surjective φ)
    (hcard : Fintype.card α = Fintype.card β + 1) {a b : α} (hab : a ≠ b) (hφab : φ a = φ b)
    {u v : α} (huv : φ u = φ v) : u = v ∨ (u = a ∧ v = b) ∨ (u = b ∧ v = a) := by
  classical
  let φ' : {x : α // x ≠ a} → β := fun x ↦ φ x.1
  have hsurj' : Function.Surjective φ' := fun y ↦ by
    obtain ⟨z, hz⟩ := hsurj y
    exact if hza : z = a then ⟨⟨b, hab.symm⟩, hφab.symm.trans (hza ▸ hz)⟩ else ⟨⟨z, hza⟩, hz⟩
  have hcard' : Fintype.card {x : α // x ≠ a} = Fintype.card β := by
    have := Fintype.card_subtype_compl (fun x : α ↦ x = a); have := Fintype.card_subtype_eq a
    change Fintype.card {x : α // ¬ x = a} = Fintype.card β; omega
  have hinj' := ((Fintype.bijective_iff_surjective_and_card φ').mpr ⟨hsurj', hcard'⟩).1
  by_cases hua : u = a <;> by_cases hva : v = a
  · exact Or.inl (hua.trans hva.symm)
  · exact Or.inr (Or.inl ⟨hua, congrArg Subtype.val
      (hinj' (show φ' ⟨v, hva⟩ = φ' ⟨b, hab.symm⟩ from huv.symm.trans (hua ▸ hφab)))⟩)
  · exact Or.inr (Or.inr ⟨congrArg Subtype.val
      (hinj' (show φ' ⟨u, hua⟩ = φ' ⟨b, hab.symm⟩ from huv.trans (hva ▸ hφab))), hva⟩)
  · exact Or.inl (congrArg Subtype.val (hinj' (show φ' ⟨u, hua⟩ = φ' ⟨v, hva⟩ from huv)))

private theorem exists_extra_dart_of_parallel {M : RibbonGraph.{u}} {f₀ : M.Face}
    (hM : M.IsOuterplaneAt f₀) (hf2 : ∀ f : M.Face, 2 ≤ M.faceDegree f)
    (hf3 : ∀ f : M.Face, f ≠ f₀ → 3 ≤ M.faceDegree f)
    {d₁ d₂ : M.D} (hv12 : M.vertexOf d₁ = M.vertexOf d₂)
    (hv12' : M.vertexOf (M.edgeRev d₁) = M.vertexOf (M.edgeRev d₂))
    (h4 : ({d₁, M.edgeRev d₁, d₂, M.edgeRev d₂} : Finset M.D).card = 4) :
    ∃ d₀ : M.D, d₀ ≠ d₁ ∧ d₀ ≠ M.edgeRev d₁ ∧ d₀ ≠ d₂ ∧ d₀ ≠ M.edgeRev d₂ := by
  by_contra hnone; push Not at hnone
  have hsub : Finset.univ ⊆ ({d₁, M.edgeRev d₁, d₂, M.edgeRev d₂} : Finset M.D) := fun x _ ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have hE_eq2 : M.edgeCount = 2 := by
    have hle : Fintype.card M.D ≤ 4 :=
      Finset.card_univ (α := M.D) ▸ (Finset.card_le_card hsub).trans h4.le
    have : 4 ≤ Fintype.card M.D := h4 ▸ Finset.card_le_univ _
    have := M.two_mul_edgeCount; omega
  have hV_le2 : M.vertexCount ≤ 2 := by
    rw [M.vertexCount_def, ← Finset.card_univ]
    refine (Finset.card_le_card (s := Finset.univ)
      (t := ({M.vertexOf d₁, M.vertexOf (M.edgeRev d₁)} : Finset M.Vertex)) fun v _ ↦ ?_).trans
      Finset.card_le_two
    obtain ⟨x, rfl⟩ := M.vertexOf_surjective v; have hx := hsub (Finset.mem_univ x)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl | rfl | rfl <;> simp [hv12, hv12']
  have hχ2 : M.eulerChar = 2 := (M.isPlanar_iff_eulerChar_eq_two.mp hM.1).2
  rw [M.eulerChar_def, hE_eq2] at hχ2
  obtain ⟨f₁, hf1ne⟩ := Fintype.exists_ne_of_one_lt_card (by rw [← M.faceCount_def]; omega) f₀
  have hsumF := M.sum_faceDegree_eq_two_mul_edgeCount
  have hsplit := Finset.add_sum_erase Finset.univ (fun f ↦ M.faceDegree f) (Finset.mem_univ f₀)
  have hle_sum := Finset.single_le_sum (f := fun f : M.Face ↦ M.faceDegree f)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_erase.mpr ⟨hf1ne, Finset.mem_univ f₁⟩)
  have := hf2 f₀; have := hf3 f₁ hf1ne; omega

private theorem not_simple_exists_inner_bigon_or_monogon_aux :
    ∀ n : ℕ, ∀ (M : RibbonGraph.{u}) (f₀ : M.Face),
      M.edgeCount = n → M.IsOuterplaneAt f₀ → ¬ M.IsSimple →
      (∀ f : M.Face, 2 ≤ M.faceDegree f) → (∀ f : M.Face, f ≠ f₀ → 3 ≤ M.faceDegree f) →
      False := by
  intro n; induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro M f₀ hE_eq hM hns hf2 hf3
    have hno_loop := hM.isOuterplane.not_selfLoop_of_two_le_faceDegree hf2
    obtain ⟨d₁, d₂, hv12, hv12', hd12⟩ : ∃ d₁ d₂ : M.D, M.vertexOf d₁ = M.vertexOf d₂ ∧
        M.vertexOf (M.edgeRev d₁) = M.vertexOf (M.edgeRev d₂) ∧ d₁ ≠ d₂ := by
      rw [M.isSimple_iff] at hns; push Not at hns; exact hns hno_loop
    have h4 : ({d₁, M.edgeRev d₁, d₂, M.edgeRev d₂} : Finset M.D).card = 4 := by
      have h1 := (M.edgeRev_ne d₁).symm; have h5 := (M.edgeRev_ne d₂).symm
      have h2 : d₁ ≠ M.edgeRev d₂ := fun h ↦ hno_loop d₂ (hv12.symm.trans (congrArg M.vertexOf h))
      have h3 : M.edgeRev d₁ ≠ d₂ :=
        fun h ↦ hno_loop d₂ (hv12'.symm.trans (congrArg M.vertexOf h)).symm
      have h4' : M.edgeRev d₁ ≠ M.edgeRev d₂ := fun h ↦ hd12 (M.edgeRev.injective h)
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton] <;> simp [h1, h2, h3, h4', h5, hd12]
    have hE2 : 2 ≤ M.edgeCount := by
      have : 4 ≤ Fintype.card M.D := h4 ▸ Finset.card_le_univ _; have := M.two_mul_edgeCount; omega
    have hD_extra := exists_extra_dart_of_parallel hM hf2 hf3 hv12 hv12' h4
    have hrot_par : M.rot d₁ ≠ d₁ ∧ M.rot (M.edgeRev d₁) ≠ M.edgeRev d₁ ∧
        M.rot d₂ ≠ d₂ ∧ M.rot (M.edgeRev d₂) ≠ M.edgeRev d₂ :=
      ⟨fun h ↦ hd12 ((M.vertexOf_eq_vertexOf_iff.mp hv12).eq_of_left h),
       fun h ↦ hd12 (M.edgeRev.injective ((M.vertexOf_eq_vertexOf_iff.mp hv12').eq_of_left h)),
       fun h ↦ hd12 ((M.vertexOf_eq_vertexOf_iff.mp hv12).symm.eq_of_left h).symm,
       fun h ↦ hd12 (M.edgeRev.injective
         ((M.vertexOf_eq_vertexOf_iff.mp hv12').symm.eq_of_left h)).symm⟩
    have hstep {d : M.D} (h1 : d ≠ d₁) (h2 : d ≠ M.edgeRev d₁) (h3 : d ≠ d₂)
        (h4' : d ≠ M.edgeRev d₂) {f₀' : (M.deleteEdge d).Face}
        (hM₁ : (M.deleteEdge d).IsOuterplaneAt f₀')
        (hf3' : ∀ f' : (M.deleteEdge d).Face, f' ≠ f₀' → 3 ≤ (M.deleteEdge d).faceDegree f') :
        False := by
      have hd1_ok : d₁ ≠ d ∧ d₁ ≠ M.edgeRev d :=
        ⟨h1.symm, fun h ↦ h2 (by rw [h, M.edgeRev_apply_apply])⟩
      have hd2_ok : d₂ ≠ d ∧ d₂ ≠ M.edgeRev d :=
        ⟨h3.symm, fun h ↦ h4' (by rw [h, M.edgeRev_apply_apply])⟩
      have hns' : ¬ (M.deleteEdge d).IsSimple := by
        rw [(M.deleteEdge d).isSimple_iff]; rintro ⟨_, hinj⟩
        exact hd12 (congrArg Subtype.val (hinj ⟨d₁, hd1_ok⟩ ⟨d₂, hd2_ok⟩
          ((vertexOf_deleteEdge_eq_iff M d ⟨d₁, hd1_ok⟩ ⟨d₂, hd2_ok⟩).mpr hv12)
          ((vertexOf_deleteEdge_eq_iff M d ((M.deleteEdge d).edgeRev ⟨d₁, hd1_ok⟩)
            ((M.deleteEdge d).edgeRev ⟨d₂, hd2_ok⟩)).mpr hv12')))
      have hf2' (f' : (M.deleteEdge d).Face) : 2 ≤ (M.deleteEdge d).faceDegree f' := by
        by_cases hf'0 : f' = f₀'
        · let x₁ : (M.deleteEdge d).D := ⟨d₁, hd1_ok⟩
          have hneV : (M.deleteEdge d).vertexOf x₁ ≠
              (M.deleteEdge d).vertexOf ((M.deleteEdge d).edgeRev x₁) := by
            rw [ne_eq, vertexOf_deleteEdge_eq_iff, M.deleteEdge_edgeRev_apply]; exact hno_loop d₁
          have h2V : 2 ≤ (M.deleteEdge d).vertexCount :=
            (M.deleteEdge d).vertexCount_def ▸ Finset.card_pair hneV ▸ Finset.card_le_univ _
          exact hf'0 ▸ h2V.trans hM₁.vertexCount_le_faceDegree
        · have := hf3' f' hf'0; omega
      have hEd := M.edgeCount_deleteEdge_add_one d
      exact ih (M.deleteEdge d).edgeCount (by omega) (M.deleteEdge d) f₀' rfl hM₁ hns' hf2' hf3'
    by_cases hleaf : ∃ d : M.D, M.rot d = d
    · obtain ⟨d, hd⟩ := hleaf
      obtain ⟨f₀', hM₁, _, hf'_deg⟩ := hM.isOuterplaneAt_deleteEdge_of_rot_eq hE2 hd
      exact hstep (fun h ↦ hrot_par.1 (h ▸ hd)) (fun h ↦ hrot_par.2.1 (h ▸ hd))
        (fun h ↦ hrot_par.2.2.1 (h ▸ hd)) (fun h ↦ hrot_par.2.2.2 (h ▸ hd)) hM₁
        fun f' hf'0 ↦ by obtain ⟨f, hfne, hdeg⟩ := hf'_deg f' hf'0; rw [hdeg]; exact hf3 f hfne
    · push Not at hleaf
      by_cases hsep : ∃ d : M.D, (d ≠ d₁ ∧ d ≠ M.edgeRev d₁ ∧ d ≠ d₂ ∧ d ≠ M.edgeRev d₂) ∧
          M.faceOf d ≠ M.faceOf (M.edgeRev d)
      · obtain ⟨d, ⟨hne1, hne2, hne3, hne4⟩, hface⟩ := hsep
        obtain ⟨f₀', hM₁, hf'_deg⟩ :=
          hM.isOuterplaneAt_deleteEdge_of_faceOf_ne hE2 hface (hleaf d) (hleaf (M.edgeRev d))
        exact hstep hne1 hne2 hne3 hne4 hM₁ fun f' hf'0 ↦ by
          rcases hf'_deg f' hf'0 with ⟨f, hfne, _, _, hdeg⟩ | ⟨hf1, hf2', hdeg⟩
          · rw [hdeg]; exact hf3 f hfne
          · have := hf3 (M.faceOf d) hf1; have := hf3 (M.faceOf (M.edgeRev d)) hf2'; omega
      · push Not at hsep
        obtain ⟨d₀, hne1, hne2, hne3, hne4⟩ := hD_extra
        have hface_d0 : M.faceOf d₀ = M.faceOf (M.edgeRev d₀) := hsep d₀ ⟨hne1, hne2, hne3, hne4⟩
        let M₁ := M.deleteEdge d₀
        let d₁' : M₁.D := ⟨d₁, hne1.symm, fun h ↦ hne2 (by rw [h, M.edgeRev_apply_apply])⟩
        let d₂' : M₁.D := ⟨d₂, hne3.symm, fun h ↦ hne4 (by rw [h, M.edgeRev_apply_apply])⟩
        let c₁ : M₁.ConnectedComponent := M₁.componentOf d₁'
        have hc2_eq : M₁.componentOf d₂' = c₁ :=
          (componentOf_deleteEdge_eq_of_sameCycle_rot_aux M d₀
            (M.vertexOf_eq_vertexOf_iff.mp hv12)).symm
        have hcc2 := hM.1.componentCount_deleteEdge_of_bridge hE2 hface_d0 (hleaf d₀)
          (hleaf (M.edgeRev d₀))
        obtain ⟨c₂, hc₂ne⟩ := Fintype.exists_ne_of_one_lt_card
          (by rw [← M₁.componentCount_def, hcc2]; omega) c₁
        let K := compRG M₁ c₂
        have hK_ne (x : K.D) (y : M₁.D) (hy : M₁.componentOf y = c₁) : x.1.1 ≠ y.1 := fun h ↦
          hc₂ne (x.2.symm.trans ((congrArg M₁.componentOf (Subtype.ext h)).trans hy))
        have hall_K_face (x : K.D) : M.faceOf x.1.1 = M.faceOf (M.edgeRev x.1.1) :=
          hsep x.1.1 ⟨hK_ne x d₁' rfl, hK_ne x (M₁.edgeRev d₁') (M₁.componentOf_edgeRev d₁'),
            hK_ne x d₂' hc2_eq,
            hK_ne x (M₁.edgeRev d₂') ((M₁.componentOf_edgeRev d₂').trans hc2_eq)⟩
        have hfp_ne (z : M.D) : M.facePerm z ≠ z := fun h ↦ by
          have := (M.faceDegree_faceOf_eq_minimalPeriod z).trans
            (Function.minimalPeriod_eq_one_iff_isFixedPt.mpr h)
          have := hf2 (M.faceOf z); omega
        have hfp_rev_ne (z : M.D) : M.facePerm (M.edgeRev z) ≠ z := fun h ↦ hleaf z
          (Equiv.Perm.inv_eq_iff_eq.mp ((facePerm_edgeRev M z).symm.trans h)).symm
        let a₁ : M₁.D := ⟨M.facePerm d₀, hfp_ne d₀,
          fun h ↦ hfp_rev_ne (M.edgeRev d₀) (by rwa [M.edgeRev_apply_apply])⟩
        let b₁ : M₁.D := ⟨M.facePerm (M.edgeRev d₀), hfp_rev_ne d₀, hfp_ne (M.edgeRev d₀)⟩
        have hp1 : M.rot b₁.1 = d₀ :=
          (rot_facePerm M (M.edgeRev d₀)).trans (M.edgeRev_apply_apply d₀)
        have hcomp_ab : M₁.componentOf b₁ ≠ M₁.componentOf a₁ :=
          not_componentOf_deleteEdge_eq_of_bridge hM.1 hE2 hface_d0 (hleaf d₀)
            (hleaf (M.edgeRev d₀)) ⟨1, by rw [zpow_one]; exact hp1⟩
            ⟨1, by rw [zpow_one]; exact rot_facePerm M d₀⟩
        have hF1 : Fintype.card M₁.Face = Fintype.card M.Face + 1 := by
          rw [← M₁.faceCount_def, ← M.faceCount_def,
            faceCount_deleteEdge_of_bridge hM.1 hE2 hface_d0 (hleaf d₀) (hleaf (M.edgeRev d₀))]
        let φ : M₁.Face → M.Face := Quotient.lift (fun x : M₁.D ↦ M.faceOf x.1) fun _ _ hxy ↦
          Equiv.Perm.SameCycle.apply_eq_of_apply_eq (f := fun u : M₁.D ↦ M.faceOf u.1)
            hxy (faceOf_deleteEdge_facePerm_of_bridge hface_d0)
        have hφ_surj : Function.Surjective φ := fun f ↦ by
          by_cases hf : f = M.faceOf d₀
          · exact ⟨M₁.faceOf a₁, hf ▸ (M.faceOf_facePerm d₀)⟩
          · obtain ⟨z, rfl⟩ := M.faceOf_surjective f
            exact ⟨M₁.faceOf ⟨z, fun h ↦ hf (congrArg M.faceOf h),
              fun h ↦ hf ((congrArg M.faceOf h).trans hface_d0.symm)⟩, rfl⟩
        have hφ_ab : φ (M₁.faceOf a₁) = φ (M₁.faceOf b₁) :=
          ((M.faceOf_facePerm d₀).trans hface_d0).trans (M.faceOf_facePerm (M.edgeRev d₀)).symm
        have hcomp_pres {u v : M₁.D} (huv : M₁.faceOf u = M₁.faceOf v) :
            M₁.componentOf u = M₁.componentOf v :=
          (M₁.faceOf_eq_faceOf_iff.mp huv).apply_eq_of_apply_eq M₁.componentOf_facePerm
        have hfab_ne : M₁.faceOf a₁ ≠ M₁.faceOf b₁ := fun h ↦ hcomp_ab (hcomp_pres h).symm
        have hK_edgeRev (x : K.D) : K.faceOf (K.edgeRev x) = K.faceOf x := by
          apply faceOf_compRG_of_faceOf_eq
          have hxrev : (K.edgeRev x).1 = M₁.edgeRev x.1 := M₁.restrict_edgeRev_apply _ _ _ x
          have hφ_eq : φ (M₁.faceOf (K.edgeRev x).1) = φ (M₁.faceOf x.1) :=
            (congrArg M.faceOf (congrArg Subtype.val hxrev)).trans
              ((congrArg M.faceOf (M.deleteEdge_edgeRev_apply d₀ x.1)).trans (hall_K_face x).symm)
          rcases fiber_pigeonhole_add_one φ hφ_surj hF1 hfab_ne hφ_ab hφ_eq with
            h | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact h
          · exact absurd ((hcomp_pres h2).symm.trans ((M₁.componentOf_edgeRev x.1).symm.trans
              ((congrArg M₁.componentOf hxrev).symm.trans (hcomp_pres h1)))) hcomp_ab
          · exact absurd ((hcomp_pres h1).symm.trans ((congrArg M₁.componentOf hxrev).trans
              ((M₁.componentOf_edgeRev x.1).trans (hcomp_pres h2)))) hcomp_ab
        have hK_rot (x : K.D) : K.faceOf (K.rot x) = K.faceOf x := by
          have hkr : K.edgeRev (K.facePerm⁻¹ x) = K.rot x := by rw [← rot_facePerm, perm_apply_inv]
          rw [← hkr, hK_edgeRev, ← K.faceOf_facePerm (K.facePerm⁻¹ x), perm_apply_inv]
        have hKconn : K.IsConnected := isConnected_compRG M₁ c₂
        have hpres : ∀ g ∈ K.monodromyGroup, ∀ x : K.D, K.faceOf (g x) = K.faceOf x := fun g hg ↦ by
          refine Subgroup.closure_induction (p := fun τ _ ↦ ∀ x : K.D, K.faceOf (τ x) = K.faceOf x)
            ?_ (fun _ ↦ rfl) (fun _ _ _ _ h1 h2 x ↦ (h1 _).trans (h2 x))
            (fun τ _ ih x ↦ (ih _).symm.trans (congrArg K.faceOf (perm_apply_inv τ x)))
            (K.monodromyGroup_def ▸ hg)
          rintro ρ (rfl | rfl) <;> [exact hK_rot; exact hK_edgeRev]
        obtain ⟨z₀⟩ := (K.isConnected_iff.mp hKconn).1
        have hKF1 : K.faceCount = 1 := by
          rw [K.faceCount_def, ← Nat.card_eq_fintype_card, Nat.card_eq_one_iff_unique]
          refine ⟨⟨fun f₁ f₂ ↦ ?_⟩, ⟨K.faceOf z₀⟩⟩
          obtain ⟨x₁, rfl⟩ := K.faceOf_surjective f₁; obtain ⟨x₂, rfl⟩ := K.faceOf_surjective f₂
          obtain ⟨g, hg⟩ := (K.isConnected_iff.mp hKconn).2.exists_smul_eq x₁ x₂
          exact (hpres g.1 g.2 x₁).symm.trans (congrArg K.faceOf hg)
        have hKF2 : 2 ≤ K.faceCount := two_le_faceCount_compRG_deleteEdge_of_bridge hM.1 hE2
          (fun _ ↦ two_le_vertexDegree_of_rot_ne fun d _ ↦ hleaf d) hface_d0 c₂
        omega

/-- **Inner bigon or monogon dichotomy**: every non-simple outerplane ribbon graph `(M, f₀)` has
either a face of degree `1` (a monogon) or an inner face `f ≠ f₀` of degree `2` (an inner bigon). -/
theorem IsOuterplaneAt.exists_inner_bigon_or_monogon_of_not_isSimple {M : RibbonGraph.{u}}
    {f₀ : M.Face} (hM : M.IsOuterplaneAt f₀) (hns : ¬ M.IsSimple) :
    (∃ f : M.Face, M.faceDegree f = 1) ∨ ∃ f : M.Face, f ≠ f₀ ∧ M.faceDegree f = 2 := by
  by_contra hnone; push Not at hnone
  have hf2 : ∀ f : M.Face, 2 ≤ M.faceDegree f := fun f ↦ by
    have := M.one_le_faceDegree f; have := hnone.1 f; omega
  have hf3 : ∀ f : M.Face, f ≠ f₀ → 3 ≤ M.faceDegree f := fun f hne ↦ by
    have := hf2 f; have := hnone.2 f hne; omega
  exact not_simple_exists_inner_bigon_or_monogon_aux M.edgeCount M f₀ rfl hM hns hf2 hf3

end Structure

/-! ### Part 4: Non-Vacuity and Separation Witnesses -/

section Witnesses

private theorem subsingleton_planarBouquet_vertex : Subsingleton planarBouquet.Vertex := by
  rw [← Fintype.card_le_one_iff_subsingleton, ← planarBouquet.vertexCount_def,
    vertexCount_planarBouquet]

/-- `planarBouquet` is outerplane at `planarBouquet.faceOf 0`. -/
theorem isOuterplaneAt_planarBouquet :
    planarBouquet.IsOuterplaneAt (planarBouquet.faceOf (0 : Fin 4)) := by
  have := subsingleton_planarBouquet_vertex
  exact ⟨isPlanar_planarBouquet, fun _ ↦
    planarBouquet.incidentVertexFace_iff.mpr ⟨(0 : Fin 4), Subsingleton.elim _ _, rfl⟩⟩

/-- `planarBouquet` is outerplane. -/
theorem isOuterplane_planarBouquet : planarBouquet.IsOuterplane :=
  isOuterplaneAt_planarBouquet.isOuterplane

/-- The underlying simple graph of `planarBouquet` is outerplanar. -/
theorem isOuterplanar_toSimpleGraph_planarBouquet : planarBouquet.toSimpleGraph.IsOuterplanar :=
  isOuterplane_planarBouquet.isOuterplanar_toSimpleGraph

/-- `planarBouquet` is not simple (its edges are self-loops). -/
theorem not_isSimple_planarBouquet : ¬ planarBouquet.IsSimple := by
  rw [planarBouquet.isSimple_iff]; rintro ⟨hno, _⟩
  have := subsingleton_planarBouquet_vertex; exact hno (0 : Fin 4) (Subsingleton.elim _ _)

/-- `planarBouquet` exhibits a monogon face of degree `1` (`planarBouquet.faceOf 1`). -/
theorem faceDegree_planarBouquet_one :
    planarBouquet.faceDegree (planarBouquet.faceOf (1 : Fin 4)) = 1 := by
  let d1 : planarBouquet.D := (1 : Fin 4)
  rw [planarBouquet.faceDegree_faceOf_eq_minimalPeriod d1,
    Function.minimalPeriod_eq_one_iff_isFixedPt, planarBouquet.facePerm_eq_rot_inv_mul_edgeRev]; rfl

/-- The underlying simple graph of `planarTetrahedron` contains `K₄` as an induced subgraph and is
therefore not outerplanar. -/
theorem not_isOuterplanar_toSimpleGraph_planarTetrahedron :
    ¬ planarTetrahedron.toSimpleGraph.IsOuterplanar := by
  let vfun : Fin 12 → Fin 4 := fun d ↦ ⟨d.val / 3, by omega⟩
  let toFin : planarTetrahedron.Vertex → Fin 4 := Quotient.lift vfun fun _ _ hab ↦
    hab.apply_eq_of_apply_eq (by decide : ∀ x : Fin 12, vfun (planarTetrahedron.rot x) = vfun x)
  let g : Fin 4 → planarTetrahedron.Vertex := fun i ↦
    planarTetrahedron.vertexOf (⟨3 * i.val, by omega⟩ : Fin 12)
  have hginj : Function.Injective g := fun i j hij ↦ Fin.ext (by
    have hv := congrArg (fun v ↦ (toFin v).val) hij
    change (3 * i.val) / 3 = (3 * j.val) / 3 at hv; omega)
  have hv (a b : Fin 12) (hab : a.val / 3 = b.val / 3) :
      planarTetrahedron.vertexOf a = planarTetrahedron.vertexOf b := by
    have hpow (x : Fin 12) :
        planarTetrahedron.vertexOf x = planarTetrahedron.vertexOf ⟨3 * (x.val / 3), by omega⟩ :=
      planarTetrahedron.vertexOf_eq_vertexOf_iff.mpr (by
        fin_cases x <;> first | exact ⟨0, rfl⟩ | exact ⟨1, by rw [zpow_one]; rfl⟩ |
          exact ⟨-1, by rw [zpow_neg_one]; rfl⟩)
    exact (hpow a).trans ((congrArg planarTetrahedron.vertexOf (Fin.ext (by simp [hab]))).trans
      (hpow b).symm)
  have hedge : ∀ i j : Fin 4, i ≠ j → ∃ d : Fin 12,
      d.val / 3 = i.val ∧ (planarTetrahedron.edgeRev d).val / 3 = j.val := by decide
  let emb : SimpleGraph.completeGraph (Fin 4) ↪g planarTetrahedron.toSimpleGraph :=
    { toFun := g, inj' := hginj, map_rel_iff' := fun {i j} ↦ by
        rw [SimpleGraph.completeGraph_eq_top, SimpleGraph.top_adj,
          planarTetrahedron.toSimpleGraph_adj]
        refine ⟨fun ⟨hne, _⟩ h ↦ hne (congrArg g h), fun hne ↦ ⟨hginj.ne hne, ?_⟩⟩
        obtain ⟨d, hd1, hd2⟩ := hedge i j hne
        exact ⟨d, hv _ _ (by change _ = (3 * i.val) / 3; omega),
          hv _ _ (by change _ = (3 * j.val) / 3; omega)⟩ }
  exact fun h ↦ SimpleGraph.not_isOuterplanar_completeGraph_fin4 (emb.isOuterplanar h)

/-- `planarTetrahedron` is simple and planar yet is not outerplane. -/
theorem not_isOuterplane_planarTetrahedron : ¬ planarTetrahedron.IsOuterplane :=
  fun h ↦ not_isOuterplanar_toSimpleGraph_planarTetrahedron h.isOuterplanar_toSimpleGraph

end Witnesses

end PaperLib.RibbonGraph
