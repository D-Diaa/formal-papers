module

public import PaperLib.Geometry.ScatteringDiagram.PathProduct

import TauCeti.Data.Finset.Sort

/-!
# Scattering Diagram Equivalence, Generic Path Avoidance, and Elementary Wall Moves
Generic endpoint density and two-segment singular-locus avoidance via codimension-two polyhedral
covers and the Baire category theorem, equivalence of scattering diagrams, agreement of ordered
segment and polygonal path products across equivalent diagrams, Kontsevich--Soibelman consistency
predicates, and elementary wall moves (coorientation reversal, zero-wall deletion, and merging
collinear walls).

## Main declarations
* `TauCeti.ScatteringDiagram.Equivalent`, `TauCeti.ScatteringDiagram.IsConsistentAtOrder`,
  `TauCeti.ScatteringDiagram.IsConsistent`, `TauCeti.ScatteringDiagram.Equivalent.instEquivalence`
* `TauCeti.ScatteringDiagram.exists_finite_orderSingularLocus_cover_codim_two`,
  `TauCeti.ScatteringDiagram.isGδ_compl_iUnion_orderSupport`,
  `TauCeti.ScatteringDiagram.dense_compl_iUnion_orderSupport`,
  `TauCeti.ScatteringDiagram.exists_mem_open_isOrderAdmissiblePath_two_segment`
* `TauCeti.ScatteringDiagram.Equivalent.trans`,
  `TauCeti.ScatteringDiagram.Equivalent.orderSegmentProduct_eq`,
  `TauCeti.ScatteringDiagram.Equivalent.orderPathProduct_eq`,
  `TauCeti.ScatteringDiagram.Equivalent.pathProduct_eq`
* `TauCeti.ScatteringDiagram.reverseCoorientation_equivalent`,
  `TauCeti.ScatteringDiagram.deleteZeroWalls_equivalent`,
  `TauCeti.ScatteringDiagram.mergePair_equivalent`,
  `TauCeti.ScatteringDiagram.mergeAt_equivalent`,
  `TauCeti.exists_planar_equivalent_and_inequivalent_scatteringDiagram`
-/

@[expose] public section

open Set Filter Topology

namespace TauCeti

namespace ScatteringDiagram

/-! ### 1. Generic Endpoint Density and Two-Segment Avoidance -/

section GenericAvoidance
variable {J : Type*} {Γ : Type} [AddCommMonoid Γ] [DecidableEq Γ] {Λ V R L : Type*}
  [AddCommGroup Λ] [NormedAddCommGroup V] [NormedSpace ℝ V] [CommRing R]
  [LieRing L] [LieAlgebra R L] {i : Λ →+ V} {ρ : Γ →+ Λ}
  {ℒ : Γ → Submodule R L} [GradedLieAlgebra ℒ] {d : PositiveDegrees Γ} [IsPositiveGrading d ℒ]
  {hi : Toric.IsIntegralLattice i} {H : DirectedWallSpaces ρ ℒ}
private lemma dense_compl_proper_affineSubspace {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (S : AffineSubspace ℝ E) (hne : S ≠ ⊤) : Dense ((S : Set E)ᶜ) := by
  rw [dense_iff_inter_open]
  rintro U hU ⟨u, hu⟩
  by_contra! hdisj
  have hsub : U ⊆ (S : Set E) := fun x hx ↦
    by_contra fun hxS ↦ Set.notMem_empty x (hdisj ▸ ⟨hx, hxS⟩)
  have huS : u ∈ S := hsub hu
  have hint_dir : (interior (S.direction : Set E)).Nonempty := by
    refine ⟨0, mem_interior_iff_mem_nhds.mpr ?_⟩
    have hcont : Continuous (fun v : E ↦ v + u) := continuous_id.add continuous_const
    have hnhds : (fun v : E ↦ v + u) ⁻¹' U ∈ 𝓝 (0 : E) :=
      hcont.continuousAt.preimage_mem_nhds (by simpa using hU.mem_nhds hu)
    filter_upwards [hnhds] with v hv
    simpa [vsub_eq_sub] using S.vsub_mem_direction (hsub hv) huS
  exact hne ((AffineSubspace.direction_eq_top_iff_of_nonempty ⟨u, huS⟩).mp
    (S.direction.eq_top_of_nonempty_interior' hint_dir))

private lemma dense_compl_finite_affineSubspace {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {ι : Type*} [Finite ι]
    (S : ι → AffineSubspace ℝ E) (hne : ∀ a, S a ≠ ⊤) :
    Dense (Set.univ \ ⋃ a, (S a : Set E)) := by
  have heq : (Set.univ \ ⋃ a, (S a : Set E)) = ⋂ a, ((S a : Set E)ᶜ) := by ext x; simp
  rw [heq]
  exact dense_iInter_of_isOpen (fun a ↦ (S a).isClosed_of_finiteDimensional.isOpen_compl)
    fun a ↦ dense_compl_proper_affineSubspace (S a) (hne a)

private lemma exists_mem_open_notMem_finite_affineSubspace {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {ι : Type*} [Finite ι]
    (S : ι → AffineSubspace ℝ E) (hne : ∀ a, S a ≠ ⊤) {U : Set E} (hU : IsOpen U)
    (hUne : U.Nonempty) : ∃ z ∈ U, ∀ a, z ∉ S a := by
  obtain ⟨z, hzU, hzS⟩ := (dense_compl_finite_affineSubspace S hne).inter_open_nonempty U hU hUne
  exact ⟨z, hzU, fun a hza ↦ hzS.2 (Set.mem_iUnion.mpr ⟨a, hza⟩)⟩

private lemma exists_mem_open_affineSubspace_notMem_proper {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (W : AffineSubspace ℝ E) {ι : Type*} [Finite ι]
    (S : ι → AffineSubspace ℝ E)
    (hproper : ∀ a, Module.finrank ℝ (W ⊓ S a).direction < Module.finrank ℝ W.direction)
    {U : Set E} (hU : IsOpen U) {p : E} (hpW : p ∈ W) (hpU : p ∈ U) :
    ∃ p' ∈ (W : Set E) ∩ U, ∀ a, p' ∉ S a := by
  let φ : W.direction →ᵃ[ℝ] E :=
    W.direction.subtype.toAffineMap + AffineMap.const ℝ W.direction p
  let T : ι → AffineSubspace ℝ W.direction := fun a ↦ (S a).comap φ
  have hT_ne : ∀ a, T a ≠ ⊤ := fun a htop ↦ by
    rcases (T a : Set W.direction).eq_empty_or_nonempty with hemp | ⟨v₀, hv₀⟩
    · rw [htop] at hemp; exact Set.notMem_empty (0 : W.direction) (hemp ▸ trivial)
    · have hp₀W : (v₀ : E) + p ∈ W := AffineSubspace.vadd_mem_of_mem_direction v₀.2 hpW
      have hp₀S : (v₀ : E) + p ∈ S a := hv₀
      have hle_dir : W.direction ≤ (W ⊓ S a).direction := fun w hw ↦ by
        have hwT : v₀ + ⟨w, hw⟩ ∈ T a := by rw [htop]; trivial
        have hwS : ((v₀ + ⟨w, hw⟩ : W.direction) : E) + p ∈ S a := hwT
        have hwW : ((v₀ + ⟨w, hw⟩ : W.direction) : E) + p ∈ W :=
          AffineSubspace.vadd_mem_of_mem_direction (v₀ + ⟨w, hw⟩).2 hpW
        simpa [vsub_eq_sub, Submodule.coe_add] using
          (W ⊓ S a).vsub_mem_direction ⟨hwW, hwS⟩ ⟨hp₀W, hp₀S⟩
      exact (not_le_of_gt (hproper a)) (Submodule.finrank_mono hle_dir)
  let U_dir : Set W.direction := (fun v : W.direction ↦ (v : E) + p) ⁻¹' U
  have hU_open : IsOpen U_dir := hU.preimage (continuous_subtype_val.add continuous_const)
  obtain ⟨v, hvU, hvT⟩ := exists_mem_open_notMem_finite_affineSubspace T hT_ne hU_open
    ⟨0, by simpa [U_dir] using hpU⟩
  exact ⟨(v : E) + p, ⟨AffineSubspace.vadd_mem_of_mem_direction v.2 hpW, hvU⟩, hvT⟩

private lemma affineSpan_insert_ne_top_of_codim_two [FiniteDimensional ℝ V] (x₀ : V)
    (A : AffineSubspace ℝ V) (hA : Module.finrank ℝ A.direction + 1 < Module.finrank ℝ V) :
    affineSpan ℝ (insert x₀ (A : Set V)) ≠ ⊤ := by
  intro htop
  have hdim_top : Module.finrank ℝ (affineSpan ℝ (insert x₀ (A : Set V))).direction =
      Module.finrank ℝ V := by rw [htop, AffineSubspace.direction_top, finrank_top]
  rcases (A : Set V).eq_empty_or_nonempty with hemp | ⟨a, ha⟩
  · have hins : insert x₀ (A : Set V) = {x₀} := by ext y; simp [hemp]
    rw [hins, direction_affineSpan, vectorSpan_singleton, finrank_bot] at hdim_top; omega
  · have hdir : (affineSpan ℝ (insert x₀ (A : Set V))).direction ≤
        A.direction ⊔ Submodule.span ℝ {x₀ - a} := by
      rw [direction_affineSpan, vectorSpan_def, Submodule.span_le]
      rintro v ⟨u, hu, w, hw, rfl⟩
      change u - w ∈ A.direction ⊔ Submodule.span ℝ {x₀ - a}
      rcases Set.mem_insert_iff.mp hu with rfl | huA <;>
        rcases Set.mem_insert_iff.mp hw with rfl | hwA
      · simp
      · rw [show u - w = (a - w) + (u - a) by abel]
        exact Submodule.add_mem_sup (A.vsub_mem_direction ha hwA) (Submodule.subset_span rfl)
      · rw [show u - w = (u - a) - (w - a) by abel]
        exact sub_mem (Submodule.mem_sup_left (A.vsub_mem_direction huA ha))
          (Submodule.mem_sup_right (Submodule.subset_span rfl))
      · exact Submodule.mem_sup_left (A.vsub_mem_direction huA hwA)
    have hle1 := Submodule.finrank_mono hdir
    have hle2 := Submodule.finrank_sup_add_finrank_inf_eq A.direction (Submodule.span ℝ {x₀ - a})
    have hle3 : Module.finrank ℝ (Submodule.span ℝ {x₀ - a}) ≤ 1 := by
      simpa using finrank_span_le_card ({x₀ - a} : Set V)
    omega

/-- At every cutoff `k`, `D.orderSingularLocus k` is closed in `V`. -/
theorem isClosed_orderSingularLocus (D : ScatteringDiagram J d hi H) (k : ℕ) :
    IsClosed (D.orderSingularLocus k) := by
  let _ := hi.finiteDimensional
  rw [D.orderSingularLocus_def, activeSingularSupport_def]
  exact isClosed_singularSupport _ fun j ↦ (D.wall j.1).isClosed_carrier

/-- `D.orderSingularLocus k` is covered by finitely many affine subspaces of codimension `≥ 2`. -/
theorem exists_finite_orderSingularLocus_cover_codim_two (D : ScatteringDiagram J d hi H)
    (k : ℕ) :
    ∃ S : Finset (AffineSubspace ℝ V),
      D.orderSingularLocus k ⊆ ⋃ A ∈ S, (A : Set V) ∧
      ∀ A ∈ S, Module.finrank ℝ A.direction + 1 < Module.finrank ℝ V := by
  let _ := hi.finiteDimensional
  rw [D.orderSingularLocus_def, activeSingularSupport_def]
  exact exists_finite_singularSupport_cover _
    (fun j ↦ (D.wall j.1).isConvexPolyhedron_carrier) (fun j ↦ (D.wall j.1).codim_one)

/-- At every cutoff `k`, `D.orderSupport k` is closed in `V`. -/
theorem isClosed_orderSupport (D : ScatteringDiagram J d hi H) (k : ℕ) :
    IsClosed (D.orderSupport k) :=
  isClosed_activeWallSupport hi (D.activeIndices k) fun j _ ↦ (D.wall j).polyhedron_carrier

/-- The complement `V \ ⋃ k, D.orderSupport k` of all finite-order supports is a `G_δ` subset. -/
theorem isGδ_compl_iUnion_orderSupport (D : ScatteringDiagram J d hi H) :
    IsGδ (Set.univ \ ⋃ k : ℕ, D.orderSupport k) := by
  rw [show (Set.univ \ ⋃ k : ℕ, D.orderSupport k) = ⋂ k : ℕ, (D.orderSupport k)ᶜ by ext; simp]
  exact IsGδ.iInter_of_isOpen fun k ↦ (D.isClosed_orderSupport k).isOpen_compl

/-- The generic endpoint locus `V \ ⋃ k, D.orderSupport k` is dense in `V`. -/
theorem dense_compl_iUnion_orderSupport (D : ScatteringDiagram J d hi H) :
    Dense (Set.univ \ ⋃ k : ℕ, D.orderSupport k) := by
  let _ := hi.finiteDimensional
  rw [show (Set.univ \ ⋃ k : ℕ, D.orderSupport k) = ⋂ k : ℕ, (D.orderSupport k)ᶜ by ext; simp]
  refine dense_iInter_of_isOpen (fun k ↦ (D.isClosed_orderSupport k).isOpen_compl) fun k ↦ ?_
  refine Dense.mono (fun p hp hsupp ↦ ?_)
    (dense_compl_finite_affineSubspace
      (fun j : D.activeIndices k ↦ affineSpan ℝ (D.wall j.1).carrier)
      fun j ↦ (D.wall j.1).affineSpan_ne_top)
  obtain ⟨j, hj, hpj⟩ := D.mem_orderSupport_iff.mp hsupp
  exact hp.2 (Set.mem_iUnion.mpr ⟨⟨j, hj⟩, subset_affineSpan ℝ _ hpj⟩)

/-- **Two-segment generic avoidance**: for any cutoff `k`, any endpoints
`x, y ∉ D.orderSupport k`, and any nonempty open set `U ⊆ V`, there exists `z ∈ U` such that
`[x, z, y]` is an order-`k` admissible polygonal path from `x` to `y`. -/
theorem exists_mem_open_isOrderAdmissiblePath_two_segment (D : ScatteringDiagram J d hi H)
    (k : ℕ) {x y : V} (hx : x ∉ D.orderSupport k) (hy : y ∉ D.orderSupport k)
    {U : Set V} (hU : IsOpen U) (hUne : U.Nonempty) :
    ∃ z ∈ U, D.IsOrderAdmissiblePath k [x, z, y] := by
  let _ := hi.finiteDimensional
  obtain ⟨S, hScover, hScodim⟩ := D.exists_finite_orderSingularLocus_cover_codim_two k
  let idx := (D.activeIndices k ⊕ (Bool × D.activeIndices k)) ⊕ (Bool × S)
  let bad : idx → AffineSubspace ℝ V := Sum.elim
    (Sum.elim (fun j ↦ affineSpan ℝ (D.wall j.1).carrier)
      (fun ⟨b, j⟩ ↦ AffineSubspace.mk' (if b then x else y)
        (LinearMap.ker (hi.realCharacter (D.wall j.1).normal))))
    (fun ⟨b, A⟩ ↦ affineSpan ℝ (insert (if b then x else y) (A.1 : Set V)))
  have hbad_ne_top : ∀ a : idx, bad a ≠ ⊤ := by
    rintro ((j | ⟨b, j⟩) | ⟨b, A⟩)
    · exact (D.wall j.1).affineSpan_ne_top
    · refine AffineSubspace.ne_top_of_finrank_direction_add_one_eq _ ?_
      change Module.finrank ℝ (AffineSubspace.mk' (if b then x else y)
        (LinearMap.ker (hi.realCharacter (D.wall j.1).normal))).direction + 1 = Module.finrank ℝ V
      rw [AffineSubspace.direction_mk', ← (D.wall j.1).direction_affineSpan]
      exact (D.wall j.1).codim_one
    · exact affineSpan_insert_ne_top_of_codim_two _ A.1 (hScodim A.1 A.2)
  obtain ⟨z, hzU, hz_not⟩ := exists_mem_open_notMem_finite_affineSubspace bad hbad_ne_top hU hUne
  have hz_supp : z ∉ D.orderSupport k := fun hsupp ↦ by
    obtain ⟨j, hj, hzj⟩ := D.mem_orderSupport_iff.mp hsupp
    exact hz_not (Sum.inl (Sum.inl ⟨j, hj⟩)) (subset_affineSpan ℝ _ hzj)
  have hseg1 : D.IsOrderAdmissibleSegment k x z := by
    refine ⟨hx, hz_supp, fun t _ hsing ↦ ?_, fun _ _ j hj _ hzero ↦ ?_⟩
    · obtain ⟨A, hAS, htA⟩ := Set.mem_iUnion₂.mp (hScover hsing)
      have ht0 : t ≠ 0 := by
        rintro rfl; rw [AffineMap.lineMap_apply_zero] at hsing
        exact hx (D.orderSingularLocus_subset_orderSupport k hsing)
      have hz_eq : z = AffineMap.lineMap x (AffineMap.lineMap x z t) t⁻¹ := by
        simp [AffineMap.lineMap_apply_module', smul_smul, inv_mul_cancel₀ ht0]
      apply hz_not (Sum.inr (true, ⟨A, hAS⟩)); rw [hz_eq]
      exact AffineMap.lineMap_mem t⁻¹
        (subset_affineSpan ℝ _ (Set.mem_insert x _))
        (subset_affineSpan ℝ _ (Set.mem_insert_of_mem x htA))
    · exact hz_not (Sum.inl (Sum.inr (true, ⟨j, hj⟩)))
        (by simpa [bad, AffineSubspace.mem_mk', vsub_eq_sub] using hzero)
  have hseg2 : D.IsOrderAdmissibleSegment k z y := by
    refine ⟨hz_supp, hy, fun t _ hsing ↦ ?_, fun _ _ j hj _ hzero ↦ ?_⟩
    · obtain ⟨A, hAS, htA⟩ := Set.mem_iUnion₂.mp (hScover hsing)
      have ht1 : 1 - t ≠ 0 := fun h1t ↦ by
        have ht_eq : t = 1 := by linarith
        subst ht_eq; rw [AffineMap.lineMap_apply_one] at hsing
        exact hy (D.orderSingularLocus_subset_orderSupport k hsing)
      have hz_eq : z = AffineMap.lineMap y (AffineMap.lineMap z y t) (1 - t)⁻¹ := by
        rw [AffineMap.lineMap_apply_module', AffineMap.lineMap_apply_module']
        match_scalars <;> (field_simp; ring)
      apply hz_not (Sum.inr (false, ⟨A, hAS⟩)); rw [hz_eq]
      exact AffineMap.lineMap_mem (1 - t)⁻¹
        (subset_affineSpan ℝ _ (Set.mem_insert y _))
        (subset_affineSpan ℝ _ (Set.mem_insert_of_mem y htA))
    · apply hz_not (Sum.inl (Sum.inr (false, ⟨j, hj⟩)))
      have hzy : hi.realCharacter (D.wall j).normal (z - y) = 0 := by
        rw [show z - y = -(y - z) by abel, map_neg, hzero, neg_zero]
      simpa [bad, AffineSubspace.mem_mk', vsub_eq_sub] using hzy
  exact ⟨z, hzU, D.isOrderAdmissiblePath_cons_cons.mpr
    ⟨hseg1, D.isOrderAdmissiblePath_cons_cons.mpr
      ⟨hseg2, D.isOrderAdmissiblePath_singleton.mpr hy⟩⟩⟩
end GenericAvoidance

/-! ### 2. Diagram Equivalence, Consistency, and Elementary Wall Moves -/

section EquivalenceBasic
variable {J J₁ J₂ J₃ : Type*} {Γ : Type} [AddCommMonoid Γ] [DecidableEq Γ]
  {Λ V R L : Type*} [AddCommGroup Λ] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [CommRing R] [LieRing L] [LieAlgebra R L] {i : Λ →+ V} {ρ : Γ →+ Λ}
  {ℒ : Γ → Submodule R L} [GradedLieAlgebra ℒ] {d : PositiveDegrees Γ} [IsPositiveGrading d ℒ]
  {hi : Toric.IsIntegralLattice i} {H : DirectedWallSpaces ρ ℒ}
/-- Equivalence `𝔇₁ ≡ 𝔇₂` of two scattering diagrams (allowing distinct wall index types): at
every truncation order `k`, every point `p ∉ Sing_{≤ k}(𝔇₁) ∪ Sing_{≤ k}(𝔇₂)`, and every velocity
`v` transverse to all active walls of `𝔇₁` and `𝔇₂` through `p`, the local wall-crossing elements
coincide. -/
def Equivalent (D₁ : ScatteringDiagram J₁ d hi H) (D₂ : ScatteringDiagram J₂ d hi H) : Prop :=
  ∀ (k : ℕ) (p : V), p ∉ D₁.orderSingularLocus k ∪ D₂.orderSingularLocus k →
    ∀ v : V,
      (∀ j ∈ D₁.activeIndices k, p ∈ (D₁.wall j).carrier →
        hi.realCharacter (D₁.wall j).normal v ≠ 0) →
      (∀ j ∈ D₂.activeIndices k, p ∈ (D₂.wall j).carrier →
        hi.realCharacter (D₂.wall j).normal v ≠ 0) →
      D₁.localWallCrossing k p v = D₂.localWallCrossing k p v

/-- Definitional unfolding of `ScatteringDiagram.Equivalent`. -/
theorem equivalent_def (D₁ : ScatteringDiagram J₁ d hi H) (D₂ : ScatteringDiagram J₂ d hi H) :
    D₁.Equivalent D₂ ↔
      ∀ (k : ℕ) (p : V), p ∉ D₁.orderSingularLocus k ∪ D₂.orderSingularLocus k →
        ∀ v : V,
          (∀ j ∈ D₁.activeIndices k, p ∈ (D₁.wall j).carrier →
            hi.realCharacter (D₁.wall j).normal v ≠ 0) →
          (∀ j ∈ D₂.activeIndices k, p ∈ (D₂.wall j).carrier →
            hi.realCharacter (D₂.wall j).normal v ≠ 0) →
          D₁.localWallCrossing k p v = D₂.localWallCrossing k p v := Iff.rfl

/-- Reflexivity of `ScatteringDiagram.Equivalent`. -/
theorem Equivalent.refl (D : ScatteringDiagram J d hi H) : D.Equivalent D :=
  fun _ _ _ _ _ _ ↦ rfl

/-- Symmetry of `ScatteringDiagram.Equivalent`. -/
theorem Equivalent.symm {D₁ : ScatteringDiagram J₁ d hi H} {D₂ : ScatteringDiagram J₂ d hi H}
    (h : D₁.Equivalent D₂) : D₂.Equivalent D₁ :=
  fun k p hp v hv₂ hv₁ ↦ (h k p (fun hmem ↦ hp hmem.symm) v hv₁ hv₂).symm

private lemma exists_open_local_activeIndicesAt_eq (D : ScatteringDiagram J d hi H) (k : ℕ)
    {p : V} (hp : p ∉ D.orderSingularLocus k) (W : AffineSubspace ℝ V)
    (hW : ∀ j ∈ D.activeIndicesAt k p, affineSpan ℝ (D.wall j).carrier = W) :
    ∃ U : Set V, IsOpen U ∧ p ∈ U ∧
      ∀ p' ∈ (W : Set V) ∩ U, D.activeIndicesAt k p' = D.activeIndicesAt k p := by
  classical
  have hmiss_closed : IsClosed
      (⋃ j ∈ D.activeIndices k \ D.activeIndicesAt k p, (D.wall j).carrier) :=
    isClosed_biUnion_finset fun j _ ↦ (D.wall j).isClosed_carrier
  have hp_not_miss :
      p ∉ ⋃ j ∈ D.activeIndices k \ D.activeIndicesAt k p, (D.wall j).carrier := by
    intro hmem; obtain ⟨j, hj, hpj⟩ := Set.mem_iUnion₂.mp hmem
    exact (Finset.mem_sdiff.mp hj).2
      (D.mem_activeIndicesAt_iff.mpr ⟨(Finset.mem_sdiff.mp hj).1, hpj⟩)
  have hev_hit : ∀ j ∈ D.activeIndicesAt k p,
      ∃ Uj : Set V, IsOpen Uj ∧ p ∈ Uj ∧ ∀ y ∈ Uj, y ∈ W → y ∈ (D.wall j).carrier := by
    intro j hj
    obtain ⟨hj_act, hpj⟩ := D.mem_activeIndicesAt_iff.mp hj
    have hint := D.mem_intrinsicInterior_of_notMem_orderSingularLocus hj_act hpj hp
    rw [mem_intrinsicInterior_iff_eventually, hW j hj] at hint
    obtain ⟨Uj, hUj_sub, hUj_open, hpUj⟩ := mem_nhds_iff.mp hint.2
    exact ⟨Uj, hUj_open, hpUj, fun y hyU hyW ↦ hUj_sub hyU hyW⟩
  choose Uj hUj_open hpUj hUj_mem using fun j : D.activeIndicesAt k p ↦ hev_hit j.1 j.2
  let U : Set V :=
    (⋃ j ∈ D.activeIndices k \ D.activeIndicesAt k p, (D.wall j).carrier)ᶜ ∩
      ⋂ j : D.activeIndicesAt k p, Uj j
  refine ⟨U, hmiss_closed.isOpen_compl.inter (isOpen_iInter_of_finite hUj_open),
    ⟨hp_not_miss, Set.mem_iInter.mpr hpUj⟩, fun p' ⟨hp'W, hp'U⟩ ↦ ?_⟩
  ext j; rw [D.mem_activeIndicesAt_iff, D.mem_activeIndicesAt_iff]
  refine ⟨fun ⟨hj_act, hp'j⟩ ↦ ⟨hj_act, ?_⟩, fun ⟨hj_act, hpj⟩ ↦ ⟨hj_act, ?_⟩⟩
  · by_contra hpj
    exact hp'U.1 (Set.mem_iUnion₂.mpr ⟨j,
      Finset.mem_sdiff.mpr ⟨hj_act, fun h ↦ hpj (D.mem_activeIndicesAt_iff.mp h).2⟩, hp'j⟩)
  · exact hUj_mem ⟨j, D.mem_activeIndicesAt_iff.mpr ⟨hj_act, hpj⟩⟩ p'
      (Set.mem_iInter.mp hp'U.2 _) hp'W

/-- Reindexing a scattering diagram along `e : J₁ ≃ J₂` produces an equivalent diagram. -/
theorem reindex_equivalent (e : J₁ ≃ J₂) (D : ScatteringDiagram J₂ d hi H) :
    (D.reindex e).Equivalent D := by
  intro k p _ v _ _
  rw [(D.reindex e).localWallCrossing_def, D.localWallCrossing_def]
  congr 1
  refine Finset.sum_bij (fun j _ ↦ e j)
    (fun j hj ↦ by
      obtain ⟨hj_act, hpj⟩ := (D.reindex e).mem_activeIndicesAt_iff.mp hj
      exact D.mem_activeIndicesAt_iff.mpr
        ⟨D.mem_activeIndices_iff.mpr ((D.reindex e).mem_activeIndices_iff.mp hj_act), hpj⟩)
    (fun _ _ _ _ h ↦ e.injective h)
    (fun j hj ↦ ⟨e.symm j, by
      obtain ⟨hj_act, hpj⟩ := D.mem_activeIndicesAt_iff.mp hj
      refine (D.reindex e).mem_activeIndicesAt_iff.mpr
        ⟨(D.reindex e).mem_activeIndices_iff.mpr ?_, ?_⟩
      · simpa using D.mem_activeIndices_iff.mp hj_act
      · simpa using hpj, e.apply_symm_apply j⟩)
    fun _ _ ↦ rfl

/-- Reverse coorientation `(D_j, m_j, f_j) ↦ (D_j, -m_j, -f_j)` where `flip j = true`. -/
def reverseCoorientation (D : ScatteringDiagram J d hi H) (flip : J → Bool) :
    ScatteringDiagram J d hi H :=
  ⟨fun j ↦ if flip j then (D.wall j).reverseCoorientation else D.wall j,
   fun k ↦ (D.finite_active k).subset fun j hj ↦ by cases h : flip j <;> simpa [h] using hj⟩

/-- Wall formula for `ScatteringDiagram.reverseCoorientation`. -/
@[simp, grind =] theorem reverseCoorientation_wall (D : ScatteringDiagram J d hi H)
    (flip : J → Bool) (j : J) :
    (D.reverseCoorientation flip).wall j =
      if flip j then (D.wall j).reverseCoorientation else D.wall j := rfl

/-- Reversing the coorientation of any subset of walls yields an equivalent diagram. -/
theorem reverseCoorientation_equivalent (D : ScatteringDiagram J d hi H) (flip : J → Bool) :
    (D.reverseCoorientation flip).Equivalent D := by
  intro k p _ v _ _
  have hat : (D.reverseCoorientation flip).activeIndicesAt k p = D.activeIndicesAt k p := by
    ext j
    rw [(D.reverseCoorientation flip).mem_activeIndicesAt_iff, D.mem_activeIndicesAt_iff,
      (D.reverseCoorientation flip).mem_activeIndices_iff, D.mem_activeIndices_iff,
      reverseCoorientation_wall]
    cases flip j <;> simp
  rw [(D.reverseCoorientation flip).localWallCrossing_def, D.localWallCrossing_def, hat]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [reverseCoorientation_wall]; cases flip j <;> simp

/-- Restrict `D` to `{j : J // (D.wall j).elem ≠ 0}`. -/
def deleteZeroWalls (D : ScatteringDiagram J d hi H) :
    ScatteringDiagram {j : J // (D.wall j).elem ≠ 0} d hi H :=
  ⟨fun j ↦ D.wall j.1, fun k ↦ (D.finite_active k).preimage Subtype.val_injective.injOn⟩

/-- Wall formula for `ScatteringDiagram.deleteZeroWalls`. -/
@[simp, grind =] theorem deleteZeroWalls_wall (D : ScatteringDiagram J d hi H)
    (j : {j : J // (D.wall j).elem ≠ 0}) :
    D.deleteZeroWalls.wall j = D.wall j.1 := rfl

/-- Elementary move 2: deleting walls with `f = 0` yields an equivalent scattering diagram. -/
theorem deleteZeroWalls_equivalent (D : ScatteringDiagram J d hi H) :
    D.deleteZeroWalls.Equivalent D := by
  intro k p _ v _ _
  rw [D.deleteZeroWalls.localWallCrossing_def, D.localWallCrossing_def]
  congr 1
  refine Finset.sum_bij (fun j _ ↦ j.1)
    (fun j hj ↦ by
      obtain ⟨hj_act, hpj⟩ := D.deleteZeroWalls.mem_activeIndicesAt_iff.mp hj
      exact D.mem_activeIndicesAt_iff.mpr
        ⟨D.mem_activeIndices_iff.mpr (D.deleteZeroWalls.mem_activeIndices_iff.mp hj_act), hpj⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun j hj ↦ by
      obtain ⟨hj_act, hpj⟩ := D.mem_activeIndicesAt_iff.mp hj
      have hproj_ne : ((D.wall j).elem).proj k ≠ 0 := D.mem_activeIndices_iff.mp hj_act
      have helem_ne : (D.wall j).elem ≠ 0 := fun h0 ↦ hproj_ne (by rw [h0, map_zero])
      exact ⟨⟨j, helem_ne⟩, D.deleteZeroWalls.mem_activeIndicesAt_iff.mpr
        ⟨D.deleteZeroWalls.mem_activeIndices_iff.mpr hproj_ne, hpj⟩, rfl⟩)
    fun _ _ ↦ rfl

/-- Adjoining a wall `w` with `w.elem = 0` to `D` yields an equivalent scattering diagram. -/
theorem adjoinZeroWall_equivalent (D : ScatteringDiagram J d hi H) (w : ScatteringWall d hi H)
    (hw : w.elem = 0) : (D.sum (single w)).Equivalent D := by
  intro k p _ v _ _
  rw [(D.sum (single w)).localWallCrossing_def, D.localWallCrossing_def]
  congr 1; symm
  refine Finset.sum_bij (fun j _ ↦ Sum.inl j)
    (fun j hj ↦ by
      obtain ⟨hj_act, hpj⟩ := D.mem_activeIndicesAt_iff.mp hj
      exact (D.sum (single w)).mem_activeIndicesAt_iff.mpr
        ⟨(D.sum (single w)).mem_activeIndices_iff.mpr (D.mem_activeIndices_iff.mp hj_act), hpj⟩)
    (fun _ _ _ _ h ↦ Sum.inl.inj h)
    (fun s hs ↦ by
      obtain ⟨hs_act, hps⟩ := (D.sum (single w)).mem_activeIndicesAt_iff.mp hs
      have hproj := (D.sum (single w)).mem_activeIndices_iff.mp hs_act
      rcases s with j | _
      · exact ⟨j, D.mem_activeIndicesAt_iff.mpr ⟨D.mem_activeIndices_iff.mpr hproj, hps⟩, rfl⟩
      · exfalso; apply hproj; simp [hw])
    fun _ _ ↦ rfl

private lemma sum_activeIndicesAt_eq_sum_superset (D : ScatteringDiagram J d hi H) (k : ℕ)
    (p v : V) [∀ j, Decidable (p ∈ (D.wall j).carrier)] {S : Finset J}
    (hsub : D.activeIndicesAt k p ⊆ S) :
    (∑ j ∈ D.activeIndicesAt k p,
        wallCrossingSign hi (D.wall j).normal v • ((D.wall j).elem).proj k) =
      ∑ j ∈ S, if p ∈ (D.wall j).carrier then
        wallCrossingSign hi (D.wall j).normal v • ((D.wall j).elem).proj k else 0 := by
  refine (Finset.sum_congr rfl fun j hj ↦ by simp [(D.mem_activeIndicesAt_iff.mp hj).2]).trans
    (Finset.sum_subset hsub fun j _ hj_not ↦ ?_)
  by_cases hpj : p ∈ (D.wall j).carrier
  · have hzero : ((D.wall j).elem).proj k = 0 := by_contra fun hproj ↦
      hj_not (D.mem_activeIndicesAt_iff.mpr ⟨D.mem_activeIndices_iff.mpr hproj, hpj⟩)
    simp [hpj, hzero]
  · simp [hpj]

/-- Two-wall scattering diagram indexed by `Bool` carrying `w₁` at `false` and `w₂` at `true`. -/
def pair (w₁ w₂ : ScatteringWall d hi H) : ScatteringDiagram Bool d hi H :=
  ofFinite fun b ↦ if b then w₂ else w₁

/-- First wall (`false`) of `ScatteringDiagram.pair w₁ w₂`. -/
@[simp, grind =] theorem pair_wall_false (w₁ w₂ : ScatteringWall d hi H) :
    (pair w₁ w₂).wall false = w₁ := rfl

/-- Second wall (`true`) of `ScatteringDiagram.pair w₁ w₂`. -/
@[simp, grind =] theorem pair_wall_true (w₁ w₂ : ScatteringWall d hi H) :
    (pair w₁ w₂).wall true = w₂ := rfl

/-- Merging `(D, m, f₁)` and `(D, m, f₂)` into `(D, m, f₁ + f₂)` yields an equivalent diagram. -/
theorem mergePair_equivalent (w₁ w₂ : ScatteringWall d hi H) (hcarrier : w₁.carrier = w₂.carrier)
    (hnormal : w₁.normal = w₂.normal) :
    (single (w₁.merge w₂ hnormal)).Equivalent (pair w₁ w₂) := by
  classical
  intro k p _ v _ _
  rw [(single (w₁.merge w₂ hnormal)).localWallCrossing_def, (pair w₁ w₂).localWallCrossing_def]
  congr 1
  rw [(single (w₁.merge w₂ hnormal)).sum_activeIndicesAt_eq_sum_superset k p v
      (S := {()}) (fun u _ ↦ by cases u; simp),
    (pair w₁ w₂).sum_activeIndicesAt_eq_sum_superset k p v
      (S := {false, true}) (fun b _ ↦ by cases b <;> simp)]
  by_cases hp : p ∈ w₁.carrier <;> simp [hp, ← hcarrier, ← hnormal, map_add, smul_add]

/-- Merge distinct walls `j₁ ≠ j₂` sharing carrier and normal on `{j : J // j ≠ j₂}`. -/
def mergeAt [DecidableEq J] (D : ScatteringDiagram J d hi H) {j₁ j₂ : J} (hne : j₁ ≠ j₂)
    (hnormal : (D.wall j₁).normal = (D.wall j₂).normal) :
    ScatteringDiagram {j : J // j ≠ j₂} d hi H where
  wall j := if j.1 = j₁ then (D.wall j₁).merge (D.wall j₂) hnormal else D.wall j.1
  finite_active k := by
    refine (((D.finite_active k).preimage Subtype.val_injective.injOn).union
      (Set.finite_singleton ⟨j₁, hne⟩)).subset fun j hj ↦ ?_
    by_cases hj1 : j.1 = j₁
    · exact Or.inr (Set.mem_singleton_iff.mpr (Subtype.ext hj1))
    · exact Or.inl (by simpa [hj1] using hj)

/-- Wall formula for `ScatteringDiagram.mergeAt`. -/
@[simp, grind =] theorem mergeAt_wall [DecidableEq J] (D : ScatteringDiagram J d hi H) {j₁ j₂ : J}
    (hne : j₁ ≠ j₂) (hnormal : (D.wall j₁).normal = (D.wall j₂).normal)
    (j : {j : J // j ≠ j₂}) :
    (D.mergeAt hne hnormal).wall j =
      if j.1 = j₁ then (D.wall j₁).merge (D.wall j₂) hnormal else D.wall j.1 := rfl

/-- Merging distinct walls `j₁ ≠ j₂` with equal carrier and normal yields an equivalent diagram. -/
theorem mergeAt_equivalent [DecidableEq J] (D : ScatteringDiagram J d hi H) {j₁ j₂ : J}
    (hne : j₁ ≠ j₂) (hcarrier : (D.wall j₁).carrier = (D.wall j₂).carrier)
    (hnormal : (D.wall j₁).normal = (D.wall j₂).normal) :
    (D.mergeAt hne hnormal).Equivalent D := by
  classical
  let D' := D.mergeAt hne hnormal
  intro k p _ v _ _
  rw [D'.localWallCrossing_def, D.localWallCrossing_def]; congr 1
  let S : Finset J := insert j₁ (insert j₂ (D.activeIndicesAt k p))
  let S' : Finset {j : J // j ≠ j₂} := insert ⟨j₁, hne⟩ (D'.activeIndicesAt k p)
  let term : J → d.truncatedLie ℒ k := fun j ↦
    if p ∈ (D.wall j).carrier then
      wallCrossingSign hi (D.wall j).normal v • ((D.wall j).elem).proj k else 0
  let term' : {j : J // j ≠ j₂} → d.truncatedLie ℒ k := fun j ↦
    if p ∈ (D'.wall j).carrier then
      wallCrossingSign hi (D'.wall j).normal v • ((D'.wall j).elem).proj k else 0
  rw [D'.sum_activeIndicesAt_eq_sum_superset k p v (Finset.subset_insert ⟨j₁, hne⟩ _),
    D.sum_activeIndicesAt_eq_sum_superset k p v
      ((Finset.subset_insert j₂ _).trans (Finset.subset_insert j₁ _))]
  change ∑ j ∈ S', term' j = ∑ j ∈ S, term j
  have hj₁S : j₁ ∈ S := Finset.mem_insert_self _ _
  have hj₂_er : j₂ ∈ S.erase j₁ :=
    Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
  have hS_split : ∑ j ∈ S, term j = term j₁ + term j₂ + ∑ j ∈ (S.erase j₁).erase j₂, term j := by
    rw [← Finset.add_sum_erase S term hj₁S, ← Finset.add_sum_erase (S.erase j₁) term hj₂_er,
      add_assoc]
  have hj₁S' : (⟨j₁, hne⟩ : {j : J // j ≠ j₂}) ∈ S' := Finset.mem_insert_self _ _
  rw [← Finset.add_sum_erase S' term' hj₁S', hS_split]
  have hhead : term' ⟨j₁, hne⟩ = term j₁ + term j₂ := by
    dsimp only [term', term, D']
    simp only [mergeAt_wall, ↓reduceIte, ScatteringWall.merge_carrier,
      ScatteringWall.merge_normal, ScatteringWall.merge_elem, map_add, ← hcarrier, ← hnormal]
    by_cases hp : p ∈ (D.wall j₁).carrier <;> simp [hp, smul_add]
  have htail : ∑ j ∈ S'.erase ⟨j₁, hne⟩, term' j = ∑ j ∈ (S.erase j₁).erase j₂, term j := by
    refine Finset.sum_bij (fun j _ ↦ j.1)
      (fun j hj ↦ by
        obtain ⟨hj_ne1, hj_in⟩ := Finset.mem_erase.mp hj
        have hj1_val : j.1 ≠ j₁ := fun h ↦ hj_ne1 (Subtype.ext h)
        rcases Finset.mem_insert.mp hj_in with rfl | hj_at
        · exact (hj_ne1 rfl).elim
        · obtain ⟨hj_act, hpj⟩ := D'.mem_activeIndicesAt_iff.mp hj_at
          have hproj : ((D.wall j.1).elem).proj k ≠ 0 := by
            simpa [D', hj1_val] using D'.mem_activeIndices_iff.mp hj_act
          have hpj' : p ∈ (D.wall j.1).carrier := by simpa [D', hj1_val] using hpj
          exact Finset.mem_erase.mpr ⟨j.2, Finset.mem_erase.mpr ⟨hj1_val,
            Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (D.mem_activeIndicesAt_iff.mpr ⟨D.mem_activeIndices_iff.mpr hproj, hpj'⟩))⟩⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun j hj ↦ by
        obtain ⟨hj2, hj_er1⟩ := Finset.mem_erase.mp hj
        obtain ⟨hj1, hjS⟩ := Finset.mem_erase.mp hj_er1
        have hj_at : j ∈ D.activeIndicesAt k p := by
          rcases Finset.mem_insert.mp hjS with rfl | hjS'
          · exact (hj1 rfl).elim
          · rcases Finset.mem_insert.mp hjS' with rfl | hj_at
            · exact (hj2 rfl).elim
            · exact hj_at
        obtain ⟨hj_act, hpj⟩ := D.mem_activeIndicesAt_iff.mp hj_at
        refine ⟨⟨j, hj2⟩, Finset.mem_erase.mpr ⟨fun h ↦ hj1 (congrArg Subtype.val h),
          Finset.mem_insert_of_mem (D'.mem_activeIndicesAt_iff.mpr ⟨?_, ?_⟩)⟩, rfl⟩
        · rw [D'.mem_activeIndices_iff]; simpa [D', hj1] using D.mem_activeIndices_iff.mp hj_act
        · simpa [D', hj1] using hpj)
      fun j hj ↦ by
        have hj1_val : j.1 ≠ j₁ := fun h ↦ (Finset.mem_erase.mp hj).1 (Subtype.ext h)
        dsimp only [term', term, D']
        simp only [mergeAt_wall, hj1_val, ↓reduceIte]
  rw [hhead, htail]

private lemma localWallCrossing_eq_on_hyperplane_of_equivalent
    {D₁ : ScatteringDiagram J₁ d hi H} {D₂ : ScatteringDiagram J₂ d hi H}
    {D₃ : ScatteringDiagram J₃ d hi H} (h₁₂ : D₁.Equivalent D₂) (h₂₃ : D₂.Equivalent D₃)
    (k : ℕ) {p v : V} (hp₁ : p ∉ D₁.orderSingularLocus k) (hp₃ : p ∉ D₃.orderSingularLocus k)
    (hv₁ : ∀ j ∈ D₁.activeIndices k, p ∈ (D₁.wall j).carrier →
      hi.realCharacter (D₁.wall j).normal v ≠ 0)
    (hv₃ : ∀ j ∈ D₃.activeIndices k, p ∈ (D₃.wall j).carrier →
      hi.realCharacter (D₃.wall j).normal v ≠ 0)
    (W : AffineSubspace ℝ V) (hW_dim : Module.finrank ℝ W.direction + 1 = Module.finrank ℝ V)
    (hpW : p ∈ W) (hvW : v ∉ W.direction)
    (hW₁ : ∀ j ∈ D₁.activeIndicesAt k p, affineSpan ℝ (D₁.wall j).carrier = W)
    (hW₃ : ∀ j ∈ D₃.activeIndicesAt k p, affineSpan ℝ (D₃.wall j).carrier = W) :
    D₁.localWallCrossing k p v = D₃.localWallCrossing k p v := by
  let _ := hi.finiteDimensional
  obtain ⟨U₁, hU₁, hpU₁, heq₁⟩ := D₁.exists_open_local_activeIndicesAt_eq k hp₁ W hW₁
  obtain ⟨U₃, hU₃, hpU₃, heq₃⟩ := D₃.exists_open_local_activeIndicesAt_eq k hp₃ W hW₃
  let U : Set V := U₁ ∩ U₃ ∩ (D₁.orderSingularLocus k)ᶜ ∩ (D₃.orderSingularLocus k)ᶜ
  have hU_open : IsOpen U :=
    ((hU₁.inter hU₃).inter (D₁.isClosed_orderSingularLocus k).isOpen_compl).inter
      (D₃.isClosed_orderSingularLocus k).isOpen_compl
  have hpU : p ∈ U := ⟨⟨⟨hpU₁, hpU₃⟩, hp₁⟩, hp₃⟩
  obtain ⟨S₂, hS₂cover, hS₂codim⟩ := D₂.exists_finite_orderSingularLocus_cover_codim_two k
  classical
  let noncol : Finset J₂ :=
    (D₂.activeIndices k).filter fun j ↦ (affineSpan ℝ (D₂.wall j).carrier).direction ≠ W.direction
  let bad : (S₂ ⊕ noncol) → AffineSubspace ℝ V :=
    Sum.elim Subtype.val fun j ↦ affineSpan ℝ (D₂.wall j.1).carrier
  have hbad_proper :
      ∀ a, Module.finrank ℝ (W ⊓ bad a).direction < Module.finrank ℝ W.direction := by
    rintro (⟨A, hAS⟩ | ⟨j, hj⟩)
    · dsimp only [bad, Sum.elim_inl]
      have hle : Module.finrank ℝ (W ⊓ A).direction ≤ Module.finrank ℝ A.direction :=
        Submodule.finrank_mono ((W.direction_inf A).trans inf_le_right)
      exact lt_of_le_of_lt hle (by have := hS₂codim A hAS; omega)
    · dsimp only [bad, Sum.elim_inr]
      have hne : W.direction ≠ (affineSpan ℝ (D₂.wall j).carrier).direction :=
        (Finset.mem_filter.mp hj).2.symm
      have heq_dim : Module.finrank ℝ W.direction =
          Module.finrank ℝ (affineSpan ℝ (D₂.wall j).carrier).direction :=
        Nat.add_right_cancel (hW_dim.trans (D₂.wall j).codim_one.symm)
      exact W.finrank_direction_inf_lt_of_eq_of_ne _ heq_dim hne
  obtain ⟨p', ⟨hp'W, hp'U⟩, hp'_not⟩ :=
    exists_mem_open_affineSubspace_notMem_proper W bad hbad_proper hU_open hpW hpU
  have hp'_sing₂ : p' ∉ D₂.orderSingularLocus k := fun hs ↦ by
    obtain ⟨A, hAS, hp'A⟩ := Set.mem_iUnion₂.mp (hS₂cover hs)
    exact hp'_not (Sum.inl ⟨A, hAS⟩) hp'A
  have hat₁ : D₁.activeIndicesAt k p' = D₁.activeIndicesAt k p := heq₁ p' ⟨hp'W, hp'U.1.1.1⟩
  have hat₃ : D₃.activeIndicesAt k p' = D₃.activeIndicesAt k p := heq₃ p' ⟨hp'W, hp'U.1.1.2⟩
  have hv₁' : ∀ j ∈ D₁.activeIndices k, p' ∈ (D₁.wall j).carrier →
      hi.realCharacter (D₁.wall j).normal v ≠ 0 := fun j hj hp'j ↦
    hv₁ j hj
      (D₁.mem_activeIndicesAt_iff.mp (hat₁ ▸ D₁.mem_activeIndicesAt_iff.mpr ⟨hj, hp'j⟩)).2
  have hv₃' : ∀ j ∈ D₃.activeIndices k, p' ∈ (D₃.wall j).carrier →
      hi.realCharacter (D₃.wall j).normal v ≠ 0 := fun j hj hp'j ↦
    hv₃ j hj
      (D₃.mem_activeIndicesAt_iff.mp (hat₃ ▸ D₃.mem_activeIndicesAt_iff.mpr ⟨hj, hp'j⟩)).2
  have hv₂' : ∀ j ∈ D₂.activeIndices k, p' ∈ (D₂.wall j).carrier →
      hi.realCharacter (D₂.wall j).normal v ≠ 0 := fun j hj hp'j ↦ by
    have hdir_eq : (affineSpan ℝ (D₂.wall j).carrier).direction = W.direction := by_contra fun hne ↦
      hp'_not (Sum.inr ⟨j, Finset.mem_filter.mpr ⟨hj, hne⟩⟩) (subset_affineSpan ℝ _ hp'j)
    exact fun hzero ↦ hvW (hdir_eq ▸ (D₂.wall j).mem_direction_affineSpan_iff.mpr hzero)
  have hlwc₁ : D₁.localWallCrossing k p v = D₁.localWallCrossing k p' v := by
    rw [D₁.localWallCrossing_def, D₁.localWallCrossing_def, hat₁]
  have hlwc₃ : D₃.localWallCrossing k p v = D₃.localWallCrossing k p' v := by
    rw [D₃.localWallCrossing_def, D₃.localWallCrossing_def, hat₃]
  rw [hlwc₁, hlwc₃,
    h₁₂ k p' (fun h ↦ h.elim hp'U.1.2 hp'_sing₂) v hv₁' hv₂',
    h₂₃ k p' (fun h ↦ h.elim hp'_sing₂ hp'U.2) v hv₂' hv₃']
end EquivalenceBasic

section EquivalenceGroupLaws
variable {J J₁ J₂ J₃ : Type*} {Γ : Type} [AddCommMonoid Γ] [DecidableEq Γ]
  {Λ V R L : Type*} [AddCommGroup Λ] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [CommRing R] [Algebra ℚ R] [LieRing L] [LieAlgebra R L] [Module ℚ L] [IsScalarTower ℚ R L]
  {i : Λ →+ V} {ρ : Γ →+ Λ} {ℒ : Γ → Submodule R L} [GradedLieAlgebra ℒ]
  {d : PositiveDegrees Γ} [IsPositiveGrading d ℒ] {hi : Toric.IsIntegralLattice i}
  {H : DirectedWallSpaces ρ ℒ}
private lemma localWallCrossing_eq_one_of_transverse_hyperplane
    {DA : ScatteringDiagram J₁ d hi H} {DB : ScatteringDiagram J₂ d hi H}
    {DC : ScatteringDiagram J₃ d hi H} (hAB : DA.Equivalent DB) (hBC : DB.Equivalent DC)
    (k : ℕ) {p v : V} (hpA_sing : p ∉ DA.orderSingularLocus k)
    (hvA : ∀ j ∈ DA.activeIndices k, p ∈ (DA.wall j).carrier →
      hi.realCharacter (DA.wall j).normal v ≠ 0)
    (WA WC : AffineSubspace ℝ V)
    (hWA_dim : Module.finrank ℝ WA.direction + 1 = Module.finrank ℝ V)
    (hWC_dim : Module.finrank ℝ WC.direction + 1 = Module.finrank ℝ V)
    (hpWA : p ∈ WA) (hvWA : v ∉ WA.direction) (hdir : WA.direction ≠ WC.direction)
    (hWA_all : ∀ j ∈ DA.activeIndicesAt k p, affineSpan ℝ (DA.wall j).carrier = WA)
    (hWC_all : ∀ j ∈ DC.activeIndicesAt k p, affineSpan ℝ (DC.wall j).carrier = WC) :
    DA.localWallCrossing k p v = 1 := by
  classical
  let _ := hi.finiteDimensional
  obtain ⟨UA, hUA, hpUA, heqA⟩ := DA.exists_open_local_activeIndicesAt_eq k hpA_sing WA hWA_all
  let U_off : Set V := UA ∩ (DA.orderSingularLocus k)ᶜ ∩
    (⋃ j ∈ DC.activeIndices k \ DC.activeIndicesAt k p, (DC.wall j).carrier)ᶜ
  have hU_open : IsOpen U_off :=
    (hUA.inter (DA.isClosed_orderSingularLocus k).isOpen_compl).inter
      (isClosed_biUnion_finset fun j _ ↦ (DC.wall j).isClosed_carrier).isOpen_compl
  have hp_off : p ∈ U_off := ⟨⟨hpUA, hpA_sing⟩, fun hm ↦ by
    obtain ⟨j, hj, hpj⟩ := Set.mem_iUnion₂.mp hm
    exact (Finset.mem_sdiff.mp hj).2
      (DC.mem_activeIndicesAt_iff.mpr ⟨(Finset.mem_sdiff.mp hj).1, hpj⟩)⟩
  have hproper : Module.finrank ℝ (WA ⊓ WC).direction < Module.finrank ℝ WA.direction :=
    WA.finrank_direction_inf_lt_of_eq_of_ne WC (Nat.add_right_cancel (hWA_dim.trans hWC_dim.symm))
      hdir
  obtain ⟨q, ⟨hqWA, hqU⟩, hq_notWC⟩ :=
    exists_mem_open_affineSubspace_notMem_proper WA (fun _ : Unit ↦ WC)
      (fun _ ↦ hproper) hU_open hpWA hp_off
  have hq_not_suppC : q ∉ DC.orderSupport k := fun hs ↦ by
    obtain ⟨j, hj, hqj⟩ := DC.mem_orderSupport_iff.mp hs
    by_cases hpj : p ∈ (DC.wall j).carrier
    · exact hq_notWC ()
        (hWC_all j (DC.mem_activeIndicesAt_iff.mpr ⟨hj, hpj⟩) ▸ subset_affineSpan ℝ _ hqj)
    · exact hqU.2 (Set.mem_iUnion₂.mpr ⟨j,
        Finset.mem_sdiff.mpr ⟨hj, fun h ↦ hpj (DC.mem_activeIndicesAt_iff.mp h).2⟩, hqj⟩)
  have hatA_q : DA.activeIndicesAt k q = DA.activeIndicesAt k p := heqA q ⟨hqWA, hqU.1.1⟩
  have hvA_q : ∀ j ∈ DA.activeIndices k, q ∈ (DA.wall j).carrier →
      hi.realCharacter (DA.wall j).normal v ≠ 0 := fun j hj hqj ↦
    hvA j hj
      (DA.mem_activeIndicesAt_iff.mp (hatA_q ▸ DA.mem_activeIndicesAt_iff.mpr ⟨hj, hqj⟩)).2
  have hlwc : DA.localWallCrossing k p v = DA.localWallCrossing k q v := by
    rw [DA.localWallCrossing_def, DA.localWallCrossing_def, hatA_q]
  rw [hlwc, ← DC.localWallCrossing_of_notMem_orderSupport hq_not_suppC v]
  exact localWallCrossing_eq_on_hyperplane_of_equivalent hAB hBC k hqU.1.2
    (fun hs ↦ hq_not_suppC (DC.orderSingularLocus_subset_orderSupport k hs))
    hvA_q (fun j hj hqj ↦ (hq_not_suppC (DC.mem_orderSupport_iff.mpr ⟨j, hj, hqj⟩)).elim)
    WA hWA_dim hqWA hvWA (fun j hj ↦ hWA_all j (hatA_q ▸ hj))
    fun j hj ↦ by rw [DC.activeIndicesAt_eq_empty_iff.mpr hq_not_suppC] at hj; simp at hj

/-- **Transitivity of `ScatteringDiagram.Equivalent`** across arbitrary index types `J₁, J₂, J₃`. -/
theorem Equivalent.trans {D₁ : ScatteringDiagram J₁ d hi H} {D₂ : ScatteringDiagram J₂ d hi H}
    {D₃ : ScatteringDiagram J₃ d hi H} (h₁₂ : D₁.Equivalent D₂) (h₂₃ : D₂.Equivalent D₃) :
    D₁.Equivalent D₃ := by
  intro k p hp v hv₁ hv₃
  have hp₁_sing : p ∉ D₁.orderSingularLocus k := fun h ↦ hp (Or.inl h)
  have hp₃_sing : p ∉ D₃.orderSingularLocus k := fun h ↦ hp (Or.inr h)
  by_cases hp₁ : p ∈ D₁.orderSupport k
  · obtain ⟨j₁, hj₁, hpj₁⟩ := D₁.mem_orderSupport_iff.mp hp₁
    let W₁ := affineSpan ℝ (D₁.wall j₁).carrier
    have hW₁_all : ∀ j ∈ D₁.activeIndicesAt k p, affineSpan ℝ (D₁.wall j).carrier = W₁ :=
      fun j hj ↦ D₁.affineSpan_carrier_eq_of_notMem_orderSingularLocus
        (D₁.mem_activeIndicesAt_iff.mp hj).1 hj₁ hp₁_sing (D₁.mem_activeIndicesAt_iff.mp hj).2 hpj₁
    have hvW₁ : v ∉ W₁.direction := by
      rw [(D₁.wall j₁).mem_direction_affineSpan_iff]; exact hv₁ j₁ hj₁ hpj₁
    by_cases hp₃ : p ∈ D₃.orderSupport k
    · obtain ⟨j₃, hj₃, hpj₃⟩ := D₃.mem_orderSupport_iff.mp hp₃
      let W₃ := affineSpan ℝ (D₃.wall j₃).carrier
      have hW₃_all : ∀ j ∈ D₃.activeIndicesAt k p, affineSpan ℝ (D₃.wall j).carrier = W₃ :=
        fun j hj ↦ D₃.affineSpan_carrier_eq_of_notMem_orderSingularLocus
          (D₃.mem_activeIndicesAt_iff.mp hj).1 hj₃ hp₃_sing
          (D₃.mem_activeIndicesAt_iff.mp hj).2 hpj₃
      have hvW₃ : v ∉ W₃.direction := by
        rw [(D₃.wall j₃).mem_direction_affineSpan_iff]; exact hv₃ j₃ hj₃ hpj₃
      by_cases hdir : W₁.direction = W₃.direction
      · have hW_eq : W₁ = W₃ := AffineSubspace.ext_of_direction_eq hdir
          ⟨p, subset_affineSpan ℝ _ hpj₁, subset_affineSpan ℝ _ hpj₃⟩
        exact localWallCrossing_eq_on_hyperplane_of_equivalent h₁₂ h₂₃ k hp₁_sing hp₃_sing hv₁ hv₃
          W₁ (D₁.wall j₁).codim_one (subset_affineSpan ℝ _ hpj₁) hvW₁ hW₁_all
          fun j hj ↦ (hW₃_all j hj).trans hW_eq.symm
      · have h1 := localWallCrossing_eq_one_of_transverse_hyperplane h₁₂ h₂₃ k hp₁_sing hv₁ W₁ W₃
          (D₁.wall j₁).codim_one (D₃.wall j₃).codim_one (subset_affineSpan ℝ _ hpj₁) hvW₁ hdir
          hW₁_all hW₃_all
        have h3 := localWallCrossing_eq_one_of_transverse_hyperplane h₂₃.symm h₁₂.symm k hp₃_sing
          hv₃ W₃ W₁ (D₃.wall j₃).codim_one (D₁.wall j₁).codim_one (subset_affineSpan ℝ _ hpj₃) hvW₃
          (Ne.symm hdir) hW₃_all hW₁_all
        exact h1.trans h3.symm
    · exact localWallCrossing_eq_on_hyperplane_of_equivalent h₁₂ h₂₃ k hp₁_sing hp₃_sing hv₁ hv₃
        W₁ (D₁.wall j₁).codim_one (subset_affineSpan ℝ _ hpj₁) hvW₁ hW₁_all
        fun j hj ↦ by rw [D₃.activeIndicesAt_eq_empty_iff.mpr hp₃] at hj; simp at hj
  · by_cases hp₃ : p ∈ D₃.orderSupport k
    · obtain ⟨j₃, hj₃, hpj₃⟩ := D₃.mem_orderSupport_iff.mp hp₃
      let W₃ := affineSpan ℝ (D₃.wall j₃).carrier
      have hW₃_all : ∀ j ∈ D₃.activeIndicesAt k p, affineSpan ℝ (D₃.wall j).carrier = W₃ :=
        fun j hj ↦ D₃.affineSpan_carrier_eq_of_notMem_orderSingularLocus
          (D₃.mem_activeIndicesAt_iff.mp hj).1 hj₃ hp₃_sing
          (D₃.mem_activeIndicesAt_iff.mp hj).2 hpj₃
      have hvW₃ : v ∉ W₃.direction := by
        rw [(D₃.wall j₃).mem_direction_affineSpan_iff]; exact hv₃ j₃ hj₃ hpj₃
      exact localWallCrossing_eq_on_hyperplane_of_equivalent h₁₂ h₂₃ k hp₁_sing hp₃_sing hv₁ hv₃
        W₃ (D₃.wall j₃).codim_one (subset_affineSpan ℝ _ hpj₃) hvW₃
        (fun j hj ↦ by rw [D₁.activeIndicesAt_eq_empty_iff.mpr hp₁] at hj; simp at hj) hW₃_all
    · rw [D₁.localWallCrossing_of_notMem_orderSupport hp₁,
        D₃.localWallCrossing_of_notMem_orderSupport hp₃]

/-- At a fixed wall index type `J`, `ScatteringDiagram.Equivalent` is an `Equivalence` relation. -/
theorem Equivalent.instEquivalence :
    _root_.Equivalence (Equivalent (J₁ := J) (J₂ := J) (d := d) (hi := hi) (H := H)) :=
  ⟨Equivalent.refl, Equivalent.symm, Equivalent.trans⟩

/-- Equivalent diagrams agree on `orderSegmentProduct` for jointly admissible segments. -/
theorem Equivalent.orderSegmentProduct_eq {D₁ : ScatteringDiagram J₁ d hi H}
    {D₂ : ScatteringDiagram J₂ d hi H} (heq : D₁.Equivalent D₂) (k : ℕ) {x y : V}
    (h₁ : D₁.IsOrderAdmissibleSegment k x y) (h₂ : D₂.IsOrderAdmissibleSegment k x y) :
    D₁.orderSegmentProduct k x y h₁ = D₂.orderSegmentProduct k x y h₂ := by
  classical
  let S := D₁.crossingParams h₁ ∪ D₂.crossingParams h₂
  have hS_Ioo : ∀ t ∈ S, t ∈ Set.Ioo (0 : ℝ) 1 := fun t ht ↦ by
    rcases Finset.mem_union.mp ht with ht₁ | ht₂
    · exact (D₁.mem_crossingParams_iff.mp ht₁).1
    · exact (D₂.mem_crossingParams_iff.mp ht₂).1
  have hlwc_eq : ∀ t ∈ S,
      D₁.localWallCrossing k (AffineMap.lineMap x y t) (y - x) =
        D₂.localWallCrossing k (AffineMap.lineMap x y t) (y - x) := fun t ht ↦ by
    have htIcc : t ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self (hS_Ioo t ht)
    exact heq k (AffineMap.lineMap x y t)
      (fun hs ↦ hs.elim (h₁.2.2.1 t htIcc) (h₂.2.2.1 t htIcc)) (y - x)
      (h₁.2.2.2 t htIcc) (h₂.2.2.2 t htIcc)
  have hsub₁ : D₁.orderSegmentProduct k x y h₁ =
      (S.sort.map fun t ↦ D₁.localWallCrossing k (AffineMap.lineMap x y t) (y - x)).prod := by
    rw [D₁.orderSegmentProduct_def]
    refine Finset.prod_map_sort_subset Finset.subset_union_left _ fun t htS ht₁ ↦
      D₁.localWallCrossing_of_notMem_orderSupport (fun hsupp ↦
        ht₁ (D₁.mem_crossingParams_iff_mem_orderSupport.mpr
          ⟨Set.Ioo_subset_Icc_self (hS_Ioo t htS), hsupp⟩)) _
  have hsub₂ : D₂.orderSegmentProduct k x y h₂ =
      (S.sort.map fun t ↦ D₂.localWallCrossing k (AffineMap.lineMap x y t) (y - x)).prod := by
    rw [D₂.orderSegmentProduct_def]
    refine Finset.prod_map_sort_subset Finset.subset_union_right _ fun t htS ht₂ ↦
      D₂.localWallCrossing_of_notMem_orderSupport (fun hsupp ↦
        ht₂ (D₂.mem_crossingParams_iff_mem_orderSupport.mpr
          ⟨Set.Ioo_subset_Icc_self (hS_Ioo t htS), hsupp⟩)) _
  rw [hsub₁, hsub₂]
  congr 1; exact List.map_congr_left fun t ht ↦ hlwc_eq t ((Finset.mem_sort _).mp ht)

/-- Equivalent diagrams agree on `orderPathProduct` for jointly admissible paths. -/
theorem Equivalent.orderPathProduct_eq {D₁ : ScatteringDiagram J₁ d hi H}
    {D₂ : ScatteringDiagram J₂ d hi H} (heq : D₁.Equivalent D₂) (k : ℕ) (γ : List V)
    (h₁ : D₁.IsOrderAdmissiblePath k γ) (h₂ : D₂.IsOrderAdmissiblePath k γ) :
    D₁.orderPathProduct k γ h₁ = D₂.orderPathProduct k γ h₂ := by
  induction γ with
  | nil => exact (h₁.ne_nil rfl).elim
  | cons p rest ih =>
    cases rest with
    | nil => simp
    | cons q tail =>
      rw [D₁.orderPathProduct_cons_cons, D₂.orderPathProduct_cons_cons,
        heq.orderSegmentProduct_eq k _ _, ih _ _]

/-- Equivalent diagrams agree on pronilpotent `pathProduct` for jointly admissible paths. -/
theorem Equivalent.pathProduct_eq {D₁ : ScatteringDiagram J₁ d hi H}
    {D₂ : ScatteringDiagram J₂ d hi H} (heq : D₁.Equivalent D₂) (γ : List V)
    (h₁ : D₁.IsAdmissiblePath γ) (h₂ : D₂.IsAdmissiblePath γ) :
    D₁.pathProduct γ h₁ = D₂.pathProduct γ h₂ :=
  Subtype.ext (funext fun k ↦ heq.orderPathProduct_eq k γ (h₁.orderAdmissible k)
    (h₂.orderAdmissible k))

/-- Kontsevich--Soibelman consistency at truncation order `k`. -/
def IsConsistentAtOrder (D : ScatteringDiagram J d hi H) (k : ℕ) : Prop :=
  ∀ ⦃γ₁ γ₂ : List V⦄ (h₁ : D.IsOrderAdmissiblePath k γ₁) (h₂ : D.IsOrderAdmissiblePath k γ₂),
    γ₁.head? = γ₂.head? → γ₁.getLast? = γ₂.getLast? →
      D.orderPathProduct k γ₁ h₁ = D.orderPathProduct k γ₂ h₂

/-- Definitional characterization of `ScatteringDiagram.IsConsistentAtOrder`. -/
@[simp, grind =] theorem isConsistentAtOrder_iff {D : ScatteringDiagram J d hi H} {k : ℕ} :
    D.IsConsistentAtOrder k ↔
      ∀ ⦃γ₁ γ₂ : List V⦄ (h₁ : D.IsOrderAdmissiblePath k γ₁) (h₂ : D.IsOrderAdmissiblePath k γ₂),
        γ₁.head? = γ₂.head? → γ₁.getLast? = γ₂.getLast? →
          D.orderPathProduct k γ₁ h₁ = D.orderPathProduct k γ₂ h₂ := Iff.rfl

/-- Every scattering diagram is consistent at order `0` because `d.truncatedLie ℒ 0` is trivial. -/
theorem isConsistentAtOrder_zero (D : ScatteringDiagram J d hi H) :
    D.IsConsistentAtOrder 0 := fun _ _ _ _ _ _ ↦
  NilpotentBCHGroup.ext (Subsingleton.elim _ _)

/-- Full Kontsevich--Soibelman consistency of `D`: consistent at every truncation order `k : ℕ`. -/
def IsConsistent (D : ScatteringDiagram J d hi H) : Prop :=
  ∀ k : ℕ, D.IsConsistentAtOrder k

/-- Definitional characterization of `ScatteringDiagram.IsConsistent`. -/
@[simp, grind =] theorem isConsistent_iff {D : ScatteringDiagram J d hi H} :
    D.IsConsistent ↔ ∀ k : ℕ, D.IsConsistentAtOrder k := Iff.rfl

/-- Along an order-`k` consistent diagram, every admissible loop has `orderPathProduct = 1`. -/
theorem IsConsistentAtOrder.orderPathProduct_loop_eq_one {D : ScatteringDiagram J d hi H} {k : ℕ}
    (hcons : D.IsConsistentAtOrder k) {p : V} {rest : List V}
    (hloop : D.IsOrderAdmissiblePath k ((p :: rest) ++ [p])) :
    D.orderPathProduct k ((p :: rest) ++ [p]) hloop = 1 := by
  have hp_not : p ∉ D.orderSupport k := hloop.2.1 p (by simp)
  have htriv : D.IsOrderAdmissiblePath k [p] := D.isOrderAdmissiblePath_singleton.mpr hp_not
  have hlast : ((p :: rest) ++ [p]).getLast? = ([p] : List V).getLast? := by
    rw [List.getLast?_concat]; rfl
  exact (hcons hloop htriv rfl hlast).trans (D.orderPathProduct_singleton k p htriv)
end EquivalenceGroupLaws

end ScatteringDiagram

/-! ### 3. Domain-Authentic Planar Equivalence and Non-Equivalence Witnesses -/

section PlanarEquivalenceWitness
private def planarEquivIntCast : ℤ × ℤ →+ ℝ × ℝ := (Int.castAddHom ℝ).prodMap (Int.castAddHom ℝ)

private lemma isIntegralLattice_planarEquivIntCast : Toric.IsIntegralLattice planarEquivIntCast :=
  let h1 := Toric.isIntegralLattice_of_basis (.singleton Unit ℤ) (.singleton Unit ℝ) (by simp)
  h1.prod h1

private lemma realCharacter_planarEquivFstNormal :
    isIntegralLattice_planarEquivIntCast.realCharacter rankTwoFstNormal = LinearMap.snd ℝ ℝ ℝ :=
  (isIntegralLattice_planarEquivIntCast.eq_realCharacter fun _ ↦ by simp [planarEquivIntCast]).symm

/-- Domain-authentic planar `[Nontrivial]` witness (`ℝ × ℝ`, `ℤ × ℤ`, `TropicalVertexLie ℚ`)
exhibiting both positive equivalence (`D₁.Equivalent D₂` with distinct coorientations `w₁ ≠ w₂`)
and negative non-equivalence (`¬ D₁.Equivalent D_empty`). -/
theorem exists_planar_equivalent_and_inequivalent_scatteringDiagram :
    ∃ (i : ℤ × ℤ →+ ℝ × ℝ) (hi : Toric.IsIntegralLattice i)
      (D₁ D₂ : ScatteringDiagram Unit nonnegQuadrantPositiveDegrees hi
        (tropicalDirectedWallSpaces ℚ (AddMonoidHom.id (ℤ × ℤ)) nonnegQuadrant))
      (D₀ : ScatteringDiagram PEmpty nonnegQuadrantPositiveDegrees hi
        (tropicalDirectedWallSpaces ℚ (AddMonoidHom.id (ℤ × ℤ)) nonnegQuadrant)),
      D₁ ≠ D₂ ∧ D₁.Equivalent D₂ ∧ ¬ D₁.Equivalent D₀ := by
  let hi := isIntegralLattice_planarEquivIntCast
  let d := nonnegQuadrantPositiveDegrees
  let H := tropicalDirectedWallSpaces ℚ (AddMonoidHom.id (ℤ × ℤ)) nonnegQuadrant
  have hm : rankTwoFstNormal ≠ 0 := fun h0 ↦ by simpa using DFunLike.congr_fun h0 (0, 1)
  let w : ScatteringWall d hi H :=
    ScatteringWall.ofHyperplane d hi H rankTwoFstNormal hm 0
      (CompletedLie.ofLie rankTwoFstWallGen)
      (proj_ofLie_mem_truncatedTotalWallSubmodule d H rankTwoFstWallGen_mem_wall)
  let D₁ : ScatteringDiagram Unit d hi H := ScatteringDiagram.single w
  let D₂ : ScatteringDiagram Unit d hi H := D₁.reverseCoorientation (fun _ ↦ true)
  let D₀ : ScatteringDiagram PEmpty d hi H := ScatteringDiagram.empty d hi H
  refine ⟨planarEquivIntCast, hi, D₁, D₂, D₀, fun heq ↦ ?_,
    (D₁.reverseCoorientation_equivalent (fun _ ↦ true)).symm, fun heq0 ↦ ?_⟩
  · have hw_eq : D₁.wall () = D₂.wall () := congrFun (congrArg ScatteringDiagram.wall heq) ()
    have hnorm := congrArg (fun u ↦ ScatteringWall.normal u (0, 1)) hw_eq
    simp [D₁, D₂, w] at hnorm
  · have hsing₁ : ((0 : ℝ), (0 : ℝ)) ∉ D₁.orderSingularLocus 1 := by
      intro hs
      rcases D₁.mem_orderSingularLocus_iff.mp hs with ⟨⟨u, _⟩, hfr⟩ | ⟨⟨_, _⟩, ⟨_, _⟩, hne, _⟩
      · rw [ScatteringDiagram.single_wall w u, ScatteringWall.intrinsicFrontier_ofHyperplane] at hfr
        exact Set.notMem_empty _ hfr
      · exact hne rfl
    have hsing₀ : ((0 : ℝ), (0 : ℝ)) ∉ D₀.orderSingularLocus 1 := by
      intro hs
      rcases D₀.mem_orderSingularLocus_iff.mp hs with ⟨⟨u, _⟩, _⟩ | ⟨⟨u, _⟩, _⟩ <;> exact u.elim
    have hlwc := heq0 1 (0, 0) (fun h ↦ h.elim hsing₁ hsing₀) (0, 1)
      (fun _ _ _ ↦ by simp [D₁, w, realCharacter_planarEquivFstNormal])
      (fun u _ _ ↦ u.elim)
    have hact1 : () ∈ D₁.activeIndices 1 :=
      D₁.mem_activeIndices_iff.mpr rankTwoFstWallGen_proj_one_ne_zero
    have hat₁ : D₁.activeIndicesAt 1 (0, 0) = {()} := by
      ext u; cases u; rw [D₁.mem_activeIndicesAt_iff]
      exact ⟨fun _ ↦ Finset.mem_singleton_self (),
        fun _ ↦ ⟨hact1, by simp [D₁, w, realCharacter_planarEquivFstNormal]⟩⟩
    have hat₀ : D₀.activeIndicesAt 1 (0, 0) = ∅ := by ext u; exact u.elim
    rw [D₁.localWallCrossing_of_activeIndicesAt_singleton hat₁, D₀.localWallCrossing_def, hat₀,
      Finset.sum_empty, NilpotentBCHGroup.exp_zero, NilpotentBCHGroup.exp_eq_one_iff] at hlwc
    have hsign : wallCrossingSign hi (D₁.wall ()).normal (0, 1) = -1 :=
      wallCrossingSign_of_pos (by simp [D₁, w, realCharacter_planarEquivFstNormal])
    rw [hsign, neg_one_smul, neg_eq_zero] at hlwc
    exact rankTwoFstWallGen_proj_one_ne_zero hlwc
end PlanarEquivalenceWitness

end TauCeti
