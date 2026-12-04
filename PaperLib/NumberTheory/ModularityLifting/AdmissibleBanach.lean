module

public import Mathlib.NumberTheory.Padics.ProperSpace
public import TauCeti.RepresentationTheory.Continuous.Transport
public import TauCeti.Topology.Algebra.Group.OpenSubgroup.Basic

/-!
# Admissible Unitary Banach Representations and Smooth Vectors

This module develops the functional-analytic representation theory underlying completed cohomology
of arithmetic groups: right-regular continuous representations on compact groups, Banach
norm-unitarity and Schneider–Teitelbaum–Emerton admissibility, smooth submodules and central
character eigenspaces, Hilbert-space inner-product characterizations, permanence under equivariant
topological isomorphisms and closed invariant subspaces, and `p`-adic function-space realizations
and non-admissible obstructions on `ℤ_[p]` and `ℚ_[p]`.

## Main declarations

* `ContRepresentation.rightRegularContinuousMap`,
  `ContRepresentation.rightRegularContinuousMapPi`,
  `ContRepresentation.rightRegularContinuousMapOpenSubgroup`,
  `ContRepresentation.rightRegularContinuousMapOpenSubgroupPi`: right-regular and diagonal `m`-fold
  right-regular continuous representations on `C(H, E)` and `Fin m → C(H, E)`, with open-subgroup
  specializations.
* `ContRepresentation.IsBanachNormUnitary`, `ContRepresentation.IsAdmissibleBanach`: Banach
  norm-unitarity and Schneider–Teitelbaum–Emerton admissibility for continuous representations.
* `ContRepresentation.smoothSubmodule`, `ContRepresentation.smoothSubrepresentation`,
  `ContRepresentation.centralCharEigenspace`: `G`-smooth submodule, restricted smooth
  subrepresentation, and central-character eigenspace inside a submodule.
* `ContRepresentation.isBanachNormUnitary_iff_continuous_and_isUnitary`,
  `ContRepresentation.isBanachNormUnitary_iff_continuous_and_inner`: Hilbert-space inner-product
  bridges over `ℝ` or `ℂ`.
* `ContRepresentation.IsBanachNormUnitary.of_linearIsometryEquiv`,
  `ContRepresentation.IsBanachNormUnitary.congr`,
  `ContRepresentation.IsAdmissibleBanach.of_continuousLinearEquiv`,
  `ContRepresentation.IsAdmissibleBanach.congr`,
  `ContRepresentation.IsBanachNormUnitary.subrepresentation`,
  `ContRepresentation.IsAdmissibleBanach.subrepresentation`: permanence under equivariant
  topological isomorphisms and closed `G`-invariant subspaces.
* `ContRepresentation.isBanachNormUnitary_rightRegularContinuousMap`,
  `ContRepresentation.isAdmissibleBanach_rightRegularContinuousMap`: Banach norm-unitarity and
  admissibility of the right-regular representation of any compact topological group over a complete
  normed field.
* `PadicInt.padicSphereIndicator`, `PadicInt.norm_padicSphereIndicator`,
  `PadicInt.linearIndependent_padicSphereIndicator`,
  `PadicInt.not_finiteDimensional_continuousMap_padic`: clopen `p`-adic valuation sphere indicators,
  their supremum norm `1`, their `ℚ_[p]`-linear independence, and infinite-dimensionality of
  `C(ℤ_[p], ℚ_[p])`.
* `ContRepresentation.padicAddRightRegularRep`,
  `ContRepresentation.isBanachNormUnitary_padicAddRightRegularRep`,
  `ContRepresentation.isAdmissibleBanach_padicAddRightRegularRep`: the infinite-dimensional
  admissible Banach norm-unitary additive right-regular representation of `Multiplicative ℤ_[p]` on
  `C(ℤ_[p], ℚ_[p])`.
* `ContRepresentation.padicUnitsMulRep`,
  `ContRepresentation.not_isBanachNormUnitary_padicUnitsMulRep`,
  `ContRepresentation.trivialPadicContMapRep`,
  `ContRepresentation.isBanachNormUnitary_trivialPadicContMapRep`,
  `ContRepresentation.not_isAdmissibleBanach_trivialPadicContMapRep`: non-unitary and non-admissible
  separation witnesses on `ℚ_[p]`, together with smooth/non-smooth witnesses
  `ContRepresentation.padicSphereIndicator_zero_mem_smoothSubmodule` and
  `ContRepresentation.padicInclusionContinuousMap_not_mem_smoothSubmodule`.
-/

public section

open scoped Topology InnerProductSpace

namespace ContRepresentation

/-! ### Right-regular Banach actions on compact groups -/

section RightRegular

variable (E H : Type*) [NormedField E] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

/-- The right-regular continuous representation of a topological group `H` on `C(H, E)`, acting by
right translation `(rightRegularContinuousMap E H h f) x = f (x * h)`. -/
@[expose] noncomputable def rightRegularContinuousMap : ContRepresentation E H C(H, E) :=
  .ofMonoidHom
    { toFun h := ContinuousMap.compCLM E E (ContinuousMap.mulRight h)
      map_one' := by ext f x; simp
      map_mul' g h := by ext f x; simp [mul_assoc] }

/-- Definitional unfolding of `rightRegularContinuousMap`. -/
theorem rightRegularContinuousMap_def (h : H) :
    rightRegularContinuousMap E H h = ContinuousMap.compCLM E E (ContinuousMap.mulRight h) :=
  rfl

/-- Evaluation of `rightRegularContinuousMap E H h` on a continuous function `f` at `x`. -/
@[simp, grind =]
theorem rightRegularContinuousMap_apply (h : H) (f : C(H, E)) (x : H) :
    rightRegularContinuousMap E H h f x = f (x * h) :=
  rfl

/-- The diagonal `m`-fold right-regular continuous representation of a topological group `H` on
`Fin m → C(H, E)`, acting by `((rightRegularContinuousMapPi E H m h v) i) x = v i (x * h)`. -/
@[expose] noncomputable def rightRegularContinuousMapPi (m : ℕ) :
    ContRepresentation E H (Fin m → C(H, E)) :=
  .ofMonoidHom
    { toFun h := ContinuousLinearMap.piMap fun _ : Fin m ↦ rightRegularContinuousMap E H h
      map_one' := by ext v i x; simp
      map_mul' g h := by ext v i x; simp }

/-- Definitional unfolding of `rightRegularContinuousMapPi`. -/
theorem rightRegularContinuousMapPi_def (m : ℕ) (h : H) :
    rightRegularContinuousMapPi E H m h =
      ContinuousLinearMap.piMap fun _ : Fin m ↦ rightRegularContinuousMap E H h :=
  rfl

/-- Coordinatewise evaluation of `rightRegularContinuousMapPi E H m h` on `v` at `(i, x)`. -/
@[simp, grind =]
theorem rightRegularContinuousMapPi_apply (m : ℕ) (h : H) (v : Fin m → C(H, E)) (i : Fin m)
    (x : H) :
    rightRegularContinuousMapPi E H m h v i x = v i (x * h) :=
  rfl

end RightRegular

section RightRegularCompactNorm

variable (E H : Type*) [NormedField E] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [CompactSpace H]

/-- Right translation preserves the supremum norm on `C(H, E)` for a compact topological group
`H`. -/
@[simp, grind =]
theorem norm_rightRegularContinuousMap_apply (h : H) (f : C(H, E)) :
    ‖rightRegularContinuousMap E H h f‖ = ‖f‖ := by
  apply le_antisymm
  · rw [ContinuousMap.norm_le _ (norm_nonneg f)]
    exact fun x ↦ f.norm_coe_le_norm (x * h)
  · rw [ContinuousMap.norm_le _ (norm_nonneg _)]
    intro x
    have hx := (rightRegularContinuousMap E H h f).norm_coe_le_norm (x * h⁻¹)
    simpa [rightRegularContinuousMap_apply, inv_mul_cancel_right] using hx

/-- Diagonal right translation preserves the `Pi` supremum norm on `Fin m → C(H, E)` for a compact
topological group `H`. -/
@[simp, grind =]
theorem norm_rightRegularContinuousMapPi_apply (m : ℕ) (h : H) (v : Fin m → C(H, E)) :
    ‖rightRegularContinuousMapPi E H m h v‖ = ‖v‖ := by
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg v)]
    exact fun i ↦ (norm_rightRegularContinuousMap_apply E H h (v i)).trans_le (norm_le_pi_norm v i)
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    exact fun i ↦ (norm_rightRegularContinuousMap_apply E H h (v i)).symm.trans_le
      (norm_le_pi_norm (rightRegularContinuousMapPi E H m h v) i)

end RightRegularCompactNorm

section RightRegularOpenSubgroup

variable (E : Type*) {G : Type*} [NormedField E] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (H : OpenSubgroup G)

/-- Specialization of the right-regular continuous representation to an open subgroup
`H : OpenSubgroup G` on `C(H, E)`. -/
@[expose] noncomputable def rightRegularContinuousMapOpenSubgroup :
    ContRepresentation E H C(H, E) :=
  rightRegularContinuousMap E H

/-- Definitional unfolding of `rightRegularContinuousMapOpenSubgroup`. -/
theorem rightRegularContinuousMapOpenSubgroup_def :
    rightRegularContinuousMapOpenSubgroup E H = rightRegularContinuousMap E H :=
  rfl

/-- Evaluation of `rightRegularContinuousMapOpenSubgroup E H h` on `f` at `x`. -/
@[simp, grind =]
theorem rightRegularContinuousMapOpenSubgroup_apply (h : H) (f : C(H, E)) (x : H) :
    rightRegularContinuousMapOpenSubgroup E H h f x = f (x * h) :=
  rfl

/-- Specialization of the diagonal `m`-fold right-regular continuous representation to an open
subgroup `H : OpenSubgroup G` on `Fin m → C(H, E)`. -/
@[expose] noncomputable def rightRegularContinuousMapOpenSubgroupPi (m : ℕ) :
    ContRepresentation E H (Fin m → C(H, E)) :=
  rightRegularContinuousMapPi E H m

/-- Definitional unfolding of `rightRegularContinuousMapOpenSubgroupPi`. -/
theorem rightRegularContinuousMapOpenSubgroupPi_def (m : ℕ) :
    rightRegularContinuousMapOpenSubgroupPi E H m = rightRegularContinuousMapPi E H m :=
  rfl

/-- Coordinatewise evaluation of `rightRegularContinuousMapOpenSubgroupPi E H m h` at `(i, x)`. -/
@[simp, grind =]
theorem rightRegularContinuousMapOpenSubgroupPi_apply (m : ℕ) (h : H) (v : Fin m → C(H, E))
    (i : Fin m) (x : H) :
    rightRegularContinuousMapOpenSubgroupPi E H m h v i x = v i (x * h) :=
  rfl

end RightRegularOpenSubgroup

/-! ### Norm-unitary and admissible Banach representations -/

section BanachDefs

variable {E G B : Type*} [NormedField E] [Group G] [TopologicalSpace G]
  [NormedAddCommGroup B] [NormedSpace E B]

/-- A continuous representation `π : ContRepresentation E G B` on a normed `E`-vector space `B` is
Banach norm-unitary if `B` is complete, the action map `G × B → B` is jointly continuous, and every
operator `π g` preserves norms. -/
@[expose] def IsBanachNormUnitary (π : ContRepresentation E G B) : Prop :=
  CompleteSpace B ∧ Continuous (fun p : G × B ↦ π p.1 p.2) ∧ ∀ (g : G) (v : B), ‖π g v‖ = ‖v‖

/-- Definitional unfolding of `IsBanachNormUnitary`. -/
theorem isBanachNormUnitary_def (π : ContRepresentation E G B) :
    π.IsBanachNormUnitary =
      (CompleteSpace B ∧ Continuous (fun p : G × B ↦ π p.1 p.2) ∧
        ∀ (g : G) (v : B), ‖π g v‖ = ‖v‖) :=
  rfl

/-- Equivalence characterization of `ContRepresentation.IsBanachNormUnitary`. -/
@[simp, grind =]
theorem isBanachNormUnitary_iff {π : ContRepresentation E G B} :
    π.IsBanachNormUnitary ↔
      CompleteSpace B ∧ Continuous (fun p : G × B ↦ π p.1 p.2) ∧
        ∀ (g : G) (v : B), ‖π g v‖ = ‖v‖ :=
  Iff.rfl

/-- A Banach norm-unitary representation has a complete underlying space. -/
theorem IsBanachNormUnitary.completeSpace {π : ContRepresentation E G B}
    (hπ : π.IsBanachNormUnitary) : CompleteSpace B :=
  hπ.1

/-- A Banach norm-unitary representation has a jointly continuous action map. -/
theorem IsBanachNormUnitary.continuous_action {π : ContRepresentation E G B}
    (hπ : π.IsBanachNormUnitary) : Continuous (fun p : G × B ↦ π p.1 p.2) :=
  hπ.2.1

/-- Every operator of a Banach norm-unitary representation is norm-preserving. -/
theorem IsBanachNormUnitary.norm_map {π : ContRepresentation E G B}
    (hπ : π.IsBanachNormUnitary) (g : G) (v : B) : ‖π g v‖ = ‖v‖ :=
  hπ.2.2 g v

variable [IsTopologicalGroup G]

/-- A continuous representation `π : ContRepresentation E G B` of a topological group `G` on a
normed `E`-vector space `B` is admissible (in the sense of Schneider–Teitelbaum and Emerton) if
`B` is complete, the action map `G × B → B` is jointly continuous, and there exist a compact open
subgroup `H ≤ G`, an integer `m : ℕ`, and an `H`-equivariant continuous `E`-linear closed
topological embedding `j : B →L[E] (Fin m → C(H, E))`. -/
@[expose] def IsAdmissibleBanach (π : ContRepresentation E G B) : Prop :=
  CompleteSpace B ∧ Continuous (fun p : G × B ↦ π p.1 p.2) ∧
    ∃ (H : OpenSubgroup G) (_ : CompactSpace H) (m : ℕ) (j : B →L[E] (Fin m → C(H, E))),
      Topology.IsClosedEmbedding j ∧
      ∀ (h : H) (v : B), j (π h.1 v) = rightRegularContinuousMapPi E H m h (j v)

/-- Definitional unfolding of `IsAdmissibleBanach`. -/
theorem isAdmissibleBanach_def (π : ContRepresentation E G B) :
    π.IsAdmissibleBanach =
      (CompleteSpace B ∧ Continuous (fun p : G × B ↦ π p.1 p.2) ∧
        ∃ (H : OpenSubgroup G) (_ : CompactSpace H) (m : ℕ) (j : B →L[E] (Fin m → C(H, E))),
          Topology.IsClosedEmbedding j ∧
          ∀ (h : H) (v : B), j (π h.1 v) = rightRegularContinuousMapPi E H m h (j v)) :=
  rfl

/-- Equivalence characterization of `ContRepresentation.IsAdmissibleBanach`. -/
@[simp, grind =]
theorem isAdmissibleBanach_iff {π : ContRepresentation E G B} :
    π.IsAdmissibleBanach ↔
      CompleteSpace B ∧ Continuous (fun p : G × B ↦ π p.1 p.2) ∧
        ∃ (H : OpenSubgroup G) (_ : CompactSpace H) (m : ℕ) (j : B →L[E] (Fin m → C(H, E))),
          Topology.IsClosedEmbedding j ∧
          ∀ (h : H) (v : B), j (π h.1 v) = rightRegularContinuousMapPi E H m h (j v) :=
  Iff.rfl

/-- An admissible Banach representation has a complete underlying space. -/
theorem IsAdmissibleBanach.completeSpace {π : ContRepresentation E G B}
    (hπ : π.IsAdmissibleBanach) : CompleteSpace B :=
  hπ.1

/-- An admissible Banach representation has a jointly continuous action map. -/
theorem IsAdmissibleBanach.continuous_action {π : ContRepresentation E G B}
    (hπ : π.IsAdmissibleBanach) : Continuous (fun p : G × B ↦ π p.1 p.2) :=
  hπ.2.1

end BanachDefs

/-! ### Smooth vectors and central-character eigenspaces -/

section SmoothSubmodule

variable {E G V : Type*} [Ring E] [Group G] [TopologicalSpace G] [AddCommGroup V]
  [TopologicalSpace V] [IsTopologicalAddGroup V] [Module E V]

/-- The `G`-smooth `E`-submodule of a continuous representation `π : ContRepresentation E G V`,
consisting of vectors fixed pointwise by some open subgroup of `G`. -/
@[expose] def smoothSubmodule (π : ContRepresentation E G V) : Submodule E V where
  carrier := {v : V | ∃ K : OpenSubgroup G, ∀ k ∈ K, π k v = v}
  zero_mem' := ⟨⊤, fun k _ ↦ map_zero (π k)⟩
  add_mem' {v₁ v₂} := by
    rintro ⟨K₁, h₁⟩ ⟨K₂, h₂⟩
    exact ⟨K₁ ⊓ K₂, fun k hk ↦ by rw [map_add, h₁ k hk.1, h₂ k hk.2]⟩
  smul_mem' c v := by
    rintro ⟨K, h⟩
    exact ⟨K, fun k hk ↦ by rw [map_smul, h k hk]⟩

/-- Definitional unfolding of `smoothSubmodule`. -/
theorem smoothSubmodule_def (π : ContRepresentation E G V) :
    (π.smoothSubmodule : Set V) = {v : V | ∃ K : OpenSubgroup G, ∀ k ∈ K, π k v = v} :=
  rfl

/-- Membership criterion for `ContRepresentation.smoothSubmodule`. -/
@[simp, grind =]
theorem mem_smoothSubmodule_iff {π : ContRepresentation E G V} {v : V} :
    v ∈ π.smoothSubmodule ↔ ∃ K : OpenSubgroup G, ∀ k ∈ K, π k v = v :=
  Iff.rfl

/-- Every `G`-invariant vector of a continuous representation is `G`-smooth. -/
theorem invariants_le_smoothSubmodule (π : ContRepresentation E G V) :
    π.invariants ≤ π.smoothSubmodule :=
  fun _ hv ↦ ⟨⊤, fun k _ ↦ hv k⟩

end SmoothSubmodule

section CentralCharEigenspace

variable {E G Z V : Type*} [CommRing E] [Group G] [Group Z] [AddCommGroup V]
  [TopologicalSpace V] [IsTopologicalAddGroup V] [Module E V]

/-- The `ψ`-eigenspace inside an `E`-submodule `N ≤ V` for a group homomorphism `ι : Z →* G` and
character `ψ : Z →* Eˣ` under `π : ContRepresentation E G V`. -/
@[expose] def centralCharEigenspace (π : ContRepresentation E G V) (ι : Z →* G)
    (N : Submodule E V) (ψ : Z →* Eˣ) : Submodule E V where
  carrier := {v : V | v ∈ N ∧ ∀ z : Z, π (ι z) v = (ψ z : E) • v}
  zero_mem' := ⟨N.zero_mem, fun z ↦ by simp⟩
  add_mem' {v₁ v₂} hv₁ hv₂ :=
    ⟨N.add_mem hv₁.1 hv₂.1, fun z ↦ by rw [map_add, hv₁.2 z, hv₂.2 z, smul_add]⟩
  smul_mem' c v hv :=
    ⟨N.smul_mem c hv.1, fun z ↦ by rw [map_smul, hv.2 z, smul_comm]⟩

/-- Definitional unfolding of `centralCharEigenspace`. -/
theorem centralCharEigenspace_def (π : ContRepresentation E G V) (ι : Z →* G)
    (N : Submodule E V) (ψ : Z →* Eˣ) :
    (π.centralCharEigenspace ι N ψ : Set V) =
      {v : V | v ∈ N ∧ ∀ z : Z, π (ι z) v = (ψ z : E) • v} :=
  rfl

/-- Membership criterion for `ContRepresentation.centralCharEigenspace`. -/
@[simp, grind =]
theorem mem_centralCharEigenspace_iff {π : ContRepresentation E G V} {ι : Z →* G}
    {N : Submodule E V} {ψ : Z →* Eˣ} {v : V} :
    v ∈ π.centralCharEigenspace ι N ψ ↔ v ∈ N ∧ ∀ z : Z, π (ι z) v = (ψ z : E) • v :=
  Iff.rfl

/-- The `ψ`-eigenspace inside `N` is a submodule of `N`. -/
theorem centralCharEigenspace_le (π : ContRepresentation E G V) (ι : Z →* G)
    (N : Submodule E V) (ψ : Z →* Eˣ) :
    π.centralCharEigenspace ι N ψ ≤ N :=
  fun _ hv ↦ hv.1

end CentralCharEigenspace

/-! ### Hilbert-space unitarity bridge, equivariant permanence, and smooth calculus -/

section HilbertBridge

variable {𝕜 G B : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [NormedAddCommGroup B]
  [InnerProductSpace 𝕜 B] [CompleteSpace B]

/-- Over `ℝ` or `ℂ` on a complete inner-product space `B`, a continuous representation `π` is
Banach norm-unitary if and only if its action is jointly continuous and `π.IsUnitary`. -/
theorem isBanachNormUnitary_iff_continuous_and_isUnitary (π : ContRepresentation 𝕜 G B) :
    π.IsBanachNormUnitary ↔ Continuous (fun p : G × B ↦ π p.1 p.2) ∧ π.IsUnitary := by
  rw [isBanachNormUnitary_iff, isUnitary_iff_norm_map]
  exact ⟨fun ⟨_, hcont, hnorm⟩ ↦ ⟨hcont, hnorm⟩,
    fun ⟨hcont, hnorm⟩ ↦ ⟨inferInstance, hcont, hnorm⟩⟩

/-- Over `ℝ` or `ℂ` on a complete inner-product space `B`, a continuous representation `π` is
Banach norm-unitary if and only if its action is jointly continuous and preserves the inner
product. -/
theorem isBanachNormUnitary_iff_continuous_and_inner (π : ContRepresentation 𝕜 G B) :
    π.IsBanachNormUnitary ↔
      Continuous (fun p : G × B ↦ π p.1 p.2) ∧
        ∀ (g : G) (v w : B), ⟪π g v, π g w⟫_𝕜 = ⟪v, w⟫_𝕜 := by
  rw [isBanachNormUnitary_iff]
  refine ⟨fun ⟨_, hcont, hnorm⟩ ↦
      ⟨hcont, fun g ↦ (LinearMap.norm_map_iff_inner_map_map (π g)).mp (hnorm g)⟩,
    fun ⟨hcont, hinner⟩ ↦
      ⟨inferInstance, hcont,
        fun g ↦ (LinearMap.norm_map_iff_inner_map_map (π g)).mpr (hinner g)⟩⟩

end HilbertBridge

section Permanence

variable {E G B₁ B₂ B : Type*} [NormedField E] [Group G] [TopologicalSpace G]
  [NormedAddCommGroup B₁] [NormedSpace E B₁]
  [NormedAddCommGroup B₂] [NormedSpace E B₂]
  [NormedAddCommGroup B] [NormedSpace E B]

/-- Banach norm-unitarity transfers across any `G`-equivariant linear isometric equivalence
`e : B₁ ≃ₗᵢ[E] B₂`. -/
theorem IsBanachNormUnitary.of_linearIsometryEquiv {π₁ : ContRepresentation E G B₁}
    {π₂ : ContRepresentation E G B₂} (hπ₁ : π₁.IsBanachNormUnitary) (e : B₁ ≃ₗᵢ[E] B₂)
    (he : ∀ (g : G) (v : B₁), e (π₁ g v) = π₂ g (e v)) :
    π₂.IsBanachNormUnitary := by
  refine ⟨?_, ?_, ?_⟩
  · have := hπ₁.completeSpace
    exact (completeSpace_congr (e := e.toEquiv)
      e.toContinuousLinearEquiv.isUniformEmbedding).mp this
  · have hEq : (fun p : G × B₂ ↦ π₂ p.1 p.2) =
        fun p : G × B₂ ↦ e (π₁ p.1 (e.symm p.2)) := by
      ext ⟨g, w⟩
      simpa using (he g (e.symm w)).symm
    rw [hEq]
    exact e.continuous.comp
      (hπ₁.continuous_action.comp (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd)))
  · intro g w
    have hw : π₂ g w = e (π₁ g (e.symm w)) := by
      simpa using (he g (e.symm w)).symm
    rw [hw, e.norm_map, hπ₁.norm_map, e.symm.norm_map]

/-- Two continuous representations intertwined by a linear isometric equivalence are simultaneously
Banach norm-unitary. -/
theorem isBanachNormUnitary_iff_of_linearIsometryEquiv {π₁ : ContRepresentation E G B₁}
    {π₂ : ContRepresentation E G B₂} (e : B₁ ≃ₗᵢ[E] B₂)
    (he : ∀ (g : G) (v : B₁), e (π₁ g v) = π₂ g (e v)) :
    π₁.IsBanachNormUnitary ↔ π₂.IsBanachNormUnitary := by
  refine ⟨fun h ↦ h.of_linearIsometryEquiv e he, fun h ↦ h.of_linearIsometryEquiv e.symm ?_⟩
  intro g w
  apply e.injective
  simpa using (he g (e.symm w)).symm

/-- Transporting a Banach norm-unitary representation along a linear isometric equivalence via
`ContinuousLinearEquiv.congr` preserves Banach norm-unitarity. -/
theorem IsBanachNormUnitary.congr {π₁ : ContRepresentation E G B₁}
    (hπ₁ : π₁.IsBanachNormUnitary) (e : B₁ ≃ₗᵢ[E] B₂) :
    (ContinuousLinearEquiv.congr e.toContinuousLinearEquiv π₁).IsBanachNormUnitary :=
  hπ₁.of_linearIsometryEquiv e fun g v ↦ by simp

/-- Restricting a jointly continuous representation to an invariant submodule preserves joint
continuity of the action map. -/
private lemma continuous_action_subrepresentation {π : ContRepresentation E G B}
    (hcont : Continuous (fun p : G × B ↦ π p.1 p.2)) {W : Submodule E B}
    (hW : ∀ g, ∀ v ∈ W, π g v ∈ W) :
    Continuous (fun p : G × W ↦ π.subrepresentation W hW p.1 p.2) := by
  rw [Topology.IsInducing.subtypeVal.continuous_iff]
  exact (hcont.comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).congr fun p ↦
      (coe_subrepresentation_apply p.1 p.2).symm

/-- Restricting a Banach norm-unitary representation to a closed `G`-invariant subspace yields a
Banach norm-unitary subrepresentation. -/
theorem IsBanachNormUnitary.subrepresentation {π : ContRepresentation E G B}
    (hπ : π.IsBanachNormUnitary) {W : Submodule E B} (hWclosed : IsClosed (W : Set B))
    (hW : ∀ g, ∀ v ∈ W, π g v ∈ W) :
    (π.subrepresentation W hW).IsBanachNormUnitary := by
  have := hπ.completeSpace
  refine ⟨hWclosed.completeSpace_coe, continuous_action_subrepresentation hπ.continuous_action hW,
    fun g v ↦ ?_⟩
  rw [← Submodule.norm_coe, ← Submodule.norm_coe (s := W) v, coe_subrepresentation_apply,
    hπ.norm_map]

section TopologicalGroup

variable [IsTopologicalGroup G]

/-- Admissibility transfers across any `G`-equivariant continuous linear equivalence
`e : B₁ ≃L[E] B₂`. -/
theorem IsAdmissibleBanach.of_continuousLinearEquiv {π₁ : ContRepresentation E G B₁}
    {π₂ : ContRepresentation E G B₂} (hπ₁ : π₁.IsAdmissibleBanach) (e : B₁ ≃L[E] B₂)
    (he : ∀ (g : G) (v : B₁), e (π₁ g v) = π₂ g (e v)) :
    π₂.IsAdmissibleBanach := by
  obtain ⟨hcomp₁, hcont₁, H, hHcomp, m, j, hjclosed, hjequiv⟩ := hπ₁
  refine ⟨?_, ?_, H, hHcomp, m, j.comp e.symm.toContinuousLinearMap, ?_, ?_⟩
  · exact (completeSpace_congr (e := e.toEquiv) e.isUniformEmbedding).mp hcomp₁
  · have hEq : (fun p : G × B₂ ↦ π₂ p.1 p.2) =
        fun p : G × B₂ ↦ e (π₁ p.1 (e.symm p.2)) := by
      ext ⟨g, w⟩
      simpa using (he g (e.symm w)).symm
    rw [hEq]
    exact e.continuous.comp
      (hcont₁.comp (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd)))
  · exact hjclosed.comp e.symm.toHomeomorph.isClosedEmbedding
  · intro h w
    have hw : e.symm (π₂ h.1 w) = π₁ h.1 (e.symm w) := by
      apply e.injective
      simpa using (he h.1 (e.symm w)).symm
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hw, hjequiv h]

/-- Two continuous representations intertwined by a continuous linear equivalence are
simultaneously admissible. -/
theorem isAdmissibleBanach_iff_of_continuousLinearEquiv {π₁ : ContRepresentation E G B₁}
    {π₂ : ContRepresentation E G B₂} (e : B₁ ≃L[E] B₂)
    (he : ∀ (g : G) (v : B₁), e (π₁ g v) = π₂ g (e v)) :
    π₁.IsAdmissibleBanach ↔ π₂.IsAdmissibleBanach := by
  refine ⟨fun h ↦ h.of_continuousLinearEquiv e he,
    fun h ↦ h.of_continuousLinearEquiv e.symm ?_⟩
  intro g w
  apply e.injective
  simpa using (he g (e.symm w)).symm

/-- Transporting an admissible Banach representation along a continuous linear equivalence via
`ContinuousLinearEquiv.congr` preserves admissibility. -/
theorem IsAdmissibleBanach.congr {π₁ : ContRepresentation E G B₁}
    (hπ₁ : π₁.IsAdmissibleBanach) (e : B₁ ≃L[E] B₂) :
    (ContinuousLinearEquiv.congr e π₁).IsAdmissibleBanach :=
  hπ₁.of_continuousLinearEquiv e fun g v ↦ by simp

/-- Transport along a continuous linear equivalence preserves and reflects admissibility. -/
theorem isAdmissibleBanach_congr_iff (e : B₁ ≃L[E] B₂) (π₁ : ContRepresentation E G B₁) :
    (ContinuousLinearEquiv.congr e π₁).IsAdmissibleBanach ↔ π₁.IsAdmissibleBanach :=
  (isAdmissibleBanach_iff_of_continuousLinearEquiv e fun g v ↦ by simp).symm

/-- Restricting an admissible Banach representation to a closed `G`-invariant subspace yields an
admissible Banach subrepresentation. -/
theorem IsAdmissibleBanach.subrepresentation {π : ContRepresentation E G B}
    (hπ : π.IsAdmissibleBanach) {W : Submodule E B} (hWclosed : IsClosed (W : Set B))
    (hW : ∀ g, ∀ v ∈ W, π g v ∈ W) :
    (π.subrepresentation W hW).IsAdmissibleBanach := by
  obtain ⟨hcomp, hcont, H, hHcomp, m, j, hjclosed, hjequiv⟩ := hπ
  refine ⟨hWclosed.completeSpace_coe, continuous_action_subrepresentation hcont hW, H, hHcomp, m,
    j.comp W.subtypeL, hjclosed.comp (W.isClosedEmbedding_subtypeL hWclosed), fun h v ↦ ?_⟩
  simp only [ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL, Submodule.coe_subtype,
    coe_subrepresentation_apply]
  exact hjequiv h v

end TopologicalGroup

end Permanence

section SmoothFunctoriality

variable {E G V W : Type*} [Ring E] [Group G] [TopologicalSpace G]
  [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V] [Module E V]
  [AddCommGroup W] [TopologicalSpace W] [IsTopologicalAddGroup W] [Module E W]

section GroupAction

variable [IsTopologicalGroup G]

/-- The `G`-smooth submodule of a continuous representation of a topological group `G` is
`G`-invariant: if `K` fixes `v`, the open conjugate subgroup `g K g⁻¹` fixes `π g v`. -/
theorem apply_mem_smoothSubmodule (π : ContRepresentation E G V) (g : G) {v : V}
    (hv : v ∈ π.smoothSubmodule) :
    π g v ∈ π.smoothSubmodule := by
  obtain ⟨K, hK⟩ := hv
  refine ⟨K.comap (MulAut.conj g⁻¹).toMonoidHom (IsTopologicalGroup.continuous_conj g⁻¹),
    fun x hx ↦ ?_⟩
  have hmem : g⁻¹ * x * g ∈ K := by
    simpa [MulAut.conj_apply] using hx
  calc
    π x (π g v) = π (x * g) v := by rw [map_mul, mul_apply_eq_comp]
    _ = π (g * (g⁻¹ * x * g)) v := by group
    _ = π g (π (g⁻¹ * x * g) v) := by rw [map_mul, mul_apply_eq_comp]
    _ = π g v := by rw [hK _ hmem]

/-- The continuous subrepresentation obtained by restricting `π` to `π.smoothSubmodule`. -/
@[expose] def smoothSubrepresentation (π : ContRepresentation E G V) :
    ContRepresentation E G π.smoothSubmodule :=
  π.subrepresentation π.smoothSubmodule fun g _ hv ↦ π.apply_mem_smoothSubmodule g hv

/-- Definitional unfolding of `smoothSubrepresentation`. -/
theorem smoothSubrepresentation_def (π : ContRepresentation E G V) :
    π.smoothSubrepresentation =
      π.subrepresentation π.smoothSubmodule fun g _ hv ↦ π.apply_mem_smoothSubmodule g hv :=
  rfl

/-- Coercion of `π.smoothSubrepresentation g v` to `V` agrees with `π g v`. -/
@[simp, grind =]
theorem coe_smoothSubrepresentation_apply (π : ContRepresentation E G V) (g : G)
    (v : π.smoothSubmodule) :
    ((π.smoothSubrepresentation g v : π.smoothSubmodule) : V) = π g v := by
  rw [smoothSubrepresentation_def, coe_subrepresentation_apply]

end GroupAction

/-- Every continuous `G`-intertwining map sends `G`-smooth vectors into `G`-smooth vectors. -/
theorem _root_.ContIntertwiningMap.apply_mem_smoothSubmodule {π₁ : ContRepresentation E G V}
    {π₂ : ContRepresentation E G W} (T : ContIntertwiningMap π₁ π₂) {v : V}
    (hv : v ∈ π₁.smoothSubmodule) :
    T v ∈ π₂.smoothSubmodule := by
  obtain ⟨K, hK⟩ := hv
  refine ⟨K, fun k hk ↦ ?_⟩
  rw [← T.isIntertwining k v, hK k hk]

/-- The image of the `G`-smooth submodule under any continuous `G`-intertwining map lies in the
target `G`-smooth submodule. -/
theorem _root_.ContIntertwiningMap.map_smoothSubmodule_le {π₁ : ContRepresentation E G V}
    {π₂ : ContRepresentation E G W} (T : ContIntertwiningMap π₁ π₂) :
    π₁.smoothSubmodule.map T.toContinuousLinearMap.toLinearMap ≤ π₂.smoothSubmodule := by
  rintro _ ⟨v, hv, rfl⟩
  exact T.apply_mem_smoothSubmodule hv

end SmoothFunctoriality

section CentralCharInvariance

variable {E G Z V : Type*} [CommRing E] [Group G] [Group Z]
  [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V] [Module E V]

/-- When every `ι z` commutes with `G` inside `G` and `N` is `G`-invariant, the `ψ`-eigenspace
`π.centralCharEigenspace ι N ψ` is `G`-invariant. -/
theorem apply_mem_centralCharEigenspace (π : ContRepresentation E G V) {ι : Z →* G}
    {N : Submodule E V} {ψ : Z →* Eˣ} (hcomm : ∀ (z : Z) (g : G), ι z * g = g * ι z)
    (hN : ∀ g, ∀ v ∈ N, π g v ∈ N) (g : G) {v : V} (hv : v ∈ π.centralCharEigenspace ι N ψ) :
    π g v ∈ π.centralCharEigenspace ι N ψ := by
  refine ⟨hN g v hv.1, fun z ↦ ?_⟩
  calc
    π (ι z) (π g v) = π (ι z * g) v := by rw [map_mul, mul_apply_eq_comp]
    _ = π (g * ι z) v := by rw [hcomm z g]
    _ = π g (π (ι z) v) := by rw [map_mul, mul_apply_eq_comp]
    _ = π g ((ψ z : E) • v) := by rw [hv.2 z]
    _ = (ψ z : E) • π g v := map_smul (π g) (ψ z : E) v

end CentralCharInvariance

/-! ### Compact-group admissibility and unitarity -/

section CompactGroupAdmissible

/-- Joint continuity of the right-regular action `G × C(G, E) → C(G, E)` on a compact topological
group `G`. -/
theorem continuous_action_rightRegularContinuousMap (E G : Type*) [NormedField E]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] :
    Continuous (fun p : G × C(G, E) ↦ rightRegularContinuousMap E G p.1 p.2) := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  have hcont : Continuous (fun q : (G × C(G, E)) × G ↦ (q.1.2, q.2 * q.1.1)) :=
    (continuous_snd.comp continuous_fst).prodMk
      (continuous_snd.mul (continuous_fst.comp continuous_fst))
  exact continuous_eval.comp hcont

variable (E G : Type*) [NormedField E] [CompleteSpace E] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

/-- For every compact topological group `G` and complete normed field `E`, the right-regular
representation `rightRegularContinuousMap E G` on `C(G, E)` is Banach norm-unitary. -/
theorem isBanachNormUnitary_rightRegularContinuousMap :
    (rightRegularContinuousMap E G).IsBanachNormUnitary :=
  ⟨inferInstance, continuous_action_rightRegularContinuousMap E G,
    norm_rightRegularContinuousMap_apply E G⟩

/-- Canonical continuous linear equivalence between `C(G, E)` and `Fin 1 → C(⊤ : OpenSubgroup G, E)`
used in the admissibility embedding of `rightRegularContinuousMap E G`. -/
private noncomputable def continuousMapEquivFinOneTop :
    C(G, E) ≃L[E] (Fin 1 → C((⊤ : OpenSubgroup G), E)) :=
  let ιTop : C((⊤ : OpenSubgroup G), G) := ⟨Subtype.val, continuous_subtype_val⟩
  let σTop : C(G, (⊤ : OpenSubgroup G)) :=
    ⟨fun x ↦ ⟨x, OpenSubgroup.mem_top x⟩, Continuous.subtype_mk continuous_id _⟩
  { toFun := fun f _ ↦ f.comp ιTop
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl
    invFun := fun v ↦ (v 0).comp σTop
    left_inv := fun f ↦ by ext x; rfl
    right_inv := fun v ↦ by
      ext i x
      rw [Fin.eq_zero i]
      rfl
    continuous_toFun := continuous_pi fun _ ↦ (ContinuousMap.compCLM E E ιTop).continuous
    continuous_invFun := (ContinuousMap.compCLM E E σTop).continuous.comp (continuous_apply 0) }

/-- For every compact topological group `G` and complete normed field `E`, the right-regular
representation `rightRegularContinuousMap E G` on `C(G, E)` is admissible. -/
theorem isAdmissibleBanach_rightRegularContinuousMap :
    (rightRegularContinuousMap E G).IsAdmissibleBanach := by
  refine ⟨inferInstance, continuous_action_rightRegularContinuousMap E G, ⊤, inferInstance, 1,
    (continuousMapEquivFinOneTop E G).toContinuousLinearMap,
    (continuousMapEquivFinOneTop E G).toHomeomorph.isClosedEmbedding, fun h f ↦ ?_⟩
  ext i x
  rfl

end CompactGroupAdmissible

end ContRepresentation

/-! ### `p`-adic valuation sphere indicators and infinite-dimensionality of `C(ℤ_[p], ℚ_[p])` -/

namespace PadicInt

section SphereIndicators

variable (p : ℕ) [hp : Fact p.Prime]

/-- The `p`-adic valuation sphere `{x : ℤ_[p] | ‖x‖ = (p : ℝ) ^ (-(n : ℤ))}` is clopen in `ℤ_[p]`
by ultrametricity. -/
theorem isClopen_padicSphere (n : ℕ) :
    IsClopen {x : ℤ_[p] | ‖x‖ = (p : ℝ) ^ (-(n : ℤ))} := by
  have hpos : (0 : ℝ) < (p : ℝ) ^ (-(n : ℤ)) := zpow_pos (Nat.cast_pos.mpr hp.out.pos) _
  have hset : {x : ℤ_[p] | ‖x‖ = (p : ℝ) ^ (-(n : ℤ))} =
      Metric.sphere (0 : ℤ_[p]) ((p : ℝ) ^ (-(n : ℤ))) := by
    ext x
    simp
  rw [hset]
  exact IsUltrametricDist.isClopen_sphere (0 : ℤ_[p]) hpos.ne'

/-- Indicator continuous function `1_{‖x‖ = p^{-n}} : C(ℤ_[p], ℚ_[p])` of the `n`-th `p`-adic
valuation sphere in `ℤ_[p]`. -/
@[expose] noncomputable def padicSphereIndicator (n : ℕ) : C(ℤ_[p], ℚ_[p]) where
  toFun := Set.indicator {x : ℤ_[p] | ‖x‖ = (p : ℝ) ^ (-(n : ℤ))} 1
  continuous_toFun := (isClopen_padicSphere p n).continuous_indicator continuous_const

/-- Definitional unfolding of `padicSphereIndicator`. -/
theorem padicSphereIndicator_def (n : ℕ) :
    (padicSphereIndicator p n : ℤ_[p] → ℚ_[p]) =
      Set.indicator {x : ℤ_[p] | ‖x‖ = (p : ℝ) ^ (-(n : ℤ))} 1 :=
  rfl

/-- Pointwise evaluation of `padicSphereIndicator p n` as a sphere indicator function. -/
@[simp, grind =]
theorem padicSphereIndicator_apply (n : ℕ) (x : ℤ_[p]) :
    padicSphereIndicator p n x =
      Set.indicator {y : ℤ_[p] | ‖y‖ = (p : ℝ) ^ (-(n : ℤ))} (1 : ℤ_[p] → ℚ_[p]) x :=
  rfl

/-- `padicSphereIndicator p n` takes the value `1` on the `n`-th `p`-adic valuation sphere. -/
theorem padicSphereIndicator_apply_of_norm_eq {n : ℕ} {x : ℤ_[p]}
    (hx : ‖x‖ = (p : ℝ) ^ (-(n : ℤ))) :
    padicSphereIndicator p n x = 1 :=
  Set.indicator_of_mem hx 1

/-- `padicSphereIndicator p n` takes the value `0` outside the `n`-th `p`-adic valuation sphere. -/
theorem padicSphereIndicator_apply_of_norm_ne {n : ℕ} {x : ℤ_[p]}
    (hx : ‖x‖ ≠ (p : ℝ) ^ (-(n : ℤ))) :
    padicSphereIndicator p n x = 0 :=
  Set.indicator_of_notMem hx 1

/-- Evaluating `padicSphereIndicator p n` at `p ^ n ∈ ℤ_[p]` gives `1`. -/
@[grind =]
theorem padicSphereIndicator_apply_pow_self (n : ℕ) :
    padicSphereIndicator p n ((p : ℤ_[p]) ^ n) = 1 :=
  padicSphereIndicator_apply_of_norm_eq p (norm_p_pow n)

/-- Evaluating `padicSphereIndicator p j` at `p ^ i ∈ ℤ_[p]` gives `0` whenever `i ≠ j`. -/
theorem padicSphereIndicator_apply_pow_of_ne {i j : ℕ} (hij : i ≠ j) :
    padicSphereIndicator p j ((p : ℤ_[p]) ^ i) = 0 := by
  refine padicSphereIndicator_apply_of_norm_ne p ?_
  rw [norm_p_pow]
  have hp1 : (1 : ℝ) < p := Nat.one_lt_cast.mpr hp.out.one_lt
  intro hEq
  have hinj := zpow_right_injective₀ (Nat.cast_pos.mpr hp.out.pos) hp1.ne' hEq
  omega

/-- Every `p`-adic sphere indicator has supremum norm `1` in `C(ℤ_[p], ℚ_[p])`. -/
@[simp, grind =]
theorem norm_padicSphereIndicator (n : ℕ) :
    ‖padicSphereIndicator p n‖ = 1 := by
  apply le_antisymm
  · rw [ContinuousMap.norm_le _ zero_le_one]
    intro x
    by_cases hx : ‖x‖ = (p : ℝ) ^ (-(n : ℤ))
    · rw [padicSphereIndicator_apply_of_norm_eq p hx, norm_one]
    · rw [padicSphereIndicator_apply_of_norm_ne p hx, norm_zero]
      exact zero_le_one
  · have hval := (padicSphereIndicator p n).norm_coe_le_norm ((p : ℤ_[p]) ^ n)
    simpa [padicSphereIndicator_apply_pow_self] using hval

/-- The family `(padicSphereIndicator p n)_{n : ℕ}` is linearly independent over `ℚ_[p]`. -/
theorem linearIndependent_padicSphereIndicator :
    LinearIndependent ℚ_[p] (padicSphereIndicator p) := by
  rw [linearIndependent_iff']
  intro s c hsum i hi
  have heval : (∑ j ∈ s, c j • padicSphereIndicator p j) ((p : ℤ_[p]) ^ i) = 0 := by
    rw [hsum, ContinuousMap.zero_apply]
  rw [ContinuousMap.coe_sum, Finset.sum_apply] at heval
  have hsingle : ∑ j ∈ s, (c j • padicSphereIndicator p j) ((p : ℤ_[p]) ^ i) = c i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [padicSphereIndicator_apply_pow_of_ne p hji.symm]
    · intro hi'
      exact False.elim (hi' hi)
  exact hsingle.symm.trans heval

/-- The `ℚ_[p]`-Banach space `C(ℤ_[p], ℚ_[p])` is infinite-dimensional over `ℚ_[p]`. -/
theorem not_finiteDimensional_continuousMap_padic :
    ¬ FiniteDimensional ℚ_[p] C(ℤ_[p], ℚ_[p]) := by
  intro hfin
  have hfinite : Finite ℕ := (linearIndependent_padicSphereIndicator p).finite
  exact not_finite ℕ

end SphereIndicators

end PadicInt

/-! ### `p`-adic right-regular realization, non-unitary/non-admissible separation, and witnesses -/

namespace ContRepresentation

section PadicRepresentations

variable (p : ℕ) [hp : Fact p.Prime]

/-- Linear isometric equivalence `C(Multiplicative ℤ_[p], ℚ_[p]) ≃ₗᵢ[ℚ_[p]] C(ℤ_[p], ℚ_[p])`
identifying continuous functions on `Multiplicative ℤ_[p]` with `C(ℤ_[p], ℚ_[p])`. -/
@[expose] noncomputable def continuousMapMultiplicativePadicIntEquiv :
    C(Multiplicative ℤ_[p], ℚ_[p]) ≃ₗᵢ[ℚ_[p]] C(ℤ_[p], ℚ_[p]) where
  toFun f := f.comp ⟨Multiplicative.ofAdd, continuous_ofAdd⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f := f.comp ⟨Multiplicative.toAdd, continuous_toAdd⟩
  left_inv f := by ext x; rfl
  right_inv f := by ext x; rfl
  norm_map' f := by
    apply le_antisymm
    · rw [ContinuousMap.norm_le _ (norm_nonneg f)]
      exact fun x ↦ f.norm_coe_le_norm (Multiplicative.ofAdd x)
    · rw [ContinuousMap.norm_le _ (norm_nonneg _)]
      exact fun x ↦
        (f.comp ⟨Multiplicative.ofAdd, continuous_ofAdd⟩).norm_coe_le_norm (Multiplicative.toAdd x)

/-- Forward evaluation of `continuousMapMultiplicativePadicIntEquiv p`. -/
@[simp, grind =]
theorem continuousMapMultiplicativePadicIntEquiv_apply
    (f : C(Multiplicative ℤ_[p], ℚ_[p])) (x : ℤ_[p]) :
    continuousMapMultiplicativePadicIntEquiv p f x = f (Multiplicative.ofAdd x) :=
  rfl

/-- Inverse evaluation of `continuousMapMultiplicativePadicIntEquiv p`. -/
@[simp, grind =]
theorem continuousMapMultiplicativePadicIntEquiv_symm_apply
    (f : C(ℤ_[p], ℚ_[p])) (x : Multiplicative ℤ_[p]) :
    (continuousMapMultiplicativePadicIntEquiv p).symm f x = f x.toAdd :=
  rfl

/-- Additive right-regular continuous representation of `Multiplicative ℤ_[p]` on `C(ℤ_[p], ℚ_[p])`,
acting by `(padicAddRightRegularRep p g f) x = f (x + g.toAdd)`. -/
@[expose] noncomputable def padicAddRightRegularRep :
    ContRepresentation ℚ_[p] (Multiplicative ℤ_[p]) C(ℤ_[p], ℚ_[p]) :=
  ContinuousLinearEquiv.congr
    (continuousMapMultiplicativePadicIntEquiv p).toContinuousLinearEquiv
    (rightRegularContinuousMap ℚ_[p] (Multiplicative ℤ_[p]))

/-- Definitional unfolding of `padicAddRightRegularRep`. -/
theorem padicAddRightRegularRep_def :
    padicAddRightRegularRep p =
      ContinuousLinearEquiv.congr
        (continuousMapMultiplicativePadicIntEquiv p).toContinuousLinearEquiv
        (rightRegularContinuousMap ℚ_[p] (Multiplicative ℤ_[p])) :=
  rfl

/-- Pointwise evaluation of `padicAddRightRegularRep p g` on `f` at `x`. -/
@[simp, grind =]
theorem padicAddRightRegularRep_apply (g : Multiplicative ℤ_[p]) (f : C(ℤ_[p], ℚ_[p]))
    (x : ℤ_[p]) :
    padicAddRightRegularRep p g f x = f (x + g.toAdd) := by
  rw [padicAddRightRegularRep_def, ContinuousLinearEquiv.congr_apply]
  rfl

/-- The additive right-regular representation of `Multiplicative ℤ_[p]` on `C(ℤ_[p], ℚ_[p])` is
Banach norm-unitary. -/
theorem isBanachNormUnitary_padicAddRightRegularRep :
    (padicAddRightRegularRep p).IsBanachNormUnitary :=
  (isBanachNormUnitary_rightRegularContinuousMap ℚ_[p] (Multiplicative ℤ_[p])).congr
    (continuousMapMultiplicativePadicIntEquiv p)

/-- The additive right-regular representation of `Multiplicative ℤ_[p]` on `C(ℤ_[p], ℚ_[p])` is
admissible. -/
theorem isAdmissibleBanach_padicAddRightRegularRep :
    (padicAddRightRegularRep p).IsAdmissibleBanach :=
  (isAdmissibleBanach_rightRegularContinuousMap ℚ_[p] (Multiplicative ℤ_[p])).congr
    (continuousMapMultiplicativePadicIntEquiv p).toContinuousLinearEquiv

/-! #### Non-unitary and non-admissible separation -/

/-- The continuous multiplicative representation of `ℚ_[p]ˣ` on `ℚ_[p]` acting by scalar
multiplication `u ↦ (u : ℚ_[p]) • id`. -/
@[expose] noncomputable def padicUnitsMulRep : ContRepresentation ℚ_[p] (ℚ_[p])ˣ ℚ_[p] :=
  .ofMonoidHom
    { toFun u := (u : ℚ_[p]) • ContinuousLinearMap.id ℚ_[p] ℚ_[p]
      map_one' := by ext; simp
      map_mul' u v := by ext; simp [mul_comm] }

/-- Definitional unfolding of `padicUnitsMulRep`. -/
theorem padicUnitsMulRep_def (u : (ℚ_[p])ˣ) :
    padicUnitsMulRep p u = (u : ℚ_[p]) • ContinuousLinearMap.id ℚ_[p] ℚ_[p] :=
  rfl

/-- Evaluation of `padicUnitsMulRep p u` at `x : ℚ_[p]`. -/
@[simp, grind =]
theorem padicUnitsMulRep_apply (u : (ℚ_[p])ˣ) (x : ℚ_[p]) :
    padicUnitsMulRep p u x = (u : ℚ_[p]) * x := by
  simp [padicUnitsMulRep_def]

/-- The multiplicative action of `ℚ_[p]ˣ` on `ℚ_[p]` is jointly continuous. -/
theorem continuous_action_padicUnitsMulRep :
    Continuous (fun q : (ℚ_[p])ˣ × ℚ_[p] ↦ padicUnitsMulRep p q.1 q.2) :=
  ((Units.continuous_val.comp continuous_fst).mul continuous_snd).congr fun q ↦
    (padicUnitsMulRep_apply p q.1 q.2).symm

/-- Although `ℚ_[p]` is complete and `padicUnitsMulRep p` is jointly continuous, the multiplicative
action of `ℚ_[p]ˣ` on `ℚ_[p]` is not Banach norm-unitary (`‖p · 1‖ = p⁻¹ ≠ 1`). -/
theorem not_isBanachNormUnitary_padicUnitsMulRep :
    ¬ (padicUnitsMulRep p).IsBanachNormUnitary := by
  intro hunit
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  let u : (ℚ_[p])ˣ := Units.mk0 (p : ℚ_[p]) hp0
  have hnorm := hunit.norm_map u (1 : ℚ_[p])
  rw [padicUnitsMulRep_apply, mul_one, Units.val_mk0, Padic.norm_p, norm_one] at hnorm
  have hp1 : (1 : ℝ) < p := Nat.one_lt_cast.mpr hp.out.one_lt
  exact (inv_lt_one_of_one_lt₀ hp1).ne hnorm

/-- The trivial continuous representation of the additive Banach group
`Multiplicative C(ℤ_[p], ℚ_[p])` on `ℚ_[p]`. -/
@[expose] noncomputable def trivialPadicContMapRep :
    ContRepresentation ℚ_[p] (Multiplicative C(ℤ_[p], ℚ_[p])) ℚ_[p] :=
  ContRepresentation.trivial ℚ_[p] (Multiplicative C(ℤ_[p], ℚ_[p])) ℚ_[p]

/-- Definitional unfolding of `trivialPadicContMapRep`. -/
theorem trivialPadicContMapRep_def :
    trivialPadicContMapRep p =
      ContRepresentation.trivial ℚ_[p] (Multiplicative C(ℤ_[p], ℚ_[p])) ℚ_[p] :=
  rfl

/-- Evaluation of `trivialPadicContMapRep p g` at `x : ℚ_[p]`. -/
@[simp, grind =]
theorem trivialPadicContMapRep_apply (g : Multiplicative C(ℤ_[p], ℚ_[p])) (x : ℚ_[p]) :
    trivialPadicContMapRep p g x = x :=
  rfl

/-- The trivial representation `trivialPadicContMapRep p` on `ℚ_[p]` is Banach norm-unitary. -/
theorem isBanachNormUnitary_trivialPadicContMapRep :
    (trivialPadicContMapRep p).IsBanachNormUnitary :=
  ⟨inferInstance, continuous_snd, fun _ _ ↦ rfl⟩

/-- The additive Banach group `Multiplicative C(ℤ_[p], ℚ_[p])` possesses no compact open subgroup:
any open neighborhood of `1` contains an infinite `(p : ℝ) ^ (-k : ℤ)`-separated sequence
`(p ^ k • padicSphereIndicator p n)_{n : ℕ}`, violating total boundedness. -/
theorem not_exists_compact_openSubgroup_continuousMap_padic :
    ¬ ∃ H : OpenSubgroup (Multiplicative C(ℤ_[p], ℚ_[p])), CompactSpace H := by
  rintro ⟨H, hHcomp⟩
  let S : Set C(ℤ_[p], ℚ_[p]) :=
    Multiplicative.ofAdd ⁻¹' (H : Set (Multiplicative C(ℤ_[p], ℚ_[p])))
  have hSopen : IsOpen S := H.isOpen.preimage continuous_ofAdd
  have h0mem : (0 : C(ℤ_[p], ℚ_[p])) ∈ S := H.one_mem
  obtain ⟨r, hrpos, hrball⟩ := Metric.isOpen_iff.mp hSopen 0 h0mem
  obtain ⟨k, hk⟩ := PadicInt.exists_pow_neg_lt p hrpos
  let g : ℕ → C(ℤ_[p], ℚ_[p]) := fun n ↦ ((p : ℚ_[p]) ^ k) • PadicInt.padicSphereIndicator p n
  have hgnorm (n : ℕ) : ‖g n‖ = (p : ℝ) ^ (-(k : ℤ)) := by
    simp [g, norm_smul, PadicInt.norm_padicSphereIndicator]
  have hgmem (n : ℕ) : Multiplicative.ofAdd (g n) ∈ H := by
    have hball : g n ∈ Metric.ball (0 : C(ℤ_[p], ℚ_[p])) r := by
      rw [Metric.mem_ball, dist_zero_right, hgnorm n]
      exact hk
    exact hrball hball
  have hK : IsCompact (Multiplicative.toAdd '' (H : Set (Multiplicative C(ℤ_[p], ℚ_[p])))) :=
    (isCompact_iff_compactSpace.mpr hHcomp).image continuous_toAdd
  have htb : TotallyBounded (Multiplicative.toAdd '' (H : Set (Multiplicative C(ℤ_[p], ℚ_[p])))) :=
    hK.totallyBounded
  have hpk_pos : (0 : ℝ) < (p : ℝ) ^ (-(k : ℤ)) := zpow_pos (Nat.cast_pos.mpr hp.out.pos) _
  have hε : (0 : ℝ) < (p : ℝ) ^ (-(k : ℤ)) / 3 := by positivity
  obtain ⟨t, htfin, htcov⟩ := Metric.totallyBounded_iff.mp htb ((p : ℝ) ^ (-(k : ℤ)) / 3) hε
  have hmap : ∀ n : ℕ, ∃ y ∈ t, dist (g n) y < (p : ℝ) ^ (-(k : ℤ)) / 3 := by
    intro n
    have hn : g n ∈ Multiplicative.toAdd '' (H : Set (Multiplicative C(ℤ_[p], ℚ_[p]))) :=
      ⟨Multiplicative.ofAdd (g n), hgmem n, rfl⟩
    simpa using htcov hn
  choose f hft hfdist using hmap
  have hfin_t : Finite t := htfin.to_subtype
  obtain ⟨m, n, hmn, hfm⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ ↦ (⟨f n, hft n⟩ : t))
  have hsep : (p : ℝ) ^ (-(k : ℤ)) ≤ dist (g m) (g n) := by
    rw [dist_eq_norm]
    have heval := (g m - g n).norm_coe_le_norm ((p : ℤ_[p]) ^ m)
    have hval : (g m - g n) ((p : ℤ_[p]) ^ m) = (p : ℚ_[p]) ^ k := by
      simp [g, PadicInt.padicSphereIndicator_apply_pow_of_ne p hmn]
    rw [hval] at heval
    simpa using heval
  have hfn_eq : f m = f n := congrArg Subtype.val hfm
  have hlt : dist (g m) (g n) < 2 * ((p : ℝ) ^ (-(k : ℤ)) / 3) := by
    calc
      dist (g m) (g n) ≤ dist (g m) (f m) + dist (f m) (g n) := dist_triangle _ _ _
      _ = dist (g m) (f m) + dist (g n) (f n) := by rw [hfn_eq, dist_comm (f n) (g n)]
      _ < (p : ℝ) ^ (-(k : ℤ)) / 3 + (p : ℝ) ^ (-(k : ℤ)) / 3 :=
        add_lt_add (hfdist m) (hfdist n)
      _ = 2 * ((p : ℝ) ^ (-(k : ℤ)) / 3) := by ring
  linarith

/-- The trivial representation `trivialPadicContMapRep p` of `Multiplicative C(ℤ_[p], ℚ_[p])` on
`ℚ_[p]` is not admissible (separating `IsBanachNormUnitary` from `IsAdmissibleBanach`). -/
theorem not_isAdmissibleBanach_trivialPadicContMapRep :
    ¬ (trivialPadicContMapRep p).IsAdmissibleBanach := by
  rintro ⟨_, _, H, hHcomp, _⟩
  exact not_exists_compact_openSubgroup_continuousMap_padic p ⟨H, hHcomp⟩

/-! #### Non-vacuity and non-tautology witnesses for `smoothSubmodule` -/

/-- The `0`-th `p`-adic sphere indicator (the indicator of `ℤ_[p]ˣ`) is a smooth vector in
`C(ℤ_[p], ℚ_[p])` under `padicAddRightRegularRep p`, fixed by the open subgroup `p ℤ_[p]`. -/
theorem padicSphereIndicator_zero_mem_smoothSubmodule :
    PadicInt.padicSphereIndicator p 0 ∈ (padicAddRightRegularRep p).smoothSubmodule := by
  let K : OpenSubgroup (Multiplicative ℤ_[p]) :=
    { carrier := {g | ‖g.toAdd‖ < 1}
      one_mem' := by simp
      mul_mem' := fun {a b} (ha : ‖a.toAdd‖ < 1) (hb : ‖b.toAdd‖ < 1) ↦ by
        change ‖(a * b).toAdd‖ < 1
        rw [toAdd_mul]
        exact (PadicInt.nonarchimedean a.toAdd b.toAdd).trans_lt (max_lt ha hb)
      inv_mem' := fun {a} (ha : ‖a.toAdd‖ < 1) ↦ by
        change ‖a⁻¹.toAdd‖ < 1
        rwa [toAdd_inv, norm_neg]
      isOpen' := isOpen_lt (continuous_norm.comp continuous_toAdd) continuous_const }
  refine ⟨K, fun k hk ↦ ?_⟩
  ext x
  rw [padicAddRightRegularRep_apply]
  have hk_lt : ‖k.toAdd‖ < 1 := hk
  by_cases hx : ‖x‖ = 1
  · have hxk : ‖x + k.toAdd‖ = 1 := by
      have hne : ‖x‖ ≠ ‖k.toAdd‖ := by linarith
      rw [PadicInt.norm_add_eq_max_of_ne hne, hx, max_eq_left hk_lt.le]
    simp [PadicInt.padicSphereIndicator_apply, hx, hxk]
  · have hxlt : ‖x‖ < 1 := lt_of_le_of_ne (PadicInt.norm_le_one x) hx
    have hxk_lt : ‖x + k.toAdd‖ < 1 :=
      (PadicInt.nonarchimedean x k.toAdd).trans_lt (max_lt hxlt hk_lt)
    have hxk : ‖x + k.toAdd‖ ≠ 1 := hxk_lt.ne
    simp [PadicInt.padicSphereIndicator_apply, hx, hxk]

/-- The continuous coercion map `ℤ_[p] → ℚ_[p]`, bundled in `C(ℤ_[p], ℚ_[p])`. -/
@[expose] def padicInclusionContinuousMap : C(ℤ_[p], ℚ_[p]) :=
  ⟨Subtype.val, PadicInt.isOpenEmbedding_coe.continuous⟩

/-- Evaluation of `padicInclusionContinuousMap p` at `x : ℤ_[p]` is the coercion `(x : ℚ_[p])`. -/
@[simp, grind =]
theorem padicInclusionContinuousMap_apply (x : ℤ_[p]) :
    padicInclusionContinuousMap p x = (x : ℚ_[p]) :=
  rfl

/-- The continuous inclusion `x ↦ (x : ℚ_[p])` in `C(ℤ_[p], ℚ_[p])` is NOT smooth under
`padicAddRightRegularRep p`, because every open subgroup of `Multiplicative ℤ_[p]` contains a
nonzero power `p ^ k`. -/
theorem padicInclusionContinuousMap_not_mem_smoothSubmodule :
    padicInclusionContinuousMap p ∉ (padicAddRightRegularRep p).smoothSubmodule := by
  rintro ⟨K, hK⟩
  let S : Set ℤ_[p] := Multiplicative.ofAdd ⁻¹' (K : Set (Multiplicative ℤ_[p]))
  have hSopen : IsOpen S := K.isOpen.preimage continuous_ofAdd
  obtain ⟨r, hrpos, hrball⟩ := Metric.isOpen_iff.mp hSopen 0 K.one_mem
  obtain ⟨k, hk⟩ := PadicInt.exists_pow_neg_lt p hrpos
  have hkmem : Multiplicative.ofAdd ((p : ℤ_[p]) ^ k) ∈ K := by
    have hball : (p : ℤ_[p]) ^ k ∈ Metric.ball (0 : ℤ_[p]) r := by
      rw [Metric.mem_ball, dist_zero_right, PadicInt.norm_p_pow]
      exact hk
    exact hrball hball
  have hfix := congrArg (fun f : C(ℤ_[p], ℚ_[p]) ↦ f 0)
    (hK (Multiplicative.ofAdd ((p : ℤ_[p]) ^ k)) hkmem)
  simp only [padicAddRightRegularRep_apply, toAdd_ofAdd, zero_add,
    padicInclusionContinuousMap_apply, PadicInt.coe_zero] at hfix
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  exact pow_ne_zero k hp0 (by simpa using hfix)

end PadicRepresentations

end ContRepresentation
