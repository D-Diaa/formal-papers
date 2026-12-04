module

public import PaperLib.Analysis.NormedSpace.RyllNardzewski
public import PaperLib.Analysis.NormedSpace.SuperReflexive

/-!
# Banach Property (T) and Relative Banach Property (T)

This module establishes the foundational definitions and core structural theorems for Banach
property `(T)` (Bader--Furman--Gelander--Monod) and relative Banach property `(T)` / `(T^proj)`
(Oppenheim / de Laat--de la Salle) for strongly continuous linear isometric group representations
`π : G →* (E ≃ₗᵢ[ℝ] E)` on real normed and Banach spaces.

## Main declarations

- **Strongly continuous representations & almost invariant vectors**:
  `BanachPropertyT.IsStronglyContinuous`, `BanachPropertyT.subrepresentation`,
  `BanachPropertyT.quotientRep`, `BanachPropertyT.complementRep`,
  `BanachPropertyT.HasAlmostInvariantVectors`,
  `BanachPropertyT.HasAlmostInvariantVectors.of_continuousLinearEquiv`.
- **Banach property `(T_E)`**:
  `BanachPropertyT.HasBanachPropertyT`, `BanachPropertyT.complementQuotientEquiv`,
  `BanachPropertyT.hasBanachPropertyT_iff_complement`,
  `BanachPropertyT.hasBanachPropertyT_forall_uniformConvex_iff_no_invariants`,
  `BanachPropertyT.hasBanachPropertyT_of_forall_uniformConvex_of_isSuperReflexive`,
  `BanachPropertyT.hasBanachPropertyT_forall_superReflexive_iff_uniformConvex`,
  `BanachPropertyT.HasBanachPropertyT.of_surjective_continuousHom`,
  `BanachPropertyT.hasBanachPropertyT_of_finite`,
  `BanachPropertyT.hasBanachPropertyT_of_quotient_finite_normal`,
  `BanachPropertyT.hasBanachPropertyT_forall_uniformConvex_of_quotient_finite_normal`.
- **Relative Banach property `(T_E)` and `(T^proj)`**:
  `BanachPropertyT.HasRelBanachPropertyT`,
  `BanachPropertyT.HasRelBanachPropertyT.of_isSuperReflexive`,
  `BanachPropertyT.hasRelBanachPropertyT_forall_superReflexive_iff_uniformConvex`,
  `BanachPropertyT.HasBanachPropertyT.hasRelBanachPropertyT`,
  `BanachPropertyT.hasRelBanachPropertyT_top_iff_hasBanachPropertyT`,
  `BanachPropertyT.finsuppOp`, `BanachPropertyT.finsuppConv`,
  `BanachPropertyT.IsProbFinsupp`, `BanachPropertyT.HasRelBanachPropertyTProjDiscrete`,
  `BanachPropertyT.HasRelBanachPropertyTProjDiscrete.map_monoidHom`,
  `BanachPropertyT.hasRelBanachPropertyT_of_hasRelBanachPropertyTProjDiscrete`.
- **Non-degenerate `[Nontrivial]` witnesses**:
  `BanachPropertyT.hasBanachPropertyT_units_int_real`,
  `BanachPropertyT.hasRelBanachPropertyTProjDiscrete_of_finite`,
  `BanachPropertyT.intShiftRep`, `BanachPropertyT.not_hasBanachPropertyT_int_lp_two`.
-/

public section

open Filter Function Metric Set Topology
open scoped ENNReal

namespace BanachPropertyT

universe u

/-! ### 1. Strongly Continuous Linear Isometric Representations and Almost Invariant Vectors -/

section Representations

variable {G E : Type*} [Group G] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Typeclass witness that `NormedSpace.invariantSubmodule π` is closed, giving the canonical
`NormedAddCommGroup` structure on `E ⧸ NormedSpace.invariantSubmodule π`. -/
instance instIsClosedInvariantSubmodule (π : G →* (E ≃ₗᵢ[ℝ] E)) :
    IsClosed (NormedSpace.invariantSubmodule π : Set E) :=
  NormedSpace.isClosed_invariantSubmodule π

/-- A linear isometric representation `π : G →* (E ≃ₗᵢ[ℝ] E)` is strongly continuous when every
orbit map `g ↦ π g v` is continuous. -/
def IsStronglyContinuous [TopologicalSpace G] (π : G →* (E ≃ₗᵢ[ℝ] E)) : Prop :=
  ∀ v : E, Continuous fun g : G ↦ π g v

theorem isStronglyContinuous_def [TopologicalSpace G] (π : G →* (E ≃ₗᵢ[ℝ] E)) :
    IsStronglyContinuous π = ∀ v : E, Continuous fun g : G ↦ π g v := by rfl

@[simp, grind =]
theorem isStronglyContinuous_iff [TopologicalSpace G] (π : G →* (E ≃ₗᵢ[ℝ] E)) :
    IsStronglyContinuous π ↔ ∀ v : E, Continuous fun g : G ↦ π g v := by rfl

/-- Every linear isometric representation of a discrete group is strongly continuous. -/
theorem IsStronglyContinuous.of_discreteTopology [TopologicalSpace G] [DiscreteTopology G]
    (π : G →* (E ≃ₗᵢ[ℝ] E)) : IsStronglyContinuous π :=
  fun _ ↦ continuous_of_discreteTopology

/-- Precomposition with a continuous group homomorphism preserves strong continuity. -/
theorem IsStronglyContinuous.comp_continuousMonoidHom [TopologicalSpace G]
    {H : Type*} [Group H] [TopologicalSpace H] {π : G →* (E ≃ₗᵢ[ℝ] E)}
    (hπ : IsStronglyContinuous π) (φ : H →* G) (hφ : Continuous φ) :
    IsStronglyContinuous (π.comp φ) :=
  fun v ↦ (hπ v).comp hφ

/-- Restriction of a strongly continuous representation to a subgroup is strongly continuous. -/
theorem IsStronglyContinuous.restrict [TopologicalSpace G] {π : G →* (E ≃ₗᵢ[ℝ] E)}
    (hπ : IsStronglyContinuous π) (H : Subgroup G) :
    IsStronglyContinuous (π.comp H.subtype) :=
  hπ.comp_continuousMonoidHom H.subtype continuous_subtype_val

/-- The restricted linear isometric representation on a `G`-invariant submodule `S`. -/
def subrepresentation (π : G →* (E ≃ₗᵢ[ℝ] E)) (S : Submodule ℝ E)
    (hS : ∀ g : G, ∀ v ∈ S, π g v ∈ S) : G →* (S ≃ₗᵢ[ℝ] S) where
  toFun g :=
    { toFun := fun v ↦ ⟨π g v.1, hS g v.1 v.2⟩
      invFun := fun v ↦ ⟨π g⁻¹ v.1, hS g⁻¹ v.1 v.2⟩
      map_add' := fun u v ↦ Subtype.ext (map_add (π g) u.1 v.1)
      map_smul' := fun c v ↦ Subtype.ext (map_smul (π g) c v.1)
      left_inv := fun v ↦ Subtype.ext (by
        change (π g⁻¹ * π g) v.1 = v.1; rw [← map_mul, inv_mul_cancel, map_one]; rfl)
      right_inv := fun v ↦ Subtype.ext (by
        change (π g * π g⁻¹) v.1 = v.1; rw [← map_mul, mul_inv_cancel, map_one]; rfl)
      norm_map' := fun v ↦ (π g).norm_map v.1 }
  map_one' := by ext v; change π 1 v.1 = v.1; rw [map_one]; rfl
  map_mul' g h := by ext v; change π (g * h) v.1 = π g (π h v.1); rw [map_mul]; rfl

theorem subrepresentation_def (π : G →* (E ≃ₗᵢ[ℝ] E)) (S : Submodule ℝ E)
    (hS : ∀ g : G, ∀ v ∈ S, π g v ∈ S) (g : G) (v : S) :
    subrepresentation π S hS g v = ⟨π g v.1, hS g v.1 v.2⟩ := by rfl

@[simp, grind =]
theorem subrepresentation_apply (π : G →* (E ≃ₗᵢ[ℝ] E)) (S : Submodule ℝ E)
    (hS : ∀ g : G, ∀ v ∈ S, π g v ∈ S) (g : G) (v : S) :
    (subrepresentation π S hS g v : E) = π g v.1 := by rfl

/-- Restricting a strongly continuous representation to an invariant submodule preserves strong
continuity. -/
theorem IsStronglyContinuous.subrepresentation [TopologicalSpace G] {π : G →* (E ≃ₗᵢ[ℝ] E)}
    (hπ : IsStronglyContinuous π) (S : Submodule ℝ E) (hS : ∀ g : G, ∀ v ∈ S, π g v ∈ S) :
    IsStronglyContinuous (subrepresentation π S hS) :=
  fun v ↦ (hπ v.1).subtype_mk _

private def quotientLinearMap (π : G →* (E ≃ₗᵢ[ℝ] E)) (g : G) :
    (E ⧸ NormedSpace.invariantSubmodule π) →ₗ[ℝ] (E ⧸ NormedSpace.invariantSubmodule π) :=
  (NormedSpace.invariantSubmodule π).liftQ
    ((NormedSpace.invariantSubmodule π).mkQ.comp (π g).toLinearMap) fun v hv ↦ by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero, NormedSpace.mem_invariantSubmodule_iff]
      have hv' := (NormedSpace.mem_invariantSubmodule_iff π).mp hv
      intro h; change π h (π g v) = π g v; rw [hv' g, hv' h]

private lemma quotientLinearMap_norm_le (π : G →* (E ≃ₗᵢ[ℝ] E)) (g : G)
    (q : E ⧸ NormedSpace.invariantSubmodule π) : ‖quotientLinearMap π g q‖ ≤ ‖q‖ := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨v, rfl, hv⟩ := Submodule.Quotient.norm_mk_lt q hε
  exact ((Submodule.Quotient.norm_mk_le _ _).trans_eq ((π g).norm_map v)).trans hv.le

/-- The induced quotient linear isometric representation on `E ⧸ NormedSpace.invariantSubmodule π`.
-/
noncomputable def quotientRep (π : G →* (E ≃ₗᵢ[ℝ] E)) :
    G →* ((E ⧸ NormedSpace.invariantSubmodule π) ≃ₗᵢ[ℝ]
      (E ⧸ NormedSpace.invariantSubmodule π)) where
  toFun g :=
    { toLinearMap := quotientLinearMap π g
      invFun := quotientLinearMap π g⁻¹
      left_inv := fun q ↦ Submodule.Quotient.induction_on _ q fun v ↦ by
        change Submodule.Quotient.mk ((π g⁻¹ * π g) v) = _
        rw [← map_mul, inv_mul_cancel, map_one]; rfl
      right_inv := fun q ↦ Submodule.Quotient.induction_on _ q fun v ↦ by
        change Submodule.Quotient.mk ((π g * π g⁻¹) v) = _
        rw [← map_mul, mul_inv_cancel, map_one]; rfl
      norm_map' := fun q ↦ le_antisymm (quotientLinearMap_norm_le π g q) (by
        have hback := quotientLinearMap_norm_le π g⁻¹ (quotientLinearMap π g q)
        have hid : quotientLinearMap π g⁻¹ (quotientLinearMap π g q) = q :=
          Submodule.Quotient.induction_on _ q fun v ↦ by
            change Submodule.Quotient.mk ((π g⁻¹ * π g) v) = _
            rw [← map_mul, inv_mul_cancel, map_one]; rfl
        rwa [hid] at hback) }
  map_one' := by
    ext q
    refine Submodule.Quotient.induction_on _ q fun v ↦ ?_
    change Submodule.Quotient.mk (π 1 v) = Submodule.Quotient.mk v; rw [map_one]; rfl
  map_mul' g h := by
    ext q
    refine Submodule.Quotient.induction_on _ q fun v ↦ ?_
    change Submodule.Quotient.mk (π (g * h) v) = Submodule.Quotient.mk (π g (π h v))
    rw [map_mul]; rfl

theorem quotientRep_def (π : G →* (E ≃ₗᵢ[ℝ] E)) (g : G) (v : E) :
    quotientRep π g (Submodule.Quotient.mk v) = Submodule.Quotient.mk (π g v) := by rfl

@[simp, grind =]
theorem quotientRep_mk (π : G →* (E ≃ₗᵢ[ℝ] E)) (g : G) (v : E) :
    quotientRep π g (Submodule.Quotient.mk v) = Submodule.Quotient.mk (π g v) := by rfl

/-- The quotient representation on `E ⧸ NormedSpace.invariantSubmodule π` of a strongly continuous
representation is strongly continuous. -/
theorem IsStronglyContinuous.quotientRep [TopologicalSpace G] {π : G →* (E ≃ₗᵢ[ℝ] E)}
    (hπ : IsStronglyContinuous π) : IsStronglyContinuous (quotientRep π) := fun q ↦
  Submodule.Quotient.induction_on _ q fun v ↦
    ((NormedSpace.invariantSubmodule π).mkQ.mkContinuous 1
      (fun x ↦ by rw [one_mul]; exact Submodule.Quotient.norm_mk_le _ x)).continuous.comp (hπ v)

/-- The canonical complement representation on `NormedSpace.complementSubmodule π`. -/
def complementRep (π : G →* (E ≃ₗᵢ[ℝ] E)) :
    G →* (NormedSpace.complementSubmodule π ≃ₗᵢ[ℝ] NormedSpace.complementSubmodule π) :=
  subrepresentation π (NormedSpace.complementSubmodule π)
    (fun g _ hv ↦ NormedSpace.map_mem_complementSubmodule π hv g)

theorem complementRep_def (π : G →* (E ≃ₗᵢ[ℝ] E)) :
    complementRep π = subrepresentation π (NormedSpace.complementSubmodule π)
      (fun g _ hv ↦ NormedSpace.map_mem_complementSubmodule π hv g) := by rfl

@[simp, grind =]
theorem complementRep_apply (π : G →* (E ≃ₗᵢ[ℝ] E)) (g : G)
    (v : NormedSpace.complementSubmodule π) : (complementRep π g v : E) = π g v.1 := by rfl

/-- The complement representation of a strongly continuous representation is strongly continuous. -/
theorem IsStronglyContinuous.complementRep [TopologicalSpace G] {π : G →* (E ≃ₗᵢ[ℝ] E)}
    (hπ : IsStronglyContinuous π) : IsStronglyContinuous (complementRep π) :=
  hπ.subrepresentation _ _

/-- A linear isometric representation `π : G →* (E ≃ₗᵢ[ℝ] E)` has *almost invariant vectors* if
for every compact subset `K ⊆ G` and every `ε > 0`, there exists a unit vector `v : E` satisfying
`‖π g v - v‖ < ε` for all `g ∈ K`. -/
def HasAlmostInvariantVectors [TopologicalSpace G] (π : G →* (E ≃ₗᵢ[ℝ] E)) : Prop :=
  ∀ (K : Set G), IsCompact K → ∀ ε : ℝ, 0 < ε →
    ∃ v : E, ‖v‖ = 1 ∧ ∀ g ∈ K, ‖π g v - v‖ < ε

theorem hasAlmostInvariantVectors_def [TopologicalSpace G] (π : G →* (E ≃ₗᵢ[ℝ] E)) :
    HasAlmostInvariantVectors π =
      ∀ (K : Set G), IsCompact K → ∀ ε : ℝ, 0 < ε →
        ∃ v : E, ‖v‖ = 1 ∧ ∀ g ∈ K, ‖π g v - v‖ < ε := by rfl

@[simp, grind =]
theorem hasAlmostInvariantVectors_iff [TopologicalSpace G] (π : G →* (E ≃ₗᵢ[ℝ] E)) :
    HasAlmostInvariantVectors π ↔
      ∀ (K : Set G), IsCompact K → ∀ ε : ℝ, 0 < ε →
        ∃ v : E, ‖v‖ = 1 ∧ ∀ g ∈ K, ‖π g v - v‖ < ε := by rfl

/-- Almost invariant vectors pull back along any continuous group homomorphism. -/
theorem HasAlmostInvariantVectors.comp_continuousMonoidHom [TopologicalSpace G]
    {H : Type*} [Group H] [TopologicalSpace H] {π : G →* (E ≃ₗᵢ[ℝ] E)}
    (hπ : HasAlmostInvariantVectors π) (φ : H →* G) (hφ : Continuous φ) :
    HasAlmostInvariantVectors (π.comp φ) := fun K hK ε hε ↦ by
  obtain ⟨v, hv1, hv⟩ := hπ (φ '' K) (hK.image hφ) ε hε
  exact ⟨v, hv1, fun h hh ↦ hv (φ h) (mem_image_of_mem φ hh)⟩

/-- Almost invariant vectors pass to restrictions on subgroups. -/
theorem HasAlmostInvariantVectors.mono_subgroup [TopologicalSpace G] {π : G →* (E ≃ₗᵢ[ℝ] E)}
    (hπ : HasAlmostInvariantVectors π) (H : Subgroup G) :
    HasAlmostInvariantVectors (π.comp H.subtype) :=
  hπ.comp_continuousMonoidHom H.subtype continuous_subtype_val

private lemma equiv_norm_bounds {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃L[ℝ] F) (v : E) :
    ‖e v‖ ≤ (‖(e : E →L[ℝ] F)‖ + 1) * ‖v‖ ∧
      ‖v‖ ≤ (‖(e.symm : F →L[ℝ] E)‖ + 1) * ‖e v‖ :=
  ⟨by have h : ‖e v‖ ≤ ‖(e : E →L[ℝ] F)‖ * ‖v‖ := e.toContinuousLinearMap.le_opNorm v
      nlinarith [norm_nonneg v],
   by have h : ‖e.symm (e v)‖ ≤ ‖(e.symm : F →L[ℝ] E)‖ * ‖e v‖ :=
        e.symm.toContinuousLinearMap.le_opNorm (e v)
      rw [e.symm_apply_apply] at h; nlinarith [norm_nonneg (e v)]⟩

/-- Almost invariant vectors are preserved under equivariant continuous linear equivalences. -/
theorem HasAlmostInvariantVectors.of_continuousLinearEquiv [TopologicalSpace G]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {π : G →* (E ≃ₗᵢ[ℝ] E)} {ρ : G →* (F ≃ₗᵢ[ℝ] F)}
    (hπ : HasAlmostInvariantVectors π) (e : E ≃L[ℝ] F)
    (he : ∀ (g : G) (v : E), e (π g v) = ρ g (e v)) : HasAlmostInvariantVectors ρ := by
  intro K hK ε hε
  set C₁ : ℝ := ‖(e : E →L[ℝ] F)‖ + 1
  set C₂ : ℝ := ‖(e.symm : F →L[ℝ] E)‖ + 1
  have hC₁ : 0 < C₁ := by linarith [norm_nonneg (e : E →L[ℝ] F)]
  have hC₂ : 0 < C₂ := by linarith [norm_nonneg (e.symm : F →L[ℝ] E)]
  obtain ⟨v, hv1, hv⟩ := hπ K hK (ε / (C₁ * C₂)) (div_pos hε (mul_pos hC₁ hC₂))
  have hge : 1 ≤ C₂ * ‖e v‖ := by simpa [hv1] using (equiv_norm_bounds e v).2
  have hev_pos : 0 < ‖e v‖ := by nlinarith
  have hinv_le : ‖e v‖⁻¹ ≤ C₂ := (inv_le_iff_one_le_mul₀' hev_pos).mpr (by linarith)
  refine ⟨‖e v‖⁻¹ • e v, by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hev_pos.le), inv_mul_cancel₀ hev_pos.ne'],
    fun g hg ↦ ?_⟩
  have hsub : ρ g (‖e v‖⁻¹ • e v) - ‖e v‖⁻¹ • e v = ‖e v‖⁻¹ • e (π g v - v) := by
    rw [map_smul, ← he g v, map_sub, smul_sub]
  rw [hsub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hev_pos.le)]
  calc ‖e v‖⁻¹ * ‖e (π g v - v)‖
      ≤ C₂ * (C₁ * ‖π g v - v‖) :=
        mul_le_mul hinv_le (equiv_norm_bounds e _).1 (norm_nonneg _) hC₂.le
    _ = (C₁ * C₂) * ‖π g v - v‖ := by ring
    _ < (C₁ * C₂) * (ε / (C₁ * C₂)) := mul_lt_mul_of_pos_left (hv g hg) (mul_pos hC₁ hC₂)
    _ = ε := mul_div_cancel₀ ε (mul_pos hC₁ hC₂).ne'

/-- Equivalence of `HasAlmostInvariantVectors` across an equivariant continuous linear equivalence.
-/
theorem hasAlmostInvariantVectors_iff_of_continuousLinearEquiv [TopologicalSpace G]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {π : G →* (E ≃ₗᵢ[ℝ] E)} {ρ : G →* (F ≃ₗᵢ[ℝ] F)}
    (e : E ≃L[ℝ] F) (he : ∀ (g : G) (v : E), e (π g v) = ρ g (e v)) :
    HasAlmostInvariantVectors π ↔ HasAlmostInvariantVectors ρ :=
  ⟨fun h ↦ h.of_continuousLinearEquiv e he, fun h ↦ h.of_continuousLinearEquiv e.symm fun g w ↦
    e.injective (by rw [e.apply_symm_apply, he g (e.symm w), e.apply_symm_apply])⟩

end Representations

/-! ### 2. Banach Property `(T_E)` and Core Structural Characterizations -/

section BanachPropertyT

/-- A topological group `G` has *Banach property `(T_E)`* with respect to a real normed space `E`
when for every strongly continuous linear isometric representation `π : G →* (E ≃ₗᵢ[ℝ] E)`, the
quotient representation on `E ⧸ NormedSpace.invariantSubmodule π` does not have almost invariant
vectors. -/
def HasBanachPropertyT (G : Type*) [Group G] [TopologicalSpace G]
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  ∀ (π : G →* (E ≃ₗᵢ[ℝ] E)), IsStronglyContinuous π → ¬ HasAlmostInvariantVectors (quotientRep π)

theorem hasBanachPropertyT_def (G : Type*) [Group G] [TopologicalSpace G]
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    HasBanachPropertyT G E =
      ∀ (π : G →* (E ≃ₗᵢ[ℝ] E)), IsStronglyContinuous π →
        ¬ HasAlmostInvariantVectors (quotientRep π) := by rfl

@[simp, grind =]
theorem hasBanachPropertyT_iff (G : Type*) [Group G] [TopologicalSpace G]
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    HasBanachPropertyT G E ↔
      ∀ (π : G →* (E ≃ₗᵢ[ℝ] E)), IsStronglyContinuous π →
        ¬ HasAlmostInvariantVectors (quotientRep π) := by rfl

private noncomputable def liftQContinuous {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (S : Submodule ℝ E) [IsClosed (S : Set E)]
    (f : E →ₗ[ℝ] F) (C : ℝ) (hC : 0 ≤ C) (hfC : ∀ x : E, ‖f x‖ ≤ C * ‖x‖)
    (hker : S ≤ LinearMap.ker f) : (E ⧸ S) →L[ℝ] F :=
  (S.liftQ f hker).mkContinuous C fun q ↦ le_of_forall_pos_le_add fun ε hε ↦ by
    have hC1 : 0 < C + 1 := by linarith
    obtain ⟨v, rfl, hv⟩ := Submodule.Quotient.norm_mk_lt q (div_pos hε hC1)
    have h1 : ‖f v‖ ≤ C * ‖v‖ := hfC v
    have h2 : C * (ε / (C + 1)) ≤ ε := by rw [mul_div_assoc', div_le_iff₀ hC1]; nlinarith
    change ‖f v‖ ≤ C * ‖(Submodule.Quotient.mk v : E ⧸ S)‖ + ε
    nlinarith

/-- For a reflexive real normed space `E`, the canonical `G`-equivariant continuous linear
equivalence between `NormedSpace.complementSubmodule π` and
`E ⧸ NormedSpace.invariantSubmodule π`. -/
noncomputable def complementQuotientEquiv {G E : Type*} [Group G] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (hE : Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    (π : G →* (E ≃ₗᵢ[ℝ] E)) :
    NormedSpace.complementSubmodule π ≃L[ℝ] (E ⧸ NormedSpace.invariantSubmodule π) :=
  let f : E →ₗ[ℝ] NormedSpace.complementSubmodule π :=
    { toFun := fun v ↦
        ⟨v - NormedSpace.invariantProj hE π v,
          NormedSpace.sub_invariantProj_mem_complementSubmodule hE π v⟩
      map_add' := fun u v ↦ Subtype.ext (by
        change (u + v) - NormedSpace.invariantProj hE π (u + v) =
          (u - NormedSpace.invariantProj hE π u) + (v - NormedSpace.invariantProj hE π v)
        rw [map_add]; abel)
      map_smul' := fun c v ↦ Subtype.ext (by
        change c • v - NormedSpace.invariantProj hE π (c • v) =
          c • (v - NormedSpace.invariantProj hE π v)
        rw [map_smul, smul_sub]) }
  ContinuousLinearEquiv.equivOfInverse
    (LinearMap.mkContinuous
      ((NormedSpace.invariantSubmodule π).mkQ.comp (NormedSpace.complementSubmodule π).subtype)
      1 fun v ↦ by rw [one_mul]; exact Submodule.Quotient.norm_mk_le _ v.1)
    (liftQContinuous (NormedSpace.invariantSubmodule π) f 2 (by norm_num)
      (fun v ↦ by
        change ‖v - NormedSpace.invariantProj hE π v‖ ≤ 2 * ‖v‖
        linarith [norm_sub_le v (NormedSpace.invariantProj hE π v),
          NormedSpace.invariantProj_apply_norm_le hE π v])
      (fun v hv ↦ Subtype.ext (by
        change v - NormedSpace.invariantProj hE π v = 0
        rw [NormedSpace.invariantProj_apply_of_mem_invariantSubmodule hE π hv, sub_self])))
    (fun v ↦ Subtype.ext (by
      change v.1 - NormedSpace.invariantProj hE π v.1 = v.1
      rw [NormedSpace.invariantProj_apply_of_mem_complementSubmodule hE π v.2, sub_zero]))
    (fun q ↦ Submodule.Quotient.induction_on _ q fun v ↦ by
      change Submodule.Quotient.mk (v - NormedSpace.invariantProj hE π v) =
        Submodule.Quotient.mk v
      rw [Submodule.Quotient.eq]
      have hsub : v - NormedSpace.invariantProj hE π v - v =
          -NormedSpace.invariantProj hE π v := by abel
      rw [hsub]
      exact (NormedSpace.invariantSubmodule π).neg_mem
        (NormedSpace.invariantProj_mem_invariantSubmodule hE π v))

@[simp]
theorem complementQuotientEquiv_apply {G E : Type*} [Group G] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (hE : Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    (π : G →* (E ≃ₗᵢ[ℝ] E)) (v : NormedSpace.complementSubmodule π) :
    complementQuotientEquiv hE π v = Submodule.Quotient.mk v.1 := by rfl

@[simp]
theorem complementQuotientEquiv_symm_mk {G E : Type*} [Group G] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (hE : Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    (π : G →* (E ≃ₗᵢ[ℝ] E)) (v : E) :
    ((complementQuotientEquiv hE π).symm (Submodule.Quotient.mk v) : E) =
      v - NormedSpace.invariantProj hE π v := by rfl

/-- On a reflexive real normed space `E`, Banach property `(T_E)` is equivalent to absence of
almost invariant vectors in `complementRep π` for every strongly continuous `π`. -/
theorem hasBanachPropertyT_iff_complement {G E : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hE : Surjective (NormedSpace.inclusionInDoubleDual ℝ E)) :
    HasBanachPropertyT G E ↔
      ∀ (π : G →* (E ≃ₗᵢ[ℝ] E)), IsStronglyContinuous π →
        ¬ HasAlmostInvariantVectors (complementRep π) :=
  ⟨fun hT π hπ ↦ (hasAlmostInvariantVectors_iff_of_continuousLinearEquiv
      (complementQuotientEquiv hE π) (fun _ _ ↦ rfl)).not.mpr (hT π hπ),
   fun hC π hπ ↦ (hasAlmostInvariantVectors_iff_of_continuousLinearEquiv
      (complementQuotientEquiv hE π) (fun _ _ ↦ rfl)).not.mp (hC π hπ)⟩

private lemma uniformConvexSpace_submodule {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [UniformConvexSpace E] (S : Submodule ℝ E) : UniformConvexSpace S :=
  NormedSpace.uniformConvexSpace_of_hasModulusOfConvexityLowerBound
    (fun ε hε _ ↦ (TauCeti.uniformConvexSpace_iff_modulusOfConvexity_pos E).mp ‹_› ε hε)
    ((NormedSpace.hasModulusOfConvexityLowerBound_modulusOfConvexity E).submodule S)

private noncomputable def quotientBotLinearIsometryEquiv {G E : Type*} [Group G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {π : G →* (E ≃ₗᵢ[ℝ] E)}
    (hbot : NormedSpace.invariantSubmodule π = ⊥) :
    E ≃ₗᵢ[ℝ] (E ⧸ NormedSpace.invariantSubmodule π) where
  toLinearEquiv := LinearEquiv.ofBijective (NormedSpace.invariantSubmodule π).mkQ
    ⟨by rw [← LinearMap.ker_eq_bot, Submodule.ker_mkQ, hbot], Submodule.Quotient.mk_surjective _⟩
  norm_map' v := le_antisymm (Submodule.Quotient.norm_mk_le _ v)
    (le_of_forall_pos_le_add fun ε hε ↦ by
      obtain ⟨w, hw, hwn⟩ := Submodule.Quotient.norm_mk_lt
        (S := NormedSpace.invariantSubmodule π) (Submodule.Quotient.mk v) hε
      have hvw : w = v := sub_eq_zero.mp ((Submodule.mem_bot ℝ).mp
        (hbot ▸ (Submodule.Quotient.eq (NormedSpace.invariantSubmodule π)).mp hw))
      exact hvw ▸ hwn.le)

/-- A topological group `G` has Banach property `(T_E)` for all complete uniformly convex spaces
`E : Type u` if and only if no strongly continuous linear isometric representation of `G` on a
complete uniformly convex `E : Type u` with trivial invariant subspace has almost invariant
vectors. -/
theorem hasBanachPropertyT_forall_uniformConvex_iff_no_invariants
    (G : Type*) [Group G] [TopologicalSpace G] :
    (∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
      [CompleteSpace E] [UniformConvexSpace E], HasBanachPropertyT G E) ↔
    (∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
      [CompleteSpace E] [UniformConvexSpace E]
      (π : G →* (E ≃ₗᵢ[ℝ] E)), IsStronglyContinuous π →
      NormedSpace.invariantSubmodule π = ⊥ → ¬ HasAlmostInvariantVectors π) := by
  constructor
  · intro hT E _ _ _ _ π hπ hbot
    exact (hasAlmostInvariantVectors_iff_of_continuousLinearEquiv
      (quotientBotLinearIsometryEquiv hbot).toContinuousLinearEquiv
      (fun _ _ ↦ rfl)).not.mpr (hT E π hπ)
  · intro hNoInv E _ _ _ _
    have hRefl : Surjective (NormedSpace.inclusionInDoubleDual ℝ E) :=
      (NormedSpace.isSuperReflexive_of_uniformConvexSpace E).surjective_inclusionInDoubleDual
    rw [hasBanachPropertyT_iff_complement hRefl]
    intro π hπ
    have : CompleteSpace (NormedSpace.complementSubmodule π) :=
      (NormedSpace.isClosed_complementSubmodule π).completeSpace_coe
    have : UniformConvexSpace (NormedSpace.complementSubmodule π) :=
      uniformConvexSpace_submodule (NormedSpace.complementSubmodule π)
    have hbot : NormedSpace.invariantSubmodule (complementRep π) = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro v hv
      have hv_inv : v.1 ∈ NormedSpace.invariantSubmodule π :=
        (NormedSpace.mem_invariantSubmodule_iff π).mpr fun g ↦
          congrArg Subtype.val ((NormedSpace.mem_invariantSubmodule_iff _).mp hv g)
      have hdisj := (NormedSpace.isCompl_invariantSubmodule_complementSubmodule hRefl π).inf_eq_bot
      exact Subtype.ext ((Submodule.mem_bot ℝ).mp (hdisj ▸ ⟨hv_inv, v.2⟩))
    exact hNoInv (NormedSpace.complementSubmodule π) (complementRep π) hπ.complementRep hbot

private noncomputable def conjRep {G E F : Type*} [Group G] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (π : G →* (E ≃ₗᵢ[ℝ] E)) (e : E ≃L[ℝ] F) (he : ∀ (g : G) (x : E), ‖e (π g x)‖ = ‖e x‖) :
    G →* (F ≃ₗᵢ[ℝ] F) where
  toFun g :=
    { toFun := fun y ↦ e (π g (e.symm y))
      invFun := fun y ↦ e (π g⁻¹ (e.symm y))
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ by simp
      left_inv := fun y ↦ by
        simp only [ContinuousLinearEquiv.symm_apply_apply]
        change e ((π g⁻¹ * π g) (e.symm y)) = y; rw [← map_mul, inv_mul_cancel, map_one]; simp
      right_inv := fun y ↦ by
        simp only [ContinuousLinearEquiv.symm_apply_apply]
        change e ((π g * π g⁻¹) (e.symm y)) = y; rw [← map_mul, mul_inv_cancel, map_one]; simp
      norm_map' := fun y ↦ by
        change ‖e (π g (e.symm y))‖ = ‖y‖; rw [he g (e.symm y), e.apply_symm_apply] }
  map_one' := by ext y; change e (π 1 (e.symm y)) = y; rw [map_one]; simp
  map_mul' g h := by
    ext y; change e (π (g * h) (e.symm y)) = e (π g (e.symm (e (π h (e.symm y)))))
    rw [map_mul, e.symm_apply_apply]; rfl

private noncomputable def quotientEquivOfEquiv {G E F : Type*} [Group G] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {π : G →* (E ≃ₗᵢ[ℝ] E)} {ρ : G →* (F ≃ₗᵢ[ℝ] F)}
    (e : E ≃L[ℝ] F) (he : ∀ (g : G) (x : E), e (π g x) = ρ g (e x)) :
    (E ⧸ NormedSpace.invariantSubmodule π) ≃L[ℝ] (F ⧸ NormedSpace.invariantSubmodule ρ) :=
  ContinuousLinearEquiv.equivOfInverse
    (liftQContinuous (NormedSpace.invariantSubmodule π)
      ((NormedSpace.invariantSubmodule ρ).mkQ.comp (e : E →ₗ[ℝ] F))
      ‖(e : E →L[ℝ] F)‖ (norm_nonneg _)
      (fun v ↦ (Submodule.Quotient.norm_mk_le _ _).trans (e.toContinuousLinearMap.le_opNorm v))
      (fun v hv ↦ by
        rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero, NormedSpace.mem_invariantSubmodule_iff]
        intro g; change ρ g (e v) = e v
        rw [← he g v, (NormedSpace.mem_invariantSubmodule_iff π).mp hv g]))
    (liftQContinuous (NormedSpace.invariantSubmodule ρ)
      ((NormedSpace.invariantSubmodule π).mkQ.comp (e.symm : F →ₗ[ℝ] E))
      ‖(e.symm : F →L[ℝ] E)‖ (norm_nonneg _)
      (fun w ↦ (Submodule.Quotient.norm_mk_le _ _).trans (e.symm.toContinuousLinearMap.le_opNorm w))
      (fun w hw ↦ by
        rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero, NormedSpace.mem_invariantSubmodule_iff]
        intro g; apply e.injective
        change e (π g (e.symm w)) = e (e.symm w)
        rw [he g (e.symm w), e.apply_symm_apply,
          (NormedSpace.mem_invariantSubmodule_iff ρ).mp hw g]))
    (fun q ↦ Submodule.Quotient.induction_on _ q fun v ↦ by
      change Submodule.Quotient.mk (e.symm (e v)) = _; rw [e.symm_apply_apply])
    (fun q ↦ Submodule.Quotient.induction_on _ q fun w ↦ by
      change Submodule.Quotient.mk (e (e.symm w)) = _; rw [e.apply_symm_apply])

/-- If a topological group `G` has Banach property `(T_N)` for every complete uniformly convex space
`N : Type u`, then `G` has Banach property `(T_E)` for every complete super-reflexive space
`E : Type u`. -/
theorem hasBanachPropertyT_of_forall_uniformConvex_of_isSuperReflexive
    {G : Type*} [Group G] [TopologicalSpace G]
    (hUC : ∀ (N : Type u) [NormedAddCommGroup N] [NormedSpace ℝ N]
      [CompleteSpace N] [UniformConvexSpace N], HasBanachPropertyT G N)
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (hE : NormedSpace.IsSuperReflexive E) : HasBanachPropertyT G E := by
  intro π hπ
  obtain ⟨N, _, _, _, _, e, he_norm⟩ := hE.exists_invariant_uniformConvex_equiv π
  let ρ : G →* (N ≃ₗᵢ[ℝ] N) := conjRep π e he_norm
  have he_eqv : ∀ (g : G) (x : E), e (π g x) = ρ g (e x) := fun g x ↦ by
    change e (π g x) = e (π g (e.symm (e x))); rw [e.symm_apply_apply]
  exact (hasAlmostInvariantVectors_iff_of_continuousLinearEquiv (quotientEquivOfEquiv e he_eqv)
    (fun g q ↦ Submodule.Quotient.induction_on _ q fun v ↦ by
      change Submodule.Quotient.mk (e (π g v)) = Submodule.Quotient.mk (ρ g (e v))
      rw [he_eqv g v])).not.mpr (hUC N ρ fun y ↦ e.continuous.comp (hπ (e.symm y)))

/-- Banach property `(T)` for all complete super-reflexive spaces in universe `u` is equivalent to
Banach property `(T)` for all complete uniformly convex spaces in universe `u`. -/
theorem hasBanachPropertyT_forall_superReflexive_iff_uniformConvex
    (G : Type*) [Group G] [TopologicalSpace G] :
    (∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E],
      NormedSpace.IsSuperReflexive E → HasBanachPropertyT G E) ↔
    (∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
      [CompleteSpace E] [UniformConvexSpace E], HasBanachPropertyT G E) :=
  ⟨fun hSR E _ _ _ _ ↦ hSR E (NormedSpace.isSuperReflexive_of_uniformConvexSpace E),
    fun hUC _ _ _ _ hE ↦ hasBanachPropertyT_of_forall_uniformConvex_of_isSuperReflexive hUC hE⟩

/-- Banach property `(T_E)` passes to continuous surjective homomorphic images. -/
theorem HasBanachPropertyT.of_surjective_continuousHom
    {G Q E : Type*} [Group G] [TopologicalSpace G] [Group Q] [TopologicalSpace Q]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hG : HasBanachPropertyT G E) (φ : G →* Q) (hφ_cont : Continuous φ)
    (hφ_surj : Surjective φ) : HasBanachPropertyT Q E := by
  intro π hπ hAIV
  have hInv : NormedSpace.invariantSubmodule (π.comp φ) = NormedSpace.invariantSubmodule π := by
    ext v; simp only [NormedSpace.mem_invariantSubmodule_iff, MonoidHom.comp_apply]
    exact ⟨fun hv q ↦ by obtain ⟨g, rfl⟩ := hφ_surj q; exact hv g, fun hv g ↦ hv (φ g)⟩
  exact hG (π.comp φ) (hπ.comp_continuousMonoidHom φ hφ_cont)
    ((hasAlmostInvariantVectors_iff_of_continuousLinearEquiv
      (Submodule.quotLIEOfEq _ _ hInv).toContinuousLinearEquiv
      (fun g q ↦ Submodule.Quotient.induction_on _ q fun _ ↦ rfl)).mpr
      (hAIV.comp_continuousMonoidHom φ hφ_cont))

private lemma norm_finAvg_sub_lt {ι E : Type*} [Fintype ι] [Nonempty ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ι → E} {c : ℝ} (hf : ∀ i : ι, ‖f i‖ < c) :
    ‖(Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, f i‖ < c := by
  have hcard : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hcard.le)]
  calc (Fintype.card ι : ℝ)⁻¹ * ‖∑ i : ι, f i‖
      < (Fintype.card ι : ℝ)⁻¹ * ∑ _i : ι, c :=
        mul_lt_mul_of_pos_left
          ((norm_sum_le _ _).trans_lt
            (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ hf i))
          (inv_pos.mpr hcard)
    _ = c := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ hcard.ne', one_mul]

/-- Every finite group has Banach property `(T_E)` for every real normed space `E` (with any
topology on the group). -/
theorem hasBanachPropertyT_of_finite {G E : Type*} [Group G] [TopologicalSpace G] [Finite G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] : HasBanachPropertyT G E := by
  classical
  have : Fintype G := Fintype.ofFinite G
  have hcard : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  intro π _ hAIV
  obtain ⟨q, hq1, hq⟩ := hAIV univ finite_univ.isCompact (1 / 2) (by norm_num)
  have havg : (Fintype.card G : ℝ)⁻¹ • ∑ g : G, quotientRep π g q = 0 :=
    Submodule.Quotient.induction_on _ q fun x ↦ by
      let y : E := (Fintype.card G : ℝ)⁻¹ • ∑ g : G, π g x
      have hy : y ∈ NormedSpace.invariantSubmodule π :=
        (NormedSpace.mem_invariantSubmodule_iff π).mpr fun h ↦ by
          simp only [y, map_smul, map_sum]
          congr 1
          exact Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun g ↦ by
            change (π h * π g) x = π (h * g) x; rw [← map_mul]
      have hmk : (Submodule.Quotient.mk y : E ⧸ NormedSpace.invariantSubmodule π) =
          (Fintype.card G : ℝ)⁻¹ • ∑ g : G, quotientRep π g (Submodule.Quotient.mk x) := by
        change (NormedSpace.invariantSubmodule π).mkQ ((Fintype.card G : ℝ)⁻¹ • ∑ g : G, π g x) = _
        rw [map_smul, map_sum]; rfl
      rw [← hmk, (Submodule.Quotient.mk_eq_zero _).mpr hy]
  have hdiff : -q = (Fintype.card G : ℝ)⁻¹ • ∑ g : G, (quotientRep π g q - q) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_sub, havg, smul_smul, inv_mul_cancel₀ hcard.ne', one_smul, zero_sub]
  have hlt := norm_finAvg_sub_lt (f := fun g : G ↦ quotientRep π g q - q) fun g ↦ hq g trivial
  rw [← hdiff, norm_neg, hq1] at hlt
  linarith

private lemma isCompact_preimage_quotientMk_of_finite {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (N : Subgroup G) [Finite N] {K : Set (G ⧸ N)} (hK : IsCompact K) :
    IsCompact ((QuotientGroup.mk : G → G ⧸ N) ⁻¹' K) := by
  classical
  have : Fintype N := Fintype.ofFinite N
  refine isCompact_iff_finite_subcover.mpr fun {ι} U hU_open hU_cov ↦ ?_
  have hpoint : ∀ x ∈ K, ∃ (V : Set G) (t : Finset ι), IsOpen V ∧
      x ∈ (QuotientGroup.mk : G → G ⧸ N) '' V ∧
      (QuotientGroup.mk : G → G ⧸ N) ⁻¹' ((QuotientGroup.mk : G → G ⧸ N) '' V) ⊆
        ⋃ i ∈ t, U i := by
    intro x hx
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    have hfib : ∀ n : N, ∃ i : ι, g * n.1 ∈ U i := fun n ↦ mem_iUnion.mp (hU_cov (by
      change QuotientGroup.mk (g * n.1) ∈ K
      have heq : (QuotientGroup.mk (g * n.1) : G ⧸ N) = QuotientGroup.mk g := by
        rw [QuotientGroup.eq]; simp [mul_assoc, N.inv_mem n.2]
      rwa [heq]))
    choose idx hidx using hfib
    let V : Set G := ⋂ n : N, (fun y : G ↦ y * n.1) ⁻¹' U (idx n)
    refine ⟨V, Finset.univ.image idx,
      isOpen_iInter_of_finite fun n ↦ (hU_open (idx n)).preimage (continuous_mul_const n.1),
      mem_image_of_mem _ (mem_iInter.mpr hidx), fun y ⟨v, hvV, hvy⟩ ↦ ?_⟩
    let n : N := ⟨v⁻¹ * y, QuotientGroup.eq.mp hvy⟩
    have hyv : y = v * n.1 := by simp [n]
    rw [hyv]
    exact mem_iUnion₂.mpr ⟨idx n, Finset.mem_image_of_mem idx (Finset.mem_univ n),
      mem_iInter.mp hvV n⟩
  choose V t hV_open hxV hV_cov using hpoint
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover
    (fun x : K ↦ (QuotientGroup.mk : G → G ⧸ N) '' V x.1 x.2)
    (fun x ↦ QuotientGroup.isOpenQuotientMap_mk.isOpenMap _ (hV_open x.1 x.2))
    (fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, hxV x hx⟩)
  refine ⟨s.biUnion fun x ↦ t x.1 x.2, fun y hy ↦ ?_⟩
  obtain ⟨x, hxs, hyx⟩ := mem_iUnion₂.mp (hs hy)
  obtain ⟨i, hit, hyi⟩ := mem_iUnion₂.mp (hV_cov x.1 x.2 hyx)
  exact mem_iUnion₂.mpr ⟨i, Finset.mem_biUnion.mpr ⟨x, hxs, hit⟩, hyi⟩

/-- If `N` is a finite normal subgroup of a topological group `G` and `G ⧸ N` has Banach property
`(T_S)` for every closed subspace `S` of a real normed space `E`, then `G` has Banach property
`(T_E)`. -/
theorem hasBanachPropertyT_of_quotient_finite_normal {G E : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (N : Subgroup G) [hN : N.Normal] [Finite N]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hQ : ∀ (S : Submodule ℝ E), IsClosed (S : Set E) → HasBanachPropertyT (G ⧸ N) S) :
    HasBanachPropertyT G E := by
  classical
  have : Fintype N := Fintype.ofFinite N
  have hcard : (0 : ℝ) < (Fintype.card N : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  intro π hπ hAIV
  let S : Submodule ℝ E := NormedSpace.invariantSubmodule (π.comp N.subtype)
  have hS_inv : ∀ g : G, ∀ v ∈ S, π g v ∈ S := fun g v hv ↦
    (NormedSpace.mem_invariantSubmodule_iff _).mpr fun n ↦ by
      have h1 := (NormedSpace.mem_invariantSubmodule_iff _).mp hv
        ⟨g⁻¹ * n.1 * g, hN.conj_mem' n.1 n.2 g⟩
      have hmul : n.1 * g = g * (g⁻¹ * n.1 * g) := by group
      change (π n.1 * π g) v = π g v
      rw [← map_mul, hmul, map_mul]
      exact congrArg (π g) h1
  let σ : (G ⧸ N) →* (S ≃ₗᵢ[ℝ] S) :=
    QuotientGroup.lift N (subrepresentation π S hS_inv) fun n hn ↦ by
      ext v; exact (NormedSpace.mem_invariantSubmodule_iff _).mp v.2 ⟨n, hn⟩
  have hNoAIV := hQ S (NormedSpace.isClosed_invariantSubmodule _) σ fun v ↦
    QuotientGroup.isOpenQuotientMap_mk.isQuotientMap.continuous_iff.mpr
      (hπ.subrepresentation S hS_inv v)
  rw [hasAlmostInvariantVectors_iff] at hNoAIV; push Not at hNoAIV
  obtain ⟨K_Q, hK_Q_comp, ε_Q, hε_Q_pos, hK_Q_gap⟩ := hNoAIV
  let P_N : E →ₗ[ℝ] S :=
    { toFun := fun x ↦ ⟨(Fintype.card N : ℝ)⁻¹ • ∑ n : N, π n.1 x,
        (NormedSpace.mem_invariantSubmodule_iff _).mpr fun m ↦ by
          change π m.1 ((Fintype.card N : ℝ)⁻¹ • ∑ n : N, π n.1 x) = _
          rw [map_smul, map_sum]
          congr 1
          exact Fintype.sum_equiv (Equiv.mulLeft m) _ _ fun n ↦ by
            change (π m.1 * π n.1) x = π (m.1 * n.1) x; rw [← map_mul]⟩
      map_add' := fun x y ↦ Subtype.ext (by
        change (Fintype.card N : ℝ)⁻¹ • ∑ n : N, π n.1 (x + y) =
          (Fintype.card N : ℝ)⁻¹ • ∑ n : N, π n.1 x + (Fintype.card N : ℝ)⁻¹ • ∑ n : N, π n.1 y
        simp only [map_add, Finset.sum_add_distrib, smul_add])
      map_smul' := fun c x ↦ Subtype.ext (by
        change (Fintype.card N : ℝ)⁻¹ • ∑ n : N, π n.1 (c • x) =
          c • ((Fintype.card N : ℝ)⁻¹ • ∑ n : N, π n.1 x)
        rw [smul_comm c]; congr 1; rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun n _ ↦ map_smul (π n.1) c x) }
  have hP_N_norm : ∀ x : E, ‖P_N x‖ ≤ ‖x‖ := fun x ↦ by
    change ‖(Fintype.card N : ℝ)⁻¹ • ∑ n : N, π n.1 x‖ ≤ ‖x‖
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hcard.le)]
    calc (Fintype.card N : ℝ)⁻¹ * ‖∑ n : N, π n.1 x‖
        ≤ (Fintype.card N : ℝ)⁻¹ * ∑ n : N, ‖π n.1 x‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hcard.le)
      _ = ‖x‖ := by
          simp only [(π _).norm_map, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            ← mul_assoc, inv_mul_cancel₀ hcard.ne', one_mul]
  have hP_N_eqv : ∀ (g : G) (x : E), P_N (π g x) = σ (QuotientGroup.mk g) (P_N x) := fun g x ↦
    Subtype.ext (by
      change (Fintype.card N : ℝ)⁻¹ • ∑ n : N, π n.1 (π g x) =
        π g ((Fintype.card N : ℝ)⁻¹ • ∑ n : N, π n.1 x)
      rw [map_smul, map_sum]; congr 1
      let conjE : N ≃ N :=
        { toFun := fun n ↦ ⟨g⁻¹ * n.1 * g, hN.conj_mem' n.1 n.2 g⟩
          invFun := fun n ↦ ⟨g * n.1 * g⁻¹, hN.conj_mem n.1 n.2 g⟩
          left_inv := fun n ↦ Subtype.ext (by group)
          right_inv := fun n ↦ Subtype.ext (by group) }
      exact Fintype.sum_equiv conjE _ _ fun n ↦ by
        change (π n.1 * π g) x = (π g * π (g⁻¹ * n.1 * g)) x
        rw [← map_mul, ← map_mul]; congr 2; group)
  let P_bar := liftQContinuous (NormedSpace.invariantSubmodule π)
    ((NormedSpace.invariantSubmodule σ).mkQ.comp P_N) 1 zero_le_one
    (fun x ↦ by rw [one_mul]; exact (Submodule.Quotient.norm_mk_le _ _).trans (hP_N_norm x))
    (fun x hx ↦ by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero, NormedSpace.mem_invariantSubmodule_iff]
      intro q; obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      rw [← hP_N_eqv g x, (NormedSpace.mem_invariantSubmodule_iff π).mp hx g])
  let ι_bar := liftQContinuous (NormedSpace.invariantSubmodule σ)
    ((NormedSpace.invariantSubmodule π).mkQ.comp S.subtype) 1 zero_le_one
    (fun s ↦ by rw [one_mul]; exact Submodule.Quotient.norm_mk_le _ s.1)
    (fun s hs ↦ by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero, NormedSpace.mem_invariantSubmodule_iff]
      intro g
      exact congrArg Subtype.val
        ((NormedSpace.mem_invariantSubmodule_iff σ).mp hs (QuotientGroup.mk g)))
  have hP_bar_eqv : ∀ (g : G) (z : E ⧸ NormedSpace.invariantSubmodule π),
      P_bar (quotientRep π g z) = quotientRep σ (QuotientGroup.mk g) (P_bar z) := fun g z ↦
    Submodule.Quotient.induction_on _ z fun x ↦ by
      change Submodule.Quotient.mk (P_N (π g x)) =
        Submodule.Quotient.mk (σ (QuotientGroup.mk g) (P_N x))
      rw [hP_N_eqv g x]
  have hcomp_eq : ∀ z : E ⧸ NormedSpace.invariantSubmodule π,
      z - ι_bar (P_bar z) = (Fintype.card N : ℝ)⁻¹ • ∑ n : N, (z - quotientRep π n.1 z) := fun z ↦
    Submodule.Quotient.induction_on _ z fun x ↦ by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ,
        smul_sub, smul_smul, inv_mul_cancel₀ hcard.ne', one_smul]
      congr 1
      change (NormedSpace.invariantSubmodule π).mkQ ((Fintype.card N : ℝ)⁻¹ • ∑ n : N, π n.1 x) = _
      rw [map_smul, map_sum]; rfl
  let K : Set G := ((QuotientGroup.mk : G → G ⧸ N) ⁻¹' K_Q) ∪ (N : Set G)
  obtain ⟨z, hz1, hz⟩ := hAIV K
    ((isCompact_preimage_quotientMk_of_finite N hK_Q_comp).union
      (Set.toFinite (N : Set G)).isCompact)
    (min (1 / 2) (ε_Q / 2)) (lt_min (by norm_num) (half_pos hε_Q_pos))
  have hdiff_lt : ‖z - ι_bar (P_bar z)‖ < 1 / 2 := by
    rw [hcomp_eq z]
    exact norm_finAvg_sub_lt fun n ↦ by
      rw [norm_sub_rev]; exact (hz n.1 (Or.inr n.2)).trans_le (min_le_left _ _)
  have hu_gt : 1 / 2 < ‖P_bar z‖ := by
    have hι : ‖ι_bar (P_bar z)‖ ≤ ‖P_bar z‖ := by
      have := ι_bar.le_opNorm (P_bar z)
      have hle : ‖ι_bar‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
      nlinarith [norm_nonneg (P_bar z)]
    linarith [norm_sub_norm_le z (ι_bar (P_bar z))]
  have hu_pos : 0 < ‖P_bar z‖ := by linarith
  obtain ⟨q, hqK, hq_ge⟩ := hK_Q_gap (‖P_bar z‖⁻¹ • P_bar z) (by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le), inv_mul_cancel₀ hu_pos.ne'])
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  have hP_le : ‖P_bar (quotientRep π g z - z)‖ ≤ ‖quotientRep π g z - z‖ := by
    have := P_bar.le_opNorm (quotientRep π g z - z)
    have hle : ‖P_bar‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
    nlinarith [norm_nonneg (quotientRep π g z - z)]
  have hstep1 : ‖quotientRep σ (QuotientGroup.mk g) (P_bar z) - P_bar z‖ < ε_Q / 2 := by
    rw [← hP_bar_eqv g z, ← map_sub]
    exact hP_le.trans_lt ((hz g (Or.inl hqK)).trans_le (min_le_right _ _))
  have hstep2 : ε_Q * ‖P_bar z‖ ≤ ‖quotientRep σ (QuotientGroup.mk g) (P_bar z) - P_bar z‖ := by
    rw [map_smul, ← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le),
      le_inv_mul_iff₀ hu_pos, mul_comm] at hq_ge
    exact hq_ge
  nlinarith

/-- If `N` is a finite normal subgroup of a topological group `G` and `G ⧸ N` has Banach property
`(T_E)` for all complete uniformly convex spaces `E : Type u`, then so does `G`. -/
theorem hasBanachPropertyT_forall_uniformConvex_of_quotient_finite_normal
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (N : Subgroup G) [N.Normal] [Finite N]
    (hQ : ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
      [CompleteSpace E] [UniformConvexSpace E], HasBanachPropertyT (G ⧸ N) E) :
    ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
      [CompleteSpace E] [UniformConvexSpace E], HasBanachPropertyT G E := fun E _ _ _ _ ↦
  hasBanachPropertyT_of_quotient_finite_normal N fun S hS ↦ by
    have : CompleteSpace S := hS.completeSpace_coe
    have : UniformConvexSpace S := uniformConvexSpace_submodule S
    exact hQ S

end BanachPropertyT

/-! ### 3. Relative Banach Property `(T)` and Discrete Relative Property `(T^proj)` -/

section RelativeBanachPropertyT

/-- A pair `(G, H)` has *relative Banach property `(T_E)`* with respect to a real normed space `E`
when for every strongly continuous linear isometric representation `π : G →* (E ≃ₗᵢ[ℝ] E)` and
every `γ > 0`, there exist a compact subset `K ⊆ G` and `ε > 0` such that every unit vector
`ξ : E` with `‖π g ξ - ξ‖ < ε` for all `g ∈ K` lies within distance `< γ` of an `H`-invariant
vector. -/
def HasRelBanachPropertyT (G : Type*) [Group G] [TopologicalSpace G] (H : Subgroup G)
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  ∀ (π : G →* (E ≃ₗᵢ[ℝ] E)), IsStronglyContinuous π → ∀ γ : ℝ, 0 < γ →
    ∃ (K : Set G) (ε : ℝ), IsCompact K ∧ 0 < ε ∧
      ∀ ξ : E, ‖ξ‖ = 1 → (∀ g ∈ K, ‖π g ξ - ξ‖ < ε) →
        ∃ η ∈ NormedSpace.invariantSubmodule (π.comp H.subtype), ‖ξ - η‖ < γ

theorem hasRelBanachPropertyT_def (G : Type*) [Group G] [TopologicalSpace G] (H : Subgroup G)
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    HasRelBanachPropertyT G H E =
      ∀ (π : G →* (E ≃ₗᵢ[ℝ] E)), IsStronglyContinuous π → ∀ γ : ℝ, 0 < γ →
        ∃ (K : Set G) (ε : ℝ), IsCompact K ∧ 0 < ε ∧
          ∀ ξ : E, ‖ξ‖ = 1 → (∀ g ∈ K, ‖π g ξ - ξ‖ < ε) →
            ∃ η ∈ NormedSpace.invariantSubmodule (π.comp H.subtype), ‖ξ - η‖ < γ := by rfl

@[simp, grind =]
theorem hasRelBanachPropertyT_iff (G : Type*) [Group G] [TopologicalSpace G] (H : Subgroup G)
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    HasRelBanachPropertyT G H E ↔
      ∀ (π : G →* (E ≃ₗᵢ[ℝ] E)), IsStronglyContinuous π → ∀ γ : ℝ, 0 < γ →
        ∃ (K : Set G) (ε : ℝ), IsCompact K ∧ 0 < ε ∧
          ∀ ξ : E, ‖ξ‖ = 1 → (∀ g ∈ K, ‖π g ξ - ξ‖ < ε) →
            ∃ η ∈ NormedSpace.invariantSubmodule (π.comp H.subtype), ‖ξ - η‖ < γ := by rfl

/-- Relative Banach property `(T)` passes from all complete uniformly convex spaces in universe `u`
to every complete super-reflexive space in universe `u`. -/
theorem HasRelBanachPropertyT.of_isSuperReflexive {G : Type*} [Group G] [TopologicalSpace G]
    {H : Subgroup G}
    (hUC : ∀ (N : Type u) [NormedAddCommGroup N] [NormedSpace ℝ N]
      [CompleteSpace N] [UniformConvexSpace N], HasRelBanachPropertyT G H N)
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (hE : NormedSpace.IsSuperReflexive E) : HasRelBanachPropertyT G H E := by
  intro π hπ γ hγ
  obtain ⟨N, _, _, _, _, e, he_norm⟩ := hE.exists_invariant_uniformConvex_equiv π
  let ρ : G →* (N ≃ₗᵢ[ℝ] N) := conjRep π e he_norm
  have he_eqv : ∀ (g : G) (x : E), e (π g x) = ρ g (e x) := fun g x ↦ by
    change e (π g x) = e (π g (e.symm (e x))); rw [e.symm_apply_apply]
  set C₁ : ℝ := ‖(e : E →L[ℝ] N)‖ + 1
  set C₂ : ℝ := ‖(e.symm : N →L[ℝ] E)‖ + 1
  have hC₁ : 0 < C₁ := by linarith [norm_nonneg (e : E →L[ℝ] N)]
  have hC₂ : 0 < C₂ := by linarith [norm_nonneg (e.symm : N →L[ℝ] E)]
  obtain ⟨K, ε', hK_comp, hε'_pos, hK⟩ :=
    hUC N ρ (fun y ↦ e.continuous.comp (hπ (e.symm y))) (γ / (C₁ * C₂))
      (div_pos hγ (mul_pos hC₁ hC₂))
  refine ⟨K, ε' / (C₁ * C₂), hK_comp, div_pos hε'_pos (mul_pos hC₁ hC₂), fun ξ hξ1 hξ ↦ ?_⟩
  have hnorm_le : ‖e ξ‖ ≤ C₁ := by simpa [hξ1] using (equiv_norm_bounds e ξ).1
  have hnorm_ge : 1 ≤ C₂ * ‖e ξ‖ := by simpa [hξ1] using (equiv_norm_bounds e ξ).2
  have heξ_pos : 0 < ‖e ξ‖ := by nlinarith
  have hinv_le : ‖e ξ‖⁻¹ ≤ C₂ := (inv_le_iff_one_le_mul₀' heξ_pos).mpr (by linarith)
  let ζ : N := ‖e ξ‖⁻¹ • e ξ
  have hζ1 : ‖ζ‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr heξ_pos.le), inv_mul_cancel₀ heξ_pos.ne']
  have hζ : ∀ g ∈ K, ‖ρ g ζ - ζ‖ < ε' := fun g hg ↦ by
    have hsub : ρ g ζ - ζ = ‖e ξ‖⁻¹ • e (π g ξ - ξ) := by
      simp only [ζ, map_smul, ← he_eqv g ξ, map_sub, smul_sub]
    rw [hsub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr heξ_pos.le)]
    calc ‖e ξ‖⁻¹ * ‖e (π g ξ - ξ)‖
        ≤ C₂ * (C₁ * ‖π g ξ - ξ‖) :=
          mul_le_mul hinv_le (equiv_norm_bounds e _).1 (norm_nonneg _) hC₂.le
      _ = (C₁ * C₂) * ‖π g ξ - ξ‖ := by ring
      _ < (C₁ * C₂) * (ε' / (C₁ * C₂)) := mul_lt_mul_of_pos_left (hξ g hg) (mul_pos hC₁ hC₂)
      _ = ε' := mul_div_cancel₀ ε' (mul_pos hC₁ hC₂).ne'
  obtain ⟨θ, hθ_inv, hθ_dist⟩ := hK ζ hζ1 hζ
  refine ⟨e.symm (‖e ξ‖ • θ), (NormedSpace.mem_invariantSubmodule_iff _).mpr fun h ↦ e.injective ?_,
    ?_⟩
  · change e (π h.1 (e.symm (‖e ξ‖ • θ))) = e (e.symm (‖e ξ‖ • θ))
    rw [he_eqv h.1, e.apply_symm_apply, map_smul]
    exact congrArg (‖e ξ‖ • ·) ((NormedSpace.mem_invariantSubmodule_iff _).mp hθ_inv h)
  · have hsub : ξ - e.symm (‖e ξ‖ • θ) = e.symm (‖e ξ‖ • (ζ - θ)) := by
      rw [smul_sub, show ‖e ξ‖ • ζ = e ξ by
        simp only [ζ, smul_smul, mul_inv_cancel₀ heξ_pos.ne', one_smul],
        map_sub, e.symm_apply_apply]
    rw [hsub]
    have h1 := (equiv_norm_bounds e.symm (‖e ξ‖ • (ζ - θ))).1
    rw [norm_smul, Real.norm_of_nonneg heξ_pos.le] at h1
    calc ‖e.symm (‖e ξ‖ • (ζ - θ))‖
        ≤ C₂ * (‖e ξ‖ * ‖ζ - θ‖) := h1
      _ ≤ (C₁ * C₂) * ‖ζ - θ‖ := by
          have : C₂ * ‖e ξ‖ ≤ C₁ * C₂ := by nlinarith
          nlinarith [norm_nonneg (ζ - θ)]
      _ < (C₁ * C₂) * (γ / (C₁ * C₂)) := mul_lt_mul_of_pos_left hθ_dist (mul_pos hC₁ hC₂)
      _ = γ := mul_div_cancel₀ γ (mul_pos hC₁ hC₂).ne'

/-- Relative Banach property `(T)` for all complete super-reflexive spaces in universe `u` is
equivalent to relative Banach property `(T)` for all complete uniformly convex spaces in universe
`u`. -/
theorem hasRelBanachPropertyT_forall_superReflexive_iff_uniformConvex
    (G : Type*) [Group G] [TopologicalSpace G] (H : Subgroup G) :
    (∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E],
      NormedSpace.IsSuperReflexive E → HasRelBanachPropertyT G H E) ↔
    (∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
      [CompleteSpace E] [UniformConvexSpace E], HasRelBanachPropertyT G H E) :=
  ⟨fun hSR E _ _ _ _ ↦ hSR E (NormedSpace.isSuperReflexive_of_uniformConvexSpace E),
    fun hUC _ _ _ _ hE ↦ HasRelBanachPropertyT.of_isSuperReflexive hUC hE⟩

/-- If a subgroup `H` has Banach property `(T_E)`, then the pair `(G, H)` has relative Banach
property `(T_E)`. -/
theorem HasBanachPropertyT.hasRelBanachPropertyT {G E : Type*} [Group G] [TopologicalSpace G]
    {H : Subgroup G} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hH : HasBanachPropertyT H E) : HasRelBanachPropertyT G H E := by
  intro π hπ γ hγ
  have hNoAIV := hH (π.comp H.subtype) (hπ.restrict H)
  rw [hasAlmostInvariantVectors_iff] at hNoAIV; push Not at hNoAIV
  obtain ⟨K_H, hK_H_comp, ε_H, hε_H_pos, hK_H_gap⟩ := hNoAIV
  refine ⟨(H.subtype : H → G) '' K_H, (γ / 2) * ε_H, hK_H_comp.image continuous_subtype_val,
    mul_pos (half_pos hγ) hε_H_pos, fun ξ _ hξ ↦ ?_⟩
  let u : E ⧸ NormedSpace.invariantSubmodule (π.comp H.subtype) := Submodule.Quotient.mk ξ
  have hu_lt : ‖u‖ < γ / 2 := by
    rcases (norm_nonneg u).eq_or_lt with hu0 | hu_pos
    · rw [← hu0]; exact half_pos hγ
    · obtain ⟨h, hhK, hh_ge⟩ := hK_H_gap (‖u‖⁻¹ • u) (by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le), inv_mul_cancel₀ hu_pos.ne'])
      have heq : quotientRep (π.comp H.subtype) h (‖u‖⁻¹ • u) - ‖u‖⁻¹ • u =
          ‖u‖⁻¹ • Submodule.Quotient.mk (π h.1 ξ - ξ) := by
        simp only [u, map_smul, smul_sub, quotientRep_mk, MonoidHom.comp_apply,
          Subgroup.coe_subtype, Submodule.Quotient.mk_sub]
      rw [heq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le)] at hh_ge
      have hprod : ε_H < ‖u‖⁻¹ * ((γ / 2) * ε_H) := hh_ge.trans_lt (mul_lt_mul_of_pos_left
        ((Submodule.Quotient.norm_mk_le _ _).trans_lt (hξ h.1 (mem_image_of_mem _ hhK)))
        (inv_pos.mpr hu_pos))
      have hmul : ‖u‖ * ε_H < (γ / 2) * ε_H := by
        have := mul_lt_mul_of_pos_left hprod hu_pos
        rwa [← mul_assoc, mul_inv_cancel₀ hu_pos.ne', one_mul] at this
      exact (mul_lt_mul_iff_left₀ hε_H_pos).mp hmul
  obtain ⟨w, hw_eq, hw_norm⟩ := Submodule.Quotient.norm_mk_lt u (half_pos hγ)
  refine ⟨ξ - w, ?_, by rw [sub_sub_cancel]; linarith⟩
  rw [← Submodule.Quotient.mk_eq_zero (p := NormedSpace.invariantSubmodule (π.comp H.subtype)),
    Submodule.Quotient.mk_sub, hw_eq, sub_self]

/-- On a reflexive real normed space `E`, relative Banach property `(T_E)` for `(G, ⊤)` is
equivalent to Banach property `(T_E)` for `G`. -/
theorem hasRelBanachPropertyT_top_iff_hasBanachPropertyT {G E : Type*} [Group G]
    [TopologicalSpace G] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hE : Surjective (NormedSpace.inclusionInDoubleDual ℝ E)) :
    HasRelBanachPropertyT G ⊤ E ↔ HasBanachPropertyT G E := by
  constructor
  · intro hRel
    rw [hasBanachPropertyT_iff_complement hE]
    intro π hπ hAIV
    obtain ⟨K, ε, hK_comp, hε_pos, hK⟩ := hRel π hπ (1 / 2) (by norm_num)
    obtain ⟨ξ, hξ1, hξ⟩ := hAIV K hK_comp ε hε_pos
    obtain ⟨η, hη_top, hη_dist⟩ := hK ξ.1 hξ1 (fun g hg ↦ hξ g hg)
    have hη_inv : η ∈ NormedSpace.invariantSubmodule π :=
      (NormedSpace.mem_invariantSubmodule_iff π).mpr fun g ↦
        (NormedSpace.mem_invariantSubmodule_iff _).mp hη_top ⟨g, trivial⟩
    have hproj : NormedSpace.invariantProj hE π (ξ.1 - η) = -η := by
      rw [map_sub, NormedSpace.invariantProj_apply_of_mem_complementSubmodule hE π ξ.2,
        NormedSpace.invariantProj_apply_of_mem_invariantSubmodule hE π hη_inv, zero_sub]
    have hη_norm : ‖η‖ < 1 / 2 := by
      have h1 := NormedSpace.invariantProj_apply_norm_le hE π (ξ.1 - η)
      rw [hproj, norm_neg] at h1; exact h1.trans_lt hη_dist
    have htri : ‖ξ.1‖ ≤ ‖ξ.1 - η‖ + ‖η‖ := by
      simpa only [sub_add_cancel] using norm_add_le (ξ.1 - η) η
    change ‖ξ.1‖ = 1 at hξ1
    linarith
  · intro hT
    exact (hT.of_surjective_continuousHom
      { toFun := fun g ↦ ⟨g, trivial⟩, map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
      (continuous_id.subtype_mk _) (fun ⟨g, _⟩ ↦ ⟨g, rfl⟩)).hasRelBanachPropertyT

/-! ### 4. Finitely-Supported Group-Algebra Operators and Discrete Relative Property `(T^proj)` -/

section DiscreteGroupAlgebra

variable {G E : Type*} [Group G] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The bounded linear operator `∑ g, f g • π g` associated with a finitely supported function
`f : G →₀ ℝ` and a linear isometric representation `π : G →* (E ≃ₗᵢ[ℝ] E)`. -/
noncomputable def finsuppOp (π : G →* (E ≃ₗᵢ[ℝ] E)) (f : G →₀ ℝ) : E →L[ℝ] E :=
  f.sum fun g c ↦ c • (π g).toLinearIsometry.toContinuousLinearMap

theorem finsuppOp_def (π : G →* (E ≃ₗᵢ[ℝ] E)) (f : G →₀ ℝ) :
    finsuppOp π f = f.sum fun g c ↦ c • (π g).toLinearIsometry.toContinuousLinearMap := by rfl

@[simp, grind =]
theorem finsuppOp_apply (π : G →* (E ≃ₗᵢ[ℝ] E)) (f : G →₀ ℝ) (ξ : E) :
    finsuppOp π f ξ = f.sum fun g c ↦ c • π g ξ := by
  simp only [finsuppOp, Finsupp.sum, FunLike.coe_sum, Finset.sum_apply, smul_apply]; rfl

@[simp]
theorem finsuppOp_zero (π : G →* (E ≃ₗᵢ[ℝ] E)) : finsuppOp π 0 = 0 := by simp [finsuppOp]

@[simp]
theorem finsuppOp_single (π : G →* (E ≃ₗᵢ[ℝ] E)) (g : G) (c : ℝ) :
    finsuppOp π (Finsupp.single g c) = c • (π g).toLinearIsometry.toContinuousLinearMap := by
  simp [finsuppOp]

theorem finsuppOp_add (π : G →* (E ≃ₗᵢ[ℝ] E)) (f₁ f₂ : G →₀ ℝ) :
    finsuppOp π (f₁ + f₂) = finsuppOp π f₁ + finsuppOp π f₂ := by
  simpa [finsuppOp] using Finsupp.sum_add_index'
    (f := f₁) (g := f₂) (h := fun g c ↦ c • (π g).toLinearIsometry.toContinuousLinearMap)
    (fun _ ↦ zero_smul ℝ _) (fun _ _ _ ↦ add_smul _ _ _)

theorem finsuppOp_sub (π : G →* (E ≃ₗᵢ[ℝ] E)) (f₁ f₂ : G →₀ ℝ) :
    finsuppOp π (f₁ - f₂) = finsuppOp π f₁ - finsuppOp π f₂ := by
  have h := finsuppOp_add π (f₁ - f₂) f₂; rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

theorem finsuppOp_smul (π : G →* (E ≃ₗᵢ[ℝ] E)) (r : ℝ) (f : G →₀ ℝ) :
    finsuppOp π (r • f) = r • finsuppOp π f := by
  ext ξ
  simp only [finsuppOp_apply, smul_apply, Finsupp.sum, Finset.smul_sum]
  rw [Finset.sum_subset Finsupp.support_smul fun g _ hg ↦ by
    rw [Finsupp.notMem_support_iff.mp hg, zero_smul]]
  exact Finset.sum_congr rfl fun g _ ↦ by rw [Finsupp.smul_apply, smul_eq_mul, mul_smul]

/-- Convolution product on finitely supported real-valued functions on a group `G`. -/
noncomputable def finsuppConv (f₁ f₂ : G →₀ ℝ) : G →₀ ℝ :=
  f₁.sum fun g₁ c₁ ↦ f₂.sum fun g₂ c₂ ↦ Finsupp.single (g₁ * g₂) (c₁ * c₂)

theorem finsuppConv_def (f₁ f₂ : G →₀ ℝ) :
    finsuppConv f₁ f₂ =
      f₁.sum fun g₁ c₁ ↦ f₂.sum fun g₂ c₂ ↦ Finsupp.single (g₁ * g₂) (c₁ * c₂) := by rfl

/-- `finsuppOp π` turns convolution of finitely supported functions into operator composition. -/
theorem finsuppOp_conv (π : G →* (E ≃ₗᵢ[ℝ] E)) (f₁ f₂ : G →₀ ℝ) :
    finsuppOp π (finsuppConv f₁ f₂) = (finsuppOp π f₁).comp (finsuppOp π f₂) := by
  classical
  have hsum (s : Finset G) (u : G → (G →₀ ℝ)) :
      finsuppOp π (∑ i ∈ s, u i) = ∑ i ∈ s, finsuppOp π (u i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, finsuppOp_add, ih, Finset.sum_insert ha]
  rw [finsuppConv_def, Finsupp.sum, hsum]
  ext ξ
  rw [ContinuousLinearMap.comp_apply, FunLike.coe_sum, Finset.sum_apply, finsuppOp_apply,
    Finsupp.sum]
  refine Finset.sum_congr rfl fun g₁ _ ↦ ?_
  rw [Finsupp.sum, hsum, FunLike.coe_sum, Finset.sum_apply, finsuppOp_apply, Finsupp.sum,
    map_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun g₂ _ ↦ by
    simp only [finsuppOp_single, smul_apply, map_smul]
    change (f₁ g₁ * f₂ g₂) • π (g₁ * g₂) ξ = f₁ g₁ • (f₂ g₂ • π g₁ (π g₂ ξ))
    rw [map_mul, mul_smul]; rfl

/-- Pointwise `ℓ¹`-norm bound for `finsuppOp π f`. -/
theorem norm_finsuppOp_apply_le (π : G →* (E ≃ₗᵢ[ℝ] E)) (f : G →₀ ℝ) (ξ : E) :
    ‖finsuppOp π f ξ‖ ≤ (f.sum fun _ c ↦ |c|) * ‖ξ‖ := by
  rw [finsuppOp_apply, Finsupp.sum, Finsupp.sum, Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun g _ ↦ by
    rw [norm_smul, Real.norm_eq_abs, (π g).norm_map])

/-- Operator-norm `ℓ¹` bound for `finsuppOp π f`. -/
theorem norm_finsuppOp_le (π : G →* (E ≃ₗᵢ[ℝ] E)) (f : G →₀ ℝ) :
    ‖finsuppOp π f‖ ≤ f.sum fun _ c ↦ |c| :=
  ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    (norm_finsuppOp_apply_le π f)

/-- A finitely supported function `f : G →₀ ℝ` is a *probability measure* when it is pointwise
nonnegative with total mass `1`. -/
def IsProbFinsupp {G : Type*} (f : G →₀ ℝ) : Prop :=
  (∀ g : G, 0 ≤ f g) ∧ f.sum (fun _ c ↦ c) = 1

theorem isProbFinsupp_def {G : Type*} (f : G →₀ ℝ) :
    IsProbFinsupp f = ((∀ g : G, 0 ≤ f g) ∧ f.sum (fun _ c ↦ c) = 1) := by rfl

@[simp, grind =]
theorem isProbFinsupp_iff {G : Type*} (f : G →₀ ℝ) :
    IsProbFinsupp f ↔ (∀ g : G, 0 ≤ f g) ∧ f.sum (fun _ c ↦ c) = 1 := by rfl

/-- Every Dirac mass `Finsupp.single g 1` is a finitely supported probability measure. -/
theorem isProbFinsupp_single_one {α : Type*} (g : α) :
    IsProbFinsupp (Finsupp.single g (1 : ℝ)) := by
  classical
  refine ⟨fun x ↦ ?_, by simp⟩
  simp only [Finsupp.single_apply]; split_ifs <;> norm_num

/-- The convolution of two finitely supported probability measures is a probability measure. -/
theorem IsProbFinsupp.conv {f₁ f₂ : G →₀ ℝ} (h₁ : IsProbFinsupp f₁) (h₂ : IsProbFinsupp f₂) :
    IsProbFinsupp (finsuppConv f₁ f₂) := by
  classical
  have hsum_mass (s : Finset G) (u : G → (G →₀ ℝ)) :
      (∑ i ∈ s, u i).sum (fun _ c ↦ c) = ∑ i ∈ s, (u i).sum (fun _ c ↦ c) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha,
        Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), ih, Finset.sum_insert ha]
  refine ⟨fun g ↦ ?_, ?_⟩
  · simp only [finsuppConv_def, Finsupp.sum, Finset.sum_apply']
    refine Finset.sum_nonneg fun g₁ _ ↦ Finset.sum_nonneg fun g₂ _ ↦ ?_
    simp only [Finsupp.single_apply]
    split_ifs
    · exact mul_nonneg (h₁.1 g₁) (h₂.1 g₂)
    · exact le_rfl
  · change (∑ g₁ ∈ f₁.support, f₂.sum fun g₂ c₂ ↦
        Finsupp.single (g₁ * g₂) (f₁ g₁ * c₂)).sum (fun _ c ↦ c) = 1
    rw [hsum_mass]
    calc ∑ g₁ ∈ f₁.support, (f₂.sum fun g₂ c₂ ↦ Finsupp.single (g₁ * g₂) (f₁ g₁ * c₂)).sum
            (fun _ c ↦ c)
        = ∑ g₁ ∈ f₁.support, ∑ g₂ ∈ f₂.support, f₁ g₁ * f₂ g₂ :=
          Finset.sum_congr rfl fun g₁ _ ↦ by
            change (∑ g₂ ∈ f₂.support,
              Finsupp.single (g₁ * g₂) (f₁ g₁ * f₂ g₂)).sum (fun _ c ↦ c) = _
            rw [hsum_mass]
            exact Finset.sum_congr rfl fun g₂ _ ↦ by simp
      _ = (∑ g₁ ∈ f₁.support, f₁ g₁) * (∑ g₂ ∈ f₂.support, f₂ g₂) := by rw [Finset.sum_mul_sum]
      _ = 1 := by rw [show ∑ g₁ ∈ f₁.support, f₁ g₁ = 1 from h₁.2,
          show ∑ g₂ ∈ f₂.support, f₂ g₂ = 1 from h₂.2, mul_one]

/-- Every finitely supported probability measure acts as a contraction. -/
theorem IsProbFinsupp.norm_finsuppOp_le_one (π : G →* (E ≃ₗᵢ[ℝ] E)) {f : G →₀ ℝ}
    (hf : IsProbFinsupp f) : ‖finsuppOp π f‖ ≤ 1 := by
  refine (norm_finsuppOp_le π f).trans ?_
  have habs : (f.sum fun _ c ↦ |c|) = f.sum fun _ c ↦ c :=
    Finset.sum_congr rfl fun g _ ↦ abs_of_nonneg (hf.1 g)
  rw [habs, hf.2]

/-- Every finitely supported probability measure fixes every `G`-invariant vector. -/
theorem IsProbFinsupp.finsuppOp_apply_of_mem_invariantSubmodule (π : G →* (E ≃ₗᵢ[ℝ] E))
    {f : G →₀ ℝ} (hf : IsProbFinsupp f) {ξ : E}
    (hξ : ξ ∈ NormedSpace.invariantSubmodule π) : finsuppOp π f ξ = ξ := by
  rw [finsuppOp_apply, Finsupp.sum]
  have hcongr : ∑ g ∈ f.support, f g • π g ξ = ∑ g ∈ f.support, f g • ξ :=
    Finset.sum_congr rfl fun g _ ↦ by rw [(NormedSpace.mem_invariantSubmodule_iff π).mp hξ g]
  rw [hcongr, ← Finset.sum_smul, show ∑ g ∈ f.support, f g = 1 from hf.2, one_smul]

/-- If `f` is a finitely supported probability measure and `‖π g ξ - ξ‖ < ε` on `f.support`, then
`‖ξ - finsuppOp π f ξ‖ < ε`. -/
theorem IsProbFinsupp.norm_sub_finsuppOp_lt (π : G →* (E ≃ₗᵢ[ℝ] E)) {f : G →₀ ℝ}
    (hf : IsProbFinsupp f) {ξ : E} {ε : ℝ} (hξ : ∀ g ∈ f.support, ‖π g ξ - ξ‖ < ε) :
    ‖ξ - finsuppOp π f ξ‖ < ε := by
  have hne : f.support.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 : f.sum (fun _ c ↦ c) = 0 := by simp [Finsupp.sum, hemp]
    linarith [hf.2]
  have hdiff : ξ - finsuppOp π f ξ = ∑ g ∈ f.support, f g • (ξ - π g ξ) := by
    calc ξ - finsuppOp π f ξ
        = (∑ g ∈ f.support, f g) • ξ - ∑ g ∈ f.support, f g • π g ξ := by
          rw [finsuppOp_apply, Finsupp.sum, show ∑ g ∈ f.support, f g = 1 from hf.2, one_smul]
      _ = ∑ g ∈ f.support, (f g • ξ - f g • π g ξ) := by
          rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
      _ = ∑ g ∈ f.support, f g • (ξ - π g ξ) :=
          Finset.sum_congr rfl fun g _ ↦ (smul_sub (f g) ξ (π g ξ)).symm
  rw [hdiff]
  calc ‖∑ g ∈ f.support, f g • (ξ - π g ξ)‖
      ≤ ∑ g ∈ f.support, ‖f g • (ξ - π g ξ)‖ := norm_sum_le _ _
    _ = ∑ g ∈ f.support, f g * ‖π g ξ - ξ‖ := Finset.sum_congr rfl fun g _ ↦ by
        rw [norm_smul, Real.norm_of_nonneg (hf.1 g), norm_sub_rev]
    _ < ∑ g ∈ f.support, f g * ε := Finset.sum_lt_sum_of_nonempty hne fun g hg ↦
        mul_lt_mul_of_pos_left (hξ g hg)
          (lt_of_le_of_ne (hf.1 g) (Ne.symm (Finsupp.mem_support_iff.mp hg)))
    _ = ε := by rw [← Finset.sum_mul, show ∑ g ∈ f.support, f g = 1 from hf.2, one_mul]

end DiscreteGroupAlgebra

/-- Discrete relative Banach property `(T^proj)` for `(G, H)` and a class `ℰ` of real normed
spaces in universe `u`. -/
def HasRelBanachPropertyTProjDiscrete (G : Type*) [Group G] (H : Subgroup G)
    (ℰ : ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E], Prop) : Prop :=
  ∃ f : ℕ → (G →₀ ℝ), (∀ n, IsProbFinsupp (f n)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E],
        ℰ E → ∀ (π : G →* (E ≃ₗᵢ[ℝ] E)),
          ‖finsuppOp π (f m) - finsuppOp π (f n)‖ < ε) ∧
    (∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E],
      ℰ E → ∀ (π : G →* (E ≃ₗᵢ[ℝ] E)) (h : H) (ξ : E),
        Tendsto (fun n ↦ ‖π h.1 (finsuppOp π (f n) ξ) - finsuppOp π (f n) ξ‖) atTop (𝓝 0))

theorem hasRelBanachPropertyTProjDiscrete_def (G : Type*) [Group G] (H : Subgroup G)
    (ℰ : ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E], Prop) :
    HasRelBanachPropertyTProjDiscrete G H ℰ =
      ∃ f : ℕ → (G →₀ ℝ), (∀ n, IsProbFinsupp (f n)) ∧
        (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
          ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E],
            ℰ E → ∀ (π : G →* (E ≃ₗᵢ[ℝ] E)),
              ‖finsuppOp π (f m) - finsuppOp π (f n)‖ < ε) ∧
        (∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E],
          ℰ E → ∀ (π : G →* (E ≃ₗᵢ[ℝ] E)) (h : H) (ξ : E),
            Tendsto (fun n ↦ ‖π h.1 (finsuppOp π (f n) ξ) - finsuppOp π (f n) ξ‖)
              atTop (𝓝 0)) := by rfl

@[simp, grind =]
theorem hasRelBanachPropertyTProjDiscrete_iff (G : Type*) [Group G] (H : Subgroup G)
    (ℰ : ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E], Prop) :
    HasRelBanachPropertyTProjDiscrete G H ℰ ↔
      ∃ f : ℕ → (G →₀ ℝ), (∀ n, IsProbFinsupp (f n)) ∧
        (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
          ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E],
            ℰ E → ∀ (π : G →* (E ≃ₗᵢ[ℝ] E)),
              ‖finsuppOp π (f m) - finsuppOp π (f n)‖ < ε) ∧
        (∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E],
          ℰ E → ∀ (π : G →* (E ≃ₗᵢ[ℝ] E)) (h : H) (ξ : E),
            Tendsto (fun n ↦ ‖π h.1 (finsuppOp π (f n) ξ) - finsuppOp π (f n) ξ‖)
              atTop (𝓝 0)) := by rfl

/-- Transport of `HasRelBanachPropertyTProjDiscrete` along any group homomorphism
`φ : G₁ →* G₂` via pushforward `Finsupp.mapDomain φ`. -/
theorem HasRelBanachPropertyTProjDiscrete.map_monoidHom {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    {H : Subgroup G₁} {ℰ : ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E], Prop}
    (h : HasRelBanachPropertyTProjDiscrete G₁ H ℰ) (φ : G₁ →* G₂) :
    HasRelBanachPropertyTProjDiscrete G₂ (H.map φ) ℰ := by
  classical
  obtain ⟨f, hf_prob, hf_cauchy, hf_inv⟩ := (hasRelBanachPropertyTProjDiscrete_iff _ _ _).mp h
  have hop : ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (π : G₂ →* (E ≃ₗᵢ[ℝ] E)) (k : ℕ),
      finsuppOp π (Finsupp.mapDomain φ (f k)) = finsuppOp (π.comp φ) (f k) := fun π k ↦ by
    rw [finsuppOp_def, finsuppOp_def,
      Finsupp.sum_mapDomain_index
        (fun g ↦ zero_smul ℝ ((π g).toLinearIsometry.toContinuousLinearMap))
        (fun g c₁ c₂ ↦ add_smul c₁ c₂ ((π g).toLinearIsometry.toContinuousLinearMap))]
    rfl
  rw [hasRelBanachPropertyTProjDiscrete_iff]
  refine ⟨fun n ↦ Finsupp.mapDomain φ (f n), fun n ↦ ?_, fun ε hε ↦ ?_,
    fun E _ _ _ hE π h₂ ξ ↦ ?_⟩
  · have hfn := (isProbFinsupp_iff (f n)).mp (hf_prob n)
    rw [isProbFinsupp_iff]; refine ⟨Finsupp.mapDomain_nonneg hfn.1, ?_⟩
    rw [Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]; exact hfn.2
  · obtain ⟨N, hN⟩ := hf_cauchy ε hε
    refine ⟨N, fun m hm n hn E _ _ _ hE π ↦ ?_⟩
    rw [hop π m, hop π n]; exact hN m hm n hn E hE (π.comp φ)
  · obtain ⟨h₁, hh₁, hh₂⟩ := Subgroup.mem_map.mp h₂.2
    have heq : (fun n ↦ ‖π h₂.1 (finsuppOp π (Finsupp.mapDomain φ (f n)) ξ) -
        finsuppOp π (Finsupp.mapDomain φ (f n)) ξ‖) =
        (fun n ↦ ‖(π.comp φ) h₁ (finsuppOp (π.comp φ) (f n) ξ) -
        finsuppOp (π.comp φ) (f n) ξ‖) := by
      ext n; rw [← hh₂, hop π n]; rfl
    rw [heq]; exact hf_inv E hE (π.comp φ) ⟨h₁, hh₁⟩ ξ

/-- **Discrete `(T^proj)` implies relative Banach property `(T)`.** If `(G, H)` has
`HasRelBanachPropertyTProjDiscrete G H ℰ`, then `(G, H)` has `HasRelBanachPropertyT G H E` for
every complete real normed space `E` belonging to `ℰ` (with respect to any topology on `G`). -/
theorem hasRelBanachPropertyT_of_hasRelBanachPropertyTProjDiscrete
    {G : Type*} [Group G] [TopologicalSpace G] {H : Subgroup G}
    {ℰ : ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E], Prop}
    (hProj : HasRelBanachPropertyTProjDiscrete G H ℰ)
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (hE : ℰ E) : HasRelBanachPropertyT G H E := by
  obtain ⟨f, hf_prob, hf_cauchy, hf_inv⟩ := hProj
  intro π _ γ hγ
  have hcauchy : CauchySeq (fun n ↦ finsuppOp π (f n)) := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
    obtain ⟨N, hN⟩ := hf_cauchy ε hε
    exact ⟨N, fun m hm n hn ↦ by rw [dist_eq_norm]; exact hN m hm n hn E hE π⟩
  obtain ⟨P, hP⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hP_inv : ∀ ξ : E, P ξ ∈ NormedSpace.invariantSubmodule (π.comp H.subtype) := fun ξ ↦
    (NormedSpace.mem_invariantSubmodule_iff _).mpr fun h ↦ by
      have hev : Continuous fun A : E →L[ℝ] E ↦ A ξ := (ContinuousLinearMap.apply ℝ E ξ).continuous
      have hcont : Continuous fun A : E →L[ℝ] E ↦ ‖π h.1 (A ξ) - A ξ‖ :=
        (((π h.1).continuous.comp hev).sub hev).norm
      exact sub_eq_zero.mp (norm_eq_zero.mp
        (tendsto_nhds_unique ((hcont.tendsto P).comp hP) (hf_inv E hE π h ξ)))
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hP) (γ / 2) (half_pos hγ)
  have hPN : ‖finsuppOp π (f N) - P‖ < γ / 2 := by simpa only [dist_eq_norm] using hN N le_rfl
  refine ⟨((f N).support : Set G), γ / 2, (f N).support.finite_toSet.isCompact, half_pos hγ,
    fun ξ hξ1 hξ ↦ ⟨P ξ, hP_inv ξ, ?_⟩⟩
  have h1 := (hf_prob N).norm_sub_finsuppOp_lt π fun g hg ↦ hξ g hg
  have h2 : ‖finsuppOp π (f N) ξ - P ξ‖ < γ / 2 := by
    calc ‖finsuppOp π (f N) ξ - P ξ‖ = ‖(finsuppOp π (f N) - P) ξ‖ := rfl
      _ ≤ ‖finsuppOp π (f N) - P‖ * ‖ξ‖ := (finsuppOp π (f N) - P).le_opNorm ξ
      _ < γ / 2 := by rwa [hξ1, mul_one]
  have htri : ‖ξ - P ξ‖ ≤ ‖ξ - finsuppOp π (f N) ξ‖ + ‖finsuppOp π (f N) ξ - P ξ‖ := by
    simpa only [sub_add_sub_cancel] using norm_add_le (ξ - finsuppOp π (f N) ξ)
      (finsuppOp π (f N) ξ - P ξ)
  linarith

end RelativeBanachPropertyT

/-! ### 5. Non-Degenerate `[Nontrivial]` Witnesses -/

section Witnesses

/-- Positive witness on `[Nontrivial]` carriers: `ℤˣ` has Banach property `(T_ℝ)`. -/
theorem hasBanachPropertyT_units_int_real : HasBanachPropertyT ℤˣ ℝ :=
  hasBanachPropertyT_of_finite

/-- Positive witness for `HasRelBanachPropertyTProjDiscrete`: every finite group `G` has discrete
relative Banach property `(T^proj)` with respect to `⊤` and all complete real normed spaces. -/
theorem hasRelBanachPropertyTProjDiscrete_of_finite (G : Type*) [Group G] [Finite G] :
    HasRelBanachPropertyTProjDiscrete G ⊤ (fun (_ : Type u) _ _ ↦ True) := by
  classical
  have : Fintype G := Fintype.ofFinite G
  have hcard : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let f₀ : G →₀ ℝ := ∑ g : G, Finsupp.single g (Fintype.card G : ℝ)⁻¹
  have hf₀_apply : ∀ g : G, f₀ g = (Fintype.card G : ℝ)⁻¹ := fun g ↦ by
    simp [f₀, Finset.sum_apply', Finsupp.single_apply]
  have hsupp : f₀.support = Finset.univ := by ext g; simp [hf₀_apply, hcard.ne']
  refine ⟨fun _ ↦ f₀, fun _ ↦ ⟨fun g ↦ by rw [hf₀_apply]; positivity, by
      rw [Finsupp.sum, hsupp]; simp [hf₀_apply, hcard.ne']⟩,
    fun ε hε ↦ ⟨0, fun _ _ _ _ _ _ _ _ _ _ ↦ by simpa using hε⟩,
    fun E _ _ _ _ π h ξ ↦ ?_⟩
  have hzero : ‖π h.1 (finsuppOp π f₀ ξ) - finsuppOp π f₀ ξ‖ = 0 := by
    rw [norm_eq_zero, sub_eq_zero]
    simp only [finsuppOp_apply, Finsupp.sum, hsupp, hf₀_apply, map_sum, map_smul]
    exact Fintype.sum_equiv (Equiv.mulLeft h.1) _ _ fun g ↦ by
      congr 1; change (π h.1 * π g) ξ = π (h.1 * g) ξ; rw [← map_mul]
  simpa only [hzero] using tendsto_const_nhds

private lemma shift_memℓp (g : Multiplicative ℤ) (f : lp (fun _ : ℤ ↦ ℝ) 2) :
    Memℓp (fun k : ℤ ↦ f (k - Multiplicative.toAdd g)) 2 := by
  have hp0 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  exact (memℓp_gen_iff hp0).mpr
    ((Equiv.subRight (Multiplicative.toAdd g)).summable_iff.mpr ((memℓp_gen_iff hp0).mp f.2))

private lemma shift_norm_eq (g : Multiplicative ℤ) (f : lp (fun _ : ℤ ↦ ℝ) 2) :
    ‖(⟨fun k : ℤ ↦ f (k - Multiplicative.toAdd g), shift_memℓp g f⟩ :
      lp (fun _ : ℤ ↦ ℝ) 2)‖ = ‖f‖ := by
  have hp0 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  rw [lp.norm_eq_tsum_rpow hp0, lp.norm_eq_tsum_rpow hp0]
  congr 1
  exact (Equiv.subRight (Multiplicative.toAdd g)).tsum_eq (fun k : ℤ ↦ ‖f k‖ ^ (2 : ℝ≥0∞).toReal)

/-- The left regular shift linear isometric representation of `Multiplicative ℤ` on
`lp (fun _ : ℤ ↦ ℝ) 2`. -/
noncomputable def intShiftRep :
    Multiplicative ℤ →* (lp (fun _ : ℤ ↦ ℝ) 2 ≃ₗᵢ[ℝ] lp (fun _ : ℤ ↦ ℝ) 2) where
  toFun g :=
    { toFun := fun f ↦ ⟨fun k ↦ f (k - Multiplicative.toAdd g), shift_memℓp g f⟩
      invFun := fun f ↦ ⟨fun k ↦ f (k + Multiplicative.toAdd g), by
        change Memℓp _ 2
        simpa only [toAdd_inv, sub_neg_eq_add] using shift_memℓp g⁻¹ f⟩
      map_add' := fun _ _ ↦ by ext k; rfl
      map_smul' := fun _ _ ↦ by ext k; rfl
      left_inv := fun f ↦ by ext k; simp
      right_inv := fun f ↦ by ext k; simp
      norm_map' := shift_norm_eq g }
  map_one' := by ext f k; simp
  map_mul' g h := by
    ext f k
    change f (k - (Multiplicative.toAdd g + Multiplicative.toAdd h)) =
      f ((k - Multiplicative.toAdd g) - Multiplicative.toAdd h)
    rw [sub_sub]

theorem intShiftRep_def (g : Multiplicative ℤ) (f : lp (fun _ : ℤ ↦ ℝ) 2) (k : ℤ) :
    intShiftRep g f k = f (k - Multiplicative.toAdd g) := by rfl

@[simp, grind =]
theorem intShiftRep_apply (g : Multiplicative ℤ) (f : lp (fun _ : ℤ ↦ ℝ) 2) (k : ℤ) :
    intShiftRep g f k = f (k - Multiplicative.toAdd g) := by rfl

/-- The shift representation of `Multiplicative ℤ` on `ℓ²(ℤ)` has no nonzero invariant vectors. -/
theorem invariantSubmodule_intShiftRep : NormedSpace.invariantSubmodule intShiftRep = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro f hf
  have hconst : ∀ k : ℤ, f k = f 0 := fun k ↦ by
    have hk := congrArg (fun u : lp (fun _ : ℤ ↦ ℝ) 2 ↦ u k)
      ((NormedSpace.mem_invariantSubmodule_iff intShiftRep).mp hf (Multiplicative.ofAdd k))
    simpa only [intShiftRep_apply, toAdd_ofAdd, sub_self] using hk.symm
  have hp0 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hsum : Summable (fun _ : ℤ ↦ ‖f 0‖ ^ (2 : ℝ≥0∞).toReal) := by
    simpa only [hconst] using (memℓp_gen_iff hp0).mp f.2
  have hzero := tendsto_nhds_unique tendsto_const_nhds hsum.tendsto_cofinite_zero
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [h2, Real.rpow_two, sq_eq_zero_iff, norm_eq_zero] at hzero
  ext k; rw [hconst k, hzero]; rfl

/-- The shift representation of `Multiplicative ℤ` on `ℓ²(ℤ)` has almost invariant vectors. -/
theorem hasAlmostInvariantVectors_intShiftRep : HasAlmostInvariantVectors intShiftRep := by
  classical
  have hp0 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have h2eq : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  intro K hK ε hε
  have hK_fin : K.Finite := hK.finite_of_discrete
  let M : ℕ := hK_fin.toFinset.sup fun g ↦ (Multiplicative.toAdd g).natAbs
  obtain ⟨N, hN⟩ := exists_nat_gt (4 * (M : ℝ) / ε ^ 2)
  let N' : ℕ := N + 1
  have hN'_pos : (0 : ℝ) < (N' : ℝ) := by positivity
  have hN'_gt : 4 * (M : ℝ) / ε ^ 2 < (N' : ℝ) := hN.trans (by exact_mod_cast Nat.lt_succ_self N)
  let c : ℝ := (Real.sqrt (N' : ℝ))⁻¹
  have hc_nn : 0 ≤ c := by positivity
  have hc_sq : c ^ 2 = (N' : ℝ)⁻¹ := by simp only [c, inv_pow, Real.sq_sqrt hN'_pos.le]
  let I : Finset ℤ := Finset.Ico (0 : ℤ) (N' : ℤ)
  let vFun : ℤ → ℝ := fun k ↦ if k ∈ I then c else 0
  let v : lp (fun _ : ℤ ↦ ℝ) 2 := ⟨vFun, (memℓp_gen_iff hp0).mpr
    (summable_of_ne_finset_zero (s := I) fun k hk ↦ by simp [vFun, hk])⟩
  have hv_norm_sq : ‖v‖ ^ 2 = 1 := by
    have hhas : HasSum (fun k : ℤ ↦ ‖v k‖ ^ 2) (‖v‖ ^ 2) := by
      simpa only [h2eq, Real.rpow_two] using lp.hasSum_norm hp0 v
    rw [hhas.unique (hasSum_sum_of_ne_finset_zero (s := I) fun k hk ↦ by simp [v, vFun, hk])]
    have hval : ∑ k ∈ I, ‖v k‖ ^ 2 = ∑ _k ∈ I, (N' : ℝ)⁻¹ := Finset.sum_congr rfl fun k hk ↦ by
      change ‖if k ∈ I then c else 0‖ ^ 2 = (N' : ℝ)⁻¹
      simp [hk, Real.norm_of_nonneg hc_nn, hc_sq]
    rw [hval, Finset.sum_const, show I.card = N' by simp [I, Int.card_Ico], nsmul_eq_mul,
      mul_inv_cancel₀ hN'_pos.ne']
  refine ⟨v, by nlinarith [norm_nonneg v, hv_norm_sq], fun g hg ↦ ?_⟩
  let d : ℤ := Multiplicative.toAdd g
  have hd_abs : -(M : ℤ) ≤ d ∧ d ≤ (M : ℤ) := abs_le.mp (by
    rw [← Int.natCast_natAbs]
    exact_mod_cast Finset.le_sup (f := fun x ↦ (Multiplicative.toAdd x).natAbs)
      (hK_fin.mem_toFinset.mpr hg))
  let B : Finset ℤ := Finset.Ico (-(M : ℤ)) (M : ℤ) ∪ Finset.Ico ((N' : ℤ) - M) ((N' : ℤ) + M)
  have hB_card : (B.card : ℝ) ≤ 4 * (M : ℝ) := by
    have h1 : (Finset.Ico (-(M : ℤ)) (M : ℤ)).card = 2 * M := by rw [Int.card_Ico]; omega
    have h2 : (Finset.Ico ((N' : ℤ) - M) ((N' : ℤ) + M)).card = 2 * M := by rw [Int.card_Ico]; omega
    exact_mod_cast (Finset.card_union_le _ _).trans (by omega : _ ≤ 4 * M)
  have hdiff_sq : ‖intShiftRep g v - v‖ ^ 2 < ε ^ 2 := by
    have hhas : HasSum (fun k : ℤ ↦ ‖(intShiftRep g v - v) k‖ ^ 2)
        (‖intShiftRep g v - v‖ ^ 2) := by
      simpa only [h2eq, Real.rpow_two] using lp.hasSum_norm hp0 (intShiftRep g v - v)
    have hfin : HasSum (fun k : ℤ ↦ ‖(intShiftRep g v - v) k‖ ^ 2)
        (∑ k ∈ B, ‖(intShiftRep g v - v) k‖ ^ 2) := hasSum_sum_of_ne_finset_zero fun k hk ↦ by
      have hk1 : ¬ (-(M : ℤ) ≤ k ∧ k < (M : ℤ)) := fun h ↦
        hk (Finset.mem_union_left _ (Finset.mem_Ico.mpr h))
      have hk2 : ¬ ((N' : ℤ) - M ≤ k ∧ k < (N' : ℤ) + M) := fun h ↦
        hk (Finset.mem_union_right _ (Finset.mem_Ico.mpr h))
      have hsame : (k - d ∈ I) ↔ (k ∈ I) := by simp only [I, Finset.mem_Ico]; omega
      change ‖vFun (k - d) - vFun k‖ ^ 2 = 0
      by_cases hkI : k ∈ I <;> simp [vFun, hkI, hsame]
    rw [hhas.unique hfin]
    have hterm : ∀ k ∈ B, ‖(intShiftRep g v - v) k‖ ^ 2 ≤ (N' : ℝ)⁻¹ := fun k _ ↦ by
      change ‖vFun (k - d) - vFun k‖ ^ 2 ≤ (N' : ℝ)⁻¹
      rw [← hc_sq, Real.norm_eq_abs, sq_abs]
      have h1 : 0 ≤ vFun (k - d) ∧ vFun (k - d) ≤ c := by
        by_cases h : k - d ∈ I <;> simp [vFun, h, hc_nn]
      have h2 : 0 ≤ vFun k ∧ vFun k ≤ c := by by_cases h : k ∈ I <;> simp [vFun, h, hc_nn]
      nlinarith
    calc ∑ k ∈ B, ‖(intShiftRep g v - v) k‖ ^ 2
        ≤ ∑ _k ∈ B, (N' : ℝ)⁻¹ := Finset.sum_le_sum hterm
      _ = (B.card : ℝ) * (N' : ℝ)⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (4 * (M : ℝ)) * (N' : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right hB_card (inv_nonneg.mpr hN'_pos.le)
      _ < ε ^ 2 := by
          rw [div_lt_iff₀ (sq_pos_of_pos hε)] at hN'_gt
          rw [mul_inv_lt_iff₀ hN'_pos]; linarith
  nlinarith [norm_nonneg (intShiftRep g v - v), hε]

/-- Negative witness on `[Nontrivial]` carriers: `Multiplicative ℤ` (with the discrete topology)
does not have Banach property `(T)` with respect to `ℓ²(ℤ)`. -/
theorem not_hasBanachPropertyT_int_lp_two :
    ¬ HasBanachPropertyT (Multiplicative ℤ) (lp (fun _ : ℤ ↦ ℝ) 2) := fun hT ↦
  hT intShiftRep (IsStronglyContinuous.of_discreteTopology intShiftRep)
    ((hasAlmostInvariantVectors_iff_of_continuousLinearEquiv
      (quotientBotLinearIsometryEquiv invariantSubmodule_intShiftRep).toContinuousLinearEquiv
      (fun _ _ ↦ rfl)).mp hasAlmostInvariantVectors_intShiftRep)

end Witnesses

end BanachPropertyT
