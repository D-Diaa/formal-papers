module

public import PaperLib.Analysis.LocallyCompactQuantumGroups.HilbertTensor.Basic
public import PaperLib.RepresentationTheory.Continuous.StronglyContinuous
public import PaperLib.Topology.LocallyCompactGroupLie.DirectIntegral
public import TauCeti.RepresentationTheory.Continuous.Unitary.HilbertSum

import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

/-!
# Completed Hilbert Tensor Representations and Weak Containment

This module develops completed internal and external Hilbert tensor products of continuous
representations together with Fell's positive-definite Gram-matrix formulation of weak containment,
Hilbert direct-sum equivalence, unitary-equivalence invariance, and tensor-product monotonicity of
weak containment.

## Main declarations

* `ContRepresentation.hilbertTensor`, `ContRepresentation.externalHilbertTensor`: completed
  internal and external Hilbert tensor products of continuous representations, preserving unitarity,
  strong continuity, and joint continuity, with pure-tensor matrix coefficient factorization,
  factor-inclusion and diagonal restrictions, scalar unitor equivalences, and four-factor
  interchange unitary equivalence.
* `ContRepresentation.WeaklyContainedInFamily`, `ContRepresentation.WeaklyContained`: Fell's
  positive-definite Gram-matrix weak containment uniformly on compact subsets, with reflexivity,
  family transitivity, subrepresentation containment, restriction functoriality, isometric
  intertwiner containment, Hilbert direct-sum equivalence, right trivial-tensor containment, and
  invariance under `ContRepresentation.IsUnitarilyEquiv`.
* `ContRepresentation.WeaklyContainedInFamily.hilbertTensor`,
  `ContRepresentation.WeaklyContained.hilbertTensor`,
  `ContRepresentation.WeaklyContainedInFamily.externalHilbertTensor`,
  `ContRepresentation.WeaklyContained.externalHilbertTensor`: monotonicity of family and singleton
  weak containment under internal and external completed Hilbert tensor products of unitary
  representations.
-/

public section

open Filter Set Topology UniformSpace
open scoped ENNReal InnerProductSpace TensorProduct

namespace ContRepresentation

/-! ### Completed Hilbert tensor products of continuous representations -/

section HilbertTensor

variable {𝕜 G E F : Type*} [RCLike 𝕜] [Monoid G]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- Completed internal Hilbert tensor product $\pi \mathbin{\widehat{\otimes}} \rho$ of two
continuous representations of a monoid $G$, acting via `HilbertTensor.mapL (π g) (ρ g)`. -/
noncomputable def hilbertTensor (π : ContRepresentation 𝕜 G E) (ρ : ContRepresentation 𝕜 G F) :
    ContRepresentation 𝕜 G (HilbertTensor 𝕜 E F) :=
  .ofMonoidHom
    { toFun := fun g ↦ HilbertTensor.mapL (π g) (ρ g)
      map_one' := by simp [ContinuousLinearMap.one_def]
      map_mul' := fun g h ↦ by rw [map_mul, map_mul, HilbertTensor.mapL_mul] }

lemma hilbertTensor_def (π : ContRepresentation 𝕜 G E) (ρ : ContRepresentation 𝕜 G F) :
    π.hilbertTensor ρ = .ofMonoidHom
      { toFun := fun g ↦ HilbertTensor.mapL (π g) (ρ g)
        map_one' := by simp [ContinuousLinearMap.one_def]
        map_mul' := fun g h ↦ by rw [map_mul, map_mul, HilbertTensor.mapL_mul] } := by rfl

@[simp, grind =]
theorem hilbertTensor_apply (π : ContRepresentation 𝕜 G E) (ρ : ContRepresentation 𝕜 G F) (g : G) :
    (π.hilbertTensor ρ) g = HilbertTensor.mapL (π g) (ρ g) := by rfl

@[grind =]
theorem hilbertTensor_tmul (π : ContRepresentation 𝕜 G E) (ρ : ContRepresentation 𝕜 G F)
    (g : G) (u : E) (v : F) :
    (π.hilbertTensor ρ) g (HilbertTensor.tmul 𝕜 u v) = HilbertTensor.tmul 𝕜 (π g u) (ρ g v) :=
  HilbertTensor.mapL_tmul (π g) (ρ g) u v

/-- On completed pure tensors, matrix coefficients of `π.hilbertTensor ρ` factor as products of
matrix coefficients of `π` and `ρ`. -/
@[grind =]
theorem inner_hilbertTensor_tmul (π : ContRepresentation 𝕜 G E) (ρ : ContRepresentation 𝕜 G F)
    (g : G) (u₁ u₂ : E) (v₁ v₂ : F) :
    ⟪(π.hilbertTensor ρ) g (HilbertTensor.tmul 𝕜 u₁ v₁), HilbertTensor.tmul 𝕜 u₂ v₂⟫_𝕜 =
      ⟪π g u₁, u₂⟫_𝕜 * ⟪ρ g v₁, v₂⟫_𝕜 := by
  rw [hilbertTensor_tmul, HilbertTensor.inner_tmul]

/-- Restriction along a monoid homomorphism commutes with `ContRepresentation.hilbertTensor`. -/
@[simp, grind =]
theorem hilbertTensor_restrict {H : Type*} [Monoid H] (π : ContRepresentation 𝕜 G E)
    (ρ : ContRepresentation 𝕜 G F) (φ : H →* G) :
    (π.hilbertTensor ρ).restrict φ = (π.restrict φ).hilbertTensor (ρ.restrict φ) := by rfl

/-- The completed Hilbert tensor product of two unitary representations is unitary. -/
theorem IsUnitary.hilbertTensor {π : ContRepresentation 𝕜 G E} {ρ : ContRepresentation 𝕜 G F}
    (hπ : π.IsUnitary) (hρ : ρ.IsUnitary) : (π.hilbertTensor ρ).IsUnitary := by
  rw [isUnitary_iff_norm_map]; intro g w
  refine Completion.induction_on w
    (isClosed_eq (continuous_norm.comp ((π.hilbertTensor ρ) g).continuous) continuous_norm)
    fun t ↦ ?_
  rw [hilbertTensor_apply, HilbertTensor.mapL_def, ContinuousLinearMap.completion_apply_coe,
    Completion.norm_coe, Completion.norm_coe]
  simpa using TensorProduct.norm_map (((π g) : E →ₗ[𝕜] E).isometryOfInner (hπ.inner_map_map g))
    (((ρ g) : F →ₗ[𝕜] F).isometryOfInner (hρ.inner_map_map g)) t

/-- Strong orbit continuity is preserved under `ContRepresentation.hilbertTensor` for unitary
representations. -/
theorem IsStronglyContinuous.hilbertTensor [TopologicalSpace G]
    {π : ContRepresentation 𝕜 G E} {ρ : ContRepresentation 𝕜 G F}
    (hπ : π.IsUnitary) (hρ : ρ.IsUnitary)
    (hcπ : π.IsStronglyContinuous) (hcρ : ρ.IsStronglyContinuous) :
    (π.hilbertTensor ρ).IsStronglyContinuous := by
  rw [isStronglyContinuous_iff]
  have hu : (π.hilbertTensor ρ).IsUnitary := hπ.hilbertTensor hρ
  let S : Submodule 𝕜 (HilbertTensor 𝕜 E F) :=
    { carrier := {w | Continuous fun g : G ↦ (π.hilbertTensor ρ) g w}
      zero_mem' := by
        change Continuous fun g : G ↦ (π.hilbertTensor ρ) g 0; simp_rw [map_zero]; fun_prop
      add_mem' := fun {a b} ha hb ↦ by
        change Continuous fun g : G ↦ (π.hilbertTensor ρ) g (a + b)
        simp_rw [map_add]; exact ha.add hb
      smul_mem' := fun c {a} ha ↦ by
        change Continuous fun g : G ↦ (π.hilbertTensor ρ) g (c • a)
        simp_rw [map_smul]; exact ha.const_smul c }
  have hS_closed : IsClosed (S : Set (HilbertTensor 𝕜 E F)) := by
    refine closure_subset_iff_isClosed.mp fun w hw ↦ ?_
    rw [Metric.mem_closure_iff] at hw
    change Continuous fun g : G ↦ (π.hilbertTensor ρ) g w
    refine continuous_iff_continuousAt.mpr fun g₀ ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    obtain ⟨u, huS, hwu⟩ := hw (ε / 3) (by positivity)
    filter_upwards [Metric.tendsto_nhds.mp (Continuous.continuousAt huS)
      (ε / 3) (by positivity)] with g hgu
    rw [dist_eq_norm] at hwu hgu ⊢
    have heq : (π.hilbertTensor ρ) g w - (π.hilbertTensor ρ) g₀ w =
        (π.hilbertTensor ρ) g (w - u) + ((π.hilbertTensor ρ) g u - (π.hilbertTensor ρ) g₀ u) +
          (π.hilbertTensor ρ) g₀ (u - w) := by simp [map_sub]
    have htr : ‖(π.hilbertTensor ρ) g w - (π.hilbertTensor ρ) g₀ w‖ ≤
        ‖w - u‖ + ‖(π.hilbertTensor ρ) g u - (π.hilbertTensor ρ) g₀ u‖ + ‖w - u‖ := by
      rw [heq]
      exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans_eq
        (by rw [hu.norm_map, hu.norm_map, norm_sub_rev u w])
    linarith
  intro w
  let P : Submodule 𝕜 (HilbertTensor 𝕜 E F) :=
    Submodule.span 𝕜 {z : HilbertTensor 𝕜 E F | ∃ (x : E) (y : F), HilbertTensor.tmul 𝕜 x y = z}
  have hmem : w ∈ P.topologicalClosure := by
    rw [HilbertTensor.topologicalClosure_span_tmul]; trivial
  refine (Submodule.topologicalClosure_minimal P ?_ hS_closed) hmem
  rw [Submodule.span_le]; rintro _ ⟨x, y, rfl⟩
  change Continuous fun g : G ↦ (π.hilbertTensor ρ) g (HilbertTensor.tmul 𝕜 x y)
  simp_rw [hilbertTensor_tmul]
  refine continuous_iff_continuousAt.mpr fun g₀ ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  have hp1 : 0 < ‖y‖ + 1 := by positivity
  have hp2 : 0 < ‖x‖ + 1 := by positivity
  filter_upwards [
    Metric.tendsto_nhds.mp (((isStronglyContinuous_iff π).mp hcπ x).continuousAt (x := g₀))
      (ε / (2 * (‖y‖ + 1))) (by positivity),
    Metric.tendsto_nhds.mp (((isStronglyContinuous_iff ρ).mp hcρ y).continuousAt (x := g₀))
      (ε / (2 * (‖x‖ + 1))) (by positivity)] with g hd₁ hd₂
  rw [dist_eq_norm] at hd₁ hd₂ ⊢
  have hdecomp : HilbertTensor.tmul 𝕜 (π g x) (ρ g y) - HilbertTensor.tmul 𝕜 (π g₀ x) (ρ g₀ y) =
      HilbertTensor.tmul 𝕜 (π g x - π g₀ x) (ρ g y) +
        HilbertTensor.tmul 𝕜 (π g₀ x) (ρ g y - ρ g₀ y) := by
    simp only [sub_eq_add_neg, HilbertTensor.add_tmul, HilbertTensor.tmul_add,
      HilbertTensor.neg_tmul, HilbertTensor.tmul_neg]; abel
  have htr : ‖HilbertTensor.tmul 𝕜 (π g x) (ρ g y) - HilbertTensor.tmul 𝕜 (π g₀ x) (ρ g₀ y)‖ ≤
      ‖π g x - π g₀ x‖ * (‖y‖ + 1) + (‖x‖ + 1) * ‖ρ g y - ρ g₀ y‖ := by
    rw [hdecomp]
    have h1 := norm_add_le (HilbertTensor.tmul 𝕜 (π g x - π g₀ x) (ρ g y))
      (HilbertTensor.tmul 𝕜 (π g₀ x) (ρ g y - ρ g₀ y))
    simp only [HilbertTensor.norm_tmul, hπ.norm_map, hρ.norm_map] at h1
    nlinarith [norm_nonneg (π g x - π g₀ x), norm_nonneg (ρ g y - ρ g₀ y)]
  have hlt := add_lt_add (mul_lt_mul_of_pos_right hd₁ hp1) (mul_lt_mul_of_pos_left hd₂ hp2)
  have heq : (ε / (2 * (‖y‖ + 1))) * (‖y‖ + 1) + (‖x‖ + 1) * (ε / (2 * (‖x‖ + 1))) = ε := by
    field_simp [hp1.ne', hp2.ne']; ring
  linarith

/-- Joint continuity is preserved under `ContRepresentation.hilbertTensor` for unitary
representations. -/
theorem IsJointlyContinuous.hilbertTensor [TopologicalSpace G]
    {π : ContRepresentation 𝕜 G E} {ρ : ContRepresentation 𝕜 G F}
    (hπ : π.IsUnitary) (hρ : ρ.IsUnitary)
    (hcπ : π.IsJointlyContinuous) (hcρ : ρ.IsJointlyContinuous) :
    (π.hilbertTensor ρ).IsJointlyContinuous :=
  (hπ.hilbertTensor hρ).isJointlyContinuous_iff_forall_continuous_apply.mpr
    (IsStronglyContinuous.hilbertTensor hπ hρ hcπ.continuous_apply hcρ.continuous_apply)

end HilbertTensor

section ExternalHilbertTensor

variable {𝕜 G₁ G₂ E F : Type*} [RCLike 𝕜] [Monoid G₁] [Monoid G₂]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- Completed external Hilbert tensor product $\pi \mathbin{\widehat{\boxtimes}} \rho$ of continuous
representations of $G_1$ and $G_2$ on $G_1 \times G_2$. -/
noncomputable def externalHilbertTensor (π : ContRepresentation 𝕜 G₁ E)
    (ρ : ContRepresentation 𝕜 G₂ F) : ContRepresentation 𝕜 (G₁ × G₂) (HilbertTensor 𝕜 E F) :=
  (π.restrict (MonoidHom.fst G₁ G₂)).hilbertTensor (ρ.restrict (MonoidHom.snd G₁ G₂))

lemma externalHilbertTensor_def (π : ContRepresentation 𝕜 G₁ E) (ρ : ContRepresentation 𝕜 G₂ F) :
    π.externalHilbertTensor ρ =
      (π.restrict (MonoidHom.fst G₁ G₂)).hilbertTensor (ρ.restrict (MonoidHom.snd G₁ G₂)) := by rfl

@[simp, grind =]
theorem externalHilbertTensor_apply (π : ContRepresentation 𝕜 G₁ E)
    (ρ : ContRepresentation 𝕜 G₂ F) (g : G₁ × G₂) :
    (π.externalHilbertTensor ρ) g = HilbertTensor.mapL (π g.1) (ρ g.2) := by rfl

@[grind =]
theorem externalHilbertTensor_tmul (π : ContRepresentation 𝕜 G₁ E)
    (ρ : ContRepresentation 𝕜 G₂ F) (g : G₁ × G₂) (u : E) (v : F) :
    (π.externalHilbertTensor ρ) g (HilbertTensor.tmul 𝕜 u v) =
      HilbertTensor.tmul 𝕜 (π g.1 u) (ρ g.2 v) :=
  HilbertTensor.mapL_tmul (π g.1) (ρ g.2) u v

/-- Pure-tensor matrix coefficients of `π.externalHilbertTensor ρ` factor across
$G_1 \times G_2$. -/
@[grind =]
theorem inner_externalHilbertTensor_tmul (π : ContRepresentation 𝕜 G₁ E)
    (ρ : ContRepresentation 𝕜 G₂ F) (g : G₁ × G₂) (u₁ u₂ : E) (v₁ v₂ : F) :
    ⟪(π.externalHilbertTensor ρ) g (HilbertTensor.tmul 𝕜 u₁ v₁), HilbertTensor.tmul 𝕜 u₂ v₂⟫_𝕜 =
      ⟪π g.1 u₁, u₂⟫_𝕜 * ⟪ρ g.2 v₁, v₂⟫_𝕜 := by
  rw [externalHilbertTensor_tmul, HilbertTensor.inner_tmul]

/-- The external completed Hilbert tensor product of unitary representations is unitary. -/
theorem IsUnitary.externalHilbertTensor {π : ContRepresentation 𝕜 G₁ E}
    {ρ : ContRepresentation 𝕜 G₂ F} (hπ : π.IsUnitary) (hρ : ρ.IsUnitary) :
    (π.externalHilbertTensor ρ).IsUnitary :=
  (hπ.restrict (MonoidHom.fst G₁ G₂)).hilbertTensor (hρ.restrict (MonoidHom.snd G₁ G₂))

/-- Strong orbit continuity is preserved under `ContRepresentation.externalHilbertTensor` for
unitary representations. -/
theorem IsStronglyContinuous.externalHilbertTensor [TopologicalSpace G₁] [TopologicalSpace G₂]
    {π : ContRepresentation 𝕜 G₁ E} {ρ : ContRepresentation 𝕜 G₂ F}
    (hπ : π.IsUnitary) (hρ : ρ.IsUnitary)
    (hcπ : π.IsStronglyContinuous) (hcρ : ρ.IsStronglyContinuous) :
    (π.externalHilbertTensor ρ).IsStronglyContinuous :=
  IsStronglyContinuous.hilbertTensor (hπ.restrict (MonoidHom.fst G₁ G₂))
    (hρ.restrict (MonoidHom.snd G₁ G₂))
    ((isStronglyContinuous_iff _).mpr fun v ↦ ((isStronglyContinuous_iff π).mp hcπ v).comp
      continuous_fst)
    ((isStronglyContinuous_iff _).mpr fun v ↦ ((isStronglyContinuous_iff ρ).mp hcρ v).comp
      continuous_snd)

/-- Joint continuity is preserved under `ContRepresentation.externalHilbertTensor` for unitary
representations. -/
theorem IsJointlyContinuous.externalHilbertTensor [TopologicalSpace G₁] [TopologicalSpace G₂]
    {π : ContRepresentation 𝕜 G₁ E} {ρ : ContRepresentation 𝕜 G₂ F}
    (hπ : π.IsUnitary) (hρ : ρ.IsUnitary)
    (hcπ : π.IsJointlyContinuous) (hcρ : ρ.IsJointlyContinuous) :
    (π.externalHilbertTensor ρ).IsJointlyContinuous :=
  (hπ.externalHilbertTensor hρ).isJointlyContinuous_iff_forall_continuous_apply.mpr
    (IsStronglyContinuous.externalHilbertTensor hπ hρ hcπ.continuous_apply hcρ.continuous_apply)

/-- Restricting `π.externalHilbertTensor ρ` along `MonoidHom.inl G₁ G₂` (`G₁ × {1}`) yields
`π.hilbertTensor (ContRepresentation.trivial 𝕜 G₁ F)`. -/
@[simp, grind =]
theorem externalHilbertTensor_restrict_inl (π : ContRepresentation 𝕜 G₁ E)
    (ρ : ContRepresentation 𝕜 G₂ F) :
    (π.externalHilbertTensor ρ).restrict (MonoidHom.inl G₁ G₂) =
      π.hilbertTensor (ContRepresentation.trivial 𝕜 G₁ F) :=
  DFunLike.ext _ _ fun _ ↦ HilbertTensor.hom_ext fun _ _ ↦ by simp [externalHilbertTensor_def]

/-- Restricting `π.externalHilbertTensor ρ` along `MonoidHom.inr G₁ G₂` (`{1} × G₂`) yields
`(ContRepresentation.trivial 𝕜 G₂ E).hilbertTensor ρ`. -/
@[simp, grind =]
theorem externalHilbertTensor_restrict_inr (π : ContRepresentation 𝕜 G₁ E)
    (ρ : ContRepresentation 𝕜 G₂ F) :
    (π.externalHilbertTensor ρ).restrict (MonoidHom.inr G₁ G₂) =
      (ContRepresentation.trivial 𝕜 G₂ E).hilbertTensor ρ :=
  DFunLike.ext _ _ fun _ ↦ HilbertTensor.hom_ext fun _ _ ↦ by simp [externalHilbertTensor_def]

/-- Pulling back `π.externalHilbertTensor ρ` along the diagonal homomorphism recovers
`π.hilbertTensor ρ`. -/
@[simp, grind =]
theorem externalHilbertTensor_restrict_diag {G : Type*} [Monoid G]
    (π : ContRepresentation 𝕜 G E) (ρ : ContRepresentation 𝕜 G F) :
    (π.externalHilbertTensor ρ).restrict ((MonoidHom.id G).prod (MonoidHom.id G)) =
      π.hilbertTensor ρ := by rfl

end ExternalHilbertTensor

section TensorUnitaryEquiv

variable {G H H₁ H₂ K₁ K₂ : Type*} [Group G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Right scalar unitor equivalence `(π.hilbertTensor (trivial ℂ G ℂ)).IsUnitarilyEquiv π`. -/
theorem isUnitarilyEquiv_hilbertTensor_trivial_right [CompleteSpace H]
    (π : ContRepresentation ℂ G H) :
    (π.hilbertTensor (ContRepresentation.trivial ℂ G ℂ)).IsUnitarilyEquiv π :=
  ⟨HilbertTensor.ridIsometry ℂ H, fun g w ↦ DFunLike.congr_fun
    (HilbertTensor.hom_ext
      (f := (HilbertTensor.ridIsometry ℂ H).toLinearIsometry.toContinuousLinearMap ∘L
        (π.hilbertTensor (ContRepresentation.trivial ℂ G ℂ)) g)
      (g := π g ∘L (HilbertTensor.ridIsometry ℂ H).toLinearIsometry.toContinuousLinearMap)
      fun x c ↦ by simp) w⟩

/-- Left scalar unitor equivalence `((trivial ℂ G ℂ).hilbertTensor π).IsUnitarilyEquiv π`. -/
theorem isUnitarilyEquiv_hilbertTensor_trivial_left [CompleteSpace H]
    (π : ContRepresentation ℂ G H) :
    ((ContRepresentation.trivial ℂ G ℂ).hilbertTensor π).IsUnitarilyEquiv π :=
  ⟨HilbertTensor.lidIsometry ℂ H, fun g w ↦ DFunLike.congr_fun
    (HilbertTensor.hom_ext
      (f := (HilbertTensor.lidIsometry ℂ H).toLinearIsometry.toContinuousLinearMap ∘L
        ((ContRepresentation.trivial ℂ G ℂ).hilbertTensor π) g)
      (g := π g ∘L (HilbertTensor.lidIsometry ℂ H).toLinearIsometry.toContinuousLinearMap)
      fun c x ↦ by simp) w⟩

/-- Four-factor interchange unitary equivalence on $G_1 \times G_2$:
$(\pi_1 \mathbin{\widehat{\boxtimes}} \pi_2) \mathbin{\widehat{\otimes}}
(\sigma_1 \mathbin{\widehat{\boxtimes}} \sigma_2)$ is unitarily equivalent to
$(\pi_1 \mathbin{\widehat{\otimes}} \sigma_1) \mathbin{\widehat{\boxtimes}}
(\pi_2 \mathbin{\widehat{\otimes}} \sigma_2)$. -/
theorem isUnitarilyEquiv_externalHilbertTensor_hilbertTensor {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁]
    [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂]
    (π₁ : ContRepresentation ℂ G₁ H₁) (π₂ : ContRepresentation ℂ G₂ H₂)
    (σ₁ : ContRepresentation ℂ G₁ K₁) (σ₂ : ContRepresentation ℂ G₂ K₂) :
    ((π₁.externalHilbertTensor π₂).hilbertTensor (σ₁.externalHilbertTensor σ₂)).IsUnitarilyEquiv
      ((π₁.hilbertTensor σ₁).externalHilbertTensor (π₂.hilbertTensor σ₂)) := by
  let U : HilbertTensor ℂ (HilbertTensor ℂ H₁ H₂) (HilbertTensor ℂ K₁ K₂) ≃ₗᵢ[ℂ]
      HilbertTensor ℂ (HilbertTensor ℂ H₁ K₁) (HilbertTensor ℂ H₂ K₂) :=
    (HilbertTensor.assocIsometry ℂ H₁ H₂ (HilbertTensor ℂ K₁ K₂)).trans <|
      (HilbertTensor.congrIsometry (.refl ℂ H₁)
        ((HilbertTensor.assocIsometry ℂ H₂ K₁ K₂).symm.trans <|
          (HilbertTensor.congrIsometry (HilbertTensor.commIsometry ℂ H₂ K₁) (.refl ℂ K₂)).trans
            (HilbertTensor.assocIsometry ℂ K₁ H₂ K₂))).trans
        (HilbertTensor.assocIsometry ℂ H₁ K₁ (HilbertTensor ℂ H₂ K₂)).symm
  refine ⟨U, fun g w ↦ ?_⟩
  let L₁ := U.toLinearIsometry.toContinuousLinearMap ∘L
    ((π₁.externalHilbertTensor π₂).hilbertTensor (σ₁.externalHilbertTensor σ₂)) g
  let L₂ := ((π₁.hilbertTensor σ₁).externalHilbertTensor (π₂.hilbertTensor σ₂)) g ∘L
    U.toLinearIsometry.toContinuousLinearMap
  have hEq : L₁ = L₂ := by
    refine HilbertTensor.hom_ext fun a b ↦ ?_
    have h₁ : L₁.comp (HilbertTensor.tmulLeft ℂ b) = L₂.comp (HilbertTensor.tmulLeft ℂ b) := by
      refine HilbertTensor.hom_ext fun x₁ x₂ ↦ ?_
      have h₂ : L₁.comp (HilbertTensor.tmulRight ℂ (HilbertTensor.tmul ℂ x₁ x₂)) =
          L₂.comp (HilbertTensor.tmulRight ℂ (HilbertTensor.tmul ℂ x₁ x₂)) :=
        HilbertTensor.hom_ext fun y₁ y₂ ↦ by simp [L₁, L₂, U]
      simpa using DFunLike.congr_fun h₂ b
    simpa using DFunLike.congr_fun h₁ a
  exact DFunLike.congr_fun hEq w

end TensorUnitaryEquiv

/-! ### Weak containment via Fell Gram matrices and tensor monotonicity -/

section WeakContainment

variable {𝕜 G E E₁ E₂ E₃ : Type*} [RCLike 𝕜] [Monoid G] [TopologicalSpace G]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup E₁] [InnerProductSpace 𝕜 E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace 𝕜 E₂]
  [NormedAddCommGroup E₃] [InnerProductSpace 𝕜 E₃]

omit [TopologicalSpace G] in
private lemma norm_inner_map_sub_le {X : Type*} [NormedAddCommGroup X] [InnerProductSpace 𝕜 X]
    {π : ContRepresentation 𝕜 G X} (hπ : π.IsUnitary) (g : G) (x₁ x₂ y₁ y₂ : X) :
    ‖⟪π g x₁, x₂⟫_𝕜 - ⟪π g y₁, y₂⟫_𝕜‖ ≤
      ‖x₁ - y₁‖ * ‖x₂‖ + (‖x₁‖ + ‖x₁ - y₁‖) * ‖x₂ - y₂‖ := by
  have hsplit : ⟪π g x₁, x₂⟫_𝕜 - ⟪π g y₁, y₂⟫_𝕜 =
      ⟪π g (x₁ - y₁), x₂⟫_𝕜 + ⟪π g y₁, x₂ - y₂⟫_𝕜 := by
    rw [map_sub, inner_sub_left, inner_sub_right]; abel
  have hy₁ : ‖y₁‖ ≤ ‖x₁‖ + ‖x₁ - y₁‖ := by
    have h := norm_add_le x₁ (y₁ - x₁)
    rw [add_sub_cancel, norm_sub_rev] at h; exact h
  rw [hsplit]
  exact ((norm_add_le _ _).trans
    (add_le_add (hπ.norm_inner_map_le g _ _) (hπ.norm_inner_map_le g _ _))).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right hy₁ (norm_nonneg _)))

/-- **Weak containment in an indexed family** (`π ≺ {ρ i}_{i : ι}`) in Fell's positive-definite
Gram-matrix sense uniformly on compact subsets of `G`. -/
def WeaklyContainedInFamily (π : ContRepresentation 𝕜 G E) {ι : Type*} {F : ι → Type*}
    [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace 𝕜 (F i)]
    (ρ : ∀ i, ContRepresentation 𝕜 G (F i)) : Prop :=
  ∀ (n : ℕ) (u : Fin n → E) (K : Set G), IsCompact K → ∀ ε : ℝ, 0 < ε →
    ∃ (m : ℕ) (idx : Fin m → ι) (v : ∀ k : Fin m, Fin n → F (idx k)),
      ∀ (a b : Fin n), ∀ g ∈ K,
        ‖⟪π g (u a), u b⟫_𝕜 - ∑ k : Fin m, ⟪ρ (idx k) g (v k a), v k b⟫_𝕜‖ < ε

lemma weaklyContainedInFamily_def (π : ContRepresentation 𝕜 G E) {ι : Type*} {F : ι → Type*}
    [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace 𝕜 (F i)]
    (ρ : ∀ i, ContRepresentation 𝕜 G (F i)) :
    π.WeaklyContainedInFamily ρ =
      ∀ (n : ℕ) (u : Fin n → E) (K : Set G), IsCompact K → ∀ ε : ℝ, 0 < ε →
        ∃ (m : ℕ) (idx : Fin m → ι) (v : ∀ k : Fin m, Fin n → F (idx k)),
          ∀ (a b : Fin n), ∀ g ∈ K,
            ‖⟪π g (u a), u b⟫_𝕜 - ∑ k : Fin m, ⟪ρ (idx k) g (v k a), v k b⟫_𝕜‖ < ε := by rfl

@[simp, grind =]
theorem weaklyContainedInFamily_iff (π : ContRepresentation 𝕜 G E) {ι : Type*} {F : ι → Type*}
    [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace 𝕜 (F i)]
    (ρ : ∀ i, ContRepresentation 𝕜 G (F i)) :
    π.WeaklyContainedInFamily ρ ↔
      ∀ (n : ℕ) (u : Fin n → E) (K : Set G), IsCompact K → ∀ ε : ℝ, 0 < ε →
        ∃ (m : ℕ) (idx : Fin m → ι) (v : ∀ k : Fin m, Fin n → F (idx k)),
          ∀ (a b : Fin n), ∀ g ∈ K,
            ‖⟪π g (u a), u b⟫_𝕜 - ∑ k : Fin m, ⟪ρ (idx k) g (v k a), v k b⟫_𝕜‖ < ε := Iff.rfl

/-- **Singleton weak containment** (`π ≺ σ`), defined via `PUnit.{1}`-indexed family containment. -/
def WeaklyContained (π : ContRepresentation 𝕜 G E₁) (σ : ContRepresentation 𝕜 G E₂) : Prop :=
  π.WeaklyContainedInFamily (fun _ : PUnit.{1} ↦ σ)

lemma weaklyContained_def (π : ContRepresentation 𝕜 G E₁) (σ : ContRepresentation 𝕜 G E₂) :
    π.WeaklyContained σ = π.WeaklyContainedInFamily (fun _ : PUnit.{1} ↦ σ) := by rfl

@[simp, grind =]
theorem weaklyContained_iff (π : ContRepresentation 𝕜 G E₁) (σ : ContRepresentation 𝕜 G E₂) :
    π.WeaklyContained σ ↔
      ∀ (n : ℕ) (u : Fin n → E₁) (K : Set G), IsCompact K → ∀ ε : ℝ, 0 < ε →
        ∃ (m : ℕ) (v : Fin m → Fin n → E₂), ∀ (a b : Fin n), ∀ g ∈ K,
          ‖⟪π g (u a), u b⟫_𝕜 - ∑ k : Fin m, ⟪σ g (v k a), v k b⟫_𝕜‖ < ε := by
  rw [weaklyContained_def, weaklyContainedInFamily_iff]
  exact ⟨fun h n u K hK ε hε ↦ let ⟨m, _, v, hv⟩ := h n u K hK ε hε; ⟨m, v, hv⟩,
    fun h n u K hK ε hε ↦ let ⟨m, v, hv⟩ := h n u K hK ε hε; ⟨m, fun _ ↦ PUnit.unit, v, hv⟩⟩

/-- Every member of an indexed family of representations is weakly contained in that family. -/
theorem weaklyContained_of_mem_family {ι : Type*} {F : ι → Type*}
    [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace 𝕜 (F i)]
    (ρ : ∀ i, ContRepresentation 𝕜 G (F i)) (i₀ : ι) : (ρ i₀).WeaklyContainedInFamily ρ :=
  fun _ u _ _ ε hε ↦ ⟨1, fun _ ↦ i₀, fun _ ↦ u, fun _ _ _ _ ↦ by simpa using hε⟩

/-- Weak containment of continuous representations is reflexive. -/
theorem WeaklyContained.refl (π : ContRepresentation 𝕜 G E) : π.WeaklyContained π :=
  weaklyContained_of_mem_family (fun _ : PUnit.{1} ↦ π) PUnit.unit

/-- Monotonicity of `WeaklyContainedInFamily` along index maps. -/
theorem WeaklyContainedInFamily.mono {π : ContRepresentation 𝕜 G E} {ι κ : Type*} {F : κ → Type*}
    [∀ j, NormedAddCommGroup (F j)] [∀ j, InnerProductSpace 𝕜 (F j)]
    {τ : ∀ j, ContRepresentation 𝕜 G (F j)} (f : ι → κ)
    (h : π.WeaklyContainedInFamily (fun i ↦ τ (f i))) : π.WeaklyContainedInFamily τ :=
  fun n u K hK ε hε ↦ let ⟨m, idx, v, hv⟩ := h n u K hK ε hε; ⟨m, fun k ↦ f (idx k), v, hv⟩

/-- Transitivity of `WeaklyContainedInFamily`. -/
theorem WeaklyContainedInFamily.trans {π : ContRepresentation 𝕜 G E}
    {ι : Type*} {F : ι → Type*} [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace 𝕜 (F i)]
    {ρ : ∀ i, ContRepresentation 𝕜 G (F i)}
    {κ : Type*} {H : κ → Type*} [∀ j, NormedAddCommGroup (H j)] [∀ j, InnerProductSpace 𝕜 (H j)]
    {τ : ∀ j, ContRepresentation 𝕜 G (H j)}
    (hπρ : π.WeaklyContainedInFamily ρ) (hρτ : ∀ i, (ρ i).WeaklyContainedInFamily τ) :
    π.WeaklyContainedInFamily τ := by
  intro n u K hK ε hε
  obtain ⟨m₁, idx₁, v, hv⟩ := hπρ n u K hK (ε / 2) (half_pos hε)
  have hpos : 0 < ε / (2 * ((m₁ : ℝ) + 1)) := by positivity
  choose m₂ idx₂ w hw using fun k : Fin m₁ ↦
    hρτ (idx₁ k) n (v k) K hK (ε / (2 * ((m₁ : ℝ) + 1))) hpos
  let e : (Σ k : Fin m₁, Fin (m₂ k)) ≃ Fin (Fintype.card (Σ k : Fin m₁, Fin (m₂ k))) :=
    Fintype.equivFin _
  refine ⟨Fintype.card (Σ k : Fin m₁, Fin (m₂ k)), fun r ↦ idx₂ (e.symm r).1 (e.symm r).2,
    fun r ↦ w (e.symm r).1 (e.symm r).2, fun a b g hg ↦ ?_⟩
  have hsum : (∑ r, ⟪τ (idx₂ (e.symm r).1 (e.symm r).2) g
      (w (e.symm r).1 (e.symm r).2 a), w (e.symm r).1 (e.symm r).2 b⟫_𝕜) =
      ∑ k : Fin m₁, ∑ l : Fin (m₂ k), ⟪τ (idx₂ k l) g (w k l a), w k l b⟫_𝕜 := by
    rw [Equiv.sum_comp e.symm
      (fun p : Σ k : Fin m₁, Fin (m₂ k) ↦ ⟪τ (idx₂ p.1 p.2) g (w p.1 p.2 a), w p.1 p.2 b⟫_𝕜),
      Fintype.sum_sigma]
  rw [hsum]
  have hdiff : ⟪π g (u a), u b⟫_𝕜 - ∑ k, ∑ l, ⟪τ (idx₂ k l) g (w k l a), w k l b⟫_𝕜 =
      (⟪π g (u a), u b⟫_𝕜 - ∑ k, ⟪ρ (idx₁ k) g (v k a), v k b⟫_𝕜) +
        ∑ k, (⟪ρ (idx₁ k) g (v k a), v k b⟫_𝕜 -
          ∑ l, ⟪τ (idx₂ k l) g (w k l a), w k l b⟫_𝕜) := by rw [Finset.sum_sub_distrib]; abel
  have h2 : 0 < (m₁ : ℝ) + 1 := by positivity
  have htail : ‖∑ k : Fin m₁, (⟪ρ (idx₁ k) g (v k a), v k b⟫_𝕜 -
      ∑ l : Fin (m₂ k), ⟪τ (idx₂ k l) g (w k l a), w k l b⟫_𝕜)‖ < ε / 2 := by
    have hle := (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ (hw k a b g hg).le)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
    have hlt := mul_lt_mul_of_pos_right (lt_add_one (m₁ : ℝ)) hpos
    have heq : ((m₁ : ℝ) + 1) * (ε / (2 * ((m₁ : ℝ) + 1))) = ε / 2 := by field_simp [h2.ne']
    linarith
  rw [hdiff]
  exact (norm_add_le _ _).trans_lt ((add_lt_add (hv a b g hg) htail).trans_eq (add_halves ε))

/-- Singleton weak containment is transitive. -/
theorem WeaklyContained.trans {π₁ : ContRepresentation 𝕜 G E₁} {π₂ : ContRepresentation 𝕜 G E₂}
    {π₃ : ContRepresentation 𝕜 G E₃}
    (h₁₂ : π₁.WeaklyContained π₂) (h₂₃ : π₂.WeaklyContained π₃) : π₁.WeaklyContained π₃ :=
  WeaklyContainedInFamily.trans h₁₂ fun _ ↦ h₂₃

/-- Every subrepresentation is weakly contained in the ambient representation. -/
theorem WeaklyContained.of_subrepresentation (π : ContRepresentation 𝕜 G E)
    (W : Submodule 𝕜 E) (hW : ∀ g, ∀ w ∈ W, π g w ∈ W) :
    (π.subrepresentation W hW).WeaklyContained π := by
  rw [weaklyContained_iff]
  exact fun _ u _ _ ε hε ↦ ⟨1, fun _ a ↦ (u a : E), fun _ _ _ _ ↦ by simpa using hε⟩

/-- Restriction functoriality of `WeaklyContainedInFamily` along `φ : H →ₜ* G`. -/
theorem WeaklyContainedInFamily.restrict {H : Type*} [Monoid H] [TopologicalSpace H]
    {π : ContRepresentation 𝕜 G E} {ι : Type*} {F : ι → Type*}
    [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace 𝕜 (F i)]
    {ρ : ∀ i, ContRepresentation 𝕜 G (F i)}
    (h : π.WeaklyContainedInFamily ρ) (φ : H →ₜ* G) :
    (π.restrict (φ : H →* G)).WeaklyContainedInFamily (fun i ↦ (ρ i).restrict (φ : H →* G)) :=
  fun n u K hK ε hε ↦ let ⟨m, idx, v, hv⟩ := h n u (φ '' K) (hK.image φ.continuous) ε hε
    ⟨m, idx, v, fun a b x hx ↦ hv a b (φ x) ⟨x, hx, rfl⟩⟩

/-- Restriction functoriality of `WeaklyContained` along any continuous monoid homomorphism. -/
theorem WeaklyContained.restrict {H : Type*} [Monoid H] [TopologicalSpace H]
    {π : ContRepresentation 𝕜 G E₁} {σ : ContRepresentation 𝕜 G E₂}
    (h : π.WeaklyContained σ) (φ : H →ₜ* G) :
    (π.restrict (φ : H →* G)).WeaklyContained (σ.restrict (φ : H →* G)) :=
  WeaklyContainedInFamily.restrict h φ

/-- Any isometric intertwiner `U : E₁ →ₗᵢ[𝕜] E₂` from `π` to `σ` implies `π.WeaklyContained σ`. -/
theorem WeaklyContained.of_isometry_intertwining {π : ContRepresentation 𝕜 G E₁}
    {σ : ContRepresentation 𝕜 G E₂} (U : E₁ →ₗᵢ[𝕜] E₂)
    (hU : ∀ (g : G) (v : E₁), U (π g v) = σ g (U v)) : π.WeaklyContained σ := by
  rw [weaklyContained_iff]
  refine fun n u _ _ ε hε ↦ ⟨1, fun _ a ↦ U (u a), fun a b g _ ↦ ?_⟩
  have hinner : ⟪π g (u a), u b⟫_𝕜 = ⟪σ g (U (u a)), U (u b)⟫_𝕜 := by
    rw [← U.inner_map_map (π g (u a)) (u b), hU]
  simpa [hinner] using hε

/-- Weak containment in `hilbertSum ρ hρ` is equivalent to weak containment in the family `ρ`. -/
theorem weaklyContained_hilbertSum_iff (π : ContRepresentation 𝕜 G E)
    {ι : Type*} {F : ι → Type*} [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace 𝕜 (F i)]
    (ρ : ∀ i, ContRepresentation 𝕜 G (F i)) (hρ : ∀ i, (ρ i).IsUnitary) :
    π.WeaklyContained (ContRepresentation.hilbertSum ρ hρ) ↔ π.WeaklyContainedInFamily ρ := by
  classical
  rw [weaklyContained_iff, weaklyContainedInFamily_iff]; constructor
  · intro h n u K hK ε hε
    obtain ⟨m, η, hη⟩ := h n u K hK (ε / 2) (half_pos hε)
    let ηf : Fin m → Fin n → ∀ i, F i := fun k a i ↦ η k a i
    let B : ℝ := (∑ p : Fin m × Fin n, ‖η p.1 p.2‖) + 1
    have hB : 0 < B := by positivity
    let δ : ℝ := min 1 (ε / (4 * ((m : ℝ) + 1) * (B + 1)))
    have hδ : 0 < δ := by positivity
    choose sp hsp using fun p : Fin m × Fin n ↦ Metric.tendsto_atTop.mp
      (lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (η p.1 p.2)) δ hδ
    let s : Finset ι := Finset.univ.sup sp
    let η' : Fin m → Fin n → lp F 2 := fun k a ↦ ∑ i ∈ s, lp.single 2 i (ηf k a i)
    have hη_approx : ∀ k a, ‖η k a - η' k a‖ < δ := fun k a ↦ by
      simpa [η', ηf, dist_comm, dist_eq_norm] using
        hsp (k, a) s (Finset.le_sup (f := sp) (Finset.mem_univ (k, a)))
    let e : (Fin m × ↥s) ≃ Fin (Fintype.card (Fin m × ↥s)) := Fintype.equivFin _
    refine ⟨Fintype.card (Fin m × ↥s), fun r ↦ (e.symm r).2.1,
      fun r a ↦ ηf (e.symm r).1 a (e.symm r).2.1, fun a b g hg ↦ ?_⟩
    have hsum_eq :
        (∑ r, ⟪ρ (e.symm r).2.1 g (ηf (e.symm r).1 a (e.symm r).2.1),
          ηf (e.symm r).1 b (e.symm r).2.1⟫_𝕜) =
          ∑ k : Fin m, ⟪ContRepresentation.hilbertSum ρ hρ g (η' k a), η' k b⟫_𝕜 := by
      rw [Equiv.sum_comp e.symm (fun p : Fin m × ↥s ↦
        ⟪ρ p.2.1 g (ηf p.1 a p.2.1), ηf p.1 b p.2.1⟫_𝕜), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_coe_sort s (fun i ↦ ⟪ρ i g (ηf k a i), ηf k b i⟫_𝕜)]
      dsimp only [η']; rw [map_sum, sum_inner]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [inner_sum, ContRepresentation.hilbertSum_apply_single]
      have horth : ∀ j ∈ s, ⟪lp.single 2 i (ρ i g (ηf k a i)), lp.single 2 j (ηf k b j)⟫_𝕜 =
          if i = j then ⟪ρ i g (ηf k a i), ηf k b i⟫_𝕜 else 0 := fun j _ ↦ by
        rw [lp.inner_single_left, lp.single_apply]
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
      rw [Finset.sum_congr rfl fun j hj ↦ horth j hj, Finset.sum_ite_eq s i]; simp [hi]
    rw [hsum_eq]
    have hu := isUnitary_hilbertSum ρ hρ
    have hrem : ∀ k : Fin m, ‖⟪ContRepresentation.hilbertSum ρ hρ g (η k a), η k b⟫_𝕜 -
        ⟪ContRepresentation.hilbertSum ρ hρ g (η' k a), η' k b⟫_𝕜‖ <
        ε / (2 * ((m : ℝ) + 1)) := fun k ↦ by
      have hηa : ‖η k a‖ ≤ B := by
        have hs1 := Finset.single_le_sum (f := fun p : Fin m × Fin n ↦ ‖η p.1 p.2‖)
          (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ (k, a))
        linarith
      have hηb : ‖η k b‖ ≤ B := by
        have hs1 := Finset.single_le_sum (f := fun p : Fin m × Fin n ↦ ‖η p.1 p.2‖)
          (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ (k, b))
        linarith
      have hd1 : ‖η k a - η' k a‖ < 1 := lt_of_lt_of_le (hη_approx k a) (min_le_left _ _)
      have h1 := (norm_inner_map_sub_le hu g (η k a) (η k b) (η' k a) (η' k b)).trans
        (add_le_add (mul_le_mul_of_nonneg_left hηb (norm_nonneg _))
          (mul_le_mul_of_nonneg_right (by linarith : ‖η k a‖ + ‖η k a - η' k a‖ ≤ B + 1)
            (norm_nonneg _)))
      have hm_pos : 0 < (m : ℝ) + 1 := by positivity
      have hB1_pos : 0 < B + 1 := by positivity
      have h2 := add_lt_add (mul_lt_mul_of_pos_right (hη_approx k a) hB)
        (mul_lt_mul_of_pos_left (hη_approx k b) hB1_pos)
      have h3 : (ε / (4 * ((m : ℝ) + 1) * (B + 1))) * (2 * (B + 1)) = ε / (2 * ((m : ℝ) + 1)) := by
        field_simp [hm_pos.ne', hB1_pos.ne']; ring
      have h4 : δ * (2 * B + 1) < (ε / (4 * ((m : ℝ) + 1) * (B + 1))) * (2 * (B + 1)) :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))
          (mul_lt_mul_of_pos_left (by linarith) (by positivity))
      linarith
    have hdiff : ⟪π g (u a), u b⟫_𝕜 -
        ∑ k : Fin m, ⟪ContRepresentation.hilbertSum ρ hρ g (η' k a), η' k b⟫_𝕜 =
        (⟪π g (u a), u b⟫_𝕜 -
          ∑ k : Fin m, ⟪ContRepresentation.hilbertSum ρ hρ g (η k a), η k b⟫_𝕜) +
        ∑ k : Fin m, (⟪ContRepresentation.hilbertSum ρ hρ g (η k a), η k b⟫_𝕜 -
          ⟪ContRepresentation.hilbertSum ρ hρ g (η' k a), η' k b⟫_𝕜) := by
      rw [Finset.sum_sub_distrib]; abel
    have h2 : 0 < (m : ℝ) + 1 := by positivity
    have htail : ‖∑ k : Fin m, (⟪ContRepresentation.hilbertSum ρ hρ g (η k a), η k b⟫_𝕜 -
        ⟪ContRepresentation.hilbertSum ρ hρ g (η' k a), η' k b⟫_𝕜)‖ < ε / 2 := by
      have hle := (norm_sum_le _ _).trans
        (Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ (hrem k).le)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
      have hlt := mul_lt_mul_of_pos_right (lt_add_one (m : ℝ)) (by positivity :
        0 < ε / (2 * ((m : ℝ) + 1)))
      have heq : ((m : ℝ) + 1) * (ε / (2 * ((m : ℝ) + 1))) = ε / 2 := by field_simp [h2.ne']
      linarith
    rw [hdiff]
    exact (norm_add_le _ _).trans_lt ((add_lt_add (hη a b g hg) htail).trans_eq (add_halves ε))
  · intro h n u K hK ε hε
    obtain ⟨m, idx, v, hv⟩ := h n u K hK ε hε
    refine ⟨m, fun k a ↦ lp.single 2 (idx k) (v k a), fun a b g hg ↦ ?_⟩
    have hsingle : ∀ k : Fin m,
        ⟪ContRepresentation.hilbertSum ρ hρ g (lp.single 2 (idx k) (v k a)),
          lp.single 2 (idx k) (v k b)⟫_𝕜 = ⟪ρ (idx k) g (v k a), v k b⟫_𝕜 := fun k ↦ by
      rw [ContRepresentation.hilbertSum_apply_single, lp.inner_single_left, lp.single_apply_self]
    simp_rw [hsingle]; exact hv a b g hg

/-- A Hilbert direct sum of strongly continuous unitary representations is strongly continuous. -/
theorem IsStronglyContinuous.hilbertSum {ι : Type*} {F : ι → Type*}
    [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace 𝕜 (F i)]
    {ρ : ∀ i, ContRepresentation 𝕜 G (F i)} (hρ : ∀ i, (ρ i).IsUnitary)
    (hcρ : ∀ i, (ρ i).IsStronglyContinuous) :
    (ContRepresentation.hilbertSum ρ hρ).IsStronglyContinuous := by
  classical
  rw [isStronglyContinuous_iff]; intro x
  let xf : ∀ i, F i := fun i ↦ x i
  refine continuous_iff_continuousAt.mpr fun g₀ ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨s, hs⟩ := Metric.tendsto_atTop.mp
    (lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) x) (ε / 3) (by positivity)
  let xs : lp F 2 := ∑ i ∈ s, lp.single 2 i (xf i)
  have hnorm_diff : ‖x - xs‖ < ε / 3 := by simpa [xs, xf, dist_comm, dist_eq_norm] using hs s le_rfl
  have hcont_xs : Continuous fun g : G ↦ ContRepresentation.hilbertSum ρ hρ g xs := by
    have heq : (fun g : G ↦ ContRepresentation.hilbertSum ρ hρ g xs) =
        fun g : G ↦ ∑ i ∈ s, lp.single 2 i (ρ i g (xf i)) := by
      ext g i; simp [xs, xf, map_sum, ContRepresentation.hilbertSum_apply_single]
    rw [heq]
    refine Finset.induction_on s (by simpa using continuous_const) fun i t hit ih ↦ ?_
    simp_rw [Finset.sum_insert hit]
    exact ((lp.isometry_single i).continuous.comp
      ((isStronglyContinuous_iff (ρ i)).mp (hcρ i) (xf i))).add ih
  filter_upwards [Metric.tendsto_nhds.mp hcont_xs.continuousAt (ε / 3) (by positivity)] with g hgs
  rw [dist_eq_norm] at hgs ⊢
  have hu := isUnitary_hilbertSum ρ hρ
  have heq : ContRepresentation.hilbertSum ρ hρ g x - ContRepresentation.hilbertSum ρ hρ g₀ x =
      ContRepresentation.hilbertSum ρ hρ g (x - xs) +
        (ContRepresentation.hilbertSum ρ hρ g xs - ContRepresentation.hilbertSum ρ hρ g₀ xs) +
        ContRepresentation.hilbertSum ρ hρ g₀ (xs - x) := by simp [map_sub]
  have htr : ‖ContRepresentation.hilbertSum ρ hρ g x - ContRepresentation.hilbertSum ρ hρ g₀ x‖ ≤
      ‖x - xs‖ + ‖ContRepresentation.hilbertSum ρ hρ g xs -
        ContRepresentation.hilbertSum ρ hρ g₀ xs‖ + ‖x - xs‖ := by
    rw [heq]
    exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans_eq
      (by rw [hu.norm_map, hu.norm_map, norm_sub_rev xs x])
  linarith

private lemma exists_fin_sum_tmul_approx {F₁ F₂ : Type*}
    [NormedAddCommGroup F₁] [InnerProductSpace 𝕜 F₁]
    [NormedAddCommGroup F₂] [InnerProductSpace 𝕜 F₂]
    {n : ℕ} (z : Fin n → HilbertTensor 𝕜 F₁ F₂) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (R : ℕ) (c : Fin n → Fin R → 𝕜) (u : Fin R → F₁) (w : Fin R → F₂),
      (∀ a r, ‖c a r‖ ≤ 1) ∧
        ∀ a : Fin n, ‖z a - ∑ r : Fin R, c a r • HilbertTensor.tmul 𝕜 (u r) (w r)‖ < δ := by
  classical
  have hsingle : ∀ a : Fin n, ∃ (k : ℕ) (x : Fin k → F₁) (y : Fin k → F₂),
      ‖z a - ∑ j : Fin k, HilbertTensor.tmul 𝕜 (x j) (y j)‖ < δ := fun a ↦ by
    obtain ⟨w₀, hw₀_ball, hw₀_mem⟩ := (HilbertTensor.dense_span_tmul (𝕜 := 𝕜) (E := F₁)
      (F := F₂)).inter_open_nonempty (Metric.ball (z a) δ) Metric.isOpen_ball
      ⟨z a, Metric.mem_ball_self hδ⟩
    have hrep : ∃ (k : ℕ) (x : Fin k → F₁) (y : Fin k → F₂),
        w₀ = ∑ j : Fin k, HilbertTensor.tmul 𝕜 (x j) (y j) := by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hw₀_mem
      · rintro _ ⟨x₀, y₀, rfl⟩; exact ⟨1, fun _ ↦ x₀, fun _ ↦ y₀, by simp⟩
      · exact ⟨0, Fin.elim0, Fin.elim0, by simp⟩
      · rintro _ _ _ _ ⟨k₁, x₁, y₁, rfl⟩ ⟨k₂, x₂, y₂, rfl⟩
        exact ⟨k₁ + k₂, Fin.append x₁ x₂, Fin.append y₁ y₂,
          by rw [Fin.sum_univ_add]; simp [Fin.append_left, Fin.append_right]⟩
      · rintro c₀ _ _ ⟨k₁, x₁, y₁, rfl⟩
        exact ⟨k₁, fun j ↦ c₀ • x₁ j, y₁, by rw [Finset.smul_sum]; simp [HilbertTensor.smul_tmul']⟩
    obtain ⟨k, x, y, rfl⟩ := hrep
    rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hw₀_ball
    exact ⟨k, x, y, hw₀_ball⟩
  choose k x y hxy using hsingle
  let e : (Σ a : Fin n, Fin (k a)) ≃ Fin (Fintype.card (Σ a : Fin n, Fin (k a))) :=
    Fintype.equivFin _
  refine ⟨Fintype.card (Σ a : Fin n, Fin (k a)), fun a r ↦ if (e.symm r).1 = a then 1 else 0,
    fun r ↦ x (e.symm r).1 (e.symm r).2, fun r ↦ y (e.symm r).1 (e.symm r).2,
    fun a r ↦ by dsimp only; split_ifs <;> simp, fun a ↦ ?_⟩
  have hsum : (∑ r, (if (e.symm r).1 = a then (1 : 𝕜) else 0) •
      HilbertTensor.tmul 𝕜 (x (e.symm r).1 (e.symm r).2) (y (e.symm r).1 (e.symm r).2)) =
      ∑ j : Fin (k a), HilbertTensor.tmul 𝕜 (x a j) (y a j) := by
    rw [Equiv.sum_comp e.symm (fun p : Σ a' : Fin n, Fin (k a') ↦
      (if p.1 = a then (1 : 𝕜) else 0) • HilbertTensor.tmul 𝕜 (x p.1 p.2) (y p.1 p.2)),
      Fintype.sum_sigma]; simp
  rw [hsum]; exact hxy a

/-- Tensoring a unitary representation `π` on the right with any trivial representation yields a
representation weakly contained in `π`. -/
theorem hilbertTensor_trivial_weaklyContained {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    {π : ContRepresentation 𝕜 G E} (hπ : π.IsUnitary) :
    (π.hilbertTensor (ContRepresentation.trivial 𝕜 G F)).WeaklyContained π := by
  classical
  rw [weaklyContained_iff]; intro n z K _ ε hε
  have hu : (π.hilbertTensor (ContRepresentation.trivial 𝕜 G F)).IsUnitary :=
    hπ.hilbertTensor isUnitary_trivial
  let B : ℝ := (∑ a : Fin n, ‖z a‖) + 1
  have hB : 0 < B := by positivity
  let δ : ℝ := min 1 (ε / (2 * B + 2))
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨R, c, u, w, _, happrox⟩ := exists_fin_sum_tmul_approx z hδ_pos
  let W : Submodule 𝕜 F := Submodule.span 𝕜 (Set.range w)
  have : FiniteDimensional 𝕜 W := FiniteDimensional.span_of_finite 𝕜 (Set.finite_range w)
  let b : OrthonormalBasis (Fin (Module.finrank 𝕜 W)) 𝕜 W := stdOrthonormalBasis 𝕜 W
  let v : Fin (Module.finrank 𝕜 W) → Fin n → E :=
    fun l a ↦ ∑ r : Fin R, (c a r * ⟪(b l : F), w r⟫_𝕜) • u r
  refine ⟨Module.finrank 𝕜 W, v, fun a₁ a₂ g _ ↦ ?_⟩
  let z' : Fin n → HilbertTensor 𝕜 E F :=
    fun a ↦ ∑ r : Fin R, c a r • HilbertTensor.tmul 𝕜 (u r) (w r)
  have hz'_eq : ∀ a : Fin n, z' a = ∑ l, HilbertTensor.tmul 𝕜 (v l a) (b l : F) := fun a ↦ by
    have hw_exp : ∀ r : Fin R, w r = ∑ l, ⟪(b l : F), w r⟫_𝕜 • (b l : F) := fun r ↦ by
      simpa [Submodule.coe_inner] using
        (congrArg (Subtype.val : W → F) (b.sum_repr' ⟨w r, Submodule.subset_span ⟨r, rfl⟩⟩)).symm
    calc
      z' a = ∑ r : Fin R,
          c a r • HilbertTensor.tmul 𝕜 (u r) (∑ l, ⟪(b l : F), w r⟫_𝕜 • (b l : F)) :=
        Finset.sum_congr rfl fun r _ ↦ by rw [← hw_exp r]
      _ = ∑ r : Fin R,
          ∑ l, HilbertTensor.tmul 𝕜 ((c a r * ⟪(b l : F), w r⟫_𝕜) • u r) (b l : F) := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have htmul_sum : ∀ s : Finset (Fin (Module.finrank 𝕜 W)),
            HilbertTensor.tmul 𝕜 (u r) (∑ l ∈ s, ⟪(b l : F), w r⟫_𝕜 • (b l : F)) =
              ∑ l ∈ s, HilbertTensor.tmul 𝕜 (u r) (⟪(b l : F), w r⟫_𝕜 • (b l : F)) := fun s ↦
          Finset.induction_on s (by simp) fun l s hls ih ↦ by
            rw [Finset.sum_insert hls, HilbertTensor.tmul_add, ih, Finset.sum_insert hls]
        rw [htmul_sum, Finset.smul_sum]
        exact Finset.sum_congr rfl fun l _ ↦ by
          rw [HilbertTensor.tmul_smul, smul_smul, HilbertTensor.smul_tmul']
      _ = ∑ l, HilbertTensor.tmul 𝕜 (v l a) (b l : F) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        have hsum_left : ∀ s : Finset (Fin R),
            HilbertTensor.tmul 𝕜 (∑ r ∈ s, (c a r * ⟪(b l : F), w r⟫_𝕜) • u r) (b l : F) =
              ∑ r ∈ s, HilbertTensor.tmul 𝕜 ((c a r * ⟪(b l : F), w r⟫_𝕜) • u r) (b l : F) :=
          fun s ↦ Finset.induction_on s (by simp) fun r s hrs ih ↦ by
            rw [Finset.sum_insert hrs, HilbertTensor.add_tmul, ih, Finset.sum_insert hrs]
        exact (hsum_left Finset.univ).symm
  have hgram_eq : ⟪(π.hilbertTensor (ContRepresentation.trivial 𝕜 G F)) g (z' a₁), z' a₂⟫_𝕜 =
      ∑ l, ⟪π g (v l a₁), v l a₂⟫_𝕜 := by
    have hb_orth : ∀ l₁ l₂, ⟪(b l₁ : F), (b l₂ : F)⟫_𝕜 = if l₁ = l₂ then 1 else 0 := fun l₁ l₂ ↦ by
      rw [← Submodule.coe_inner, orthonormal_iff_ite.mp b.orthonormal]
    rw [hz'_eq a₁, hz'_eq a₂, map_sum, sum_inner]
    refine Finset.sum_congr rfl fun l₁ _ ↦ ?_
    rw [inner_sum]; simp [hb_orth, mul_ite, mul_one, mul_zero]
  rw [← hgram_eq]
  have hap₁ : ‖z a₁ - z' a₁‖ < δ := happrox a₁
  have hap₂ : ‖z a₂ - z' a₂‖ < δ := happrox a₂
  have hza₁ : ‖z a₁‖ ≤ B := by
    have hs := Finset.single_le_sum (f := fun a : Fin n ↦ ‖z a‖)
      (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ a₁)
    linarith
  have hza₂ : ‖z a₂‖ ≤ B := by
    have hs := Finset.single_le_sum (f := fun a : Fin n ↦ ‖z a‖)
      (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ a₂)
    linarith
  have hd : ‖z a₁ - z' a₁‖ < 1 := lt_of_lt_of_le hap₁ (min_le_left _ _)
  have h1 := (norm_inner_map_sub_le hu g (z a₁) (z a₂) (z' a₁) (z' a₂)).trans
    (add_le_add (mul_le_mul_of_nonneg_left hza₂ (norm_nonneg _))
      (mul_le_mul_of_nonneg_right (by linarith : ‖z a₁‖ + ‖z a₁ - z' a₁‖ ≤ B + 1)
        (norm_nonneg _)))
  have hpos_d : 0 < 2 * B + 2 := by positivity
  have h2 := add_lt_add (mul_lt_mul_of_pos_right hap₁ hB)
    (mul_lt_mul_of_pos_left hap₂ (by positivity : 0 < B + 1))
  have h3 : δ * B + (B + 1) * δ ≤ ε := by
    calc δ * B + (B + 1) * δ = δ * (2 * B + 1) := by ring
      _ ≤ (ε / (2 * B + 2)) * (2 * B + 2) :=
        mul_le_mul (min_le_right _ _) (by linarith) (by positivity) (by positivity)
      _ = ε := div_mul_cancel₀ ε hpos_d.ne'
  linarith

/-- **Tensor Product Monotonicity of Weak Containment**: if `π₁` is weakly contained in `(ρ i)` and
`π₂` is weakly contained in `(σ j)` (for unitary representations), then `π₁.hilbertTensor π₂` is
weakly contained in `((ρ i).hilbertTensor (σ j))_{(i, j) : ι × κ}`. -/
theorem WeaklyContainedInFamily.hilbertTensor
    {π₁ : ContRepresentation 𝕜 G E₁} {π₂ : ContRepresentation 𝕜 G E₂}
    {ι : Type*} {F₁ : ι → Type*} [∀ i, NormedAddCommGroup (F₁ i)] [∀ i, InnerProductSpace 𝕜 (F₁ i)]
    {ρ : ∀ i, ContRepresentation 𝕜 G (F₁ i)}
    {κ : Type*} {F₂ : κ → Type*} [∀ j, NormedAddCommGroup (F₂ j)] [∀ j, InnerProductSpace 𝕜 (F₂ j)]
    {σ : ∀ j, ContRepresentation 𝕜 G (F₂ j)}
    (hπ₁ : π₁.IsUnitary) (hπ₂ : π₂.IsUnitary)
    (hwc₁ : π₁.WeaklyContainedInFamily ρ) (hwc₂ : π₂.WeaklyContainedInFamily σ) :
    (π₁.hilbertTensor π₂).WeaklyContainedInFamily
      (fun p : ι × κ ↦ (ρ p.1).hilbertTensor (σ p.2)) := by
  classical
  rw [weaklyContainedInFamily_iff]; intro n z K hK ε hε
  have hu : (π₁.hilbertTensor π₂).IsUnitary := hπ₁.hilbertTensor hπ₂
  let B : ℝ := (∑ a : Fin n, ‖z a‖) + 1
  have hB : 0 < B := by positivity
  let η : ℝ := min 1 (ε / (3 * (2 * B + 2)))
  have hη_pos : 0 < η := by positivity
  obtain ⟨R, c, u, w, hc_le, happrox⟩ := exists_fin_sum_tmul_approx z hη_pos
  let z' : Fin n → HilbertTensor 𝕜 E₁ E₂ :=
    fun a ↦ ∑ r : Fin R, c a r • HilbertTensor.tmul 𝕜 (u r) (w r)
  have hz_diff : ∀ (a b : Fin n) (g : G),
      ‖⟪(π₁.hilbertTensor π₂) g (z a), z b⟫_𝕜 -
        ⟪(π₁.hilbertTensor π₂) g (z' a), z' b⟫_𝕜‖ < ε / 3 := fun a b g ↦ by
    have hap_a : ‖z a - z' a‖ < η := happrox a
    have hap_b : ‖z b - z' b‖ < η := happrox b
    have hza : ‖z a‖ ≤ B := by
      have hs := Finset.single_le_sum (f := fun a' : Fin n ↦ ‖z a'‖)
        (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ a)
      linarith
    have hzb : ‖z b‖ ≤ B := by
      have hs := Finset.single_le_sum (f := fun a' : Fin n ↦ ‖z a'‖)
        (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ b)
      linarith
    have hd : ‖z a - z' a‖ < 1 := lt_of_lt_of_le hap_a (min_le_left _ _)
    have hpos_d : 0 < 2 * B + 2 := by positivity
    have h1 := (norm_inner_map_sub_le hu g (z a) (z b) (z' a) (z' b)).trans
      (add_le_add (mul_le_mul_of_nonneg_left hzb (norm_nonneg _))
        (mul_le_mul_of_nonneg_right (by linarith : ‖z a‖ + ‖z a - z' a‖ ≤ B + 1)
          (norm_nonneg _)))
    have h2 := add_lt_add (mul_lt_mul_of_pos_right hap_a hB)
      (mul_lt_mul_of_pos_left hap_b (by positivity : 0 < B + 1))
    have h3 : η * B + (B + 1) * η ≤ ε / 3 := by
      calc η * B + (B + 1) * η = η * (2 * B + 1) := by ring
        _ ≤ (ε / (3 * (2 * B + 2))) * (2 * B + 2) :=
          mul_le_mul (min_le_right _ _) (by linarith) (by positivity) (by positivity)
        _ = ε / 3 := by field_simp [hpos_d.ne']
    linarith
  let M₁ : ℝ := (∑ r : Fin R, ‖u r‖) ^ 2 + 1
  let M₂ : ℝ := (∑ r : Fin R, ‖w r‖) ^ 2 + 1
  let N : ℝ := (R : ℝ) ^ 2 + 1
  have hN : 0 < N := by positivity
  let δ₁ : ℝ := min 1 (ε / (3 * N * (M₂ + 1)))
  let δ₂ : ℝ := ε / (3 * N * (M₁ + 1))
  obtain ⟨m₁, idx₁, u', hu'⟩ := hwc₁ R u K hK δ₁ (by positivity)
  obtain ⟨m₂, idx₂, w', hw'⟩ := hwc₂ R w K hK δ₂ (by positivity)
  let e : (Fin m₁ × Fin m₂) ≃ Fin (Fintype.card (Fin m₁ × Fin m₂)) := Fintype.equivFin _
  refine ⟨Fintype.card (Fin m₁ × Fin m₂), fun q ↦ (idx₁ (e.symm q).1, idx₂ (e.symm q).2),
    fun q a ↦ ∑ r : Fin R, c a r • HilbertTensor.tmul 𝕜 (u' (e.symm q).1 r) (w' (e.symm q).2 r),
    fun a b g hg ↦ ?_⟩
  let S_approx : 𝕜 := ∑ r₁ : Fin R, ∑ r₂ : Fin R, (starRingEnd 𝕜 (c a r₁) * c b r₂) *
    ((∑ k₁ : Fin m₁, ⟪ρ (idx₁ k₁) g (u' k₁ r₁), u' k₁ r₂⟫_𝕜) *
      (∑ k₂ : Fin m₂, ⟪σ (idx₂ k₂) g (w' k₂ r₁), w' k₂ r₂⟫_𝕜))
  have hz'_expand : ⟪(π₁.hilbertTensor π₂) g (z' a), z' b⟫_𝕜 =
      ∑ r₁ : Fin R, ∑ r₂ : Fin R, (starRingEnd 𝕜 (c a r₁) * c b r₂) *
        (⟪π₁ g (u r₁), u r₂⟫_𝕜 * ⟪π₂ g (w r₁), w r₂⟫_𝕜) := by
    dsimp only [z']; rw [map_sum, sum_inner]
    refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
    rw [inner_sum]; refine Finset.sum_congr rfl fun r₂ _ ↦ ?_
    rw [map_smul, inner_smul_left, inner_smul_right, inner_hilbertTensor_tmul, mul_assoc]
  have hfam_expand :
      (∑ q, ⟪((ρ (idx₁ (e.symm q).1)).hilbertTensor (σ (idx₂ (e.symm q).2))) g
        (∑ r : Fin R, c a r • HilbertTensor.tmul 𝕜 (u' (e.symm q).1 r) (w' (e.symm q).2 r)),
        ∑ r : Fin R, c b r • HilbertTensor.tmul 𝕜 (u' (e.symm q).1 r) (w' (e.symm q).2 r)⟫_𝕜) =
      S_approx := by
    rw [Equiv.sum_comp e.symm (fun p : Fin m₁ × Fin m₂ ↦
      ⟪((ρ (idx₁ p.1)).hilbertTensor (σ (idx₂ p.2))) g
        (∑ r : Fin R, c a r • HilbertTensor.tmul 𝕜 (u' p.1 r) (w' p.2 r)),
        ∑ r : Fin R, c b r • HilbertTensor.tmul 𝕜 (u' p.1 r) (w' p.2 r)⟫_𝕜),
      Fintype.sum_prod_type]
    have hexp_each : ∀ (k₁ : Fin m₁) (k₂ : Fin m₂),
        ⟪((ρ (idx₁ k₁)).hilbertTensor (σ (idx₂ k₂))) g
          (∑ r : Fin R, c a r • HilbertTensor.tmul 𝕜 (u' k₁ r) (w' k₂ r)),
          ∑ r : Fin R, c b r • HilbertTensor.tmul 𝕜 (u' k₁ r) (w' k₂ r)⟫_𝕜 =
        ∑ r₁ : Fin R, ∑ r₂ : Fin R, (starRingEnd 𝕜 (c a r₁) * c b r₂) *
          (⟪ρ (idx₁ k₁) g (u' k₁ r₁), u' k₁ r₂⟫_𝕜 * ⟪σ (idx₂ k₂) g (w' k₂ r₁), w' k₂ r₂⟫_𝕜) :=
      fun k₁ k₂ ↦ by
        rw [map_sum, sum_inner]; refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
        rw [inner_sum]; refine Finset.sum_congr rfl fun r₂ _ ↦ ?_
        rw [map_smul, inner_smul_left, inner_smul_right, inner_hilbertTensor_tmul, mul_assoc]
    simp_rw [hexp_each, Finset.sum_comm (s := (Finset.univ : Finset (Fin m₂))),
      Finset.sum_comm (s := (Finset.univ : Finset (Fin m₁)))]
    dsimp only [S_approx]
    refine Finset.sum_congr rfl fun r₁ _ ↦ Finset.sum_congr rfl fun r₂ _ ↦ ?_
    have hpull : ∀ k₁ : Fin m₁,
        (∑ k₂ : Fin m₂, (starRingEnd 𝕜 (c a r₁) * c b r₂) *
          (⟪ρ (idx₁ k₁) g (u' k₁ r₁), u' k₁ r₂⟫_𝕜 * ⟪σ (idx₂ k₂) g (w' k₂ r₁), w' k₂ r₂⟫_𝕜)) =
        (starRingEnd 𝕜 (c a r₁) * c b r₂) * (⟪ρ (idx₁ k₁) g (u' k₁ r₁), u' k₁ r₂⟫_𝕜 *
          ∑ k₂ : Fin m₂, ⟪σ (idx₂ k₂) g (w' k₂ r₁), w' k₂ r₂⟫_𝕜) := fun k₁ ↦ by
      rw [← Finset.mul_sum, ← Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_congr rfl fun k₁ _ ↦ hpull k₁, ← Finset.mul_sum,
      ← Finset.sum_mul]
  rw [hfam_expand]
  have hprod_err : ∀ r₁ r₂ : Fin R,
      ‖(starRingEnd 𝕜 (c a r₁) * c b r₂) *
          (⟪π₁ g (u r₁), u r₂⟫_𝕜 * ⟪π₂ g (w r₁), w r₂⟫_𝕜 -
            (∑ k₁ : Fin m₁, ⟪ρ (idx₁ k₁) g (u' k₁ r₁), u' k₁ r₂⟫_𝕜) *
              (∑ k₂ : Fin m₂, ⟪σ (idx₂ k₂) g (w' k₂ r₁), w' k₂ r₂⟫_𝕜))‖ ≤
        (2 * ε) / (3 * N) := fun r₁ r₂ ↦ by
    have hc_prod : ‖starRingEnd 𝕜 (c a r₁) * c b r₂‖ ≤ 1 := by
      rw [norm_mul, RCLike.norm_conj]
      simpa using mul_le_mul (hc_le a r₁) (hc_le b r₂) (norm_nonneg _) zero_le_one
    have hu_le : ‖⟪π₁ g (u r₁), u r₂⟫_𝕜‖ ≤ M₁ := by
      have h1 := Finset.single_le_sum (f := fun r : Fin R ↦ ‖u r‖)
        (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ r₁)
      have h2 := Finset.single_le_sum (f := fun r : Fin R ↦ ‖u r‖)
        (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ r₂)
      have hm := mul_le_mul h1 h2 (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
      exact (hπ₁.norm_inner_map_le g _ _).trans (by nlinarith)
    have hw_le : ‖⟪π₂ g (w r₁), w r₂⟫_𝕜‖ ≤ M₂ := by
      have h1 := Finset.single_le_sum (f := fun r : Fin R ↦ ‖w r‖)
        (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ r₁)
      have h2 := Finset.single_le_sum (f := fun r : Fin R ↦ ‖w r‖)
        (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ r₂)
      have hm := mul_le_mul h1 h2 (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
      exact (hπ₂.norm_inner_map_le g _ _).trans (by nlinarith)
    let A₁ := ∑ k₁ : Fin m₁, ⟪ρ (idx₁ k₁) g (u' k₁ r₁), u' k₁ r₂⟫_𝕜
    let B₂ := ∑ k₂ : Fin m₂, ⟪σ (idx₂ k₂) g (w' k₂ r₁), w' k₂ r₂⟫_𝕜
    have hA₁_le : ‖A₁‖ ≤ M₁ + 1 := by
      have hd : ‖⟪π₁ g (u r₁), u r₂⟫_𝕜 - A₁‖ < 1 :=
        lt_of_lt_of_le (hu' r₁ r₂ g hg) (min_le_left _ _)
      have htr := norm_add_le ⟪π₁ g (u r₁), u r₂⟫_𝕜 (A₁ - ⟪π₁ g (u r₁), u r₂⟫_𝕜)
      rw [add_sub_cancel, norm_sub_rev] at htr; linarith
    have hsplit : ⟪π₁ g (u r₁), u r₂⟫_𝕜 * ⟪π₂ g (w r₁), w r₂⟫_𝕜 - A₁ * B₂ =
        (⟪π₁ g (u r₁), u r₂⟫_𝕜 - A₁) * ⟪π₂ g (w r₁), w r₂⟫_𝕜 +
          A₁ * (⟪π₂ g (w r₁), w r₂⟫_𝕜 - B₂) := by ring
    have hpm2 : 0 < M₂ + 1 := by positivity
    have hpm1 : 0 < M₁ + 1 := by positivity
    have h1 : ‖(⟪π₁ g (u r₁), u r₂⟫_𝕜 - A₁) * ⟪π₂ g (w r₁), w r₂⟫_𝕜‖ ≤ ε / (3 * N) := by
      rw [norm_mul]
      exact (mul_le_mul ((hu' r₁ r₂ g hg).le.trans (min_le_right _ _))
        (by linarith : ‖⟪π₂ g (w r₁), w r₂⟫_𝕜‖ ≤ M₂ + 1)
        (norm_nonneg _) (by positivity)).trans_eq (by field_simp [hN.ne', hpm2.ne'])
    have h2 : ‖A₁ * (⟪π₂ g (w r₁), w r₂⟫_𝕜 - B₂)‖ ≤ ε / (3 * N) := by
      rw [norm_mul]
      exact (mul_le_mul hA₁_le (hw' r₁ r₂ g hg).le (norm_nonneg _)
        (by positivity)).trans_eq (by dsimp [δ₂]; field_simp [hN.ne', hpm1.ne'])
    rw [norm_mul]
    have htr : ‖⟪π₁ g (u r₁), u r₂⟫_𝕜 * ⟪π₂ g (w r₁), w r₂⟫_𝕜 - A₁ * B₂‖ ≤
        ε / (3 * N) + ε / (3 * N) := by
      rw [hsplit]; exact (norm_add_le _ _).trans (add_le_add h1 h2)
    exact (mul_le_mul hc_prod htr (norm_nonneg _) zero_le_one).trans_eq (by ring)
  have hmid_diff : ‖⟪(π₁.hilbertTensor π₂) g (z' a), z' b⟫_𝕜 - S_approx‖ < 2 * ε / 3 := by
    dsimp only [S_approx]
    rw [hz'_expand, ← Finset.sum_sub_distrib]
    simp_rw [← Finset.sum_sub_distrib, ← mul_sub]
    have hle : ‖∑ r₁ : Fin R, ∑ r₂ : Fin R, (starRingEnd 𝕜 (c a r₁) * c b r₂) *
        (⟪π₁ g (u r₁), u r₂⟫_𝕜 * ⟪π₂ g (w r₁), w r₂⟫_𝕜 -
          (∑ k₁ : Fin m₁, ⟪ρ (idx₁ k₁) g (u' k₁ r₁), u' k₁ r₂⟫_𝕜) *
            (∑ k₂ : Fin m₂, ⟪σ (idx₂ k₂) g (w' k₂ r₁), w' k₂ r₂⟫_𝕜))‖ ≤
        ∑ _r₁ : Fin R, ∑ _r₂ : Fin R, (2 * ε) / (3 * N) :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun r₁ _ ↦
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun r₂ _ ↦ hprod_err r₁ r₂))
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← mul_assoc] at hle
    have hlt : (R : ℝ) * (R : ℝ) * ((2 * ε) / (3 * N)) < N * ((2 * ε) / (3 * N)) :=
      mul_lt_mul_of_pos_right (by dsimp [N]; linarith) (by positivity)
    have heq : N * ((2 * ε) / (3 * N)) = 2 * ε / 3 := by field_simp [hN.ne']
    linarith
  rw [← sub_add_sub_cancel ⟪(π₁.hilbertTensor π₂) g (z a), z b⟫_𝕜
    ⟪(π₁.hilbertTensor π₂) g (z' a), z' b⟫_𝕜 S_approx]
  exact (norm_add_le _ _).trans_lt ((add_lt_add (hz_diff a b g) hmid_diff).trans_eq (by ring))

/-- Singleton weak containment is preserved under completed internal Hilbert tensor products of
unitary representations. -/
theorem WeaklyContained.hilbertTensor {F₁ F₂ : Type*}
    [NormedAddCommGroup F₁] [InnerProductSpace 𝕜 F₁]
    [NormedAddCommGroup F₂] [InnerProductSpace 𝕜 F₂]
    {π₁ : ContRepresentation 𝕜 G E₁} {π₂ : ContRepresentation 𝕜 G E₂}
    {σ₁ : ContRepresentation 𝕜 G F₁} {σ₂ : ContRepresentation 𝕜 G F₂}
    (hπ₁ : π₁.IsUnitary) (hπ₂ : π₂.IsUnitary)
    (h₁ : π₁.WeaklyContained σ₁) (h₂ : π₂.WeaklyContained σ₂) :
    (π₁.hilbertTensor π₂).WeaklyContained (σ₁.hilbertTensor σ₂) :=
  WeaklyContainedInFamily.mono (fun _ : PUnit.{1} × PUnit.{1} ↦ PUnit.unit)
    (WeaklyContainedInFamily.hilbertTensor hπ₁ hπ₂ h₁ h₂)

end WeakContainment

section ExternalTensorWeakContainment

/-- Family weak containment is preserved under completed external Hilbert tensor products of
unitary representations on $G_1 \times G_2$. -/
theorem WeaklyContainedInFamily.externalHilbertTensor {𝕜 G₁ G₂ E₁ E₂ : Type*} [RCLike 𝕜]
    [Monoid G₁] [TopologicalSpace G₁] [Monoid G₂] [TopologicalSpace G₂]
    [NormedAddCommGroup E₁] [InnerProductSpace 𝕜 E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace 𝕜 E₂]
    {π₁ : ContRepresentation 𝕜 G₁ E₁} {π₂ : ContRepresentation 𝕜 G₂ E₂}
    {ι : Type*} {F₁ : ι → Type*} [∀ i, NormedAddCommGroup (F₁ i)] [∀ i, InnerProductSpace 𝕜 (F₁ i)]
    {ρ : ∀ i, ContRepresentation 𝕜 G₁ (F₁ i)}
    {κ : Type*} {F₂ : κ → Type*} [∀ j, NormedAddCommGroup (F₂ j)] [∀ j, InnerProductSpace 𝕜 (F₂ j)]
    {σ : ∀ j, ContRepresentation 𝕜 G₂ (F₂ j)}
    (hπ₁ : π₁.IsUnitary) (hπ₂ : π₂.IsUnitary)
    (hwc₁ : π₁.WeaklyContainedInFamily ρ) (hwc₂ : π₂.WeaklyContainedInFamily σ) :
    (π₁.externalHilbertTensor π₂).WeaklyContainedInFamily
      (fun p : ι × κ ↦ (ρ p.1).externalHilbertTensor (σ p.2)) := by
  have h₁ : (π₁.restrict (MonoidHom.fst G₁ G₂)).WeaklyContainedInFamily
      (fun i ↦ (ρ i).restrict (MonoidHom.fst G₁ G₂)) := by
    rw [weaklyContainedInFamily_iff] at hwc₁ ⊢
    intro n u K hK ε hε
    obtain ⟨m, idx, v, hv⟩ := hwc₁ n u (Prod.fst '' K) (hK.image continuous_fst) ε hε
    exact ⟨m, idx, v, fun a b x hx ↦ hv a b x.1 ⟨x, hx, rfl⟩⟩
  have h₂ : (π₂.restrict (MonoidHom.snd G₁ G₂)).WeaklyContainedInFamily
      (fun j ↦ (σ j).restrict (MonoidHom.snd G₁ G₂)) := by
    rw [weaklyContainedInFamily_iff] at hwc₂ ⊢
    intro n u K hK ε hε
    obtain ⟨m, idx, v, hv⟩ := hwc₂ n u (Prod.snd '' K) (hK.image continuous_snd) ε hε
    exact ⟨m, idx, v, fun a b x hx ↦ hv a b x.2 ⟨x, hx, rfl⟩⟩
  have hmain := WeaklyContainedInFamily.hilbertTensor
    (hπ₁.restrict (MonoidHom.fst G₁ G₂)) (hπ₂.restrict (MonoidHom.snd G₁ G₂)) h₁ h₂
  rw [weaklyContainedInFamily_iff] at hmain ⊢
  intro n u K hK ε hε
  obtain ⟨m, idx, v, hv⟩ := hmain n u K hK ε hε
  refine ⟨m, idx, v, fun a b g hg ↦ ?_⟩
  simpa only [externalHilbertTensor_apply, hilbertTensor_apply, restrict_apply,
    MonoidHom.coe_fst, MonoidHom.coe_snd] using hv a b g hg

/-- Singleton weak containment is preserved under completed external Hilbert tensor products of
unitary representations on $G_1 \times G_2$. -/
theorem WeaklyContained.externalHilbertTensor {𝕜 G₁ G₂ E₁ E₂ F₁ F₂ : Type*} [RCLike 𝕜]
    [Monoid G₁] [TopologicalSpace G₁] [Monoid G₂] [TopologicalSpace G₂]
    [NormedAddCommGroup E₁] [InnerProductSpace 𝕜 E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace 𝕜 E₂]
    [NormedAddCommGroup F₁] [InnerProductSpace 𝕜 F₁]
    [NormedAddCommGroup F₂] [InnerProductSpace 𝕜 F₂]
    {π₁ : ContRepresentation 𝕜 G₁ E₁} {π₂ : ContRepresentation 𝕜 G₂ E₂}
    {σ₁ : ContRepresentation 𝕜 G₁ F₁} {σ₂ : ContRepresentation 𝕜 G₂ F₂}
    (hπ₁ : π₁.IsUnitary) (hπ₂ : π₂.IsUnitary)
    (h₁ : π₁.WeaklyContained σ₁) (h₂ : π₂.WeaklyContained σ₂) :
    (π₁.externalHilbertTensor π₂).WeaklyContained (σ₁.externalHilbertTensor σ₂) :=
  WeaklyContainedInFamily.mono (fun _ : PUnit.{1} × PUnit.{1} ↦ PUnit.unit)
    (WeaklyContainedInFamily.externalHilbertTensor hπ₁ hπ₂ h₁ h₂)

end ExternalTensorWeakContainment

section UnitaryEquivWeakContainment

variable {G H₁ H₂ H₃ : Type*} [Group G] [TopologicalSpace G]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
  [NormedAddCommGroup H₃] [InnerProductSpace ℂ H₃]

/-- Unitary equivalence implies weak containment. -/
theorem IsUnitarilyEquiv.weaklyContained {π : ContRepresentation ℂ G H₁}
    {ρ : ContRepresentation ℂ G H₂} (h : π.IsUnitarilyEquiv ρ) : π.WeaklyContained ρ :=
  let ⟨U, hU⟩ := (isUnitarilyEquiv_iff π ρ).mp h
  WeaklyContained.of_isometry_intertwining U.toLinearIsometry hU

/-- Left invariance of `WeaklyContainedInFamily` under `IsUnitarilyEquiv`. -/
theorem IsUnitarilyEquiv.weaklyContainedInFamily_iff_left {π₁ : ContRepresentation ℂ G H₁}
    {π₂ : ContRepresentation ℂ G H₂} (h : π₁.IsUnitarilyEquiv π₂)
    {ι : Type*} {F : ι → Type*} [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℂ (F i)]
    (ρ : ∀ i, ContRepresentation ℂ G (F i)) :
    π₁.WeaklyContainedInFamily ρ ↔ π₂.WeaklyContainedInFamily ρ :=
  ⟨fun h₁ ↦ WeaklyContainedInFamily.trans h.symm.weaklyContained fun _ ↦ h₁,
    fun h₂ ↦ WeaklyContainedInFamily.trans h.weaklyContained fun _ ↦ h₂⟩

/-- Left invariance of `WeaklyContained` under `IsUnitarilyEquiv`. -/
theorem IsUnitarilyEquiv.weaklyContained_iff_left {π₁ : ContRepresentation ℂ G H₁}
    {π₂ : ContRepresentation ℂ G H₂} (h : π₁.IsUnitarilyEquiv π₂)
    (ρ : ContRepresentation ℂ G H₃) : π₁.WeaklyContained ρ ↔ π₂.WeaklyContained ρ :=
  h.weaklyContainedInFamily_iff_left (fun _ : PUnit.{1} ↦ ρ)

/-- Right invariance of `WeaklyContained` under `IsUnitarilyEquiv`. -/
theorem IsUnitarilyEquiv.weaklyContained_iff_right {ρ₁ : ContRepresentation ℂ G H₂}
    {ρ₂ : ContRepresentation ℂ G H₃} (π : ContRepresentation ℂ G H₁)
    (h : ρ₁.IsUnitarilyEquiv ρ₂) : π.WeaklyContained ρ₁ ↔ π.WeaklyContained ρ₂ :=
  ⟨fun h₁ ↦ h₁.trans h.weaklyContained, fun h₂ ↦ h₂.trans h.symm.weaklyContained⟩

end UnitaryEquivWeakContainment

end ContRepresentation
