module

public import PaperLib.Dynamics.Flow.TrajectoryEquiv
public import PaperLib.Dynamics.HighRankCone.Cone
public import PaperLib.GroupTheory.SpecificGroups.DiffeomorphismGroupsCritical.HolderDiffeomorph
public import PaperLib.Topology.Grassmannian.GapMetric

/-!
# Smooth Cone-Monotone Flows, $k$-Exponential Separation, and $k$-Lyapunov Exponents

This module formulates the core analytical, topological, and linear-skew-product carriers for
smooth flows monotone with respect to Fusco–Oliva cones of rank $k$:

- forward orbits and forward orbit sets of continuous $\mathbb{R}$-flows (`Flow.posOrbit`,
  `Flow.posOrbitSet`);
- $C^{1,\alpha}$-smooth flows (`Dynamics.IsC1AlphaFlow`, reusing `PaperLib.ContDiffHolder` and
  `PaperLib.IsLocallyHolder`), cone monotonicity (`Dynamics.IsConeMonotone`), strong cone
  monotonicity (`Dynamics.IsStronglyConeMonotone`), linearized cone contraction
  (`Dynamics.HasLinearizedConeContraction`), and the bundled high-rank cone hypothesis
  (`Dynamics.SatisfiesHighRankConeHyp`);
- $\omega$-compactness (`Dynamics.IsOmegaCompactIn`), the pseudo-ordered locus
  (`Dynamics.pseudoOrderedSet`), and the singleton-$\omega$-limit locus
  (`Dynamics.singletonOmegaSet`);
- Grassmannian invariant vector-bundle splittings and Tereščák $k$-exponential separations along
  subsets of $\mathbb{R}^n$ (`Dynamics.KExpSeparation`,
  `Dynamics.KExpSeparation.IsAssociatedWithCone`, `Dynamics.AdmitsKExpSeparation`), the subspace
  infimum norm (`Dynamics.subspaceInfNorm`), $k$-Lyapunov exponents
  (`Dynamics.KExpSeparation.kLyapunovExp`), and Lyapunov-regular points
  (`Dynamics.KExpSeparation.IsKLyapunovRegular`).

## Main declarations

- `Flow.posOrbit`, `Flow.posOrbitSet`: forward orbit $\mathcal{O}^+(x)$ and forward orbit set
  $\mathcal{O}^+(D)$ of a continuous $\mathbb{R}$-flow.
- `Dynamics.IsC1AlphaFlow`, `Dynamics.isC1AlphaFlow_iff_fderiv`: $C^{1,\alpha}$-smooth flows with
  $\alpha \in (0, 1]$.
- `Dynamics.IsConeMonotone`, `Dynamics.IsStronglyConeMonotone`,
  `Dynamics.HasLinearizedConeContraction`, `Dynamics.SatisfiesHighRankConeHyp`: monotonicity,
  strong monotonicity, linearized cone contraction, and the high-rank cone hypothesis.
- `Dynamics.IsOmegaCompactIn`, `Dynamics.isOmegaCompactIn_of_isBounded_posOrbitSet`,
  `Dynamics.pseudoOrderedSet`, `Dynamics.singletonOmegaSet`: $\omega$-compactness and asymptotic
  dynamical loci.
- `Dynamics.KExpSeparation`, `Dynamics.KExpSeparation.IsAssociatedWithCone`,
  `Dynamics.AdmitsKExpSeparation`, `Dynamics.subspaceInfNorm`,
  `Dynamics.KExpSeparation.kLyapunovExp`, `Dynamics.KExpSeparation.IsKLyapunovRegular`:
  $k$-exponential separations, subspace infimum norms, $k$-Lyapunov exponents, and regular points.
-/

@[expose] public section

open Filter Function Set Topology
open scoped NNReal ContDiff

/-! ### 1. Forward orbits and forward orbit sets of continuous $\mathbb{R}$-flows -/

namespace Flow

section ForwardOrbit

variable {X : Type*} [TopologicalSpace X] (Φ : Flow ℝ X)

/-- The forward orbit $\mathcal{O}^+(x) = \{\Phi_t(x) \mid t \ge 0\}$ of a point $x \in X$ under a
continuous $\mathbb{R}$-flow $\Phi$. -/
def posOrbit (x : X) : Set X :=
  (fun t : ℝ ↦ Φ t x) '' Ici 0

theorem posOrbit_def (x : X) : Φ.posOrbit x = (fun t : ℝ ↦ Φ t x) '' Ici 0 := rfl

@[simp, grind =]
theorem mem_posOrbit_iff {Φ : Flow ℝ X} {x y : X} :
    y ∈ Φ.posOrbit x ↔ ∃ t : ℝ, 0 ≤ t ∧ Φ t x = y := by
  simp [posOrbit]

theorem self_mem_posOrbit (x : X) : x ∈ Φ.posOrbit x :=
  ⟨0, le_rfl, Φ.map_zero_apply x⟩

theorem posOrbit_nonempty (x : X) : (Φ.posOrbit x).Nonempty :=
  ⟨x, Φ.self_mem_posOrbit x⟩

theorem apply_mem_posOrbit {x : X} {t : ℝ} (ht : 0 ≤ t) : Φ t x ∈ Φ.posOrbit x :=
  ⟨t, ht, rfl⟩

theorem posOrbit_subset_orbit (x : X) : Φ.posOrbit x ⊆ orbit Φ x := by
  rintro _ ⟨t, -, rfl⟩
  exact mem_orbit Φ x t

theorem omegaLimitPt_subset_closure_posOrbit (x : X) :
    Φ.omegaLimitPt x ⊆ closure (Φ.posOrbit x) := by
  intro y hy
  rw [mem_omegaLimitPt_iff_mapClusterPt, MapClusterPt, clusterPt_iff_forall_mem_closure] at hy
  exact hy (Φ.posOrbit x) (image_mem_map (Ici_mem_atTop 0))

/-- The forward orbit set $\mathcal{O}^+(D) = \bigcup_{x \in D} \mathcal{O}^+(x) =
\{\Phi_t(x) \mid x \in D,\; t \ge 0\}$ of a subset $D \subseteq X$. -/
def posOrbitSet (D : Set X) : Set X :=
  ⋃ x ∈ D, Φ.posOrbit x

theorem posOrbitSet_def (D : Set X) : Φ.posOrbitSet D = ⋃ x ∈ D, Φ.posOrbit x := rfl

@[simp, grind =]
theorem mem_posOrbitSet_iff {Φ : Flow ℝ X} {D : Set X} {y : X} :
    y ∈ Φ.posOrbitSet D ↔ ∃ x ∈ D, ∃ t : ℝ, 0 ≤ t ∧ Φ t x = y := by
  simp [posOrbitSet]

theorem subset_posOrbitSet (D : Set X) : D ⊆ Φ.posOrbitSet D :=
  fun x hx ↦ mem_posOrbitSet_iff.mpr ⟨x, hx, 0, le_rfl, Φ.map_zero_apply x⟩

theorem posOrbit_subset_posOrbitSet {D : Set X} {x : X} (hx : x ∈ D) :
    Φ.posOrbit x ⊆ Φ.posOrbitSet D :=
  subset_biUnion_of_mem hx

theorem posOrbitSet_mono {D₁ D₂ : Set X} (h : D₁ ⊆ D₂) :
    Φ.posOrbitSet D₁ ⊆ Φ.posOrbitSet D₂ :=
  biUnion_mono h fun _ _ ↦ Subset.rfl

end ForwardOrbit

end Flow

namespace Dynamics

/-! ### 2. $C^{1,\alpha}$-smooth flows, cone monotonicity, and dynamical loci -/

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A continuous flow $\Phi : \mathbb{R} \times E \to E$ on a real normed space is
*$C^{1,\alpha}$-smooth* if $\alpha \in (0, 1]$ and the uncurried flow map is locally $C^{1,\alpha}$
(`PaperLib.ContDiffHolder 1 α.toNNReal`). -/
def IsC1AlphaFlow (α : ℝ) (Φ : Flow ℝ E) : Prop :=
  α ∈ Ioc 0 1 ∧ PaperLib.ContDiffHolder 1 α.toNNReal (uncurry Φ)

theorem isC1AlphaFlow_def (α : ℝ) (Φ : Flow ℝ E) :
    IsC1AlphaFlow α Φ ↔ α ∈ Ioc 0 1 ∧ PaperLib.ContDiffHolder 1 α.toNNReal (uncurry Φ) := Iff.rfl

@[simp, grind =]
theorem isC1AlphaFlow_iff {α : ℝ} {Φ : Flow ℝ E} :
    IsC1AlphaFlow α Φ ↔ α ∈ Ioc 0 1 ∧ PaperLib.ContDiffHolder 1 α.toNNReal (uncurry Φ) := Iff.rfl

theorem IsC1AlphaFlow.alpha_mem_Ioc {α : ℝ} {Φ : Flow ℝ E} (h : IsC1AlphaFlow α Φ) :
    α ∈ Ioc 0 1 := h.1

theorem IsC1AlphaFlow.alpha_pos {α : ℝ} {Φ : Flow ℝ E} (h : IsC1AlphaFlow α Φ) : 0 < α :=
  h.1.1

theorem IsC1AlphaFlow.alpha_le_one {α : ℝ} {Φ : Flow ℝ E} (h : IsC1AlphaFlow α Φ) : α ≤ 1 :=
  h.1.2

theorem IsC1AlphaFlow.contDiffHolder {α : ℝ} {Φ : Flow ℝ E} (h : IsC1AlphaFlow α Φ) :
    PaperLib.ContDiffHolder 1 α.toNNReal (uncurry Φ) := h.2

/-- Underlying joint $C^1$ smoothness of a $C^{1,\alpha}$-smooth flow. -/
theorem IsC1AlphaFlow.contDiff {α : ℝ} {Φ : Flow ℝ E} (h : IsC1AlphaFlow α Φ) :
    ContDiff ℝ 1 (uncurry Φ) := by
  simpa using h.2.contDiff

/-- Spatial $C^1$ smoothness of each time-$t$ map of a $C^{1,\alpha}$-smooth flow. -/
theorem IsC1AlphaFlow.contDiff_apply {α : ℝ} {Φ : Flow ℝ E} (h : IsC1AlphaFlow α Φ) (t : ℝ) :
    ContDiff ℝ 1 (Φ t) :=
  h.contDiff.comp (contDiff_const.prodMk contDiff_id)

/-- Spatial Fréchet differentiability of each time-$t$ map of a $C^{1,\alpha}$-smooth flow. -/
theorem IsC1AlphaFlow.differentiable_apply {α : ℝ} {Φ : Flow ℝ E} (h : IsC1AlphaFlow α Φ)
    (t : ℝ) : Differentiable ℝ (Φ t) :=
  (h.contDiff_apply t).differentiable one_ne_zero

/-- Characterization of `IsC1AlphaFlow` directly in terms of joint $C^1$ smoothness and local
$\alpha$-Hölder continuity of the Fréchet derivative `fderiv ℝ (uncurry Φ)`. -/
theorem isC1AlphaFlow_iff_fderiv {α : ℝ} {Φ : Flow ℝ E} :
    IsC1AlphaFlow α Φ ↔
      α ∈ Ioc 0 1 ∧ ContDiff ℝ 1 (uncurry Φ) ∧
        PaperLib.IsLocallyHolder α.toNNReal (fderiv ℝ (uncurry Φ)) := by
  rw [isC1AlphaFlow_iff]
  refine and_congr_right fun hα ↦ ?_
  have hαpos : 0 < α.toNNReal := Real.toNNReal_pos.mpr hα.1
  rw [PaperLib.contDiffHolder_succ_iff, PaperLib.contDiffHolder_zero_iff_isLocallyHolder hαpos]
  exact ⟨fun ⟨hd, hhol⟩ ↦ ⟨contDiff_one_iff_fderiv.mpr ⟨hd, hhol.continuous hαpos⟩, hhol⟩,
    fun ⟨hcd, hhol⟩ ↦ ⟨hcd.differentiable one_ne_zero, hhol⟩⟩

/-- A flow $\Phi$ satisfies *linearized cone contraction* with respect to $C$ if each positive-time
map $\Phi_t$ ($t > 0$) is Fréchet differentiable on $E$ and $D_x \Phi_t(C \setminus \{0\})
\subseteq \mathrm{int}(C)$ for all $x \in E$ and $t > 0$. -/
def HasLinearizedConeContraction (C : Set E) (Φ : Flow ℝ E) : Prop :=
  (∀ t > 0, Differentiable ℝ (Φ t)) ∧
    ∀ (x : E) ⦃t : ℝ⦄, 0 < t → ∀ ⦃v : E⦄, v ∈ C \ {0} → fderiv ℝ (Φ t) x v ∈ interior C

theorem hasLinearizedConeContraction_def (C : Set E) (Φ : Flow ℝ E) :
    HasLinearizedConeContraction C Φ ↔
      (∀ t > 0, Differentiable ℝ (Φ t)) ∧
        ∀ (x : E) ⦃t : ℝ⦄, 0 < t → ∀ ⦃v : E⦄, v ∈ C \ {0} → fderiv ℝ (Φ t) x v ∈ interior C :=
  Iff.rfl

@[simp, grind =]
theorem hasLinearizedConeContraction_iff {C : Set E} {Φ : Flow ℝ E} :
    HasLinearizedConeContraction C Φ ↔
      (∀ t > 0, Differentiable ℝ (Φ t)) ∧
        ∀ (x : E) ⦃t : ℝ⦄, 0 < t → ∀ ⦃v : E⦄, v ∈ C \ {0} → fderiv ℝ (Φ t) x v ∈ interior C :=
  Iff.rfl

theorem HasLinearizedConeContraction.differentiable_apply {C : Set E} {Φ : Flow ℝ E}
    (h : HasLinearizedConeContraction C Φ) {t : ℝ} (ht : 0 < t) : Differentiable ℝ (Φ t) :=
  h.1 t ht

theorem HasLinearizedConeContraction.fderiv_mem_interior {C : Set E} {Φ : Flow ℝ E}
    (h : HasLinearizedConeContraction C Φ) (x : E) {t : ℝ} (ht : 0 < t) {v : E}
    (hv : v ∈ C \ {0}) : fderiv ℝ (Φ t) x v ∈ interior C :=
  h.2 x ht hv

theorem hasLinearizedConeContraction_iff_of_contDiff {C : Set E} {Φ : Flow ℝ E}
    (hΦ : ContDiff ℝ 1 (uncurry Φ)) :
    HasLinearizedConeContraction C Φ ↔
      ∀ (x : E) ⦃t : ℝ⦄, 0 < t → ∀ ⦃v : E⦄, v ∈ C \ {0} → fderiv ℝ (Φ t) x v ∈ interior C :=
  ⟨fun h ↦ h.2, fun h ↦
    ⟨fun t _ ↦ (hΦ.comp ((contDiff_const (c := t)).prodMk contDiff_id)).differentiable one_ne_zero,
      h⟩⟩

end NormedSpace

section ConeMonotone

variable {E : Type*} [Sub E] [TopologicalSpace E]

/-- A flow $\Phi$ is *monotone with respect to $C$* if $\Phi_t(x) \sim_C \Phi_t(y)$ whenever
$x \sim_C y$ and $t \ge 0$. -/
def IsConeMonotone (C : Set E) (Φ : Flow ℝ E) : Prop :=
  ∀ ⦃x y : E⦄ ⦃t : ℝ⦄, ConeOrdered C x y → 0 ≤ t → ConeOrdered C (Φ t x) (Φ t y)

theorem isConeMonotone_def (C : Set E) (Φ : Flow ℝ E) :
    IsConeMonotone C Φ ↔
      ∀ ⦃x y : E⦄ ⦃t : ℝ⦄, ConeOrdered C x y → 0 ≤ t → ConeOrdered C (Φ t x) (Φ t y) := Iff.rfl

/-- A flow $\Phi$ is *strongly monotone with respect to $C$* if $\Phi_t(x) \approx_C \Phi_t(y)$
whenever $x \neq y$, $x \sim_C y$, and $t > 0$. -/
def IsStronglyConeMonotone (C : Set E) (Φ : Flow ℝ E) : Prop :=
  ∀ ⦃x y : E⦄ ⦃t : ℝ⦄, x ≠ y → ConeOrdered C x y → 0 < t → ConeStronglyOrdered C (Φ t x) (Φ t y)

theorem isStronglyConeMonotone_def (C : Set E) (Φ : Flow ℝ E) :
    IsStronglyConeMonotone C Φ ↔
      ∀ ⦃x y : E⦄ ⦃t : ℝ⦄, x ≠ y → ConeOrdered C x y → 0 < t →
        ConeStronglyOrdered C (Φ t x) (Φ t y) := Iff.rfl

/-- The *pseudo-ordered locus* $Q_C(\Phi)$ of non-stationary points whose forward orbit contains a
pair of distinct $C$-ordered points. -/
def pseudoOrderedSet (C : Set E) (Φ : Flow ℝ E) : Set E :=
  {x : E | ¬ Φ.IsStationaryPt x ∧
    ∃ t₁ : ℝ, 0 ≤ t₁ ∧ ∃ t₂ : ℝ, 0 ≤ t₂ ∧ Φ t₁ x ≠ Φ t₂ x ∧ ConeOrdered C (Φ t₁ x) (Φ t₂ x)}

theorem pseudoOrderedSet_def (C : Set E) (Φ : Flow ℝ E) :
    pseudoOrderedSet C Φ =
      {x : E | ¬ Φ.IsStationaryPt x ∧
        ∃ t₁ : ℝ, 0 ≤ t₁ ∧ ∃ t₂ : ℝ, 0 ≤ t₂ ∧ Φ t₁ x ≠ Φ t₂ x ∧
          ConeOrdered C (Φ t₁ x) (Φ t₂ x)} := rfl

@[simp, grind =]
theorem mem_pseudoOrderedSet_iff {C : Set E} {Φ : Flow ℝ E} {x : E} :
    x ∈ pseudoOrderedSet C Φ ↔
      ∃ t₁ : ℝ, 0 ≤ t₁ ∧ ∃ t₂ : ℝ, 0 ≤ t₂ ∧ Φ t₁ x ≠ Φ t₂ x ∧ ConeOrdered C (Φ t₁ x) (Φ t₂ x) :=
  ⟨fun h ↦ h.2, fun ⟨t₁, ht₁, t₂, ht₂, hne, hord⟩ ↦
    ⟨fun hstat ↦ hne ((hstat t₁).trans (hstat t₂).symm), t₁, ht₁, t₂, ht₂, hne, hord⟩⟩

theorem not_isStationaryPt_of_mem_pseudoOrderedSet {C : Set E} {Φ : Flow ℝ E} {x : E}
    (hx : x ∈ pseudoOrderedSet C Φ) : ¬ Φ.IsStationaryPt x :=
  hx.1

end ConeMonotone

section HighRankConeHyp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The quadruple $(k, \alpha, C, \Phi)$ satisfies *the high-rank cone hypothesis* if $C$ is a
$k$-solid cone in $E$, $\Phi$ is $C^{1,\alpha}$-smooth and strongly monotone with respect to $C$,
and $\Phi$ satisfies linearized cone contraction with respect to $C$. -/
def SatisfiesHighRankConeHyp (k : ℕ) (α : ℝ) (C : Set E) (Φ : Flow ℝ E) : Prop :=
  IsKSolid k C ∧ IsC1AlphaFlow α Φ ∧ IsStronglyConeMonotone C Φ ∧ HasLinearizedConeContraction C Φ

theorem satisfiesHighRankConeHyp_def (k : ℕ) (α : ℝ) (C : Set E) (Φ : Flow ℝ E) :
    SatisfiesHighRankConeHyp k α C Φ ↔
      IsKSolid k C ∧ IsC1AlphaFlow α Φ ∧ IsStronglyConeMonotone C Φ ∧
        HasLinearizedConeContraction C Φ := Iff.rfl

@[simp, grind =]
theorem satisfiesHighRankConeHyp_iff {k : ℕ} {α : ℝ} {C : Set E} {Φ : Flow ℝ E} :
    SatisfiesHighRankConeHyp k α C Φ ↔
      IsKSolid k C ∧ IsC1AlphaFlow α Φ ∧ IsStronglyConeMonotone C Φ ∧
        HasLinearizedConeContraction C Φ := Iff.rfl

theorem SatisfiesHighRankConeHyp.isKSolid {k : ℕ} {α : ℝ} {C : Set E} {Φ : Flow ℝ E}
    (h : SatisfiesHighRankConeHyp k α C Φ) : IsKSolid k C := h.1

theorem SatisfiesHighRankConeHyp.isKCone {k : ℕ} {α : ℝ} {C : Set E} {Φ : Flow ℝ E}
    (h : SatisfiesHighRankConeHyp k α C Φ) : IsKCone k C := h.1.isKCone

theorem SatisfiesHighRankConeHyp.isC1AlphaFlow {k : ℕ} {α : ℝ} {C : Set E} {Φ : Flow ℝ E}
    (h : SatisfiesHighRankConeHyp k α C Φ) : IsC1AlphaFlow α Φ := h.2.1

theorem SatisfiesHighRankConeHyp.isStronglyConeMonotone {k : ℕ} {α : ℝ} {C : Set E} {Φ : Flow ℝ E}
    (h : SatisfiesHighRankConeHyp k α C Φ) : IsStronglyConeMonotone C Φ := h.2.2.1

theorem SatisfiesHighRankConeHyp.hasLinearizedConeContraction {k : ℕ} {α : ℝ} {C : Set E}
    {Φ : Flow ℝ E} (h : SatisfiesHighRankConeHyp k α C Φ) : HasLinearizedConeContraction C Φ :=
  h.2.2.2

end HighRankConeHyp

section OmegaCompact

variable {E : Type*} [PseudoMetricSpace E]

/-- A flow $\Phi$ on a metric space $E$ is *$\omega$-compact in $X \subseteq E$* if every forward
orbit $\mathcal{O}^+(x)$ ($x \in X$) is bounded and $\bigcup_{x \in X} \omega(x)$ is bounded. -/
def IsOmegaCompactIn (Φ : Flow ℝ E) (X : Set E) : Prop :=
  (∀ x ∈ X, Bornology.IsBounded (Φ.posOrbit x)) ∧
    Bornology.IsBounded (⋃ x ∈ X, Φ.omegaLimitPt x)

theorem isOmegaCompactIn_def (Φ : Flow ℝ E) (X : Set E) :
    IsOmegaCompactIn Φ X ↔
      (∀ x ∈ X, Bornology.IsBounded (Φ.posOrbit x)) ∧
        Bornology.IsBounded (⋃ x ∈ X, Φ.omegaLimitPt x) := Iff.rfl

@[simp, grind =]
theorem isOmegaCompactIn_iff {Φ : Flow ℝ E} {X : Set E} :
    IsOmegaCompactIn Φ X ↔
      (∀ x ∈ X, Bornology.IsBounded (Φ.posOrbit x)) ∧
        Bornology.IsBounded (⋃ x ∈ X, Φ.omegaLimitPt x) := Iff.rfl

theorem IsOmegaCompactIn.isBounded_posOrbit {Φ : Flow ℝ E} {X : Set E}
    (h : IsOmegaCompactIn Φ X) {x : E} (hx : x ∈ X) : Bornology.IsBounded (Φ.posOrbit x) :=
  h.1 x hx

theorem IsOmegaCompactIn.isBounded_biUnion_omegaLimitPt {Φ : Flow ℝ E} {X : Set E}
    (h : IsOmegaCompactIn Φ X) : Bornology.IsBounded (⋃ x ∈ X, Φ.omegaLimitPt x) :=
  h.2

theorem IsOmegaCompactIn.mono {Φ : Flow ℝ E} {X Y : Set E} (h : IsOmegaCompactIn Φ Y)
    (hXY : X ⊆ Y) : IsOmegaCompactIn Φ X :=
  ⟨fun x hx ↦ h.1 x (hXY hx), h.2.subset (biUnion_mono hXY fun _ _ ↦ Subset.rfl)⟩

/-- Boundedness of the forward orbit set $\mathcal{O}^+(D)$ implies $\omega$-compactness of $\Phi$
in $D$. -/
theorem isOmegaCompactIn_of_isBounded_posOrbitSet {Φ : Flow ℝ E} {D : Set E}
    (hD : Bornology.IsBounded (Φ.posOrbitSet D)) : IsOmegaCompactIn Φ D := by
  refine ⟨fun x hx ↦ hD.subset (Φ.posOrbit_subset_posOrbitSet hx), hD.closure.subset ?_⟩
  refine iUnion₂_subset fun x hx ↦ (Φ.omegaLimitPt_subset_closure_posOrbit x).trans ?_
  exact closure_mono (Φ.posOrbit_subset_posOrbitSet hx)

end OmegaCompact

section TopologicalSpace

variable {X : Type*} [TopologicalSpace X]

/-- The *singleton-$\omega$-limit locus* $S(\Phi) = \{x \in X \mid \exists p \in X,\;
\omega(x) = \{p\}\}$. -/
def singletonOmegaSet (Φ : Flow ℝ X) : Set X :=
  {x : X | ∃ p : X, Φ.omegaLimitPt x = {p}}

theorem singletonOmegaSet_def (Φ : Flow ℝ X) :
    singletonOmegaSet Φ = {x : X | ∃ p : X, Φ.omegaLimitPt x = {p}} := rfl

@[simp, grind =]
theorem mem_singletonOmegaSet_iff {Φ : Flow ℝ X} {x : X} :
    x ∈ singletonOmegaSet Φ ↔ ∃ p : X, Φ.omegaLimitPt x = {p} := Iff.rfl

theorem apply_mem_singletonOmegaSet_iff (Φ : Flow ℝ X) (t : ℝ) (x : X) :
    Φ t x ∈ singletonOmegaSet Φ ↔ x ∈ singletonOmegaSet Φ := by
  simp

theorem isInvariant_singletonOmegaSet (Φ : Flow ℝ X) : IsInvariant Φ (singletonOmegaSet Φ) :=
  fun t _ hx ↦ (apply_mem_singletonOmegaSet_iff Φ t _).mpr hx

theorem stationarySet_subset_singletonOmegaSet [T2Space X] (Φ : Flow ℝ X) :
    Φ.stationarySet ⊆ singletonOmegaSet Φ := by
  intro x hx
  have hconst : Tendsto (fun t : ℝ ↦ Φ t x) atTop (𝓝 x) :=
    tendsto_const_nhds.congr fun t ↦ (Flow.mem_stationarySet_iff.mp hx t).symm
  refine ⟨x, Subset.antisymm (fun y hy ↦ ?_) (singleton_subset_iff.mpr ?_)⟩
  · rw [Flow.mem_omegaLimitPt_iff_mapClusterPt] at hy
    exact mem_singleton_iff.mpr (eq_of_nhds_neBot (Filter.NeBot.mono hy (inf_le_inf_left _ hconst)))
  · exact Flow.mem_omegaLimitPt_iff_mapClusterPt.mpr hconst.mapClusterPt

end TopologicalSpace

/-! ### 3. $k$-exponential separation, subspace infimum norm, and $k$-Lyapunov exponents -/

section SubspaceInfNorm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The *subspace infimum norm* $m(L|_W) = \inf\{\|L v\| \mid v \in W \cap S(0, 1)\}$ of a
continuous linear operator $L : E \to E$ restricted to a linear subspace $W \le E$. -/
noncomputable def subspaceInfNorm (L : E →L[ℝ] E) (W : Submodule ℝ E) : ℝ :=
  sInf ((fun v : E ↦ ‖L v‖) '' ((W : Set E) ∩ Metric.sphere 0 1))

theorem subspaceInfNorm_def (L : E →L[ℝ] E) (W : Submodule ℝ E) :
    subspaceInfNorm L W = sInf ((fun v : E ↦ ‖L v‖) '' ((W : Set E) ∩ Metric.sphere 0 1)) := rfl

theorem subspaceInfNorm_nonneg (L : E →L[ℝ] E) (W : Submodule ℝ E) :
    0 ≤ subspaceInfNorm L W := by
  refine Real.sInf_nonneg ?_
  rintro _ ⟨_, -, rfl⟩
  exact norm_nonneg _

theorem bddBelow_image_norm_sphere (L : E →L[ℝ] E) (W : Submodule ℝ E) :
    BddBelow ((fun v : E ↦ ‖L v‖) '' ((W : Set E) ∩ Metric.sphere 0 1)) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨_, -, rfl⟩
  exact norm_nonneg _

theorem subspaceInfNorm_le_norm (L : E →L[ℝ] E) {W : Submodule ℝ E} {v : E} (hv : v ∈ W)
    (hnorm : ‖v‖ = 1) : subspaceInfNorm L W ≤ ‖L v‖ :=
  csInf_le (bddBelow_image_norm_sphere L W) ⟨v, ⟨hv, by simpa using hnorm⟩, rfl⟩

theorem subspaceInfNorm_mul_norm_le (L : E →L[ℝ] E) {W : Submodule ℝ E} {v : E} (hv : v ∈ W) :
    subspaceInfNorm L W * ‖v‖ ≤ ‖L v‖ := by
  by_cases hv0 : v = 0
  · simp [hv0]
  · have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    have hu_mem : ‖v‖⁻¹ • v ∈ W := W.smul_mem ‖v‖⁻¹ hv
    have hu_norm : ‖‖v‖⁻¹ • v‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hpos.ne']
    have hle := subspaceInfNorm_le_norm L hu_mem hu_norm
    rw [L.map_smul, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm] at hle
    exact (le_inv_mul_iff₀' hpos).mp hle

end SubspaceInfNorm

section KExpSeparation

variable {k n : ℕ}

/-- A *$k$-exponential separation* of $(\Phi_t, D\Phi_t)$ along a subset $K \subseteq \mathbb{R}^n$
consists of continuous Grassmannian subbundles $E : K \to \mathrm{Gr}_k(\mathbb{R}^n)$ and
$F : K \to \mathrm{Gr}_{n-k}(\mathbb{R}^n)$ ($1 \le k \le n$) forming a direct-sum decomposition
$E_x \oplus F_x = \mathbb{R}^n$ at every $x \in K$, satisfying $D_x \Phi_t(E_x) = E_{\Phi_t(x)}$
and $D_x \Phi_t(F_x) \subseteq F_{\Phi_t(x)}$ for $t > 0$, and admitting constants $M > 0$ and
$\gamma \in (0, 1)$ such that $\|D_x \Phi_t(w)\| \le M \gamma^t \|D_x \Phi_t(v)\|$ for all
$x \in K$, unit vectors $w \in F_x$ and $v \in E_x$, and $t \ge 0$. -/
@[ext]
structure KExpSeparation (k n : ℕ) (Φ : Flow ℝ (EuclideanSpace ℝ (Fin n)))
    (K : Set (EuclideanSpace ℝ (Fin n))) where
  /-- The $k$-dimensional dominating Grassmannian subbundle $x \mapsto E_x$. -/
  domBundle : K → TauCeti.finiteGrassmannian ℝ k n
  /-- The $(n - k)$-dimensional complementary Grassmannian subbundle $x \mapsto F_x$. -/
  compBundle : K → TauCeti.finiteGrassmannian ℝ (n - k) n
  /-- Rank positivity $1 \le k$. -/
  rank_pos : 1 ≤ k
  /-- Rank upper bound $k \le n$ guarding `n - k`. -/
  rank_le : k ≤ n
  /-- Continuity of $x \mapsto E_x$ in the Grassmannian topology. -/
  continuous_domBundle : Continuous domBundle
  /-- Continuity of $x \mapsto F_x$ in the Grassmannian topology. -/
  continuous_compBundle : Continuous compBundle
  /-- Pointwise direct-sum decomposition $\mathbb{R}^n = E_x \oplus F_x$. -/
  isCompl : ∀ x : K, IsCompl (domBundle x).toEuclidean (compBundle x).toEuclidean
  /-- Exact invariance $D_x \Phi_t(E_x) = E_{\Phi_t(x)}$ for $t > 0$. -/
  map_domBundle : ∀ (x : K) ⦃t : ℝ⦄, 0 < t → ∀ (hx' : Φ t x.1 ∈ K),
    Submodule.map (fderiv ℝ (Φ t) x.1).toLinearMap (domBundle x).toEuclidean =
      (domBundle ⟨Φ t x.1, hx'⟩).toEuclidean
  /-- Forward invariance $D_x \Phi_t(F_x) \subseteq F_{\Phi_t(x)}$ for $t > 0$. -/
  map_compBundle_le : ∀ (x : K) ⦃t : ℝ⦄, 0 < t → ∀ (hx' : Φ t x.1 ∈ K),
    Submodule.map (fderiv ℝ (Φ t) x.1).toLinearMap (compBundle x).toEuclidean ≤
      (compBundle ⟨Φ t x.1, hx'⟩).toEuclidean
  /-- Existence of uniform exponential domination constants $M > 0$ and $\gamma \in (0, 1)$. -/
  exists_exp_domination : ∃ M > (0 : ℝ), ∃ γ ∈ Ioo (0 : ℝ) 1,
    ∀ (x : K) ⦃w : EuclideanSpace ℝ (Fin n)⦄, w ∈ (compBundle x).toEuclidean → ‖w‖ = 1 →
      ∀ ⦃v : EuclideanSpace ℝ (Fin n)⦄, v ∈ (domBundle x).toEuclidean → ‖v‖ = 1 →
        ∀ ⦃t : ℝ⦄, 0 ≤ t → ‖fderiv ℝ (Φ t) x.1 w‖ ≤ M * γ ^ t * ‖fderiv ℝ (Φ t) x.1 v‖

namespace KExpSeparation

variable {Φ : Flow ℝ (EuclideanSpace ℝ (Fin n))} {K : Set (EuclideanSpace ℝ (Fin n))}

/-- Chosen prefactor $M > 0$ witnessing exponential domination for a `KExpSeparation`. -/
noncomputable def constM (S : KExpSeparation k n Φ K) : ℝ :=
  S.exists_exp_domination.choose

theorem constM_pos (S : KExpSeparation k n Φ K) : 0 < S.constM :=
  S.exists_exp_domination.choose_spec.1

/-- Chosen contraction base $\gamma \in (0, 1)$ witnessing exponential domination for a
`KExpSeparation`. -/
noncomputable def rate (S : KExpSeparation k n Φ K) : ℝ :=
  S.exists_exp_domination.choose_spec.2.choose

theorem rate_mem_Ioo (S : KExpSeparation k n Φ K) : S.rate ∈ Ioo 0 1 :=
  S.exists_exp_domination.choose_spec.2.choose_spec.1

theorem rate_pos (S : KExpSeparation k n Φ K) : 0 < S.rate :=
  (S.rate_mem_Ioo).1

theorem rate_lt_one (S : KExpSeparation k n Φ K) : S.rate < 1 :=
  (S.rate_mem_Ioo).2

theorem norm_fderiv_comp_le (S : KExpSeparation k n Φ K) (x : K)
    {w : EuclideanSpace ℝ (Fin n)} (hw : w ∈ (S.compBundle x).toEuclidean) (hwn : ‖w‖ = 1)
    {v : EuclideanSpace ℝ (Fin n)} (hv : v ∈ (S.domBundle x).toEuclidean) (hvn : ‖v‖ = 1)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖fderiv ℝ (Φ t) x.1 w‖ ≤ S.constM * S.rate ^ t * ‖fderiv ℝ (Φ t) x.1 v‖ :=
  S.exists_exp_domination.choose_spec.2.choose_spec.2 x hw hwn hv hvn ht

/-- A $k$-exponential separation $(E, F)$ along $K$ is *associated with a cone $C$* if
$E_x \subseteq \mathrm{int}(C) \cup \{0\}$ and $F_x \cap C = \{0\}$ for every $x \in K$. -/
def IsAssociatedWithCone (S : KExpSeparation k n Φ K)
    (C : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ x : K, ((S.domBundle x).toEuclidean : Set (EuclideanSpace ℝ (Fin n))) ⊆ interior C ∪ {0} ∧
    ((S.compBundle x).toEuclidean : Set (EuclideanSpace ℝ (Fin n))) ∩ C = {0}

theorem isAssociatedWithCone_def (S : KExpSeparation k n Φ K)
    (C : Set (EuclideanSpace ℝ (Fin n))) :
    S.IsAssociatedWithCone C ↔
      ∀ x : K,
        ((S.domBundle x).toEuclidean : Set (EuclideanSpace ℝ (Fin n))) ⊆ interior C ∪ {0} ∧
          ((S.compBundle x).toEuclidean : Set (EuclideanSpace ℝ (Fin n))) ∩ C = {0} := Iff.rfl

@[simp, grind =]
theorem isAssociatedWithCone_iff {S : KExpSeparation k n Φ K}
    {C : Set (EuclideanSpace ℝ (Fin n))} :
    S.IsAssociatedWithCone C ↔
      ∀ x : K,
        ((S.domBundle x).toEuclidean : Set (EuclideanSpace ℝ (Fin n))) ⊆ interior C ∪ {0} ∧
          ((S.compBundle x).toEuclidean : Set (EuclideanSpace ℝ (Fin n))) ∩ C = {0} := Iff.rfl

/-- Every dominating fiber $E_x$ of a cone-associated $k$-exponential separation is a punctured
$k$-probe for $C$. -/
theorem IsAssociatedWithCone.isKProbe_domBundle {S : KExpSeparation k n Φ K}
    {C : Set (EuclideanSpace ℝ (Fin n))} (hS : S.IsAssociatedWithCone C) (x : K) :
    IsKProbe k C (S.domBundle x).toEuclidean := by
  refine ⟨inferInstance, TauCeti.finiteGrassmannian.finrank_toEuclidean _, ?_⟩
  intro v ⟨hv, hv0⟩
  rcases (hS x).1 hv with hint | hzero
  · exact hint
  · exact False.elim (hv0 hzero)

/-- The *$k$-Lyapunov exponent*
$\lambda_{k, x} = \limsup_{t \to \infty} t^{-1} \log m(D_x \Phi_t|_{E_x})$ at $x \in K$. -/
noncomputable def kLyapunovExp (S : KExpSeparation k n Φ K) (x : K) : ℝ :=
  limsup
    (fun t : ℝ ↦
      Real.log (subspaceInfNorm (fderiv ℝ (Φ t) x.1) (S.domBundle x).toEuclidean) / t)
    atTop

theorem kLyapunovExp_def (S : KExpSeparation k n Φ K) (x : K) :
    S.kLyapunovExp x =
      limsup
        (fun t : ℝ ↦
          Real.log (subspaceInfNorm (fderiv ℝ (Φ t) x.1) (S.domBundle x).toEuclidean) / t)
        atTop := rfl

/-- A point $x \in K$ is a *regular point* for the $k$-exponential separation $S$ if the full limit
$\lim_{t \to \infty} t^{-1} \log m(D_x \Phi_t|_{E_x}) = \lambda_{k, x}$ exists in $\mathbb{R}$. -/
def IsKLyapunovRegular (S : KExpSeparation k n Φ K) (x : K) : Prop :=
  Tendsto
    (fun t : ℝ ↦
      Real.log (subspaceInfNorm (fderiv ℝ (Φ t) x.1) (S.domBundle x).toEuclidean) / t)
    atTop (𝓝 (S.kLyapunovExp x))

theorem isKLyapunovRegular_def (S : KExpSeparation k n Φ K) (x : K) :
    S.IsKLyapunovRegular x ↔
      Tendsto
        (fun t : ℝ ↦
          Real.log (subspaceInfNorm (fderiv ℝ (Φ t) x.1) (S.domBundle x).toEuclidean) / t)
        atTop (𝓝 (S.kLyapunovExp x)) := Iff.rfl

/-- Regularity is equivalent to convergence of $t^{-1} \log m(D_x \Phi_t|_{E_x})$ to some real
limit $L \in \mathbb{R}$ as $t \to \infty$. -/
theorem isKLyapunovRegular_iff_exists_tendsto (S : KExpSeparation k n Φ K) (x : K) :
    S.IsKLyapunovRegular x ↔
      ∃ L : ℝ, Tendsto
        (fun t : ℝ ↦
          Real.log (subspaceInfNorm (fderiv ℝ (Φ t) x.1) (S.domBundle x).toEuclidean) / t)
        atTop (𝓝 L) := by
  refine ⟨fun h ↦ ⟨S.kLyapunovExp x, h⟩, fun ⟨L, hL⟩ ↦ ?_⟩
  have hcl : MapClusterPt (S.kLyapunovExp x) atTop
      (fun t : ℝ ↦
        Real.log (subspaceInfNorm (fderiv ℝ (Φ t) x.1) (S.domBundle x).toEuclidean) / t) :=
    MapClusterPt.limsup hL.isCoboundedUnder_le hL.isBoundedUnder_le
  have hEq : S.kLyapunovExp x = L :=
    eq_of_nhds_neBot (Filter.NeBot.mono hcl (inf_le_inf_left _ hL))
  rwa [IsKLyapunovRegular, hEq]

end KExpSeparation

/-- The skew-product flow $(\Phi_t, D\Phi_t)$ *admits a $k$-exponential separation along $K$
associated with $C$* if there exists a $k$-exponential separation $S$ along $K$ satisfying
`S.IsAssociatedWithCone C`. -/
def AdmitsKExpSeparation (k n : ℕ) (Φ : Flow ℝ (EuclideanSpace ℝ (Fin n)))
    (K C : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ S : KExpSeparation k n Φ K, S.IsAssociatedWithCone C

theorem admitsKExpSeparation_def (k n : ℕ) (Φ : Flow ℝ (EuclideanSpace ℝ (Fin n)))
    (K C : Set (EuclideanSpace ℝ (Fin n))) :
    AdmitsKExpSeparation k n Φ K C ↔
      ∃ S : KExpSeparation k n Φ K, S.IsAssociatedWithCone C := Iff.rfl

@[simp, grind =]
theorem admitsKExpSeparation_iff {k n : ℕ} {Φ : Flow ℝ (EuclideanSpace ℝ (Fin n))}
    {K C : Set (EuclideanSpace ℝ (Fin n))} :
    AdmitsKExpSeparation k n Φ K C ↔
      ∃ S : KExpSeparation k n Φ K, S.IsAssociatedWithCone C := Iff.rfl

end KExpSeparation

end Dynamics
