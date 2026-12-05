module

public import PaperLib.Dynamics.Flow.PoincareSection
public import PaperLib.Dynamics.Hamiltonian.RestrictedThreeBody.Equilibria
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.ODE.Gronwall

/-!
# Hyperplane Poincaré Sections, Asymptotic Connections, and Involution Transfers

Hyperplane Poincaré sections, transversal crossing isolation, asymptotic heteroclinic and
homoclinic connections, and Picard–Lindelöf / Grönwall symmetric-trajectory uniqueness for the
two-oblate-primary $J_2$-perturbed Circular Restricted Three-Body Problem:

1. **Canonical hyperplane Poincaré sections** (`PaperLib.Dynamics.cr3bpCoordXCLM`,
   `PaperLib.Dynamics.cr3bpCoordYCLM`, `PaperLib.Dynamics.cr3bpSection₁`,
   `PaperLib.Dynamics.cr3bpSection₂`, `PaperLib.Dynamics.cr3bpSection₃`):
   sections $\Sigma_1 = \{x = \mu\}$, $\Sigma_2 = \{x = \mu - 1\}$, and $\Sigma_3 = \{y = 0\}$ in
   $\mathcal{D}_\mu \times \mathbb{R}^3$ built on `Dynamics.poincareSection`, nonemptiness,
   disjointness $\Sigma_1 \cap \Sigma_2 = \emptyset$, relative closedness, velocity-sign
   transversality equivalences, local crossing isolation, intermediate-value crossings, and
   `PaperLib.Dynamics.xzSymmetry` action on $\Sigma_1, \Sigma_2, \Sigma_3$ and
   $\mathrm{Fix}(\mathcal{S})$.
2. **Asymptotic heteroclinic and homoclinic connections** (`PaperLib.Dynamics.infDist_xzSymmetry`,
   `PaperLib.Dynamics.equilState`, `PaperLib.Dynamics.IsAsymptoticConnection`,
   `PaperLib.Dynamics.IsHomoclinicConnection`,
   `PaperLib.Dynamics.isAsymptoticConnection_xzSymmetry_neg_iff`,
   `PaperLib.Dynamics.isHomoclinicConnection_xzSymmetry_neg_iff`):
   point-to-set distance invariance under $\mathcal{S}$, collinear/triangular equilibrium-state
   symmetry, and time-reversal bijection between forward transfers $A_- \to A_+$ and inverse
   transfers $\mathcal{S}(A_+) \to \mathcal{S}(A_-)$ at identical Jacobi constant.
3. **Symmetric crossing uniqueness via Grönwall's inequality**
   (`PaperLib.Dynamics.eq_xzSymmetry_symm_time_of_mem_fix`):
   $C^\infty$ smoothness and local Lipschitz regularity of `PaperLib.Dynamics.cr3bpField` on
   $\mathcal{D}_\mu \times \mathbb{R}^3$, implying $\boldsymbol{\gamma}(2t_0 - t) =
   \mathcal{S}(\boldsymbol{\gamma}(t))$ for every global collision-free trajectory crossing
   $\mathrm{Fix}(\mathcal{S})$ at $t_0$.

## Main definitions

- `PaperLib.Dynamics.cr3bpCoordXCLM`, `PaperLib.Dynamics.cr3bpCoordYCLM`,
  `PaperLib.Dynamics.cr3bpSection₁`, `PaperLib.Dynamics.cr3bpSection₂`,
  `PaperLib.Dynamics.cr3bpSection₃`, `PaperLib.Dynamics.equilState`,
  `PaperLib.Dynamics.IsAsymptoticConnection`, `PaperLib.Dynamics.IsHomoclinicConnection`.

## Main results

- `PaperLib.Dynamics.cr3bpSections_nonempty_disjoint`,
  `PaperLib.Dynamics.cr3bpSection_transverse_iff`,
  `PaperLib.Dynamics.eventually_notMem_cr3bpSections_nhdsNE`,
  `PaperLib.Dynamics.exists_mem_cr3bpSection_Icc`,
  `PaperLib.Dynamics.xzSymmetry_cr3bpSections_and_fix`.
- `PaperLib.Dynamics.infDist_xzSymmetry`,
  `PaperLib.Dynamics.xzSymmetry_equilState_collinearL1`,
  `PaperLib.Dynamics.xzSymmetry_equilState_collinearL2`,
  `PaperLib.Dynamics.xzSymmetry_equilState_collinearL3`,
  `PaperLib.Dynamics.xzSymmetry_equilState_triangularL4`,
  `PaperLib.Dynamics.isAsymptoticConnection_xzSymmetry_neg_iff`,
  `PaperLib.Dynamics.isHomoclinicConnection_xzSymmetry_neg_iff`,
  `PaperLib.Dynamics.eq_xzSymmetry_symm_time_of_mem_fix`.

## References

- Kenneth R. Meyer and Daniel C. Offin, *Introduction to Hamiltonian Dynamical Systems and the
  N-Body Problem*, 3rd ed., Applied Mathematical Sciences 90, Springer, Cham, 2017,
  DOI `10.1007/978-3-319-53691-0`, ISBN `978-3-319-53690-3`.
- John Guckenheimer and Philip Holmes, *Nonlinear Oscillations, Dynamical Systems, and Bifurcations
  of Vector Fields*, Applied Mathematical Sciences 42, Springer-Verlag, New York, 1983,
  DOI `10.1007/978-1-4612-1140-2`, ISBN `0-387-90819-6`.
- Gerard Gómez, Wang Sang Koon, Martin W. Lo, Jerrold E. Marsden, Josep J. Masdemont, and
  Shane D. Ross, *Connecting orbits and invariant manifolds in the spatial restricted three-body
  problem*, *Nonlinearity* (2004), DOI `10.1088/0951-7715/17/5/002`.
-/

public section

namespace PaperLib.Dynamics

open Filter InnerProductSpace Metric Set Topology
open _root_.Dynamics
open scoped Pointwise

private lemma forall_fin_three_sym (P : Fin 3 → Prop) : (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ match i with | 0 => h0 | 1 => h1 | 2 => h2⟩

/-! ### 1. Canonical hyperplane Poincaré sections and crossing properties -/

section PoincareSections

/-- Continuous linear functional projecting a phase-space state $(\mathbf{r}, \mathbf{v})$
onto its synodic $x$-coordinate. -/
@[expose] noncomputable def cr3bpCoordXCLM :
    (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).comp
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)))

/-- Continuous linear functional projecting a phase-space state $(\mathbf{r}, \mathbf{v})$
onto its synodic $y$-coordinate. -/
@[expose] noncomputable def cr3bpCoordYCLM :
    (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1).comp
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)))

@[simp, grind =] lemma cr3bpCoordXCLM_apply
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    cr3bpCoordXCLM z = z.1 0 := rfl

@[simp, grind =] lemma cr3bpCoordYCLM_apply
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    cr3bpCoordYCLM z = z.1 1 := rfl

/-- Canonical hyperplane Poincaré section $\Sigma_1 = \{(\mathbf{r}, \mathbf{v}) \in
\mathcal{D}_\mu \times \mathbb{R}^3 \mid x = \mu\}$. -/
@[expose] noncomputable def cr3bpSection₁ (μ : ℝ) :
    Set (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :=
  poincareSection cr3bpCoordXCLM.toLinearMap μ ∩
    (collisionFreeDomain μ ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin 3))))

/-- Canonical hyperplane Poincaré section $\Sigma_2 = \{(\mathbf{r}, \mathbf{v}) \in
\mathcal{D}_\mu \times \mathbb{R}^3 \mid x = \mu - 1\}$. -/
@[expose] noncomputable def cr3bpSection₂ (μ : ℝ) :
    Set (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :=
  poincareSection cr3bpCoordXCLM.toLinearMap (μ - 1) ∩
    (collisionFreeDomain μ ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin 3))))

/-- Canonical hyperplane Poincaré section $\Sigma_3 = \{(\mathbf{r}, \mathbf{v}) \in
\mathcal{D}_\mu \times \mathbb{R}^3 \mid y = 0\}$. -/
@[expose] noncomputable def cr3bpSection₃ (μ : ℝ) :
    Set (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :=
  poincareSection cr3bpCoordYCLM.toLinearMap 0 ∩
    (collisionFreeDomain μ ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin 3))))

lemma cr3bpSection₁_def (μ : ℝ) :
    cr3bpSection₁ μ =
      poincareSection cr3bpCoordXCLM.toLinearMap μ ∩
        (collisionFreeDomain μ ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin 3)))) := rfl

lemma cr3bpSection₂_def (μ : ℝ) :
    cr3bpSection₂ μ =
      poincareSection cr3bpCoordXCLM.toLinearMap (μ - 1) ∩
        (collisionFreeDomain μ ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin 3)))) := rfl

lemma cr3bpSection₃_def (μ : ℝ) :
    cr3bpSection₃ μ =
      poincareSection cr3bpCoordYCLM.toLinearMap 0 ∩
        (collisionFreeDomain μ ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin 3)))) := rfl

@[grind =] theorem mem_cr3bpSection₁_iff {μ : ℝ}
    {z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)} :
    z ∈ cr3bpSection₁ μ ↔ z.1 0 = μ ∧ z.1 ∈ collisionFreeDomain μ := by
  rw [cr3bpSection₁_def, mem_inter_iff, mem_poincareSection_iff, mem_prod]
  simp

@[grind =] theorem mem_cr3bpSection₂_iff {μ : ℝ}
    {z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)} :
    z ∈ cr3bpSection₂ μ ↔ z.1 0 = μ - 1 ∧ z.1 ∈ collisionFreeDomain μ := by
  rw [cr3bpSection₂_def, mem_inter_iff, mem_poincareSection_iff, mem_prod]
  simp

@[grind =] theorem mem_cr3bpSection₃_iff {μ : ℝ}
    {z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)} :
    z ∈ cr3bpSection₃ μ ↔ z.1 1 = 0 ∧ z.1 ∈ collisionFreeDomain μ := by
  rw [cr3bpSection₃_def, mem_inter_iff, mem_poincareSection_iff, mem_prod]
  simp

/-- Nonemptiness, disjointness of $\Sigma_1$ and $\Sigma_2$, and relative closedness of
$\Sigma_1, \Sigma_2, \Sigma_3$ in $\mathcal{D}_\mu \times \mathbb{R}^3$. -/
theorem cr3bpSections_nonempty_disjoint (μ : ℝ) :
    (cr3bpSection₁ μ).Nonempty ∧ (cr3bpSection₂ μ).Nonempty ∧ (cr3bpSection₃ μ).Nonempty ∧
      Disjoint (cr3bpSection₁ μ) (cr3bpSection₂ μ) ∧
      IsClosed (Subtype.val ⁻¹' cr3bpSection₁ μ :
        Set ↑(collisionFreeDomain μ ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin 3))))) ∧
      IsClosed (Subtype.val ⁻¹' cr3bpSection₂ μ :
        Set ↑(collisionFreeDomain μ ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin 3))))) ∧
      IsClosed (Subtype.val ⁻¹' cr3bpSection₃ μ :
        Set ↑(collisionFreeDomain μ ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin 3))))) := by
  have h1 : (WithLp.toLp 2 ![μ, 1, 0], (0 : EuclideanSpace ℝ (Fin 3))) ∈ cr3bpSection₁ μ := by
    rw [mem_cr3bpSection₁_iff, mem_collisionFreeDomain_iff]
    refine ⟨rfl, ?_, ?_⟩ <;> intro h <;>
      · have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) h
        simp [primaryOne_one, primaryTwo_one] at h1
  have h2 : (WithLp.toLp 2 ![μ - 1, 1, 0], (0 : EuclideanSpace ℝ (Fin 3))) ∈ cr3bpSection₂ μ := by
    rw [mem_cr3bpSection₂_iff, mem_collisionFreeDomain_iff]
    refine ⟨rfl, ?_, ?_⟩ <;> intro h <;>
      · have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) h
        simp [primaryOne_one, primaryTwo_one] at h1
  have h3 : (WithLp.toLp 2 ![μ + 1, 0, 0], (0 : EuclideanSpace ℝ (Fin 3))) ∈ cr3bpSection₃ μ := by
    rw [mem_cr3bpSection₃_iff, mem_collisionFreeDomain_iff]
    refine ⟨rfl, ?_, ?_⟩ <;> intro h <;>
      · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
        change μ + 1 = _ at h0
        simp only [primaryOne_zero, primaryTwo_zero] at h0
        linarith
  have hdisj : Disjoint (cr3bpSection₁ μ) (cr3bpSection₂ μ) := by
    rw [cr3bpSection₁_def, cr3bpSection₂_def]
    exact (disjoint_poincareSection cr3bpCoordXCLM.toLinearMap (by linarith)).mono
      inter_subset_left inter_subset_left
  have hpre1 : Subtype.val ⁻¹' cr3bpSection₁ μ =
      (Subtype.val : ↑(collisionFreeDomain μ ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin 3)))) →
        EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) ⁻¹'
        poincareSection cr3bpCoordXCLM.toLinearMap μ := by
    ext x; simp [cr3bpSection₁_def]
  have hpre2 : Subtype.val ⁻¹' cr3bpSection₂ μ =
      (Subtype.val : ↑(collisionFreeDomain μ ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin 3)))) →
        EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) ⁻¹'
        poincareSection cr3bpCoordXCLM.toLinearMap (μ - 1) := by
    ext x; simp [cr3bpSection₂_def]
  have hpre3 : Subtype.val ⁻¹' cr3bpSection₃ μ =
      (Subtype.val : ↑(collisionFreeDomain μ ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin 3)))) →
        EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) ⁻¹'
        poincareSection cr3bpCoordYCLM.toLinearMap 0 := by
    ext x; simp [cr3bpSection₃_def]
  exact ⟨⟨_, h1⟩, ⟨_, h2⟩, ⟨_, h3⟩, hdisj,
    hpre1 ▸ (isClosed_poincareSection cr3bpCoordXCLM μ).preimage continuous_subtype_val,
    hpre2 ▸ (isClosed_poincareSection cr3bpCoordXCLM (μ - 1)).preimage continuous_subtype_val,
    hpre3 ▸ (isClosed_poincareSection cr3bpCoordYCLM 0).preimage continuous_subtype_val⟩

@[simp, grind =] theorem cr3bpCoordXCLM_cr3bpField (μ A₁ A₂ : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    cr3bpCoordXCLM (cr3bpField μ A₁ A₂ z) = z.2 0 := rfl

@[simp, grind =] theorem cr3bpCoordYCLM_cr3bpField (μ A₁ A₂ : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    cr3bpCoordYCLM (cr3bpField μ A₁ A₂ z) = z.2 1 := rfl

/-- Transversality equivalence on $\Sigma_1, \Sigma_2, \Sigma_3$: positive and negative
transversality of $X$ reduce to $v_x > 0$ ($v_x < 0$) on $\Sigma_1, \Sigma_2$ and $v_y > 0$
($v_y < 0$) on $\Sigma_3$. -/
theorem cr3bpSection_transverse_iff (μ A₁ A₂ : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
    (hz : z.1 ∈ collisionFreeDomain μ) :
    (IsPosTransverseTo cr3bpCoordXCLM.toLinearMap μ (cr3bpField μ A₁ A₂) z ↔
        z ∈ cr3bpSection₁ μ ∧ 0 < z.2 0) ∧
      (IsNegTransverseTo cr3bpCoordXCLM.toLinearMap μ (cr3bpField μ A₁ A₂) z ↔
        z ∈ cr3bpSection₁ μ ∧ z.2 0 < 0) ∧
      (IsPosTransverseTo cr3bpCoordXCLM.toLinearMap (μ - 1) (cr3bpField μ A₁ A₂) z ↔
        z ∈ cr3bpSection₂ μ ∧ 0 < z.2 0) ∧
      (IsNegTransverseTo cr3bpCoordXCLM.toLinearMap (μ - 1) (cr3bpField μ A₁ A₂) z ↔
        z ∈ cr3bpSection₂ μ ∧ z.2 0 < 0) ∧
      (IsPosTransverseTo cr3bpCoordYCLM.toLinearMap 0 (cr3bpField μ A₁ A₂) z ↔
        z ∈ cr3bpSection₃ μ ∧ 0 < z.2 1) ∧
      (IsNegTransverseTo cr3bpCoordYCLM.toLinearMap 0 (cr3bpField μ A₁ A₂) z ↔
        z ∈ cr3bpSection₃ μ ∧ z.2 1 < 0) := by
  simp [hz, mem_cr3bpSection₁_iff, mem_cr3bpSection₂_iff, mem_cr3bpSection₃_iff]

/-- Transverse crossings of $\Sigma_1, \Sigma_2, \Sigma_3$ along any differentiable trajectory of
`PaperLib.Dynamics.cr3bpField` are locally isolated in time. -/
theorem eventually_notMem_cr3bpSections_nhdsNE {μ A₁ A₂ : ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)} {t₀ : ℝ}
    (hγ : HasDerivAt γ (cr3bpField μ A₁ A₂ (γ t₀)) t₀) :
    ((γ t₀ ∈ cr3bpSection₁ μ ∧ (γ t₀).2 0 ≠ 0) → ∀ᶠ t in 𝓝[≠] t₀, γ t ∉ cr3bpSection₁ μ) ∧
      ((γ t₀ ∈ cr3bpSection₂ μ ∧ (γ t₀).2 0 ≠ 0) → ∀ᶠ t in 𝓝[≠] t₀, γ t ∉ cr3bpSection₂ μ) ∧
      ((γ t₀ ∈ cr3bpSection₃ μ ∧ (γ t₀).2 1 ≠ 0) → ∀ᶠ t in 𝓝[≠] t₀, γ t ∉ cr3bpSection₃ μ) := by
  refine ⟨fun ⟨hmem, hv⟩ ↦ ?_, fun ⟨hmem, hv⟩ ↦ ?_, fun ⟨hmem, hv⟩ ↦ ?_⟩
  · have htr : IsTransverseTo cr3bpCoordXCLM.toLinearMap μ (cr3bpField μ A₁ A₂) (γ t₀) := by
      rw [isTransverseTo_iff]; exact ⟨(mem_cr3bpSection₁_iff.mp hmem).1, by simpa using hv⟩
    filter_upwards [eventually_notMem_poincareSection_nhdsNE_of_isTransverseTo hγ htr] with t ht
    intro hm; exact ht (by simpa using (mem_cr3bpSection₁_iff.mp hm).1)
  · have htr : IsTransverseTo cr3bpCoordXCLM.toLinearMap (μ - 1) (cr3bpField μ A₁ A₂) (γ t₀) := by
      rw [isTransverseTo_iff]; exact ⟨(mem_cr3bpSection₂_iff.mp hmem).1, by simpa using hv⟩
    filter_upwards [eventually_notMem_poincareSection_nhdsNE_of_isTransverseTo hγ htr] with t ht
    intro hm; exact ht (by simpa using (mem_cr3bpSection₂_iff.mp hm).1)
  · have htr : IsTransverseTo cr3bpCoordYCLM.toLinearMap 0 (cr3bpField μ A₁ A₂) (γ t₀) := by
      rw [isTransverseTo_iff]; exact ⟨(mem_cr3bpSection₃_iff.mp hmem).1, by simpa using hv⟩
    filter_upwards [eventually_notMem_poincareSection_nhdsNE_of_isTransverseTo hγ htr] with t ht
    intro hm; exact ht (by simpa using (mem_cr3bpSection₃_iff.mp hm).1)

/-- Intermediate-value crossings of $\Sigma_1, \Sigma_2, \Sigma_3$ for any collision-free continuous
curve connecting opposite sides of $x = \mu$, $x = \mu - 1$, or $y = 0$. -/
theorem exists_mem_cr3bpSection_Icc {μ a b : ℝ} (hab : a ≤ b)
    {γ : ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)}
    (hγ : ContinuousOn γ (Icc a b)) (hdom : ∀ t ∈ Icc a b, (γ t).1 ∈ collisionFreeDomain μ) :
    (μ ∈ uIcc ((γ a).1 0) ((γ b).1 0) → ∃ t ∈ Icc a b, γ t ∈ cr3bpSection₁ μ) ∧
      (μ - 1 ∈ uIcc ((γ a).1 0) ((γ b).1 0) → ∃ t ∈ Icc a b, γ t ∈ cr3bpSection₂ μ) ∧
      ((0 : ℝ) ∈ uIcc ((γ a).1 1) ((γ b).1 1) → ∃ t ∈ Icc a b, γ t ∈ cr3bpSection₃ μ) := by
  refine ⟨fun hc ↦ ?_, fun hc ↦ ?_, fun hc ↦ ?_⟩
  · obtain ⟨t, ht, hmem⟩ := exists_mem_poincareSection_Icc cr3bpCoordXCLM hab hγ hc
    exact ⟨t, ht, mem_cr3bpSection₁_iff.mpr ⟨hmem, hdom t ht⟩⟩
  · obtain ⟨t, ht, hmem⟩ := exists_mem_poincareSection_Icc cr3bpCoordXCLM hab hγ hc
    exact ⟨t, ht, mem_cr3bpSection₂_iff.mpr ⟨hmem, hdom t ht⟩⟩
  · obtain ⟨t, ht, hmem⟩ := exists_mem_poincareSection_Icc cr3bpCoordYCLM hab hγ hc
    exact ⟨t, ht, mem_cr3bpSection₃_iff.mpr ⟨hmem, hdom t ht⟩⟩

/-- Involution action of `PaperLib.Dynamics.xzSymmetry` on $\Sigma_1, \Sigma_2, \Sigma_3$, signed
crossing halves, and the fixed locus $\mathrm{Fix}(\mathcal{S}) = \Sigma_3 \cap \{v_x = v_z = 0\}$.
-/
theorem xzSymmetry_cr3bpSections_and_fix (μ c : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    (xzSymmetry ''
        (poincareSection cr3bpCoordXCLM.toLinearMap c ∩
          (collisionFreeDomain μ ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin 3))))) =
        poincareSection cr3bpCoordXCLM.toLinearMap c ∩
          (collisionFreeDomain μ ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin 3))))) ∧
      (xzSymmetry '' cr3bpSection₁ μ = cr3bpSection₁ μ) ∧
      (xzSymmetry '' cr3bpSection₂ μ = cr3bpSection₂ μ) ∧
      (xzSymmetry '' cr3bpSection₃ μ = cr3bpSection₃ μ) ∧
      ((xzSymmetry z ∈ cr3bpSection₁ μ ∧ 0 < (xzSymmetry z).2 0) ↔
        (z ∈ cr3bpSection₁ μ ∧ z.2 0 < 0)) ∧
      ((xzSymmetry z ∈ cr3bpSection₂ μ ∧ 0 < (xzSymmetry z).2 0) ↔
        (z ∈ cr3bpSection₂ μ ∧ z.2 0 < 0)) ∧
      ((xzSymmetry z ∈ cr3bpSection₃ μ ∧ 0 < (xzSymmetry z).2 1) ↔
        (z ∈ cr3bpSection₃ μ ∧ 0 < z.2 1)) ∧
      (xzSymmetry z = z ↔ z.1 1 = 0 ∧ z.2 0 = 0 ∧ z.2 2 = 0) := by
  have hx_pres : ∀ d : ℝ,
      xzSymmetry ''
          (poincareSection cr3bpCoordXCLM.toLinearMap d ∩
            (collisionFreeDomain μ ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin 3))))) =
        poincareSection cr3bpCoordXCLM.toLinearMap d ∩
          (collisionFreeDomain μ ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin 3)))) := by
    intro d; ext w; constructor
    · rintro ⟨u, ⟨hu_x, hu_d, _⟩, rfl⟩
      exact ⟨by simpa [mem_poincareSection_iff] using hu_x,
        mem_collisionFreeDomain_xzSymmetryPos_iff.mpr hu_d, trivial⟩
    · rintro ⟨hw_x, hw_d, _⟩
      exact ⟨xzSymmetry w, ⟨by simpa [mem_poincareSection_iff] using hw_x,
        mem_collisionFreeDomain_xzSymmetryPos_iff.mpr hw_d, trivial⟩, xzSymmetry_involutive w⟩
  have h3_pres : xzSymmetry '' cr3bpSection₃ μ = cr3bpSection₃ μ := by
    ext w; constructor
    · rintro ⟨u, hu, rfl⟩
      rw [mem_cr3bpSection₃_iff] at hu ⊢
      exact ⟨by simp [hu.1], mem_collisionFreeDomain_xzSymmetryPos_iff.mpr hu.2⟩
    · intro hw
      rw [mem_cr3bpSection₃_iff] at hw
      exact ⟨xzSymmetry w, mem_cr3bpSection₃_iff.mpr ⟨by simp [hw.1],
        mem_collisionFreeDomain_xzSymmetryPos_iff.mpr hw.2⟩, xzSymmetry_involutive w⟩
  have hfix : xzSymmetry z = z ↔ z.1 1 = 0 ∧ z.2 0 = 0 ∧ z.2 2 = 0 := by
    constructor
    · intro h
      have h1 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦ w.1 1) h
      have hv0 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦ w.2 0) h
      have hv2 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦ w.2 2) h
      simp only [xzSymmetry_fst, xzSymmetry_snd, PiLp.neg_apply, xzSymmetryPos_zero,
        xzSymmetryPos_one, xzSymmetryPos_two] at h1 hv0 hv2
      exact ⟨by linarith, by linarith, by linarith⟩
    · rintro ⟨hy, hv0, hv2⟩
      refine Prod.ext (PiLp.ext ((forall_fin_three_sym _).mpr ⟨rfl, ?_, rfl⟩))
        (PiLp.ext ((forall_fin_three_sym _).mpr ⟨?_, ?_, ?_⟩))
      · simp [hy]
      · simp [hv0]
      · simp
      · simp [hv2]
  have hdom_iff : xzSymmetryPos z.1 ∈ collisionFreeDomain μ ↔ z.1 ∈ collisionFreeDomain μ :=
    mem_collisionFreeDomain_xzSymmetryPos_iff
  refine ⟨hx_pres c, ?_, ?_, h3_pres, ?_, ?_, ?_, hfix⟩
  · simpa only [cr3bpSection₁_def] using hx_pres μ
  · simpa only [cr3bpSection₂_def] using hx_pres (μ - 1)
  · rw [mem_cr3bpSection₁_iff, mem_cr3bpSection₁_iff, xzSymmetry_fst, xzSymmetry_snd,
      xzSymmetryPos_zero, PiLp.neg_apply, xzSymmetryPos_zero, hdom_iff, Right.neg_pos_iff]
  · rw [mem_cr3bpSection₂_iff, mem_cr3bpSection₂_iff, xzSymmetry_fst, xzSymmetry_snd,
      xzSymmetryPos_zero, PiLp.neg_apply, xzSymmetryPos_zero, hdom_iff, Right.neg_pos_iff]
  · rw [mem_cr3bpSection₃_iff, mem_cr3bpSection₃_iff, xzSymmetry_fst, xzSymmetry_snd,
      xzSymmetryPos_one, PiLp.neg_apply, xzSymmetryPos_one, neg_eq_zero, neg_neg, hdom_iff]

end PoincareSections

/-! ### 2. Asymptotic connections, inverse transfers, and symmetric crossing uniqueness -/

section ConnectionsAndUniqueness

/-- Point-to-set Euclidean distance `Metric.infDist` is invariant under `xzSymmetry`. -/
lemma infDist_xzSymmetry (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
    (A : Set (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))) :
    Metric.infDist (xzSymmetry z) (xzSymmetry '' A) = Metric.infDist z A :=
  Metric.infDist_image xzSymmetry.isometry

/-- Equilibrium state $(\mathbf{r}, \mathbf{0}) \in \mathbb{R}^3 \times \mathbb{R}^3$. -/
@[expose] def equilState (r : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) := (r, 0)

@[simp, grind =] lemma equilState_fst (r : EuclideanSpace ℝ (Fin 3)) : (equilState r).1 = r := rfl

@[simp, grind =] lemma equilState_snd (r : EuclideanSpace ℝ (Fin 3)) : (equilState r).2 = 0 := rfl

private lemma xzSymmetry_equilState_of_y_zero {r : EuclideanSpace ℝ (Fin 3)} (hy : r 1 = 0) :
    xzSymmetry (equilState r) = equilState r := by
  refine Prod.ext (PiLp.ext ((forall_fin_three_sym _).mpr ⟨rfl, ?_, rfl⟩))
    (PiLp.ext ((forall_fin_three_sym _).mpr ⟨by simp, by simp, by simp⟩))
  simp [equilState, hy]

@[simp, grind =] theorem xzSymmetry_equilState_collinearL1 (μ A₁ A₂ : ℝ) :
    xzSymmetry (equilState (collinearL1 μ A₁ A₂)) = equilState (collinearL1 μ A₁ A₂) :=
  xzSymmetry_equilState_of_y_zero (collinearL1_one μ A₁ A₂)

@[simp, grind =] theorem xzSymmetry_equilState_collinearL2 (μ A₁ A₂ : ℝ) :
    xzSymmetry (equilState (collinearL2 μ A₁ A₂)) = equilState (collinearL2 μ A₁ A₂) :=
  xzSymmetry_equilState_of_y_zero (collinearL2_one μ A₁ A₂)

@[simp, grind =] theorem xzSymmetry_equilState_collinearL3 (μ A₁ A₂ : ℝ) :
    xzSymmetry (equilState (collinearL3 μ A₁ A₂)) = equilState (collinearL3 μ A₁ A₂) :=
  xzSymmetry_equilState_of_y_zero (collinearL3_one μ A₁ A₂)

@[simp, grind =] theorem xzSymmetry_equilState_triangularL4 (μ A₁ A₂ : ℝ) :
    xzSymmetry (equilState (triangularL4 μ A₁ A₂)) = equilState (triangularL5 μ A₁ A₂) := by
  refine Prod.ext (PiLp.ext ((forall_fin_three_sym _).mpr ⟨by simp [equilState],
      by simp [equilState], by simp [equilState]⟩))
    (PiLp.ext ((forall_fin_three_sym _).mpr ⟨by simp, by simp, by simp⟩))

/-- Global collision-free asymptotic heteroclinic connection from $A_-$ ($t \to -\infty$) to $A_+$
($t \to +\infty$) under the $J_2$-CR3BP flow. -/
@[expose] def IsAsymptoticConnection (μ A₁ A₂ : ℝ)
    (A_neg A_pos : Set (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)))
    (γ : ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) : Prop :=
  (∀ t : ℝ, (γ t).1 ∈ collisionFreeDomain μ) ∧
    (∀ t : ℝ, HasDerivAt γ (cr3bpField μ A₁ A₂ (γ t)) t) ∧
    Tendsto (fun t ↦ Metric.infDist (γ t) A_neg) atBot (𝓝 0) ∧
    Tendsto (fun t ↦ Metric.infDist (γ t) A_pos) atTop (𝓝 0)

/-- Global collision-free asymptotic homoclinic connection to $A$ (not wholly contained in $A$). -/
@[expose] def IsHomoclinicConnection (μ A₁ A₂ : ℝ)
    (A : Set (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)))
    (γ : ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) : Prop :=
  IsAsymptoticConnection μ A₁ A₂ A A γ ∧ ∃ t : ℝ, γ t ∉ A

lemma isAsymptoticConnection_def (μ A₁ A₂ : ℝ)
    (A_neg A_pos : Set (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)))
    (γ : ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    IsAsymptoticConnection μ A₁ A₂ A_neg A_pos γ =
      ((∀ t : ℝ, (γ t).1 ∈ collisionFreeDomain μ) ∧
        (∀ t : ℝ, HasDerivAt γ (cr3bpField μ A₁ A₂ (γ t)) t) ∧
        Tendsto (fun t ↦ Metric.infDist (γ t) A_neg) atBot (𝓝 0) ∧
        Tendsto (fun t ↦ Metric.infDist (γ t) A_pos) atTop (𝓝 0)) := rfl

lemma isHomoclinicConnection_def (μ A₁ A₂ : ℝ)
    (A : Set (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)))
    (γ : ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    IsHomoclinicConnection μ A₁ A₂ A γ =
      (IsAsymptoticConnection μ A₁ A₂ A A γ ∧ ∃ t : ℝ, γ t ∉ A) := rfl

/-- **Involution-induced inverse transfers**: $\boldsymbol{\gamma}$ is an asymptotic connection
from $A_-$ to $A_+$ iff $t \mapsto \mathcal{S}(\boldsymbol{\gamma}(-t))$ is an asymptotic
connection from $\mathcal{S}(A_+)$ to $\mathcal{S}(A_-)$. -/
theorem isAsymptoticConnection_xzSymmetry_neg_iff {μ A₁ A₂ : ℝ}
    {A_neg A_pos : Set (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))}
    {γ : ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)} :
    IsAsymptoticConnection μ A₁ A₂ A_neg A_pos γ ↔
      IsAsymptoticConnection μ A₁ A₂ (xzSymmetry '' A_pos) (xzSymmetry '' A_neg)
        (fun t ↦ xzSymmetry (γ (-t))) := by
  have forward : ∀ (B_neg B_pos : Set (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)))
      (w : ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)),
      IsAsymptoticConnection μ A₁ A₂ B_neg B_pos w →
      IsAsymptoticConnection μ A₁ A₂ (xzSymmetry '' B_pos) (xzSymmetry '' B_neg)
        (fun t ↦ xzSymmetry (w (-t))) := by
    intro B_neg B_pos w ⟨hdom, hsol, hbot, htop⟩
    have hsol' : ∀ t ∈ (-univ : Set ℝ), HasDerivWithinAt (fun s ↦ xzSymmetry (w (-s)))
        (cr3bpField μ A₁ A₂ (xzSymmetry (w (-t)))) (-univ) t :=
      hasDerivWithinAt_cr3bp_xzSymmetry_neg_iff.mp fun t _ ↦ (hsol t).hasDerivWithinAt
    refine ⟨fun t ↦ mem_collisionFreeDomain_xzSymmetryPos_iff.mpr (hdom (-t)), fun t ↦ ?_, ?_, ?_⟩
    · have ht := hsol' t (by simp)
      rwa [neg_univ, hasDerivWithinAt_univ] at ht
    · simpa only [Function.comp_def, infDist_xzSymmetry] using htop.comp tendsto_neg_atBot_atTop
    · simpa only [Function.comp_def, infDist_xzSymmetry] using hbot.comp tendsto_neg_atTop_atBot
  refine ⟨forward A_neg A_pos γ, fun hrev ↦ ?_⟩
  have h1 := forward (xzSymmetry '' A_pos) (xzSymmetry '' A_neg) (fun t ↦ xzSymmetry (γ (-t))) hrev
  have himg : ∀ S : Set (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)),
      xzSymmetry '' (xzSymmetry '' S) = S := fun S ↦ by
    ext x; constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; simpa only [xzSymmetry_involutive] using ha
    · intro hx; exact ⟨xzSymmetry x, ⟨x, hx, rfl⟩, xzSymmetry_involutive x⟩
  have hcur : (fun t ↦ xzSymmetry (xzSymmetry (γ (- -t)))) = γ := by
    funext t; simp
  rwa [himg A_neg, himg A_pos, hcur] at h1

theorem isHomoclinicConnection_xzSymmetry_neg_iff {μ A₁ A₂ : ℝ}
    {A : Set (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))}
    (hA : xzSymmetry '' A = A)
    {γ : ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)} :
    IsHomoclinicConnection μ A₁ A₂ A γ ↔
      IsHomoclinicConnection μ A₁ A₂ A (fun t ↦ xzSymmetry (γ (-t))) := by
  rw [isHomoclinicConnection_def, isHomoclinicConnection_def,
    isAsymptoticConnection_xzSymmetry_neg_iff, hA]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨t, ht⟩
    refine ⟨-t, fun hmem ↦ ht ?_⟩
    have hin : xzSymmetry (xzSymmetry (γ (- -t))) ∈ xzSymmetry '' A := ⟨_, hmem, rfl⟩
    simpa [hA] using hin
  · rintro ⟨t, ht⟩
    refine ⟨-t, fun hmem ↦ ht ?_⟩
    have hin : xzSymmetry (γ (-t)) ∈ xzSymmetry '' A := ⟨γ (-t), hmem, rfl⟩
    rw [hA] at hin
    simpa only [neg_neg] using hin

private lemma contDiffOn_effPotentialGrad (μ A₁ A₂ : ℝ) :
    ContDiffOn ℝ ⊤ (effPotentialGrad μ A₁ A₂) (collisionFreeDomain μ) := by
  have hfderiv : ContDiffOn ℝ ⊤ (fderiv ℝ (effPotential μ A₁ A₂)) (collisionFreeDomain μ) :=
    (contDiffOn_effPotential μ A₁ A₂).fderiv_of_isOpen (isOpen_collisionFreeDomain μ) (by simp)
  have hmap :=
    ((toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm.toContinuousLinearEquiv.toContinuousLinearMap
      |>.contDiff.comp_contDiffOn hfderiv : ContDiffOn ℝ ⊤
        (fun r ↦ (toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm (fderiv ℝ (effPotential μ A₁ A₂) r))
        (collisionFreeDomain μ))
  refine hmap.congr fun r hr ↦ ?_
  dsimp only [Function.comp_def]
  rw [(hasGradientAt_effPotential (A₁ := A₁) (A₂ := A₂) hr).hasFDerivAt.fderiv]
  exact ((toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm_apply_apply _).symm

private lemma contDiffOn_cr3bpField (μ A₁ A₂ : ℝ) :
    ContDiffOn ℝ ⊤ (cr3bpField μ A₁ A₂)
      (collisionFreeDomain μ ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin 3)))) := by
  let fstCLM := ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))
  let sndCLM := ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))
  have h1 : ContDiffOn ℝ ⊤ fstCLM
      (collisionFreeDomain μ ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin 3)))) :=
    fstCLM.contDiff.contDiffOn
  have h2 : ContDiffOn ℝ ⊤ sndCLM
      (collisionFreeDomain μ ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin 3)))) :=
    sndCLM.contDiff.contDiffOn
  have hg : ContDiffOn ℝ ⊤ (fun z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      effPotentialGrad μ A₁ A₂ z.1)
      (collisionFreeDomain μ ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin 3)))) :=
    (contDiffOn_effPotentialGrad μ A₁ A₂).comp h1 (fun _ hz ↦ hz.1)
  let c₁ : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1).smulRight (EuclideanSpace.single 0 (1 : ℝ))
  let c₂ : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).smulRight (EuclideanSpace.single 1 (1 : ℝ))
  let corCLM := ((2 * oblateMeanMotion A₁ A₂) • (c₁ - c₂)).comp sndCLM
  have hcor : ContDiffOn ℝ ⊤ corCLM
      (collisionFreeDomain μ ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin 3)))) :=
    corCLM.contDiff.contDiffOn
  refine (h2.prodMk (hcor.add hg)).congr fun z _ ↦ ?_
  refine Prod.ext rfl (PiLp.ext ((forall_fin_three_sym _).mpr ⟨?_, ?_, ?_⟩)) <;>
    simp [cr3bpField_def, corCLM, c₁, c₂, sndCLM, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]

/-- **Symmetric crossing uniqueness via Picard–Lindelöf / Grönwall**: if $\boldsymbol{\gamma}$
is a global collision-free integral curve of $X$ crossing $\mathrm{Fix}(\mathcal{S})$ at $t_0$,
then $\boldsymbol{\gamma}(2t_0 - t) = \mathcal{S}(\boldsymbol{\gamma}(t))$ for all
$t \in \mathbb{R}$. -/
theorem eq_xzSymmetry_symm_time_of_mem_fix {μ A₁ A₂ t₀ : ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)}
    (hdom : ∀ t : ℝ, (γ t).1 ∈ collisionFreeDomain μ)
    (hsol : ∀ t : ℝ, HasDerivAt γ (cr3bpField μ A₁ A₂ (γ t)) t)
    (hfix : xzSymmetry (γ t₀) = γ t₀) (t : ℝ) :
    γ (2 * t₀ - t) = xzSymmetry (γ t) := by
  let γ_hat : ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
    fun s ↦ xzSymmetry (γ (2 * t₀ - s))
  have hsol_hat : ∀ s : ℝ, HasDerivAt γ_hat (cr3bpField μ A₁ A₂ (γ_hat s)) s := by
    intro s
    have haff : HasDerivAt (fun u : ℝ ↦ 2 * t₀ - u) (-1) s := by
      simpa using (hasDerivAt_id s).const_sub (2 * t₀)
    have hcomp : HasDerivAt (fun u ↦ γ (2 * t₀ - u))
        (-(cr3bpField μ A₁ A₂ (γ (2 * t₀ - s)))) s := by
      simpa only [Function.comp_def, neg_smul, one_smul] using (hsol (2 * t₀ - s)).scomp s haff
    have hlin :=
      xzSymmetry.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s hcomp
    refine hlin.congr_deriv ?_
    change xzSymmetry (-(cr3bpField μ A₁ A₂ (γ (2 * t₀ - s)))) =
      cr3bpField μ A₁ A₂ (xzSymmetry (γ (2 * t₀ - s)))
    rw [map_neg, cr3bpField_xzSymmetry]
  have hcont : Continuous γ := continuous_iff_continuousAt.mpr fun s ↦ (hsol s).continuousAt
  have hcont_hat : Continuous γ_hat :=
    continuous_iff_continuousAt.mpr fun s ↦ (hsol_hat s).continuousAt
  let S : Set ℝ := {s : ℝ | γ s = γ_hat s}
  have ht0 : t₀ ∈ S := by
    change γ t₀ = xzSymmetry (γ (2 * t₀ - t₀))
    rw [show 2 * t₀ - t₀ = t₀ by ring, hfix]
  have hclosed : IsClosed S := isClosed_eq hcont hcont_hat
  have hopen : IsOpen S := by
    rw [Metric.isOpen_iff]
    intro s hs
    have hs_eq : γ s = γ_hat s := hs
    have hs_mem : γ s ∈ collisionFreeDomain μ ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin 3))) :=
      ⟨hdom s, trivial⟩
    have hopen_dom :
        IsOpen (collisionFreeDomain μ ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin 3)))) :=
      (isOpen_collisionFreeDomain μ).prod isOpen_univ
    have hc1 : ContDiffAt ℝ 1 (cr3bpField μ A₁ A₂) (γ s) :=
      ((contDiffOn_cr3bpField μ A₁ A₂).contDiffAt (hopen_dom.mem_nhds hs_mem)).of_le (by simp)
    obtain ⟨K, U, hU, hLip⟩ := hc1.exists_lipschitzOnWith
    have hU_hat : U ∈ 𝓝 (γ_hat s) := by rwa [← hs_eq]
    have hnhds : γ ⁻¹' U ∩ γ_hat ⁻¹' U ∈ 𝓝 s :=
      Filter.inter_mem (hcont.continuousAt.preimage_mem_nhds hU)
        (hcont_hat.continuousAt.preimage_mem_nhds hU_hat)
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp hnhds
    refine ⟨δ / 2, half_pos hδ_pos, fun u hu ↦ ?_⟩
    have hsub_ball : Icc (s - δ / 2) (s + δ / 2) ⊆ Metric.ball s δ := fun v hv ↦ by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hv.1, hv.2]
    have hmem_U : ∀ v ∈ Icc (s - δ / 2) (s + δ / 2), γ v ∈ U ∧ γ_hat v ∈ U :=
      fun v hv ↦ hball (hsub_ball hv)
    rcases le_total s u with hsu | hus
    · have hdist := dist_le_of_trajectories_ODE_of_mem
        (v := fun _ ↦ cr3bpField μ A₁ A₂) (s := fun _ ↦ U) (K := K) (a := s) (b := s + δ / 2)
        (δ := 0) (fun _ _ ↦ hLip) hcont.continuousOn (fun v _ ↦ (hsol v).hasDerivWithinAt)
        (fun v hv ↦ (hmem_U v ⟨by linarith [hv.1], hv.2.le⟩).1)
        hcont_hat.continuousOn (fun v _ ↦ (hsol_hat v).hasDerivWithinAt)
        (fun v hv ↦ (hmem_U v ⟨by linarith [hv.1], hv.2.le⟩).2)
        (by rw [hs_eq, dist_self]) u ⟨hsu, by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hu; linarith [hu.2]⟩
      rw [zero_mul, dist_le_zero] at hdist
      exact hdist
    · have hf_rev : ∀ v, HasDerivAt (fun w ↦ γ (-w)) (-cr3bpField μ A₁ A₂ (γ (-v))) v :=
        fun v ↦ by
          simpa only [Function.comp_def, neg_smul, one_smul] using
            (hsol (-v)).scomp v (hasDerivAt_neg v)
      have hg_rev : ∀ v, HasDerivAt (fun w ↦ γ_hat (-w)) (-cr3bpField μ A₁ A₂ (γ_hat (-v))) v :=
        fun v ↦ by
          simpa only [Function.comp_def, neg_smul, one_smul] using
            (hsol_hat (-v)).scomp v (hasDerivAt_neg v)
      have hdist := dist_le_of_trajectories_ODE_of_mem
        (f := fun w ↦ γ (-w)) (g := fun w ↦ γ_hat (-w))
        (v := fun _ z ↦ -cr3bpField μ A₁ A₂ z) (s := fun _ ↦ U) (K := K)
        (a := -s) (b := -s + δ / 2) (δ := 0)
        (fun _ _ ↦ hLip.neg) (hcont.comp continuous_neg).continuousOn
        (fun v _ ↦ (hf_rev v).hasDerivWithinAt)
        (fun v hv ↦ (hmem_U (-v) ⟨by linarith [hv.2], by linarith [hv.1]⟩).1)
        (hcont_hat.comp continuous_neg).continuousOn
        (fun v _ ↦ (hg_rev v).hasDerivWithinAt)
        (fun v hv ↦ (hmem_U (-v) ⟨by linarith [hv.2], by linarith [hv.1]⟩).2)
        (by rw [neg_neg, hs_eq, dist_self]) (-u) ⟨by linarith, by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hu; linarith [hu.1]⟩
      rw [zero_mul, dist_le_zero, neg_neg] at hdist
      exact hdist
  have hclopen : IsClopen S := ⟨hclosed, hopen⟩
  have hS_univ : S = Set.univ := hclopen.eq_univ ⟨t₀, ht0⟩
  have heq_sub : γ (2 * t₀ - t) = xzSymmetry (γ (2 * t₀ - (2 * t₀ - t))) := by
    have hm : 2 * t₀ - t ∈ S := hS_univ ▸ trivial
    exact hm
  have hsub : 2 * t₀ - (2 * t₀ - t) = t := by ring
  rwa [hsub] at heq_sub

/-- Concrete Poincaré-section crossing witness between $L_2$ and $L_1$ across $\Sigma_2$. -/
private theorem witness_cr3bpSection_crossing {μ A₁ A₂ : ℝ} (hμ₀ : 0 < μ) (hμ₁ : μ < 1)
    (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) :
    let γ : ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) := fun s ↦
      ((1 - s) • (collinearL2 μ A₁ A₂ + WithLp.toLp 2 ![0, 1, 0]) +
        s • (collinearL1 μ A₁ A₂ + WithLp.toLp 2 ![0, 1, 0]), 0)
    ∃ t ∈ Icc (0 : ℝ) 1, γ t ∈ cr3bpSection₂ μ := by
  intro γ
  have hcont : ContinuousOn γ (Icc 0 1) := by fun_prop
  have hdom : ∀ t ∈ Icc (0 : ℝ) 1, (γ t).1 ∈ collisionFreeDomain μ := fun t _ ↦ by
    rw [mem_collisionFreeDomain_iff]
    refine ⟨?_, ?_⟩ <;> intro h <;>
      · have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) h
        simp only [γ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, collinearL2_one,
          collinearL1_one, Matrix.cons_val_one, Matrix.cons_val_zero, zero_add, primaryOne_one,
          primaryTwo_one] at h1
        linarith
  have hL2 := collinearL2_lt_primaryTwo hμ₀ hμ₁ hA₁ hA₂
  have hL1 := primaryTwo_lt_collinearL1 hμ₀ hμ₁ hA₁ hA₂
  rw [primaryTwo_zero] at hL2 hL1
  have huIcc : μ - 1 ∈ uIcc ((γ 0).1 0) ((γ 1).1 0) := by
    have h0 : (γ 0).1 0 = (collinearL2 μ A₁ A₂) 0 := by simp [γ]
    have h1 : (γ 1).1 0 = (collinearL1 μ A₁ A₂) 0 := by simp [γ]
    rw [h0, h1, uIcc_of_le (hL2.trans hL1).le]
    exact ⟨hL2.le, hL1.le⟩
  exact (exists_mem_cr3bpSection_Icc (by norm_num) hcont hdom).2.1 huIcc

end ConnectionsAndUniqueness

end PaperLib.Dynamics
