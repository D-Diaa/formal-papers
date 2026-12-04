module

public import PaperLib.Analysis.StokesOseenExterior.ResolventSpaces

import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Function.Holder
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Exterior Obstacle Geometry, Radially Weighted $L^q_\alpha$ Spaces, and Oseen Regularity Spaces

This module develops exterior obstacle domain geometry, radially weighted Lebesgue spaces
$L^q_\alpha(G; F)$ with weight $\rho(x)^\alpha = (1 + \|x\|)^\alpha$, divergence-free test fields
and solenoidal spaces $L^q_\sigma(G)$ and $L^q_{\alpha,\sigma}(G)$ (including weak divergence
vanishing and normal trace vanishing via integration by parts and Hölder's inequality), and the
weighted Oseen spatial regularity spaces $Y_q(G)$, $Z_{q,\alpha}(G)$, and $Z_q(G)$, together with
non-degenerate positive and negative witnesses.

## Main declarations

* `OseenEvolution.IsExteriorObstacleDomain`, `OseenEvolution.exteriorTrunc`,
  `OseenEvolution.exteriorShell`: exterior $C^{1,1}$ obstacle domains $D \subset \mathbb{R}^3$
  satisfying $D^c \subseteq B(0, 1)$, truncated domains $D_R$, and exterior shells $D_{R_2}
  \setminus
  \overline{D_{R_1}}$, with spherical shell inclusion and positive/negative domain witnesses.
* `OseenEvolution.weightPow`, `OseenEvolution.weightedField`, `OseenEvolution.MemWeightedLp`,
  `OseenEvolution.weightedLpNorm`: radial power weight $(1 + \|x\|)^\alpha$, weighted field
  $(1 + \|x\|)^\alpha u(x)$, weighted $L^q_\alpha(G; F)$ membership and norm, exponent
  monotonicity, unweighted $L^q$ embedding, domain monotonicity, and bounded-domain inclusion.
* `OseenEvolution.IsSmoothCompactSolenoidalTestOn`, `OseenEvolution.MemSolenoidalLp`,
  `OseenEvolution.MemWeightedSolenoidalLp`: smooth compactly supported solenoidal test fields
  $C_{c,\sigma}^\infty(G)$, completion $L^q_\sigma(G)$, weak divergence and normal trace vanishing
  `OseenEvolution.MemSolenoidalLp.integral_inner_grad_eq_zero`, and weighted solenoidal spaces
  $L^q_{\alpha,\sigma}(G)$.
* `OseenEvolution.MemOseenWeightedY`, `OseenEvolution.oseenWeightedYNorm`,
  `OseenEvolution.MemOseenWeightedOrderZ`, `OseenEvolution.oseenWeightedOrderZNorm`,
  `OseenEvolution.MemOseenWeightedZ`, `OseenEvolution.oseenWeightedZNorm`: weighted second-order
  and first-order Oseen velocity spaces $Y_q(G)$, $Z_{q,\alpha}(G)$, and $Z_q(G)$, embedding
  $Y_q(G) \hookrightarrow Z_q(G)$, and smooth solenoidal test-field membership.
* Positive and negative non-degeneracy witnesses
  (`OseenEvolution.exists_not_ae_zero_memOseenWeightedY`,
  `OseenEvolution.exists_not_ae_zero_memWeightedSolenoidalLp`,
  `OseenEvolution.not_memWeightedLp_const_e0_univ`,
  `OseenEvolution.not_memSolenoidalLp_const_e0_exterior`,
  `OseenEvolution.not_hasZeroDirichletTraceOn_const_e0_ball`,
  `OseenEvolution.not_memSolenoidalLp_grad_bump`).
-/

public section

namespace OseenEvolution

open Filter MeasureTheory Metric Set TauCeti.PDE TopologicalSpace
open scoped ContDiff ENNReal Topology

/-! ### Exterior Obstacle Domain Geometry -/

section ExteriorObstacleGeometry

/-- An exterior obstacle domain $D \subseteq \mathbb{R}^3$ is an exterior $C^{1,1}$ domain whose
compact obstacle complement $D^c$ lies strictly inside the open unit ball $B(0, 1)$. -/
def IsExteriorObstacleDomain (D : Set Euclid3) : Prop :=
  TauCeti.PDE.IsExteriorCkHolderDomain 1 1 D ∧ Dᶜ ⊆ ball 0 1

/-- Unfolding characterization of `IsExteriorObstacleDomain`. -/
@[simp, grind =]
theorem isExteriorObstacleDomain_iff {D : Set Euclid3} :
    IsExteriorObstacleDomain D ↔
      TauCeti.PDE.IsExteriorCkHolderDomain 1 1 D ∧ Dᶜ ⊆ ball 0 1 :=
  Iff.rfl

/-- Every exterior obstacle domain is an exterior $C^{1,1}$ domain. -/
theorem IsExteriorObstacleDomain.isExteriorCkHolderDomain {D : Set Euclid3}
    (h : IsExteriorObstacleDomain D) : TauCeti.PDE.IsExteriorCkHolderDomain 1 1 D :=
  h.1

/-- Every exterior obstacle domain is an exterior open set. -/
theorem IsExteriorObstacleDomain.isExteriorOpenSet {D : Set Euclid3}
    (h : IsExteriorObstacleDomain D) : TauCeti.PDE.IsExteriorOpenSet D :=
  h.1.isExteriorOpenSet

/-- Every exterior obstacle domain is open in $\mathbb{R}^3$. -/
theorem IsExteriorObstacleDomain.isOpen {D : Set Euclid3}
    (h : IsExteriorObstacleDomain D) : IsOpen D :=
  h.1.isOpen

/-- Every exterior obstacle domain is connected. -/
theorem IsExteriorObstacleDomain.isConnected {D : Set Euclid3}
    (h : IsExteriorObstacleDomain D) : IsConnected D :=
  h.1.isConnected

/-- The complement of an exterior obstacle domain is contained in the open unit ball $B(0, 1)$. -/
theorem IsExteriorObstacleDomain.compl_subset_ball_one {D : Set Euclid3}
    (h : IsExteriorObstacleDomain D) : Dᶜ ⊆ ball 0 1 :=
  h.2

/-- Truncated domain $D_R = D \cap B(0, R)$ of radius $R$. -/
noncomputable def exteriorTrunc (D : Set Euclid3) (R : ℝ) : Set Euclid3 :=
  TauCeti.PDE.truncatedDomain D R

/-- Definitional unfolding of `exteriorTrunc`. -/
theorem exteriorTrunc_def (D : Set Euclid3) (R : ℝ) :
    exteriorTrunc D R = TauCeti.PDE.truncatedDomain D R := by
  unfold exteriorTrunc; rfl

/-- Membership characterization for `exteriorTrunc`. -/
@[simp, grind =]
theorem mem_exteriorTrunc {D : Set Euclid3} {R : ℝ} {x : Euclid3} :
    x ∈ exteriorTrunc D R ↔ x ∈ D ∧ ‖x‖ < R :=
  TauCeti.PDE.mem_truncatedDomain

/-- Exterior annular shell $D_{R_2} \setminus \overline{D_{R_1}}$ between radii $R_1$ and $R_2$. -/
noncomputable def exteriorShell (D : Set Euclid3) (R₁ R₂ : ℝ) : Set Euclid3 :=
  TauCeti.PDE.truncatedDomain D R₂ \ closure (TauCeti.PDE.truncatedDomain D R₁)

/-- Definitional unfolding of `exteriorShell`. -/
theorem exteriorShell_def (D : Set Euclid3) (R₁ R₂ : ℝ) :
    exteriorShell D R₁ R₂ =
      TauCeti.PDE.truncatedDomain D R₂ \ closure (TauCeti.PDE.truncatedDomain D R₁) := by
  unfold exteriorShell; rfl

/-- Membership characterization for `exteriorShell`. -/
@[simp, grind =]
theorem mem_exteriorShell {D : Set Euclid3} {R₁ R₂ : ℝ} {x : Euclid3} :
    x ∈ exteriorShell D R₁ R₂ ↔
      x ∈ TauCeti.PDE.truncatedDomain D R₂ ∧ x ∉ closure (TauCeti.PDE.truncatedDomain D R₁) :=
  Iff.rfl

/-- For an exterior obstacle domain $D$ and radii $1 \le R_1 < R_2$, the open spherical shell
$\{R_1 < \|x\| < R_2\}$ is contained in `exteriorShell D R₁ R₂`. -/
theorem sphericalShell_subset_of_isExteriorObstacleDomain {D : Set Euclid3}
    (hD : IsExteriorObstacleDomain D) {R₁ R₂ : ℝ} (hR₁ : 1 ≤ R₁) :
    TauCeti.PDE.sphericalShell 3 R₁ R₂ ⊆ exteriorShell D R₁ R₂ := by
  intro x hx
  rw [TauCeti.PDE.mem_sphericalShell] at hx
  have hxD : x ∈ D := by
    by_contra hx_not
    have hlt := mem_ball_zero_iff.mp (hD.compl_subset_ball_one hx_not)
    linarith
  refine ⟨TauCeti.PDE.mem_truncatedDomain.mpr ⟨hxD, hx.2⟩, fun hx_cl ↦ ?_⟩
  have hcl_sub : closure (TauCeti.PDE.truncatedDomain D R₁) ⊆ closedBall 0 R₁ :=
    closure_minimal
      (fun y hy ↦ mem_closedBall_zero_iff.mpr (TauCeti.PDE.mem_truncatedDomain.mp hy).2.le)
      isClosed_closedBall
  exact hx.1.not_ge (mem_closedBall_zero_iff.mp (hcl_sub hx_cl))

/-- Positive witness: the complement of $\overline{B}(0, 1/2)$ in $\mathbb{R}^3$ is an
exterior obstacle domain. -/
theorem isExteriorObstacleDomain_compl_closedBall_half :
    IsExteriorObstacleDomain (closedBall (0 : Euclid3) (1 / 2))ᶜ := by
  refine ⟨TauCeti.PDE.isExteriorCkHolderDomain_compl_closedBall3 (by norm_num) le_rfl
    zero_le_one le_rfl, fun x hx ↦ ?_⟩
  rw [compl_compl, mem_closedBall_zero_iff] at hx
  rw [mem_ball_zero_iff]
  linarith

/-- Negative witness: no open ball $B(0, R)$ in $\mathbb{R}^3$ is an exterior obstacle domain. -/
theorem not_isExteriorObstacleDomain_ball (R : ℝ) :
    ¬ IsExteriorObstacleDomain (ball (0 : Euclid3) R) :=
  fun h ↦ TauCeti.PDE.not_isExteriorCkHolderDomain_ball3 1 1 R h.1

/-- Negative witness: $(\overline{B}(0, 2))^c$ fails `IsExteriorObstacleDomain` because its
obstacle complement extends outside $B(0, 1)$. -/
theorem not_isExteriorObstacleDomain_compl_closedBall_two :
    ¬ IsExteriorObstacleDomain (closedBall (0 : Euclid3) 2)ᶜ := by
  intro h
  let x₀ : Euclid3 := (2 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)
  have hx₀_norm : ‖x₀‖ = 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num),
      (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)).1 0, mul_one]
  have hx₀_mem : x₀ ∈ ((closedBall (0 : Euclid3) 2)ᶜ)ᶜ := by
    rw [compl_compl, mem_closedBall_zero_iff, hx₀_norm]
  have hx₀_lt := mem_ball_zero_iff.mp (h.compl_subset_ball_one hx₀_mem)
  linarith

end ExteriorObstacleGeometry

/-! ### Radially Weighted Lebesgue Spaces $L^q_\alpha(G; F)$ -/

section WeightedLebesgue

/-- Radial polynomial weight $\rho(x)^\alpha = (1 + \|x\|)^\alpha$ on $\mathbb{R}^3$. -/
noncomputable def weightPow (α : ℝ) (x : Euclid3) : ℝ :=
  (1 + ‖x‖) ^ α

/-- Definitional unfolding of `weightPow`. -/
theorem weightPow_def (α : ℝ) (x : Euclid3) :
    weightPow α x = (1 + ‖x‖) ^ α := by
  unfold weightPow; rfl

/-- Evaluation formula for `weightPow`. -/
@[simp, grind =]
theorem weightPow_apply (α : ℝ) (x : Euclid3) :
    weightPow α x = (1 + ‖x‖) ^ α := by
  unfold weightPow; rfl

/-- At exponent $\alpha = 0$, the radial weight is identically $1$. -/
theorem weightPow_zero (x : Euclid3) : weightPow 0 x = 1 := by
  simp [weightPow]

/-- At exponent $\alpha = 1$, the radial weight is $1 + \|x\|$. -/
theorem weightPow_one (x : Euclid3) : weightPow 1 x = 1 + ‖x‖ := by
  simp [weightPow]

/-- Positivity of `weightPow α x` for all $\alpha \in \mathbb{R}$ and $x \in \mathbb{R}^3$. -/
theorem weightPow_pos (α : ℝ) (x : Euclid3) : 0 < weightPow α x :=
  Real.rpow_pos_of_pos (by positivity) α

/-- Lower bound $1 \le (1 + \|x\|)^\alpha$ for $\alpha \ge 0$. -/
theorem one_le_weightPow {α : ℝ} (hα : 0 ≤ α) (x : Euclid3) : 1 ≤ weightPow α x :=
  Real.one_le_rpow (by linarith [norm_nonneg x]) hα

/-- Monotonicity of $(1 + \|x\|)^\alpha$ in the exponent $\alpha$. -/
theorem weightPow_mono {α₁ α₂ : ℝ} (hα : α₁ ≤ α₂) (x : Euclid3) :
    weightPow α₁ x ≤ weightPow α₂ x :=
  Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg x]) hα

/-- Multiplicative exponent law $(1 + \|x\|)^{\alpha_1 + \alpha_2} =
(1 + \|x\|)^{\alpha_1} (1 + \|x\|)^{\alpha_2}$. -/
theorem weightPow_add (α₁ α₂ : ℝ) (x : Euclid3) :
    weightPow (α₁ + α₂) x = weightPow α₁ x * weightPow α₂ x :=
  Real.rpow_add (by positivity) α₁ α₂

/-- Continuity of $x \mapsto (1 + \|x\|)^\alpha$ on $\mathbb{R}^3$. -/
theorem continuous_weightPow (α : ℝ) : Continuous (weightPow α) :=
  (continuous_const.add continuous_norm).rpow_const fun x ↦
    Or.inl (by dsimp; linarith [norm_nonneg x])

/-- Measurability of $x \mapsto (1 + \|x\|)^\alpha$ on $\mathbb{R}^3$. -/
theorem measurable_weightPow (α : ℝ) : Measurable (weightPow α) :=
  (continuous_weightPow α).measurable

/-- Radially weighted field $x \mapsto (1 + \|x\|)^\alpha u(x)$. -/
noncomputable def weightedField (α : ℝ) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : Euclid3 → F) (x : Euclid3) : F :=
  weightPow α x • u x

/-- Definitional unfolding of `weightedField`. -/
theorem weightedField_def (α : ℝ) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : Euclid3 → F) :
    weightedField α u = fun x ↦ weightPow α x • u x := by
  unfold weightedField; rfl

/-- Pointwise evaluation of `weightedField`. -/
@[simp, grind =]
theorem weightedField_apply (α : ℝ) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : Euclid3 → F) (x : Euclid3) :
    weightedField α u x = weightPow α x • u x := by
  unfold weightedField; rfl

/-- At exponent $\alpha = 0$, `weightedField 0 u` equals `u`. -/
@[simp]
theorem weightedField_zero_exp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : Euclid3 → F) :
    weightedField 0 u = u := by
  ext x; simp

/-- Weighted zero field vanishes identically. -/
@[simp]
theorem weightedField_zero_fun (α : ℝ) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    weightedField α (0 : Euclid3 → F) = 0 := by
  ext x; simp

/-- Additivity of `weightedField`. -/
@[simp]
theorem weightedField_add (α : ℝ) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u v : Euclid3 → F) :
    weightedField α (u + v) = weightedField α u + weightedField α v := by
  ext x; simp [smul_add]

/-- Subtraction law for `weightedField`. -/
@[simp]
theorem weightedField_sub (α : ℝ) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u v : Euclid3 → F) :
    weightedField α (u - v) = weightedField α u - weightedField α v := by
  ext x; simp [smul_sub]

/-- Scalar homogeneity of `weightedField` with respect to an arbitrary normed field $\mathbb{K}$
acting compatibly on $F$. -/
@[simp]
theorem weightedField_smul (α : ℝ) {𝕜 F : Type*} [NormedField 𝕜]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]
    (c : 𝕜) (u : Euclid3 → F) :
    weightedField α (c • u) = c • weightedField α u := by
  ext x; simp [smul_comm]

/-- Pointwise norm of `weightedField α u x`. -/
theorem norm_weightedField (α : ℝ) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : Euclid3 → F) (x : Euclid3) :
    ‖weightedField α u x‖ = weightPow α x * ‖u x‖ := by
  rw [weightedField_apply, norm_smul, Real.norm_of_nonneg (weightPow_pos α x).le]

/-- Membership in the radially weighted Lebesgue space $L^q_\alpha(G; F)$:
$(1 + \|x\|)^\alpha u(x) \in L^q(G; F)$. -/
def MemWeightedLp (G : Set Euclid3) (q : ℝ≥0∞) (α : ℝ)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (u : Euclid3 → F) : Prop :=
  MemLp (weightedField α u) q (volume.restrict G)

/-- Characterization of `MemWeightedLp`. -/
@[simp, grind =]
theorem memWeightedLp_iff {G : Set Euclid3} {q : ℝ≥0∞} {α : ℝ}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {u : Euclid3 → F} :
    MemWeightedLp G q α u ↔ MemLp (weightedField α u) q (volume.restrict G) :=
  Iff.rfl

/-- Radially weighted Lebesgue norm $\|u\|_{L^q_\alpha(G)} =
\|(1 + \|\cdot\|)^\alpha u\|_{L^q(G)}$. -/
noncomputable def weightedLpNorm (G : Set Euclid3) (q : ℝ≥0∞) (α : ℝ)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (u : Euclid3 → F) : ℝ :=
  lpNorm (weightedField α u) q (volume.restrict G)

/-- Definitional unfolding of `weightedLpNorm`. -/
theorem weightedLpNorm_def (G : Set Euclid3) (q : ℝ≥0∞) (α : ℝ)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (u : Euclid3 → F) :
    weightedLpNorm G q α u = lpNorm (weightedField α u) q (volume.restrict G) := by
  unfold weightedLpNorm; rfl

/-- Nonnegativity of `weightedLpNorm`. -/
theorem weightedLpNorm_nonneg (G : Set Euclid3) (q : ℝ≥0∞) (α : ℝ)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (u : Euclid3 → F) :
    0 ≤ weightedLpNorm G q α u :=
  lpNorm_nonneg

/-- Weighted $L^q_\alpha$ norm of the zero function vanishes. -/
@[simp]
theorem weightedLpNorm_zero (G : Set Euclid3) (q : ℝ≥0∞) (α : ℝ)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    weightedLpNorm G q α (0 : Euclid3 → F) = 0 := by
  simp [weightedLpNorm]

/-- At exponent $\alpha = 0$, `weightedLpNorm G q 0 u` reduces to
`lpNorm u q (volume.restrict G)`. -/
@[simp]
theorem weightedLpNorm_zero_exp (G : Set Euclid3) (q : ℝ≥0∞)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (u : Euclid3 → F) :
    weightedLpNorm G q 0 u = lpNorm u q (volume.restrict G) := by
  simp [weightedLpNorm]

/-- Almost-everywhere congruence for `weightedLpNorm`. -/
theorem weightedLpNorm_congr_ae {G : Set Euclid3} {q : ℝ≥0∞} {α : ℝ}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {u v : Euclid3 → F}
    (h : u =ᵐ[volume.restrict G] v) :
    weightedLpNorm G q α u = weightedLpNorm G q α v := by
  rw [weightedLpNorm_def, weightedLpNorm_def, lpNorm, lpNorm]
  exact congrArg ENNReal.toReal (eLpNorm_congr_ae (h.mono fun x hx ↦ by simp [hx]))

/-- Triangle inequality for `weightedLpNorm` ($1 \le q$). -/
theorem weightedLpNorm_add_le {G : Set Euclid3} {q : ℝ≥0∞} (hq : 1 ≤ q) (α : ℝ)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {u v : Euclid3 → F}
    (hu : MemWeightedLp G q α u) (hv : MemWeightedLp G q α v) :
    weightedLpNorm G q α (u + v) ≤ weightedLpNorm G q α u + weightedLpNorm G q α v := by
  rw [weightedLpNorm_def, weightedLpNorm_def, weightedLpNorm_def, weightedField_add,
    lpNorm, lpNorm, lpNorm, ← ENNReal.toReal_add hu.eLpNorm_ne_top hv.eLpNorm_ne_top]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hu.eLpNorm_ne_top, hv.eLpNorm_ne_top⟩)
    (eLpNorm_add_le hq)

/-- Scalar homogeneity for `weightedLpNorm` over any normed field $\mathbb{K}$ acting compatibly on
$F$. -/
theorem weightedLpNorm_smul (G : Set Euclid3) (q : ℝ≥0∞) (α : ℝ)
    {𝕜 F : Type*} [NormedField 𝕜] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F] (c : 𝕜) (u : Euclid3 → F) :
    weightedLpNorm G q α (c • u) = ‖c‖ * weightedLpNorm G q α u := by
  rw [weightedLpNorm_def, weightedLpNorm_def, weightedField_smul, lpNorm_const_smul]
  rfl

private lemma aestronglyMeasurable_unweight {G : Set Euclid3} (α : ℝ)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {u : Euclid3 → F}
    (hu : AEStronglyMeasurable (weightedField α u) (volume.restrict G)) :
    AEStronglyMeasurable u (volume.restrict G) := by
  have heq : u = fun x ↦ weightPow (-α) x • weightedField α u x := by
    ext x
    rw [weightedField_apply, smul_smul, ← weightPow_add, neg_add_cancel, weightPow_zero, one_smul]
  rw [heq]
  exact (continuous_weightPow (-α)).aestronglyMeasurable.smul hu

/-- Exponent monotonicity for `MemWeightedLp` and `weightedLpNorm`: if $\alpha_1 \le \alpha_2$,
then $L^q_{\alpha_2}(G; F) \hookrightarrow L^q_{\alpha_1}(G; F)$ with norm bound
$\|u\|_{L^q_{\alpha_1}(G)} \le \|u\|_{L^q_{\alpha_2}(G)}$. -/
theorem MemWeightedLp.mono_exp {G : Set Euclid3} {q : ℝ≥0∞} {α₁ α₂ : ℝ} (hα : α₁ ≤ α₂)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {u : Euclid3 → F}
    (hu : MemWeightedLp G q α₂ u) :
    MemWeightedLp G q α₁ u ∧ weightedLpNorm G q α₁ u ≤ weightedLpNorm G q α₂ u := by
  have hu_meas := aestronglyMeasurable_unweight α₂ hu.aestronglyMeasurable
  have h1_meas : AEStronglyMeasurable (weightedField α₁ u) (volume.restrict G) :=
    (continuous_weightPow α₁).aestronglyMeasurable.smul hu_meas
  have hpt : ∀ᵐ x ∂(volume.restrict G), ‖weightedField α₁ u x‖ ≤ ‖weightedField α₂ u x‖ :=
    Eventually.of_forall fun x ↦ by
      rw [norm_weightedField, norm_weightedField]
      exact mul_le_mul_of_nonneg_right (weightPow_mono hα x) (norm_nonneg _)
  have hmem1 : MemWeightedLp G q α₁ u := (memWeightedLp_iff.mp hu).norm.mono' h1_meas hpt
  refine ⟨hmem1, ?_⟩
  rw [weightedLpNorm_def, weightedLpNorm_def, lpNorm, lpNorm]
  exact ENNReal.toReal_mono hu.eLpNorm_ne_top (eLpNorm_mono_ae h1_meas hpt)

/-- Unweighted $L^q(G; F)$ embedding: when $\alpha \ge 0$, every $u \in L^q_\alpha(G; F)$ belongs
to $L^q(G; F)$ with $\|u\|_{L^q(G)} \le \|u\|_{L^q_\alpha(G)}$. -/
theorem MemWeightedLp.memLp {G : Set Euclid3} {q : ℝ≥0∞} {α : ℝ} (hα : 0 ≤ α)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {u : Euclid3 → F}
    (hu : MemWeightedLp G q α u) :
    MemLp u q (volume.restrict G) ∧ lpNorm u q (volume.restrict G) ≤ weightedLpNorm G q α u := by
  obtain ⟨hmem0, hnorm0⟩ := hu.mono_exp hα
  rw [memWeightedLp_iff, weightedField_zero_exp] at hmem0
  rw [weightedLpNorm_zero_exp] at hnorm0
  exact ⟨hmem0, hnorm0⟩

/-- Domain monotonicity for `MemWeightedLp` and `weightedLpNorm`: if $G_1 \subseteq G_2$, then
$L^q_\alpha(G_2; F) \hookrightarrow L^q_\alpha(G_1; F)$ with
$\|u\|_{L^q_\alpha(G_1)} \le \|u\|_{L^q_\alpha(G_2)}$. -/
theorem MemWeightedLp.mono_set {G₁ G₂ : Set Euclid3} (hG : G₁ ⊆ G₂) (q : ℝ≥0∞) (α : ℝ)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {u : Euclid3 → F}
    (hu : MemWeightedLp G₂ q α u) :
    MemWeightedLp G₁ q α u ∧ weightedLpNorm G₁ q α u ≤ weightedLpNorm G₂ q α u := by
  have hres : volume.restrict G₁ ≤ volume.restrict G₂ := Measure.restrict_mono_set volume hG
  refine ⟨hu.mono_measure hres, ?_⟩
  rw [weightedLpNorm_def, weightedLpNorm_def, lpNorm, lpNorm]
  exact ENNReal.toReal_mono hu.eLpNorm_ne_top (eLpNorm_mono_measure (weightedField α u) hres)

/-- Bounded-domain inclusion: on a bounded set $G \subset \mathbb{R}^3$ with $\alpha \ge 0$,
unweighted $L^q(G; F)$ membership implies $L^q_\alpha(G; F)$ membership. -/
theorem MemWeightedLp.of_bounded {G : Set Euclid3} (hbdd : Bornology.IsBounded G)
    {q : ℝ≥0∞} {α : ℝ} (hα : 0 ≤ α)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {u : Euclid3 → F}
    (hu : MemLp u q (volume.restrict G)) :
    MemWeightedLp G q α u := by
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : Euclid3)
  have hmeas : AEStronglyMeasurable (weightedField α u) (volume.restrict G) :=
    (continuous_weightPow α).aestronglyMeasurable.smul hu.aestronglyMeasurable
  have hae_ball : ∀ᵐ x ∂(volume.restrict G), x ∈ closedBall (0 : Euclid3) R :=
    ae_mono (Measure.restrict_mono_set volume hR)
      (ae_restrict_mem isClosed_closedBall.measurableSet)
  have hbound : ∀ᵐ x ∂(volume.restrict G),
      ‖weightedField α u x‖ ≤ (1 + max R 0) ^ α * ‖u x‖ := by
    filter_upwards [hae_ball] with x hx
    have hnorm_x : ‖x‖ ≤ max R 0 :=
      (mem_closedBall_zero_iff.mp hx).trans (le_max_left R 0)
    rw [norm_weightedField]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (by positivity) (by linarith) hα) (norm_nonneg _)
  exact (hu.norm.const_mul ((1 + max R 0) ^ α)).mono' hmeas hbound

/-- Zero field belongs to $L^q_\alpha(G; F)$ for all $G, q, \alpha$. -/
theorem memWeightedLp_zero (G : Set Euclid3) (q : ℝ≥0∞) (α : ℝ)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    MemWeightedLp G q α (0 : Euclid3 → F) := by
  rw [memWeightedLp_iff, weightedField_zero_fun]
  exact MemLp.zero

/-- Almost-everywhere invariance of `MemWeightedLp`. -/
theorem MemWeightedLp.congr_ae {G : Set Euclid3} {q : ℝ≥0∞} {α : ℝ}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {u v : Euclid3 → F}
    (hu : MemWeightedLp G q α u) (h : u =ᵐ[volume.restrict G] v) :
    MemWeightedLp G q α v :=
  hu.ae_eq (h.mono fun x hx ↦ by simp [hx])

/-- Closure of `MemWeightedLp` under addition. -/
theorem MemWeightedLp.add {G : Set Euclid3} {q : ℝ≥0∞} {α : ℝ}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {u v : Euclid3 → F}
    (hu : MemWeightedLp G q α u) (hv : MemWeightedLp G q α v) :
    MemWeightedLp G q α (u + v) := by
  rw [memWeightedLp_iff, weightedField_add]
  exact (memWeightedLp_iff.mp hu).add (memWeightedLp_iff.mp hv)

/-- Closure of `MemWeightedLp` under scalar multiplication. -/
theorem MemWeightedLp.smul {G : Set Euclid3} {q : ℝ≥0∞} {α : ℝ}
    {𝕜 F : Type*} [NormedField 𝕜] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F] (c : 𝕜) {u : Euclid3 → F}
    (hu : MemWeightedLp G q α u) :
    MemWeightedLp G q α (c • u) := by
  rw [memWeightedLp_iff, weightedField_smul]
  exact hu.const_smul c

end WeightedLebesgue

/-! ### Solenoidal Spaces $L^q_\sigma(G)$ and Weighted Solenoidal Spaces $L^q_{\alpha,\sigma}(G)$ -/

section SolenoidalSpaces

/-- Smooth compactly supported divergence-free vector test predicate
$\varphi \in C_{c,\sigma}^\infty(G; \mathbb{C}^3)$. -/
def IsSmoothCompactSolenoidalTestOn (G : Set Euclid3) (φ : Euclid3 → Vec3C) : Prop :=
  IsSmoothCompactVec3TestOn G φ ∧
    ∀ x : Euclid3, TauCeti.PDE.divOfGrad (TauCeti.PDE.classicalGradVec3C φ x) = 0

/-- Characterization of `IsSmoothCompactSolenoidalTestOn`. -/
@[simp, grind =]
theorem isSmoothCompactSolenoidalTestOn_iff {G : Set Euclid3} {φ : Euclid3 → Vec3C} :
    IsSmoothCompactSolenoidalTestOn G φ ↔
      IsSmoothCompactVec3TestOn G φ ∧
        ∀ x : Euclid3, TauCeti.PDE.divOfGrad (TauCeti.PDE.classicalGradVec3C φ x) = 0 :=
  Iff.rfl

/-- The identically zero vector field is a smooth compactly supported solenoidal test field. -/
theorem isSmoothCompactSolenoidalTestOn_zero (G : Set Euclid3) :
    IsSmoothCompactSolenoidalTestOn G 0 := by
  refine ⟨fun _ ↦ ⟨⟨HasCompactSupport.zero, contDiff_const, by simp⟩,
    ⟨HasCompactSupport.zero, contDiff_const, by simp⟩⟩, fun x ↦ ?_⟩
  simp [TauCeti.PDE.classicalGradVec3C_zero]

/-- For every real test profile $\chi \in C_c^\infty(G; \mathbb{R})$, the curl field
`TauCeti.PDE.curlBumpVec3 χ` belongs to `IsSmoothCompactSolenoidalTestOn G`. -/
theorem isSmoothCompactSolenoidalTestOn_curlBumpVec3 {G : Set Euclid3} {χ : Euclid3 → ℝ}
    (hχ : IsSmoothCompactSupportedOn G χ) :
    IsSmoothCompactSolenoidalTestOn G (TauCeti.PDE.curlBumpVec3 χ) :=
  ⟨TauCeti.PDE.isSmoothCompactVec3TestOn_curlBumpVec3 hχ,
    TauCeti.PDE.divOfGrad_classicalGrad_curlBumpVec3 hχ.2.1⟩

/-- Membership in the solenoidal space $L^q_\sigma(G)$, defined as the $L^q(G; \mathbb{C}^3)$
closure of smooth compactly supported divergence-free test fields $C_{c,\sigma}^\infty(G)$. -/
def MemSolenoidalLp (G : Set Euclid3) (q : ℝ) (u : Euclid3 → Vec3C) : Prop :=
  MemLp u (ENNReal.ofReal q) (volume.restrict G) ∧
    ∃ φseq : ℕ → Euclid3 → Vec3C,
      (∀ n : ℕ, IsSmoothCompactSolenoidalTestOn G (φseq n)) ∧
      Tendsto (fun n : ℕ ↦ lpNorm (u - φseq n) (ENNReal.ofReal q) (volume.restrict G))
        atTop (𝓝 0)

/-- Characterization of `MemSolenoidalLp`. -/
@[simp, grind =]
theorem memSolenoidalLp_iff {G : Set Euclid3} {q : ℝ} {u : Euclid3 → Vec3C} :
    MemSolenoidalLp G q u ↔
      MemLp u (ENNReal.ofReal q) (volume.restrict G) ∧
        ∃ φseq : ℕ → Euclid3 → Vec3C,
          (∀ n : ℕ, IsSmoothCompactSolenoidalTestOn G (φseq n)) ∧
          Tendsto (fun n : ℕ ↦ lpNorm (u - φseq n) (ENNReal.ofReal q) (volume.restrict G))
            atTop (𝓝 0) :=
  Iff.rfl

/-- Every element of $L^q_\sigma(G)$ belongs to $L^q(G; \mathbb{C}^3)$. -/
theorem MemSolenoidalLp.memLp {G : Set Euclid3} {q : ℝ} {u : Euclid3 → Vec3C}
    (hu : MemSolenoidalLp G q u) : MemLp u (ENNReal.ofReal q) (volume.restrict G) :=
  hu.1

/-- Zero vector field belongs to $L^q_\sigma(G)$ for all $G$ and $q$. -/
theorem memSolenoidalLp_zero (G : Set Euclid3) (q : ℝ) :
    MemSolenoidalLp G q 0 :=
  ⟨MemLp.zero, fun _ ↦ 0, fun _ ↦ isSmoothCompactSolenoidalTestOn_zero G,
    tendsto_const_nhds.congr fun _ ↦ by simp⟩

/-- Every smooth compactly supported solenoidal test field belongs to $L^q_\sigma(G)$. -/
theorem memSolenoidalLp_of_isSmoothCompactSolenoidalTestOn {G : Set Euclid3} (q : ℝ)
    {φ : Euclid3 → Vec3C} (hφ : IsSmoothCompactSolenoidalTestOn G φ) :
    MemSolenoidalLp G q φ :=
  ⟨(TauCeti.PDE.memLp_of_isSmoothCompactVec3TestOn_lp hφ.1 (ENNReal.ofReal q)).1,
    fun _ ↦ φ, fun _ ↦ hφ, tendsto_const_nhds.congr fun _ ↦ by simp⟩

/-- Almost-everywhere invariance of `MemSolenoidalLp`. -/
theorem MemSolenoidalLp.congr_ae {G : Set Euclid3} {q : ℝ} {u v : Euclid3 → Vec3C}
    (hu : MemSolenoidalLp G q u) (h : u =ᵐ[volume.restrict G] v) :
    MemSolenoidalLp G q v := by
  obtain ⟨hu_lp, φseq, hφ, htend⟩ := hu
  refine ⟨hu_lp.ae_eq h, φseq, hφ, htend.congr fun n ↦ ?_⟩
  rw [lpNorm, lpNorm]
  exact congrArg ENNReal.toReal (eLpNorm_congr_ae (h.mono fun x hx ↦ by simp [hx]))

/-- Closure of $L^q_\sigma(G)$ under addition for $q \ge 1$. -/
theorem MemSolenoidalLp.add {G : Set Euclid3} {q : ℝ} (hq : 1 ≤ q)
    {u v : Euclid3 → Vec3C} (hu : MemSolenoidalLp G q u) (hv : MemSolenoidalLp G q v) :
    MemSolenoidalLp G q (u + v) := by
  obtain ⟨hu_lp, φseq, hφ, htend_u⟩ := hu
  obtain ⟨hv_lp, ψseq, hψ, htend_v⟩ := hv
  have hsum_test (n : ℕ) : IsSmoothCompactSolenoidalTestOn G (φseq n + ψseq n) := by
    refine ⟨fun j ↦ ?_, fun x ↦ ?_⟩
    · have hre : (fun y ↦ ((φseq n + ψseq n) y j).re) =
          (fun y ↦ (φseq n y j).re) + (fun y ↦ (ψseq n y j).re) := by ext y; simp
      have him : (fun y ↦ ((φseq n + ψseq n) y j).im) =
          (fun y ↦ (φseq n y j).im) + (fun y ↦ (ψseq n y j).im) := by ext y; simp
      rw [isSmoothCompactComplexTestOn_iff, hre, him]
      exact ⟨⟨((hφ n).1 j).1.1.add ((hψ n).1 j).1.1, ((hφ n).1 j).1.2.1.add ((hψ n).1 j).1.2.1,
          (tsupport_add _ _).trans (union_subset ((hφ n).1 j).1.2.2 ((hψ n).1 j).1.2.2)⟩,
        ⟨((hφ n).1 j).2.1.add ((hψ n).1 j).2.1, ((hφ n).1 j).2.2.1.add ((hψ n).1 j).2.2.1,
          (tsupport_add _ _).trans (union_subset ((hφ n).1 j).2.2.2 ((hψ n).1 j).2.2.2)⟩⟩
    · have hgrad : TauCeti.PDE.classicalGradVec3C (φseq n + ψseq n) x =
          TauCeti.PDE.classicalGradVec3C (φseq n) x +
            TauCeti.PDE.classicalGradVec3C (ψseq n) x := by
        ext ⟨j, k⟩
        have hd (f g : Euclid3 → ℝ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
            partialDerivReal k (fun y ↦ f y + g y) x =
              partialDerivReal k f x + partialDerivReal k g x := by
          rw [partialDerivReal_apply, partialDerivReal_apply, partialDerivReal_apply,
            fderiv_fun_add (hf.differentiable (by simp) x) (hg.differentiable (by simp) x),
            add_apply]
        simp only [TauCeti.PDE.classicalGradVec3C_apply, PiLp.add_apply]
        have hre : (fun y ↦ ((φseq n + ψseq n) y j).re) =
            fun y ↦ (φseq n y j).re + (ψseq n y j).re := by ext y; simp
        have him : (fun y ↦ ((φseq n + ψseq n) y j).im) =
            fun y ↦ (φseq n y j).im + (ψseq n y j).im := by ext y; simp
        rw [hre, him, hd _ _ ((hφ n).1 j).1.2.1 ((hψ n).1 j).1.2.1,
          hd _ _ ((hφ n).1 j).2.2.1 ((hψ n).1 j).2.2.1]
        push_cast; ring
      rw [hgrad, TauCeti.PDE.divOfGrad_add, (hφ n).2 x, (hψ n).2 x, add_zero]
  refine ⟨hu_lp.add hv_lp, fun n ↦ φseq n + ψseq n, hsum_test, ?_⟩
  have hle (n : ℕ) : lpNorm (u + v - (φseq n + ψseq n)) (ENNReal.ofReal q) (volume.restrict G) ≤
      lpNorm (u - φseq n) (ENNReal.ofReal q) (volume.restrict G) +
        lpNorm (v - ψseq n) (ENNReal.ofReal q) (volume.restrict G) := by
    have heq : u + v - (φseq n + ψseq n) = (u - φseq n) + (v - ψseq n) := by ext x; simp; ring
    rw [heq]
    exact lpNorm_add_le
      (hu_lp.sub (TauCeti.PDE.memLp_of_isSmoothCompactVec3TestOn_lp (hφ n).1 (ENNReal.ofReal q)).1)
      (ENNReal.one_le_ofReal.mpr hq)
  exact squeeze_zero (fun _ ↦ lpNorm_nonneg) hle (by simpa using htend_u.add htend_v)

/-- Closure of $L^q_\sigma(G)$ under complex scalar multiplication. -/
theorem MemSolenoidalLp.smul {G : Set Euclid3} {q : ℝ} (c : ℂ)
    {u : Euclid3 → Vec3C} (hu : MemSolenoidalLp G q u) :
    MemSolenoidalLp G q (c • u) := by
  obtain ⟨hu_lp, φseq, hφ, htend⟩ := hu
  have hsmul_test (n : ℕ) : IsSmoothCompactSolenoidalTestOn G (c • φseq n) := by
    refine ⟨fun j ↦ ?_, fun x ↦ ?_⟩
    · have hre : (fun y ↦ ((c • φseq n) y j).re) =
          (fun y ↦ c.re * (φseq n y j).re) + (fun y ↦ (-c.im) * (φseq n y j).im) := by
        ext y; simp [Complex.mul_re]; ring
      have him : (fun y ↦ ((c • φseq n) y j).im) =
          (fun y ↦ c.re * (φseq n y j).im) + (fun y ↦ c.im * (φseq n y j).re) := by
        ext y; simp [Complex.mul_im]
      rw [isSmoothCompactComplexTestOn_iff, hre, him]
      exact ⟨⟨((hφ n).1 j).1.1.mul_left.add ((hφ n).1 j).2.1.mul_left,
          (contDiff_const.mul ((hφ n).1 j).1.2.1).add
            (contDiff_const.mul ((hφ n).1 j).2.2.1),
          (tsupport_add _ _).trans (union_subset
            (tsupport_mul_subset_right.trans ((hφ n).1 j).1.2.2)
            (tsupport_mul_subset_right.trans ((hφ n).1 j).2.2.2))⟩,
        ⟨((hφ n).1 j).2.1.mul_left.add ((hφ n).1 j).1.1.mul_left,
          (contDiff_const.mul ((hφ n).1 j).2.2.1).add
            (contDiff_const.mul ((hφ n).1 j).1.2.1),
          (tsupport_add _ _).trans (union_subset
            (tsupport_mul_subset_right.trans ((hφ n).1 j).2.2.2)
            (tsupport_mul_subset_right.trans ((hφ n).1 j).1.2.2))⟩⟩
    · have hgrad : TauCeti.PDE.classicalGradVec3C (c • φseq n) x =
          c • TauCeti.PDE.classicalGradVec3C (φseq n) x := by
        ext ⟨j, k⟩
        have hd_add (f g : Euclid3 → ℝ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
            partialDerivReal k (fun y ↦ f y + g y) x =
              partialDerivReal k f x + partialDerivReal k g x := by
          rw [partialDerivReal_apply, partialDerivReal_apply, partialDerivReal_apply,
            fderiv_fun_add (hf.differentiable (by simp) x) (hg.differentiable (by simp) x),
            add_apply]
        have hd_mul (a : ℝ) (f : Euclid3 → ℝ) (hf : ContDiff ℝ ∞ f) :
            partialDerivReal k (fun y ↦ a * f y) x = a * partialDerivReal k f x := by
          rw [partialDerivReal_apply, partialDerivReal_apply,
            fderiv_const_mul (hf.differentiable (by simp) x), smul_apply, smul_eq_mul]
        have hre : (fun y ↦ ((c • φseq n) y j).re) =
            fun y ↦ c.re * (φseq n y j).re + (-c.im) * (φseq n y j).im := by
          ext y; simp [Complex.mul_re]; ring
        have him : (fun y ↦ ((c • φseq n) y j).im) =
            fun y ↦ c.re * (φseq n y j).im + c.im * (φseq n y j).re := by
          ext y; simp [Complex.mul_im]
        simp only [TauCeti.PDE.classicalGradVec3C_apply, PiLp.smul_apply, smul_eq_mul]
        rw [hre, him,
          hd_add _ _ (contDiff_const.mul ((hφ n).1 j).1.2.1)
            (contDiff_const.mul ((hφ n).1 j).2.2.1),
          hd_add _ _ (contDiff_const.mul ((hφ n).1 j).2.2.1)
            (contDiff_const.mul ((hφ n).1 j).1.2.1),
          hd_mul c.re _ ((hφ n).1 j).1.2.1, hd_mul (-c.im) _ ((hφ n).1 j).2.2.1,
          hd_mul c.re _ ((hφ n).1 j).2.2.1, hd_mul c.im _ ((hφ n).1 j).1.2.1]
        apply Complex.ext <;>
          simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]; ring
      rw [hgrad, TauCeti.PDE.divOfGrad_smul, (hφ n).2 x, mul_zero]
  refine ⟨hu_lp.const_smul c, fun n ↦ c • φseq n, hsmul_test, ?_⟩
  have heq (n : ℕ) :
      lpNorm (c • u - c • φseq n) (ENNReal.ofReal q) (volume.restrict G) =
        ‖c‖ * lpNorm (u - φseq n) (ENNReal.ofReal q) (volume.restrict G) := by
    rw [← smul_sub, lpNorm_const_smul]; rfl
  simp_rw [heq]
  simpa using htend.const_mul ‖c‖

private lemma continuous_classicalGradVec3C_of_test {G : Set Euclid3} {φ : Euclid3 → Vec3C}
    (hφ : IsSmoothCompactVec3TestOn G φ) :
    Continuous (TauCeti.PDE.classicalGradVec3C φ) := by
  have heq : TauCeti.PDE.classicalGradVec3C φ = fun x ↦ WithLp.toLp 2 fun p : Fin 3 × Fin 3 ↦
      (partialDerivReal p.2 (fun y ↦ (φ y p.1).re) x : ℂ) +
        Complex.I * (partialDerivReal p.2 (fun y ↦ (φ y p.1).im) x : ℂ) :=
    funext fun x ↦ TauCeti.PDE.classicalGradVec3C_def φ x
  rw [heq]
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun p ↦
    (Complex.continuous_ofReal.comp
      (contDiff_partialDerivReal p.2 (hφ p.1).1.2.1).continuous).add
    (continuous_const.mul (Complex.continuous_ofReal.comp
      (contDiff_partialDerivReal p.2 (hφ p.1).2.2.1).continuous)))

private lemma hasCompactSupport_classicalGradVec3C_of_test {G : Set Euclid3} {φ : Euclid3 → Vec3C}
    (hφ : IsSmoothCompactVec3TestOn G φ) :
    HasCompactSupport (TauCeti.PDE.classicalGradVec3C φ) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_iUnion fun p : Fin 3 × Fin 3 ↦
      (hasCompactSupport_partialDerivReal p.2
        (hφ p.1).1.1).isCompact.union
      (hasCompactSupport_partialDerivReal p.2
        (hφ p.1).2.1).isCompact) fun x hx ↦ ?_
  rw [Function.mem_support] at hx
  by_contra hnot
  apply hx
  ext p
  have hre : partialDerivReal p.2 (fun y ↦ (φ y p.1).re) x = 0 :=
    image_eq_zero_of_notMem_tsupport fun hm ↦ hnot (mem_iUnion.mpr ⟨p, Or.inl hm⟩)
  have him : partialDerivReal p.2 (fun y ↦ (φ y p.1).im) x = 0 :=
    image_eq_zero_of_notMem_tsupport fun hm ↦ hnot (mem_iUnion.mpr ⟨p, Or.inr hm⟩)
  rw [TauCeti.PDE.classicalGradVec3C_apply, hre, him]
  simp

private lemma integrable_and_integral_mul_norm_le_ws {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hinv : p⁻¹ + q⁻¹ = (1 : ℝ)⁻¹) {μ : Measure Euclid3}
    {α β : Type*} [NormedAddCommGroup α] [NormedAddCommGroup β]
    {f : Euclid3 → α} {g : Euclid3 → β}
    (hf : MemLp f (ENNReal.ofReal p) μ) (hg : MemLp g (ENNReal.ofReal q) μ) :
    Integrable (fun x ↦ ‖f x‖ * ‖g x‖) μ ∧
      ∫ x, ‖f x‖ * ‖g x‖ ∂μ ≤ lpNorm f (ENNReal.ofReal p) μ * lpNorm g (ENNReal.ofReal q) μ := by
  have ht : ENNReal.HolderTriple (ENNReal.ofReal p) (ENNReal.ofReal q) (ENNReal.ofReal 1) :=
    ⟨by rw [← ENNReal.ofReal_inv_of_pos hp, ← ENNReal.ofReal_inv_of_pos hq,
      ← ENNReal.ofReal_inv_of_pos zero_lt_one,
      ← ENNReal.ofReal_add (inv_nonneg.mpr hp.le) (inv_nonneg.mpr hq.le), hinv]⟩
  have hprod : Integrable (fun x ↦ ‖f x‖ * ‖g x‖) μ := by
    simpa only [ENNReal.ofReal_one, memLp_one_iff_integrable] using
      hf.norm.fun_mul hg.norm (hpqr := ht)
  have hhold : lpNorm (fun x ↦ ‖f x‖ * ‖g x‖) (ENNReal.ofReal 1) μ ≤
      lpNorm (fun x ↦ ‖f x‖) (ENNReal.ofReal p) μ *
        lpNorm (fun x ↦ ‖g x‖) (ENNReal.ofReal q) μ := by
    rw [lpNorm, lpNorm, lpNorm, ← ENNReal.toReal_mul]
    refine ENNReal.toReal_mono
      (ENNReal.mul_ne_top hf.norm.eLpNorm_lt_top.ne hg.norm.eLpNorm_lt_top.ne) ?_
    change eLpNorm ((fun x ↦ ‖f x‖) • fun x ↦ ‖g x‖) _ _ ≤ _
    exact eLpNorm_smul_le_mul_eLpNorm_of_pos (ENNReal.ofReal_pos.mpr zero_lt_one) (hpqr := ht)
  rw [ENNReal.ofReal_one, lpNorm_one_eq_integral_norm hprod.aestronglyMeasurable,
    lpNorm_norm hf.aestronglyMeasurable, lpNorm_norm hg.aestronglyMeasurable] at hhold
  exact ⟨hprod, by simpa only [norm_mul, norm_norm] using hhold⟩

private lemma setIntegral_smooth_solenoidal_mul_grad_eq_zero {G : Set Euclid3}
    {φ : Euclid3 → Vec3C} (hφ : IsSmoothCompactSolenoidalTestOn G φ)
    {ψ : Euclid3 → ℝ} (hψ_cd : ContDiff ℝ ∞ ψ) (hψ_cs : HasCompactSupport ψ) :
    ∫ x in G, ∑ k : Fin 3, φ x k * (partialDerivReal k ψ x : ℂ) = 0 := by
  have hterm_zero (k : Fin 3) :
      ∫ x in G, (φ x k * (partialDerivReal k ψ x : ℂ) +
        TauCeti.PDE.classicalGradVec3C φ x (k, k) * (ψ x : ℂ)) = 0 := by
    have hre_prod : IsSmoothCompactSupportedOn G (fun x ↦ (φ x k).re * ψ x) :=
      ⟨(hφ.1 k).1.1.mul_right, (hφ.1 k).1.2.1.mul hψ_cd,
        tsupport_mul_subset_left.trans (hφ.1 k).1.2.2⟩
    have him_prod : IsSmoothCompactSupportedOn G (fun x ↦ (φ x k).im * ψ x) :=
      ⟨(hφ.1 k).2.1.mul_right, (hφ.1 k).2.2.1.mul hψ_cd,
        tsupport_mul_subset_left.trans (hφ.1 k).2.2.2⟩
    have hd_prod (f : Euclid3 → ℝ) (hf : ContDiff ℝ ∞ f) :
        partialDerivReal k (fun x ↦ f x * ψ x) =
          fun x ↦ partialDerivReal k f x * ψ x + f x * partialDerivReal k ψ x := by
      ext x
      rw [partialDerivReal_apply, partialDerivReal_apply, partialDerivReal_apply,
        fderiv_fun_mul (hf.differentiable (by simp) x) (hψ_cd.differentiable (by simp) x)]
      simp; ring
    have hre_int := TauCeti.PDE.setIntegral_partialDeriv_eq_zero_of_isSmoothCompactSupportedOn
      hre_prod k
    have him_int := TauCeti.PDE.setIntegral_partialDeriv_eq_zero_of_isSmoothCompactSupportedOn
      him_prod k
    rw [hd_prod _ (hφ.1 k).1.2.1] at hre_int
    rw [hd_prod _ (hφ.1 k).2.2.1] at him_int
    have hintegrand : (fun x ↦ φ x k * (partialDerivReal k ψ x : ℂ) +
        TauCeti.PDE.classicalGradVec3C φ x (k, k) * (ψ x : ℂ)) =
        fun x ↦ ((partialDerivReal k (fun y ↦ (φ y k).re) x * ψ x +
          (φ x k).re * partialDerivReal k ψ x : ℝ) : ℂ) +
          Complex.I * ((partialDerivReal k (fun y ↦ (φ y k).im) x * ψ x +
            (φ x k).im * partialDerivReal k ψ x : ℝ) : ℂ) := by
      ext x
      apply Complex.ext <;>
        simp [TauCeti.PDE.classicalGradVec3C_apply] <;> ring
    have hint_re : IntegrableOn (fun x ↦ partialDerivReal k (fun y ↦ (φ y k).re) x * ψ x +
        (φ x k).re * partialDerivReal k ψ x) G volume := by
      rw [← hd_prod _ (hφ.1 k).1.2.1]
      exact (((hre_prod.partialDerivReal k).2.1.continuous).integrable_of_hasCompactSupport
        (hre_prod.partialDerivReal k).1).integrableOn
    have hint_im : IntegrableOn (fun x ↦ partialDerivReal k (fun y ↦ (φ y k).im) x * ψ x +
        (φ x k).im * partialDerivReal k ψ x) G volume := by
      rw [← hd_prod _ (hφ.1 k).2.2.1]
      exact (((him_prod.partialDerivReal k).2.1.continuous).integrable_of_hasCompactSupport
        (him_prod.partialDerivReal k).1).integrableOn
    rw [hintegrand]
    calc ∫ x in G, (((partialDerivReal k (fun y ↦ (φ y k).re) x * ψ x +
            (φ x k).re * partialDerivReal k ψ x : ℝ) : ℂ) +
          Complex.I * ((partialDerivReal k (fun y ↦ (φ y k).im) x * ψ x +
            (φ x k).im * partialDerivReal k ψ x : ℝ) : ℂ))
        = (∫ x in G, ((partialDerivReal k (fun y ↦ (φ y k).re) x * ψ x +
            (φ x k).re * partialDerivReal k ψ x : ℝ) : ℂ)) +
          ∫ x in G, Complex.I * ((partialDerivReal k (fun y ↦ (φ y k).im) x * ψ x +
            (φ x k).im * partialDerivReal k ψ x : ℝ) : ℂ) :=
          integral_add hint_re.ofReal.integrable
            (hint_im.ofReal.integrable.const_mul Complex.I)
      _ = ((∫ x in G, partialDerivReal k (fun y ↦ (φ y k).re) x * ψ x +
            (φ x k).re * partialDerivReal k ψ x : ℝ) : ℂ) +
          Complex.I * ((∫ x in G, partialDerivReal k (fun y ↦ (φ y k).im) x * ψ x +
            (φ x k).im * partialDerivReal k ψ x : ℝ) : ℂ) := by
          rw [integral_const_mul]
          exact congrArg₂ (fun a b : ℂ ↦ a + Complex.I * b) integral_ofReal integral_ofReal
      _ = 0 := by rw [hre_int, him_int]; simp
  have hint_prod (k : Fin 3) :
      IntegrableOn (fun x ↦ φ x k * (partialDerivReal k ψ x : ℂ)) G volume := by
    have hcont : Continuous (fun x ↦ φ x k * (partialDerivReal k ψ x : ℂ)) :=
      ((contDiff_of_isSmoothCompactComplexTestOn (hφ.1 k)).continuous).mul
        (Complex.continuous_ofReal.comp (contDiff_partialDerivReal k hψ_cd).continuous)
    exact (hcont.integrable_of_hasCompactSupport
      (hasCompactSupport_of_isSmoothCompactComplexTestOn (hφ.1 k)).mul_right).integrableOn
  have hint_div (k : Fin 3) :
      IntegrableOn (fun x ↦ TauCeti.PDE.classicalGradVec3C φ x (k, k) * (ψ x : ℂ)) G volume := by
    have hcont : Continuous (fun x ↦ TauCeti.PDE.classicalGradVec3C φ x (k, k) * (ψ x : ℂ)) :=
      ((PiLp.continuous_apply 2 _ (k, k)).comp
        (continuous_classicalGradVec3C_of_test hφ.1)).mul
        (Complex.continuous_ofReal.comp hψ_cd.continuous)
    exact (hcont.integrable_of_hasCompactSupport
      (hψ_cs.comp_left Complex.ofReal_zero).mul_left).integrableOn
  have hsum_zero :
      (∫ x in G, ∑ k : Fin 3, φ x k * (partialDerivReal k ψ x : ℂ)) +
        (∫ x in G, ∑ k : Fin 3, TauCeti.PDE.classicalGradVec3C φ x (k, k) * (ψ x : ℂ)) = 0 := by
    rw [integral_finsetSum Finset.univ fun k _ ↦ hint_prod k,
      integral_finsetSum Finset.univ fun k _ ↦ hint_div k, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun k _ ↦ by
      rw [← integral_add (hint_prod k) (hint_div k)]; exact hterm_zero k
  have hdiv_zero :
      (∫ x in G, ∑ k : Fin 3, TauCeti.PDE.classicalGradVec3C φ x (k, k) * (ψ x : ℂ)) = 0 := by
    have heq : (fun x ↦ ∑ k : Fin 3, TauCeti.PDE.classicalGradVec3C φ x (k, k) * (ψ x : ℂ)) =
      0 := by
      ext x
      rw [← Finset.sum_mul, ← TauCeti.PDE.divOfGrad_def, hφ.2 x, zero_mul, Pi.zero_apply]
    rw [heq]; simp
  rw [hdiv_zero, add_zero] at hsum_zero
  exact hsum_zero

/-- Weak divergence-freeness and vanishing normal trace for every $u \in L^q_\sigma(G)$ ($q > 1$):
for every $\psi \in C_c^\infty(\mathbb{R}^3; \mathbb{R})$ (not necessarily supported inside $G$),
$\int_G \sum_{k=0}^2 u_k(x)\,\partial_{x_k}\psi(x)\,dx = 0$. -/
theorem MemSolenoidalLp.integral_inner_grad_eq_zero {G : Set Euclid3} {q : ℝ} (hq : 1 < q)
    {u : Euclid3 → Vec3C} (hu : MemSolenoidalLp G q u)
    {ψ : Euclid3 → ℝ} (hψ_cd : ContDiff ℝ ∞ ψ) (hψ_cs : HasCompactSupport ψ) :
    ∫ x in G, ∑ k : Fin 3, u x k * (partialDerivReal k ψ x : ℂ) = 0 := by
  obtain ⟨hu_lp, φseq, hφ, htend⟩ := hu
  set q' := q / (q - 1)
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hq'0 : 0 < q' := div_pos hq0 (sub_pos.mpr hq)
  have hinv : q⁻¹ + q'⁻¹ = (1 : ℝ)⁻¹ := by
    dsimp [q']; rw [inv_div]; field_simp [hq0.ne']; ring
  set gradPsi : Euclid3 → Vec3C :=
    fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦ (partialDerivReal k ψ x : ℂ)
  have hgradPsi_lp : MemLp gradPsi (ENNReal.ofReal q') (volume.restrict G) := by
    have hcont : Continuous gradPsi :=
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k ↦
        Complex.continuous_ofReal.comp (contDiff_partialDerivReal k hψ_cd).continuous)
    have hsupp : HasCompactSupport gradPsi := by
      refine HasCompactSupport.of_support_subset_isCompact hψ_cs.isCompact fun x hx ↦ ?_
      rw [Function.mem_support] at hx
      by_contra hnot
      apply hx
      ext k
      have hk0 : partialDerivReal k ψ x = 0 :=
        image_eq_zero_of_notMem_tsupport fun hm ↦ hnot (tsupport_partialDerivReal_subset k ψ hm)
      simp only [gradPsi]
      rw [WithLp.ofLp_toLp, hk0, Complex.ofReal_zero]
      rfl
    exact (hcont.memLp_of_hasCompactSupport hsupp).restrict G
  have heq_n (n : ℕ) :
      ∫ x in G, ∑ k : Fin 3, u x k * (partialDerivReal k ψ x : ℂ) =
        ∫ x in G, ∑ k : Fin 3, (u x k - φseq n x k) * (partialDerivReal k ψ x : ℂ) := by
    have h1 := (integrable_and_integral_mul_norm_le_ws hq0 hq'0 hinv hu_lp hgradPsi_lp).1
    have hφ_lp := (TauCeti.PDE.memLp_of_isSmoothCompactVec3TestOn_lp (hφ n).1
      (ENNReal.ofReal q) (U := G)).1
    have h2 := (integrable_and_integral_mul_norm_le_ws hq0 hq'0 hinv hφ_lp hgradPsi_lp).1
    have hint1 : Integrable (fun x ↦ ∑ k : Fin 3, u x k * (partialDerivReal k ψ x : ℂ))
        (volume.restrict G) :=
      h1.mono' ((((PiLp.continuous_apply 2 _ 0).comp_aestronglyMeasurable
            hu_lp.aestronglyMeasurable).mul
          (Complex.continuous_ofReal.comp
            (contDiff_partialDerivReal 0 hψ_cd).continuous).aestronglyMeasurable).add
        (((PiLp.continuous_apply 2 _ 1).comp_aestronglyMeasurable
            hu_lp.aestronglyMeasurable).mul
          (Complex.continuous_ofReal.comp
            (contDiff_partialDerivReal 1 hψ_cd).continuous).aestronglyMeasurable) |>.add
        (((PiLp.continuous_apply 2 _ 2).comp_aestronglyMeasurable
            hu_lp.aestronglyMeasurable).mul
          (Complex.continuous_ofReal.comp
            (contDiff_partialDerivReal 2 hψ_cd).continuous).aestronglyMeasurable) |>.congr
        (Eventually.of_forall fun x ↦ by simp [Fin.sum_univ_three, add_assoc]))
        (Eventually.of_forall fun x ↦
          (TauCeti.PDE.norm_sum_mul_vec3_le (u x) (gradPsi x)).trans_eq (by simp [gradPsi]))
    have hint2 : Integrable (fun x ↦ ∑ k : Fin 3, φseq n x k * (partialDerivReal k ψ x : ℂ))
        (volume.restrict G) :=
      h2.mono' ((((PiLp.continuous_apply 2 _ 0).comp_aestronglyMeasurable
            hφ_lp.aestronglyMeasurable).mul
          (Complex.continuous_ofReal.comp
            (contDiff_partialDerivReal 0 hψ_cd).continuous).aestronglyMeasurable).add
        (((PiLp.continuous_apply 2 _ 1).comp_aestronglyMeasurable
            hφ_lp.aestronglyMeasurable).mul
          (Complex.continuous_ofReal.comp
            (contDiff_partialDerivReal 1 hψ_cd).continuous).aestronglyMeasurable) |>.add
        (((PiLp.continuous_apply 2 _ 2).comp_aestronglyMeasurable
            hφ_lp.aestronglyMeasurable).mul
          (Complex.continuous_ofReal.comp
            (contDiff_partialDerivReal 2 hψ_cd).continuous).aestronglyMeasurable) |>.congr
        (Eventually.of_forall fun x ↦ by simp [Fin.sum_univ_three, add_assoc]))
        (Eventually.of_forall fun x ↦
          (TauCeti.PDE.norm_sum_mul_vec3_le (φseq n x) (gradPsi x)).trans_eq (by simp [gradPsi]))
    rw [← sub_zero (∫ x in G, ∑ k : Fin 3, u x k * (partialDerivReal k ψ x : ℂ)),
      ← setIntegral_smooth_solenoidal_mul_grad_eq_zero (hφ n) hψ_cd hψ_cs,
      ← integral_sub hint1 hint2]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp [sub_mul, Finset.sum_sub_distrib]
  have hnorm_le (n : ℕ) :
      ‖∫ x in G, ∑ k : Fin 3, u x k * (partialDerivReal k ψ x : ℂ)‖ ≤
        lpNorm (u - φseq n) (ENNReal.ofReal q) (volume.restrict G) *
          lpNorm gradPsi (ENNReal.ofReal q') (volume.restrict G) := by
    rw [heq_n n]
    have hdiff_lp := hu_lp.sub (TauCeti.PDE.memLp_of_isSmoothCompactVec3TestOn_lp (hφ n).1
      (ENNReal.ofReal q) (U := G)).1
    obtain ⟨hprod, hhold⟩ :=
      integrable_and_integral_mul_norm_le_ws hq0 hq'0 hinv hdiff_lp hgradPsi_lp
    exact (norm_integral_le_integral_norm _).trans <|
      (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _) hprod
        (Eventually.of_forall fun x ↦
          (TauCeti.PDE.norm_sum_mul_vec3_le (u x - φseq n x) (gradPsi x)).trans_eq
            (by simp [gradPsi]))).trans hhold
  exact norm_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds
    (squeeze_zero (fun _ ↦ norm_nonneg _) hnorm_le (by simpa using htend.mul_const _)))

/-- Membership in the radially weighted solenoidal space $L^q_{\alpha,\sigma}(G) =
L^q_\alpha(G; \mathbb{C}^3) \cap L^q_\sigma(G)$. -/
def MemWeightedSolenoidalLp (G : Set Euclid3) (q α : ℝ) (u : Euclid3 → Vec3C) : Prop :=
  MemWeightedLp G (ENNReal.ofReal q) α u ∧ MemSolenoidalLp G q u

/-- Characterization of `MemWeightedSolenoidalLp`. -/
@[simp, grind =]
theorem memWeightedSolenoidalLp_iff {G : Set Euclid3} {q α : ℝ} {u : Euclid3 → Vec3C} :
    MemWeightedSolenoidalLp G q α u ↔
      MemWeightedLp G (ENNReal.ofReal q) α u ∧ MemSolenoidalLp G q u :=
  Iff.rfl

/-- Zero vector field belongs to $L^q_{\alpha,\sigma}(G)$. -/
theorem memWeightedSolenoidalLp_zero (G : Set Euclid3) (q α : ℝ) :
    MemWeightedSolenoidalLp G q α 0 :=
  ⟨memWeightedLp_zero G (ENNReal.ofReal q) α, memSolenoidalLp_zero G q⟩

/-- Every smooth compactly supported solenoidal test field belongs to $L^q_{\alpha,\sigma}(G)$
for every exponent $\alpha \in \mathbb{R}$. -/
theorem memWeightedSolenoidalLp_of_isSmoothCompactSolenoidalTestOn {G : Set Euclid3} (q α : ℝ)
    {φ : Euclid3 → Vec3C} (hφ : IsSmoothCompactSolenoidalTestOn G φ) :
    MemWeightedSolenoidalLp G q α φ := by
  refine ⟨?_, memSolenoidalLp_of_isSmoothCompactSolenoidalTestOn q hφ⟩
  have hcont : Continuous (weightedField α φ) := by
    have hφ_cont : Continuous φ := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦
      (contDiff_of_isSmoothCompactComplexTestOn (hφ.1 j)).continuous)
    exact (continuous_weightPow α).smul hφ_cont
  have hsupp : HasCompactSupport (weightedField α φ) := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_iUnion fun j : Fin 3 ↦
        (hasCompactSupport_of_isSmoothCompactComplexTestOn (hφ.1 j)).isCompact) fun x hx ↦ ?_
    rw [Function.mem_support] at hx
    by_contra hnot
    apply hx
    rw [weightedField_apply]
    have h0 : φ x = 0 := by
      ext j
      exact image_eq_zero_of_notMem_tsupport (f := fun y ↦ φ y j) fun hm ↦
        hnot (mem_iUnion.mpr ⟨j, hm⟩)
    simp [h0]
  exact (hcont.memLp_of_hasCompactSupport hsupp).restrict G

/-- Exponent monotonicity for $L^q_{\alpha,\sigma}(G)$: if $\alpha_1 \le \alpha_2$, then
$L^q_{\alpha_2,\sigma}(G) \subseteq L^q_{\alpha_1,\sigma}(G)$. -/
theorem MemWeightedSolenoidalLp.mono_exp {G : Set Euclid3} {q α₁ α₂ : ℝ} (hα : α₁ ≤ α₂)
    {u : Euclid3 → Vec3C} (hu : MemWeightedSolenoidalLp G q α₂ u) :
    MemWeightedSolenoidalLp G q α₁ u :=
  ⟨(hu.1.mono_exp hα).1, hu.2⟩

/-- Closure of $L^q_{\alpha,\sigma}(G)$ under addition for $q \ge 1$. -/
theorem MemWeightedSolenoidalLp.add {G : Set Euclid3} {q α : ℝ} (hq : 1 ≤ q)
    {u v : Euclid3 → Vec3C}
    (hu : MemWeightedSolenoidalLp G q α u) (hv : MemWeightedSolenoidalLp G q α v) :
    MemWeightedSolenoidalLp G q α (u + v) :=
  ⟨hu.1.add hv.1, hu.2.add hq hv.2⟩

/-- Closure of $L^q_{\alpha,\sigma}(G)$ under complex scalar multiplication. -/
theorem MemWeightedSolenoidalLp.smul {G : Set Euclid3} {q α : ℝ} (c : ℂ)
    {u : Euclid3 → Vec3C} (hu : MemWeightedSolenoidalLp G q α u) :
    MemWeightedSolenoidalLp G q α (c • u) :=
  ⟨hu.1.smul c, hu.2.smul c⟩

/-- Almost-everywhere invariance of $L^q_{\alpha,\sigma}(G)$. -/
theorem MemWeightedSolenoidalLp.congr_ae {G : Set Euclid3} {q α : ℝ}
    {u v : Euclid3 → Vec3C} (hu : MemWeightedSolenoidalLp G q α u)
    (h : u =ᵐ[volume.restrict G] v) :
    MemWeightedSolenoidalLp G q α v :=
  ⟨hu.1.congr_ae h, hu.2.congr_ae h⟩

end SolenoidalSpaces

/-! ### Weighted Oseen Regularity Spaces $Y_q(G)$, $Z_{q,\alpha}(G)$, and $Z_q(G)$ -/

section OseenRegularitySpaces

/-- Weighted second-order Oseen velocity regularity space $Y_q(G)$: triples $(u, Du, D^2 u)$
such that $u \in L^q_\sigma(G)$, $u|_{\partial G} = 0$ in $W^{1,q}_{\mathrm{loc}}$,
$D^2 u$ is the weak spatial Hessian of $u$, $(1 + \|x\|) Du \in L^q(G)$, and
$D^2 u \in L^q(G)$. -/
def MemOseenWeightedY (G : Set Euclid3) (q : ℝ)
    (u : Euclid3 → Vec3C) (Du : Euclid3 → Mat3C) (D2u : Euclid3 → Hess3C) : Prop :=
  MemSolenoidalLp G q u ∧
    TauCeti.PDE.HasZeroDirichletTraceOn G q u Du ∧
    TauCeti.PDE.HasWeakSpatialHessVec G u Du D2u ∧
    MemWeightedLp G (ENNReal.ofReal q) 1 Du ∧
    MemLp D2u (ENNReal.ofReal q) (volume.restrict G)

/-- Characterization of `MemOseenWeightedY`. -/
@[simp, grind =]
theorem memOseenWeightedY_iff {G : Set Euclid3} {q : ℝ}
    {u : Euclid3 → Vec3C} {Du : Euclid3 → Mat3C} {D2u : Euclid3 → Hess3C} :
    MemOseenWeightedY G q u Du D2u ↔
      MemSolenoidalLp G q u ∧
        TauCeti.PDE.HasZeroDirichletTraceOn G q u Du ∧
        TauCeti.PDE.HasWeakSpatialHessVec G u Du D2u ∧
        MemWeightedLp G (ENNReal.ofReal q) 1 Du ∧
        MemLp D2u (ENNReal.ofReal q) (volume.restrict G) :=
  Iff.rfl

/-- Norm on the weighted second-order Oseen space $Y_q(G)$:
$\|u\|_{Y_q(G)} = \|u\|_{L^q(G)} + \|Du\|_{L^q_1(G)} + \|D^2 u\|_{L^q(G)}$. -/
noncomputable def oseenWeightedYNorm (G : Set Euclid3) (q : ℝ)
    (u : Euclid3 → Vec3C) (Du : Euclid3 → Mat3C) (D2u : Euclid3 → Hess3C) : ℝ :=
  lpNorm u (ENNReal.ofReal q) (volume.restrict G) +
    weightedLpNorm G (ENNReal.ofReal q) 1 Du +
    lpNorm D2u (ENNReal.ofReal q) (volume.restrict G)

/-- Definitional unfolding of `oseenWeightedYNorm`. -/
theorem oseenWeightedYNorm_def (G : Set Euclid3) (q : ℝ)
    (u : Euclid3 → Vec3C) (Du : Euclid3 → Mat3C) (D2u : Euclid3 → Hess3C) :
    oseenWeightedYNorm G q u Du D2u =
      lpNorm u (ENNReal.ofReal q) (volume.restrict G) +
        weightedLpNorm G (ENNReal.ofReal q) 1 Du +
        lpNorm D2u (ENNReal.ofReal q) (volume.restrict G) := by
  unfold oseenWeightedYNorm; rfl

/-- Nonnegativity of `oseenWeightedYNorm`. -/
theorem oseenWeightedYNorm_nonneg (G : Set Euclid3) (q : ℝ)
    (u : Euclid3 → Vec3C) (Du : Euclid3 → Mat3C) (D2u : Euclid3 → Hess3C) :
    0 ≤ oseenWeightedYNorm G q u Du D2u :=
  add_nonneg (add_nonneg lpNorm_nonneg (weightedLpNorm_nonneg G (ENNReal.ofReal q) 1 Du))
    lpNorm_nonneg

/-- `oseenWeightedYNorm` of the zero triple $(0, 0, 0)$ vanishes. -/
@[simp]
theorem oseenWeightedYNorm_zero (G : Set Euclid3) (q : ℝ) :
    oseenWeightedYNorm G q 0 0 0 = 0 := by
  simp [oseenWeightedYNorm, lpNorm_zero]

/-- Almost-everywhere congruence for `oseenWeightedYNorm`. -/
theorem oseenWeightedYNorm_congr_ae {G : Set Euclid3} {q : ℝ}
    {u₁ u₂ : Euclid3 → Vec3C} {Du₁ Du₂ : Euclid3 → Mat3C} {D2u₁ D2u₂ : Euclid3 → Hess3C}
    (hu : u₁ =ᵐ[volume.restrict G] u₂) (hDu : Du₁ =ᵐ[volume.restrict G] Du₂)
    (hD2u : D2u₁ =ᵐ[volume.restrict G] D2u₂) :
    oseenWeightedYNorm G q u₁ Du₁ D2u₁ = oseenWeightedYNorm G q u₂ Du₂ D2u₂ := by
  rw [oseenWeightedYNorm_def, oseenWeightedYNorm_def, lpNorm, lpNorm, lpNorm, lpNorm,
    congrArg ENNReal.toReal (eLpNorm_congr_ae hu),
    weightedLpNorm_congr_ae hDu,
    congrArg ENNReal.toReal (eLpNorm_congr_ae hD2u)]

/-- Weighted first-order Oseen velocity regularity space $Z_{q,\alpha}(G)$: pairs $(u, Du)$
with $u \in L^q_\sigma(G)$, weak gradient $Du$, and $(1 + \|x\|)^\alpha Du \in L^q(G)$. -/
def MemOseenWeightedOrderZ (G : Set Euclid3) (q α : ℝ)
    (u : Euclid3 → Vec3C) (Du : Euclid3 → Mat3C) : Prop :=
  MemSolenoidalLp G q u ∧
    TauCeti.PDE.HasWeakSpatialGradVec G u Du ∧
    MemWeightedLp G (ENNReal.ofReal q) α Du

/-- Characterization of `MemOseenWeightedOrderZ`. -/
@[simp, grind =]
theorem memOseenWeightedOrderZ_iff {G : Set Euclid3} {q α : ℝ}
    {u : Euclid3 → Vec3C} {Du : Euclid3 → Mat3C} :
    MemOseenWeightedOrderZ G q α u Du ↔
      MemSolenoidalLp G q u ∧
        TauCeti.PDE.HasWeakSpatialGradVec G u Du ∧
        MemWeightedLp G (ENNReal.ofReal q) α Du :=
  Iff.rfl

/-- Norm on the weighted first-order Oseen space $Z_{q,\alpha}(G)$:
$\|u\|_{Z_{q,\alpha}(G)} = \|u\|_{L^q(G)} + \|Du\|_{L^q_\alpha(G)}$. -/
noncomputable def oseenWeightedOrderZNorm (G : Set Euclid3) (q α : ℝ)
    (u : Euclid3 → Vec3C) (Du : Euclid3 → Mat3C) : ℝ :=
  lpNorm u (ENNReal.ofReal q) (volume.restrict G) +
    weightedLpNorm G (ENNReal.ofReal q) α Du

/-- Definitional unfolding of `oseenWeightedOrderZNorm`. -/
theorem oseenWeightedOrderZNorm_def (G : Set Euclid3) (q α : ℝ)
    (u : Euclid3 → Vec3C) (Du : Euclid3 → Mat3C) :
    oseenWeightedOrderZNorm G q α u Du =
      lpNorm u (ENNReal.ofReal q) (volume.restrict G) +
        weightedLpNorm G (ENNReal.ofReal q) α Du := by
  unfold oseenWeightedOrderZNorm; rfl

/-- Nonnegativity of `oseenWeightedOrderZNorm`. -/
theorem oseenWeightedOrderZNorm_nonneg (G : Set Euclid3) (q α : ℝ)
    (u : Euclid3 → Vec3C) (Du : Euclid3 → Mat3C) :
    0 ≤ oseenWeightedOrderZNorm G q α u Du :=
  add_nonneg lpNorm_nonneg (weightedLpNorm_nonneg G (ENNReal.ofReal q) α Du)

/-- `oseenWeightedOrderZNorm` of the zero pair $(0, 0)$ vanishes. -/
@[simp]
theorem oseenWeightedOrderZNorm_zero (G : Set Euclid3) (q α : ℝ) :
    oseenWeightedOrderZNorm G q α 0 0 = 0 := by
  simp [oseenWeightedOrderZNorm, lpNorm_zero]

/-- Weighted first-order Oseen velocity space $Z_q(G) = Z_{q,1}(G)$. -/
abbrev MemOseenWeightedZ (G : Set Euclid3) (q : ℝ)
    (u : Euclid3 → Vec3C) (Du : Euclid3 → Mat3C) : Prop :=
  MemOseenWeightedOrderZ G q 1 u Du

/-- Norm on $Z_q(G) = Z_{q,1}(G)$. -/
noncomputable abbrev oseenWeightedZNorm (G : Set Euclid3) (q : ℝ)
    (u : Euclid3 → Vec3C) (Du : Euclid3 → Mat3C) : ℝ :=
  oseenWeightedOrderZNorm G q 1 u Du

/-- Continuous embedding $Y_q(G) \hookrightarrow Z_q(G)$. -/
theorem MemOseenWeightedY.memOseenWeightedZ {G : Set Euclid3} {q : ℝ}
    {u : Euclid3 → Vec3C} {Du : Euclid3 → Mat3C} {D2u : Euclid3 → Hess3C}
    (h : MemOseenWeightedY G q u Du D2u) :
    MemOseenWeightedZ G q u Du :=
  ⟨h.1, h.2.2.1.1, h.2.2.2.1⟩

/-- Norm bound $\|u\|_{Z_q(G)} \le \|u\|_{Y_q(G)}$. -/
theorem oseenWeightedZNorm_le_oseenWeightedYNorm (G : Set Euclid3) (q : ℝ)
    (u : Euclid3 → Vec3C) (Du : Euclid3 → Mat3C) (D2u : Euclid3 → Hess3C) :
    oseenWeightedZNorm G q u Du ≤ oseenWeightedYNorm G q u Du D2u :=
  le_add_of_nonneg_right lpNorm_nonneg

/-- Unweighted gradient integrability: every $(u, Du, D^2 u) \in Y_q(G)$ satisfies
$Du \in L^q(G; \mathbb{C}^{3 \times 3})$ and $\|Du\|_{L^q(G)} \le \|Du\|_{L^q_1(G)}$. -/
theorem MemOseenWeightedY.memLp_grad {G : Set Euclid3} {q : ℝ}
    {u : Euclid3 → Vec3C} {Du : Euclid3 → Mat3C} {D2u : Euclid3 → Hess3C}
    (h : MemOseenWeightedY G q u Du D2u) :
    MemLp Du (ENNReal.ofReal q) (volume.restrict G) ∧
      lpNorm Du (ENNReal.ofReal q) (volume.restrict G) ≤
        weightedLpNorm G (ENNReal.ofReal q) 1 Du :=
  h.2.2.2.1.memLp zero_le_one

/-- Every smooth compactly supported solenoidal test field $\varphi \in C_{c,\sigma}^\infty(G)$
belongs to $Y_q(G)$ (and hence also to $Z_{q,\alpha}(G)$ for every $\alpha \in \mathbb{R}$) with its
classical gradient and Hessian. -/
theorem memOseenWeightedY_of_isSmoothCompactSolenoidalTestOn {G : Set Euclid3} (q : ℝ)
    {φ : Euclid3 → Vec3C} (hφ : IsSmoothCompactSolenoidalTestOn G φ) :
    MemOseenWeightedY G q φ (TauCeti.PDE.classicalGradVec3C φ)
      (TauCeti.PDE.classicalHessVec3C φ) := by
  have hwgrad_lp :
      MemWeightedLp G (ENNReal.ofReal q) 1 (TauCeti.PDE.classicalGradVec3C φ) :=
    (((continuous_weightPow 1).smul
      (continuous_classicalGradVec3C_of_test hφ.1)).memLp_of_hasCompactSupport
      (hasCompactSupport_classicalGradVec3C_of_test hφ.1).smul_left).restrict G
  exact ⟨memSolenoidalLp_of_isSmoothCompactSolenoidalTestOn q hφ,
    TauCeti.PDE.hasZeroDirichletTraceOn_of_isSmoothCompactVec3TestOn q hφ.1,
    TauCeti.PDE.hasWeakSpatialHessVec_of_isSmoothCompactVec3TestOn hφ.1,
    hwgrad_lp,
    (TauCeti.PDE.memLp_of_isSmoothCompactVec3TestOn_lp hφ.1 (ENNReal.ofReal q) (U := G)).2.2⟩

/-- Every smooth compactly supported solenoidal test field $\varphi \in C_{c,\sigma}^\infty(G)$
belongs to $Z_{q,\alpha}(G)$ for all $q, \alpha \in \mathbb{R}$. -/
theorem memOseenWeightedOrderZ_of_isSmoothCompactSolenoidalTestOn {G : Set Euclid3} (q α : ℝ)
    {φ : Euclid3 → Vec3C} (hφ : IsSmoothCompactSolenoidalTestOn G φ) :
    MemOseenWeightedOrderZ G q α φ (TauCeti.PDE.classicalGradVec3C φ) :=
  ⟨memSolenoidalLp_of_isSmoothCompactSolenoidalTestOn q hφ,
    (TauCeti.PDE.hasWeakSpatialHessVec_of_isSmoothCompactVec3TestOn hφ.1).1,
    (((continuous_weightPow α).smul
      (continuous_classicalGradVec3C_of_test hφ.1)).memLp_of_hasCompactSupport
      (hasCompactSupport_classicalGradVec3C_of_test hφ.1).smul_left).restrict G⟩

end OseenRegularitySpaces

/-! ### Positive and Negative Non-Degeneracy Witnesses -/

section Witnesses

private lemma curlBumpVec3_not_ae_zero_ws {G : Set Euclid3} {χ : Euclid3 → ℝ}
    (hd2 : ¬ (partialDerivReal 2 χ =ᵐ[volume.restrict G] 0)) :
    ¬ (TauCeti.PDE.curlBumpVec3 χ =ᵐ[volume.restrict G] 0) :=
  fun hae ↦ hd2 (hae.mono fun _ hx ↦ Complex.ofReal_eq_zero.mp
    (by simpa using congrArg (fun v : Vec3C ↦ v 1) hx))

/-- Positive witness: every nonempty open set $G \subseteq \mathbb{R}^3$ admits a non-zero
element $(u, Du, D^2 u) \in Y_q(G)$ for every $q \in \mathbb{R}$. -/
theorem exists_not_ae_zero_memOseenWeightedY {G : Set Euclid3} (hG : IsOpen G)
    (hne : G.Nonempty) (q : ℝ) :
    ∃ (u : Euclid3 → Vec3C) (Du : Euclid3 → Mat3C) (D2u : Euclid3 → Hess3C),
      ¬ (u =ᵐ[volume.restrict G] 0) ∧ MemOseenWeightedY G q u Du D2u := by
  obtain ⟨χ, hχ, _, hd_ne⟩ := exists_smoothBump_partialDeriv_not_ae_zero hG hne
  exact ⟨TauCeti.PDE.curlBumpVec3 χ,
    TauCeti.PDE.classicalGradVec3C (TauCeti.PDE.curlBumpVec3 χ),
    TauCeti.PDE.classicalHessVec3C (TauCeti.PDE.curlBumpVec3 χ),
    curlBumpVec3_not_ae_zero_ws (hd_ne 2),
    memOseenWeightedY_of_isSmoothCompactSolenoidalTestOn q
      (isSmoothCompactSolenoidalTestOn_curlBumpVec3 hχ)⟩

/-- Positive witness: every nonempty open set $G \subseteq \mathbb{R}^3$ admits a non-zero
element $u \in L^q_{\alpha,\sigma}(G)$ for all $q, \alpha \in \mathbb{R}$. -/
theorem exists_not_ae_zero_memWeightedSolenoidalLp {G : Set Euclid3} (hG : IsOpen G)
    (hne : G.Nonempty) (q α : ℝ) :
    ∃ u : Euclid3 → Vec3C,
      ¬ (u =ᵐ[volume.restrict G] 0) ∧ MemWeightedSolenoidalLp G q α u := by
  obtain ⟨χ, hχ, _, hd_ne⟩ := exists_smoothBump_partialDeriv_not_ae_zero hG hne
  exact ⟨TauCeti.PDE.curlBumpVec3 χ,
    curlBumpVec3_not_ae_zero_ws (hd_ne 2),
    memWeightedSolenoidalLp_of_isSmoothCompactSolenoidalTestOn q α
      (isSmoothCompactSolenoidalTestOn_curlBumpVec3 hχ)⟩

/-- Negative witness: for $q > 0$ and $\alpha \ge 0$, the nonzero constant vector field
$u \equiv e_0$ fails `MemWeightedLp Set.univ (ENNReal.ofReal q) α`. -/
theorem not_memWeightedLp_const_e0_univ {q α : ℝ} (hq : 0 < q) (hα : 0 ≤ α) :
    ¬ MemWeightedLp (univ : Set Euclid3) (ENNReal.ofReal q) α
        (fun _ : Euclid3 ↦ (EuclideanSpace.single 0 (1 : ℂ) : Vec3C)) := by
  intro hmem
  have hmem_compl : MemWeightedLp (closedBall (0 : Euclid3) 1)ᶜ (ENNReal.ofReal q) α
      (fun _ : Euclid3 ↦ (EuclideanSpace.single 0 (1 : ℂ) : Vec3C)) :=
    (hmem.mono_set (subset_univ _)).1
  have hmem0 := (hmem_compl.memLp hα).1
  exact one_ne_zero (by
    simpa using congrArg (fun w : Vec3C ↦ w 0)
      (TauCeti.PDE.eq_zero_of_ae_eq_const_of_memLp_exterior (by omega)
        (TauCeti.PDE.isExteriorOpenSet_compl_closedBall zero_le_one)
        (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top hmem0 EventuallyEq.rfl) :
      (1 : ℂ) = 0)

/-- Negative witness: for $q > 0$, the nonzero constant vector field $u \equiv e_0$ fails
`MemSolenoidalLp` on the exterior domain $(\overline{B}(0, 1/2))^c$. -/
theorem not_memSolenoidalLp_const_e0_exterior {q : ℝ} (hq : 0 < q) :
    ¬ MemSolenoidalLp (closedBall (0 : Euclid3) (1 / 2))ᶜ q
        (fun _ : Euclid3 ↦ (EuclideanSpace.single 0 (1 : ℂ) : Vec3C)) := by
  intro hsol
  exact one_ne_zero (by
    simpa using congrArg (fun w : Vec3C ↦ w 0)
      (TauCeti.PDE.eq_zero_of_ae_eq_const_of_memLp_exterior (by omega)
        (TauCeti.PDE.isExteriorOpenSet_compl_closedBall (by norm_num))
        (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top hsol.memLp EventuallyEq.rfl) :
      (1 : ℂ) = 0)

/-- Negative witness: for $q > 1$, the constant field $u \equiv e_0$ with zero gradient fails
`HasZeroDirichletTraceOn` on the unit ball $B(0, 1)$. -/
theorem not_hasZeroDirichletTraceOn_const_e0_ball {q : ℝ} (hq : 1 < q) :
    ¬ TauCeti.PDE.HasZeroDirichletTraceOn (ball (0 : Euclid3) 1) q
        (fun _ ↦ EuclideanSpace.single 0 1) 0 :=
  TauCeti.PDE.not_hasZeroDirichletTraceOn_const_nonzero_ball hq

/-- Negative witness: for any nonempty open $G \subseteq \mathbb{R}^3$ and $q > 1$, the gradient
of a non-constant smooth compactly supported bump $\chi \in C_c^\infty(G; \mathbb{R})$ fails
`MemSolenoidalLp G q` (since $\int_G \|\nabla \chi\|^2\,dx = 0$ would contradict
$\partial_k \chi \ne 0$). -/
theorem not_memSolenoidalLp_grad_bump {G : Set Euclid3} (hG : IsOpen G) (hne : G.Nonempty)
    {q : ℝ} (hq : 1 < q) :
    ∃ u : Euclid3 → Vec3C, IsSmoothCompactVec3TestOn G u ∧ ¬ MemSolenoidalLp G q u := by
  obtain ⟨χ, hχ, _, hd_ne⟩ := exists_smoothBump_partialDeriv_not_ae_zero hG hne
  let gradChi : Euclid3 → Vec3C :=
    fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦ (partialDerivReal k χ x : ℂ)
  have hgrad_test : IsSmoothCompactVec3TestOn G gradChi := fun k ↦ by
    rw [isSmoothCompactComplexTestOn_iff,
      show (fun x ↦ (gradChi x k).re) = partialDerivReal k χ by ext x; simp [gradChi],
      show (fun x ↦ (gradChi x k).im) = fun _ ↦ 0 by ext x; simp [gradChi]]
    exact ⟨hχ.partialDerivReal k, ⟨HasCompactSupport.zero, contDiff_const, by simp⟩⟩
  refine ⟨gradChi, hgrad_test, fun hsol ↦ ?_⟩
  have hint0 := hsol.integral_inner_grad_eq_zero hq hχ.2.1 hχ.1
  have hint_real : ∫ x in G, ∑ k : Fin 3, partialDerivReal k χ x ^ 2 = 0 := by
    have heq : (fun x ↦ ∑ k : Fin 3, gradChi x k * (partialDerivReal k χ x : ℂ)) =
        fun x ↦ ((∑ k : Fin 3, partialDerivReal k χ x ^ 2 : ℝ) : ℂ) := by
      ext x
      have hcomp (k : Fin 3) : gradChi x k = (partialDerivReal k χ x : ℂ) := rfl
      simp only [hcomp, sq]
      push_cast
      rfl
    rw [heq, show ∫ x in G, ((∑ k : Fin 3, partialDerivReal k χ x ^ 2 : ℝ) : ℂ) =
      ((∫ x in G, ∑ k : Fin 3, partialDerivReal k χ x ^ 2 : ℝ) : ℂ) from integral_ofReal,
      Complex.ofReal_eq_zero] at hint0
    exact hint0
  have hcont_sum : Continuous (fun x ↦ ∑ k : Fin 3, partialDerivReal k χ x ^ 2) := by
    rw [funext fun x ↦ Fin.sum_univ_three (fun k ↦ partialDerivReal k χ x ^ 2)]
    exact (((contDiff_partialDerivReal 0 hχ.2.1).continuous.fun_pow 2).fun_add
      ((contDiff_partialDerivReal 1 hχ.2.1).continuous.fun_pow 2)).fun_add
      ((contDiff_partialDerivReal 2 hχ.2.1).continuous.fun_pow 2)
  have hsupp_sum : HasCompactSupport (fun x ↦ ∑ k : Fin 3, partialDerivReal k χ x ^ 2) := by
    refine HasCompactSupport.of_support_subset_isCompact hχ.1.isCompact fun x hx ↦ ?_
    rw [Function.mem_support] at hx
    by_contra hnot
    apply hx
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hk0 : partialDerivReal k χ x = 0 :=
      image_eq_zero_of_notMem_tsupport fun hm ↦ hnot (tsupport_partialDerivReal_subset k χ hm)
    rw [hk0]
    simp
  have hae0 : (fun x ↦ ∑ k : Fin 3, partialDerivReal k χ x ^ 2) =ᵐ[volume.restrict G] 0 := by
    rw [← integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun x ↦ Finset.sum_nonneg fun k _ ↦ sq_nonneg _)
      (hcont_sum.integrable_of_hasCompactSupport hsupp_sum).integrableOn]
    exact hint_real
  exact hd_ne 0 (hae0.mono fun x hx ↦ by
    have hle : partialDerivReal 0 χ x ^ 2 ≤ ∑ k : Fin 3, partialDerivReal k χ x ^ 2 :=
      Finset.single_le_sum (f := fun k : Fin 3 ↦ partialDerivReal k χ x ^ 2)
        (fun k _ ↦ sq_nonneg _) (Finset.mem_univ (0 : Fin 3))
    have hx0 : ∑ k : Fin 3, partialDerivReal k χ x ^ 2 = 0 := hx
    nlinarith [sq_nonneg (partialDerivReal 0 χ x)])

end Witnesses

end OseenEvolution
