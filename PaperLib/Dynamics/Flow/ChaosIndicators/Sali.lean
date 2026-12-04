module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import TauCeti.Dynamics.Flow.Variational

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The Smaller Alignment Index (SALI) and Variational Alignment Asymptotics

This module develops the Smaller Alignment Index ($\mathrm{SALI}$), introduced by Skokos (2001) as
a variational chaos indicator tracking the parallel and antiparallel alignment of two normalized
tangent deviation vectors along continuous flows and discrete maps.

## Main declarations

* `PaperLib.Dynamics.unitDirection`, `PaperLib.Dynamics.parallelAlignIndex`,
  `PaperLib.Dynamics.antiparallelAlignIndex`, `PaperLib.Dynamics.sali`: normalized deviation
  vectors, $d_+$, $d_-$, and $\mathrm{SALI} = \min(d_+, d_-)$.
* `PaperLib.Dynamics.sali_comm`, `PaperLib.Dynamics.sali_nonneg`, `PaperLib.Dynamics.sali_le_two`,
  `PaperLib.Dynamics.sali_smul_smul`, `PaperLib.Dynamics.sali_linearIsometry`,
  `PaperLib.Dynamics.sali_linearIsometryEquiv`: symmetry, nonnegativity, normed upper bound,
  scale and isometric invariance.
* `PaperLib.Dynamics.parallelAlignIndex_sq_add_antiparallelAlignIndex_sq`,
  `PaperLib.Dynamics.parallelAlignIndex_sq_eq`, `PaperLib.Dynamics.antiparallelAlignIndex_sq_eq`,
  `PaperLib.Dynamics.sali_sq_eq`, `PaperLib.Dynamics.sali_le_sqrt_two`,
  `PaperLib.Dynamics.sali_eq_zero_iff`, `PaperLib.Dynamics.sali_pos_iff`,
  `PaperLib.Dynamics.sali_eq_sqrt_two_iff`, `PaperLib.Dynamics.logb_sali_le`,
  `PaperLib.Dynamics.logb_ten_sali_le`: inner-product geometry, sharp bounds
  $0 \le \mathrm{SALI} \le \sqrt{2}$, collinearity and orthogonality characterizations, and
  logarithmic upper bounds.
* `PaperLib.Dynamics.flowSali`, `PaperLib.Dynamics.iterateSali`,
  `PaperLib.Dynamics.fderiv_flowOfLipschitz_apply_ne_zero`,
  `PaperLib.Dynamics.hasDerivAt_unitDirection_flowOfLipschitz`,
  `PaperLib.Dynamics.flowSali_const_of_isometry`: variational $\mathrm{SALI}$ along flows and
  maps, nonvanishing of linearized deviations, the tangent-sphere variational ODE, and constancy
  under isometric linearized evolution.
* `PaperLib.Dynamics.tendsto_sq_mul_sali_shear`,
  `PaperLib.Dynamics.tendsto_nat_mul_sali_shear_tangent`,
  `PaperLib.Dynamics.tendsto_exp_mul_sali_hyperbolic`,
  `PaperLib.Dynamics.tendsto_exp_two_mul_sali_hyperbolic_nat`,
  `PaperLib.Dynamics.tendsto_exp_sali_hyperbolic_zero`,
  `PaperLib.Dynamics.tendsto_sali_of_tendsto_inv_smul`,
  `PaperLib.Dynamics.tendsto_sali_integrable_torus`: polynomial ($n^{-2}, n^{-1}$), exponential
  ($e^{-(\mu_1 - \mu_2)t}, e^{-2\mu_1 n}, e^{-\mu_1 t}$), and constant integrable-torus regimes.
* `PaperLib.Dynamics.planarRotationFlow`, `PaperLib.Dynamics.planarShearCLM`,
  `PaperLib.Dynamics.planarSaddleFlow`, `PaperLib.Dynamics.torusShearFlow4D`,
  `PaperLib.Dynamics.saddleCenterFlow4D`: canonical model flows and maps on
  `EuclideanSpace ℝ (Fin 2)` and `EuclideanSpace ℝ (Fin 4)`.

## References

* John Guckenheimer and Philip Holmes, *Nonlinear Oscillations, Dynamical Systems, and Bifurcations
  of Vector Fields*, Springer-Verlag, New York, 1983, DOI `10.1007/978-1-4612-1140-2`.
* Lawrence Perko, *Differential Equations and Dynamical Systems*, Springer-Verlag, New York, 2001,
  DOI `10.1007/978-1-4613-0003-8`.
* Charalampos Skokos, *Alignment indices: a new, simple method for determining the ordered or
  chaotic nature of orbits*, J. Phys. A: Math. Gen. 34 (2001), 10029–10043,
  DOI `10.1088/0305-4470/34/47/309`.
* Charalampos Skokos, Chris Antonopoulos, Tassos C. Bountis, and Michael N. Vrahatis, *How Does the
  Smaller Alignment Index (SALI) Distinguish Order from Chaos?*, Prog. Theor. Phys. Suppl. 150
  (2003), 439–443, DOI `10.1143/ptps.150.439`.
* Roberto Barrio, Wojciech Borczyk, and Sławomir Breiter, *Spurious structures in chaos indicators
  maps*, Chaos, Solitons & Fractals 40 (2009) [2007 online], 1697–1715,
  DOI `10.1016/j.chaos.2007.09.084`.
-/

public section
namespace PaperLib.Dynamics
open Filter Topology
open scoped NNReal RealInnerProductSpace

/-! ### Normalized deviation vectors and SALI on real normed spaces -/
section NormedSpace
variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- The normalized unit direction $\widehat{w} = \|w\|^{-1} w$ of $w \in E$ ($0$ at $w = 0$). -/
@[expose] noncomputable def unitDirection (w : E) : E := ‖w‖⁻¹ • w

/-- Unfolding identity for `unitDirection`. -/
theorem unitDirection_def (w : E) : unitDirection w = ‖w‖⁻¹ • w := rfl

@[simp, grind =] theorem unitDirection_zero : unitDirection (0 : E) = 0 := by
  simp [unitDirection_def]

@[simp, grind =] theorem norm_unitDirection {w : E} (hw : w ≠ 0) : ‖unitDirection w‖ = 1 := by
  rw [unitDirection_def, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]

@[simp, grind =] theorem unitDirection_neg (w : E) : unitDirection (-w) = -unitDirection w := by
  rw [unitDirection_def, unitDirection_def, norm_neg, smul_neg]

@[simp, grind =] theorem unitDirection_smul_pos {c : ℝ} (hc : 0 < c) (w : E) :
    unitDirection (c • w) = unitDirection w := by
  rw [unitDirection_def, unitDirection_def, norm_smul, Real.norm_eq_abs, abs_of_pos hc,
    mul_inv_rev, mul_smul, inv_smul_smul₀ hc.ne']

/-- Equivariance of `unitDirection` under linear isometries $L : E \to_{\ell i} E'$. -/
theorem unitDirection_linearIsometry (L : E →ₗᵢ[ℝ] E') (w : E) :
    unitDirection (L w) = L (unitDirection w) := by
  rw [unitDirection_def, unitDirection_def, L.norm_map, map_smul]

@[simp, grind =] theorem unitDirection_linearIsometryEquiv (L : E ≃ₗᵢ[ℝ] E') (w : E) :
    unitDirection (L w) = L (unitDirection w) := unitDirection_linearIsometry L.toLinearIsometry w

/-- Continuity of `unitDirection` at any nonzero vector $w \ne 0$. -/
theorem continuousAt_unitDirection {w : E} (hw : w ≠ 0) : ContinuousAt unitDirection w :=
  (continuousAt_id.norm.inv₀ (norm_ne_zero_iff.mpr hw)).smul continuousAt_id

/-- The parallel alignment index $d_+(w_1, w_2) = \|\widehat{w}_1 - \widehat{w}_2\|$. -/
@[expose] noncomputable def parallelAlignIndex (w₁ w₂ : E) : ℝ :=
  ‖unitDirection w₁ - unitDirection w₂‖

/-- Unfolding identity for `parallelAlignIndex`. -/
theorem parallelAlignIndex_def (w₁ w₂ : E) :
    parallelAlignIndex w₁ w₂ = ‖unitDirection w₁ - unitDirection w₂‖ := rfl

/-- The antiparallel alignment index $d_-(w_1, w_2) = \|\widehat{w}_1 + \widehat{w}_2\|$. -/
@[expose] noncomputable def antiparallelAlignIndex (w₁ w₂ : E) : ℝ :=
  ‖unitDirection w₁ + unitDirection w₂‖

/-- Unfolding identity for `antiparallelAlignIndex`. -/
theorem antiparallelAlignIndex_def (w₁ w₂ : E) :
    antiparallelAlignIndex w₁ w₂ = ‖unitDirection w₁ + unitDirection w₂‖ := rfl

/-- The Smaller Alignment Index $\mathrm{SALI}(w_1, w_2) = \min(d_+(w_1, w_2), d_-(w_1, w_2))$. -/
@[expose] noncomputable def sali (w₁ w₂ : E) : ℝ :=
  min (parallelAlignIndex w₁ w₂) (antiparallelAlignIndex w₁ w₂)

/-- Unfolding identity for `sali`. -/
theorem sali_def (w₁ w₂ : E) :
    sali w₁ w₂ = min (parallelAlignIndex w₁ w₂) (antiparallelAlignIndex w₁ w₂) := rfl

@[simp, grind =] theorem parallelAlignIndex_neg_left (w₁ w₂ : E) :
    parallelAlignIndex (-w₁) w₂ = antiparallelAlignIndex w₁ w₂ := by
  rw [parallelAlignIndex_def, antiparallelAlignIndex_def, unitDirection_neg, ← neg_add', norm_neg]

@[simp, grind =] theorem parallelAlignIndex_neg_right (w₁ w₂ : E) :
    parallelAlignIndex w₁ (-w₂) = antiparallelAlignIndex w₁ w₂ := by
  rw [parallelAlignIndex_def, antiparallelAlignIndex_def, unitDirection_neg, sub_neg_eq_add]

@[simp, grind =] theorem antiparallelAlignIndex_neg_left (w₁ w₂ : E) :
    antiparallelAlignIndex (-w₁) w₂ = parallelAlignIndex w₁ w₂ := by
  rw [antiparallelAlignIndex_def, parallelAlignIndex_def, unitDirection_neg, neg_add_eq_sub,
    norm_sub_rev]

@[simp, grind =] theorem antiparallelAlignIndex_neg_right (w₁ w₂ : E) :
    antiparallelAlignIndex w₁ (-w₂) = parallelAlignIndex w₁ w₂ := by
  rw [antiparallelAlignIndex_def, parallelAlignIndex_def, unitDirection_neg, ← sub_eq_add_neg]

/-- Invariance of $\mathrm{SALI}$ under linear isometries $L : E \to_{\ell i} E'$. -/
theorem sali_linearIsometry (L : E →ₗᵢ[ℝ] E') (w₁ w₂ : E) :
    sali (L w₁) (L w₂) = sali w₁ w₂ := by
  simp only [sali_def, parallelAlignIndex_def, antiparallelAlignIndex_def,
    unitDirection_linearIsometry, ← map_sub, ← map_add, L.norm_map]

@[simp, grind =] theorem sali_self (w : E) : sali w w = 0 := by
  simp [sali_def, parallelAlignIndex_def, antiparallelAlignIndex_def]

/-- Symmetry of the Smaller Alignment Index: $\mathrm{SALI}(w_1, w_2) = \mathrm{SALI}(w_2, w_1)$. -/
theorem sali_comm (w₁ w₂ : E) : sali w₁ w₂ = sali w₂ w₁ := by
  rw [sali_def, sali_def, parallelAlignIndex_def, parallelAlignIndex_def,
    norm_sub_rev (unitDirection w₁), antiparallelAlignIndex_def, antiparallelAlignIndex_def,
    add_comm]

/-- Nonnegativity of the Smaller Alignment Index: $0 \le \mathrm{SALI}(w_1, w_2)$. -/
theorem sali_nonneg (w₁ w₂ : E) : 0 ≤ sali w₁ w₂ := le_min (norm_nonneg _) (norm_nonneg _)

/-- Universal normed upper bound $\mathrm{SALI}(w_1, w_2) \le 2$ on any real normed space. -/
theorem sali_le_two (w₁ w₂ : E) : sali w₁ w₂ ≤ 2 := by
  have hnorm : ∀ w : E, ‖unitDirection w‖ ≤ 1 := fun w ↦ by
    by_cases hw : w = 0
    · simp [hw]
    · rw [norm_unitDirection hw]
  exact (min_le_left _ _).trans
    ((norm_sub_le (unitDirection w₁) (unitDirection w₂)).trans
      ((add_le_add (hnorm w₁) (hnorm w₂)).trans (by norm_num)))

@[simp, grind =] theorem sali_neg_left (w₁ w₂ : E) : sali (-w₁) w₂ = sali w₁ w₂ := by
  rw [sali_def, sali_def, parallelAlignIndex_neg_left, antiparallelAlignIndex_neg_left, min_comm]

@[simp, grind =] theorem sali_neg_right (w₁ w₂ : E) : sali w₁ (-w₂) = sali w₁ w₂ := by
  rw [sali_def, sali_def, parallelAlignIndex_neg_right, antiparallelAlignIndex_neg_right, min_comm]

private lemma sali_smul_left {c : ℝ} (hc : c ≠ 0) (w₁ w₂ : E) : sali (c • w₁) w₂ = sali w₁ w₂ := by
  rcases hc.lt_or_gt with hlt | hgt
  · rw [show c • w₁ = -((-c) • w₁) by simp, sali_neg_left]
    simp only [sali_def, parallelAlignIndex_def, antiparallelAlignIndex_def,
      unitDirection_smul_pos (neg_pos.mpr hlt)]
  · simp only [sali_def, parallelAlignIndex_def, antiparallelAlignIndex_def,
      unitDirection_smul_pos hgt]

/-- Scale invariance of $\mathrm{SALI}$ under independent nonzero rescalings of both vectors. -/
theorem sali_smul_smul {c₁ c₂ : ℝ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (w₁ w₂ : E) :
    sali (c₁ • w₁) (c₂ • w₂) = sali w₁ w₂ := by
  rw [sali_smul_left hc₁, sali_comm, sali_smul_left hc₂, sali_comm]

/-- Invariance of $\mathrm{SALI}$ under linear isometric equivalences $E \simeq_{\ell i} E'$. -/
@[simp, grind =] theorem sali_linearIsometryEquiv (L : E ≃ₗᵢ[ℝ] E') (w₁ w₂ : E) :
    sali (L w₁) (L w₂) = sali w₁ w₂ := sali_linearIsometry L.toLinearIsometry w₁ w₂

/-- For nonzero vectors $w_1, w_2 \in E$, $\mathrm{SALI}(w_1, w_2) = 0$ iff $w_1 = c w_2$ for some
nonzero scalar $c \ne 0$. -/
theorem sali_eq_zero_iff {w₁ w₂ : E} (hw₁ : w₁ ≠ 0) (hw₂ : w₂ ≠ 0) :
    sali w₁ w₂ = 0 ↔ ∃ c ≠ (0 : ℝ), w₁ = c • w₂ := by
  have hn₁ : ‖w₁‖ ≠ 0 := norm_ne_zero_iff.mpr hw₁
  have hc₀ : ‖w₁‖ / ‖w₂‖ ≠ 0 := div_ne_zero hn₁ (norm_ne_zero_iff.mpr hw₂)
  have hw₁_eq : w₁ = ‖w₁‖ • unitDirection w₁ := by
    rw [unitDirection_def, smul_smul, mul_inv_cancel₀ hn₁, one_smul]
  constructor
  · intro h; rcases min_le_iff.mp h.le with hp | ha
    · have hu := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hp (norm_nonneg _)))
      exact ⟨‖w₁‖ / ‖w₂‖, hc₀, hw₁_eq.trans (by rw [hu, unitDirection_def, smul_smul,
        div_eq_mul_inv])⟩
    · have hu := eq_neg_of_add_eq_zero_left (norm_eq_zero.mp (le_antisymm ha (norm_nonneg _)))
      exact ⟨-(‖w₁‖ / ‖w₂‖), neg_ne_zero.mpr hc₀, hw₁_eq.trans (by
        rw [hu, unitDirection_def, smul_neg, ← neg_smul, smul_smul, neg_mul, div_eq_mul_inv])⟩
  · rintro ⟨c, hc, rfl⟩; rw [sali_smul_left hc, sali_self]

/-- For nonzero vectors $w_1, w_2 \in E$, $\mathrm{SALI}(w_1, w_2) > 0$ iff $w_1$ and $w_2$ are
non-collinear ($w_1 \ne c w_2$ for all $c \in \mathbb{R}$). -/
theorem sali_pos_iff {w₁ w₂ : E} (hw₁ : w₁ ≠ 0) (hw₂ : w₂ ≠ 0) :
    0 < sali w₁ w₂ ↔ ∀ c : ℝ, w₁ ≠ c • w₂ := by
  rw [lt_iff_le_and_ne, and_iff_right (sali_nonneg w₁ w₂), ne_comm, Ne, sali_eq_zero_iff hw₁ hw₂]
  push Not
  exact ⟨fun h c hc ↦ (eq_or_ne c 0).elim (fun hc0 ↦ hw₁ (by simp [hc, hc0]))
    (fun hc0 ↦ h c hc0 hc), fun h c _ ↦ h c⟩

/-- Continuity of $\mathrm{SALI}$ along converging pairs of vectors with nonzero limits. -/
theorem tendsto_sali {ι : Type*} {l : Filter ι} {f₁ f₂ : ι → E} {v₁ v₂ : E}
    (hf₁ : Tendsto f₁ l (𝓝 v₁)) (hf₂ : Tendsto f₂ l (𝓝 v₂)) (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) :
    Tendsto (fun i ↦ sali (f₁ i) (f₂ i)) l (𝓝 (sali v₁ v₂)) :=
  ((((continuousAt_unitDirection hv₁).tendsto.comp hf₁).sub
    ((continuousAt_unitDirection hv₂).tendsto.comp hf₂)).norm).min
    ((((continuousAt_unitDirection hv₁).tendsto.comp hf₁).add
      ((continuousAt_unitDirection hv₂).tendsto.comp hf₂)).norm)

end NormedSpace
/-! ### Inner-product geometry and sharp bounds for SALI -/
section InnerProductGeometry
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Cosine expansion $d_+(w_1, w_2)^2 = 2 - 2\langle \widehat{w}_1, \widehat{w}_2 \rangle$ for
nonzero vectors. -/
theorem parallelAlignIndex_sq_eq {w₁ w₂ : E} (hw₁ : w₁ ≠ 0) (hw₂ : w₂ ≠ 0) :
    parallelAlignIndex w₁ w₂ ^ 2 = 2 - 2 * ⟪unitDirection w₁, unitDirection w₂⟫ := by
  rw [parallelAlignIndex_def, norm_sub_sq_real, norm_unitDirection hw₁, norm_unitDirection hw₂]
  ring

/-- Cosine expansion $d_-(w_1, w_2)^2 = 2 + 2\langle \widehat{w}_1, \widehat{w}_2 \rangle$ for
nonzero vectors. -/
theorem antiparallelAlignIndex_sq_eq {w₁ w₂ : E} (hw₁ : w₁ ≠ 0) (hw₂ : w₂ ≠ 0) :
    antiparallelAlignIndex w₁ w₂ ^ 2 = 2 + 2 * ⟪unitDirection w₁, unitDirection w₂⟫ := by
  rw [antiparallelAlignIndex_def, norm_add_sq_real, norm_unitDirection hw₁, norm_unitDirection hw₂]
  ring

/-- Parallelogram identity $d_+(w_1, w_2)^2 + d_-(w_1, w_2)^2 = 4$ for nonzero vectors. -/
theorem parallelAlignIndex_sq_add_antiparallelAlignIndex_sq {w₁ w₂ : E}
    (hw₁ : w₁ ≠ 0) (hw₂ : w₂ ≠ 0) :
    parallelAlignIndex w₁ w₂ ^ 2 + antiparallelAlignIndex w₁ w₂ ^ 2 = 4 := by
  rw [parallelAlignIndex_sq_eq hw₁ hw₂, antiparallelAlignIndex_sq_eq hw₁ hw₂]; ring

/-- Squared $\mathrm{SALI}$ formula
$\mathrm{SALI}(w_1, w_2)^2 = 2 - 2|\langle \widehat{w}_1, \widehat{w}_2 \rangle|$ for nonzero
vectors. -/
theorem sali_sq_eq {w₁ w₂ : E} (hw₁ : w₁ ≠ 0) (hw₂ : w₂ ≠ 0) :
    sali w₁ w₂ ^ 2 = 2 - 2 * |⟪unitDirection w₁, unitDirection w₂⟫| := by
  have hmin_sq : sali w₁ w₂ ^ 2 =
      min (parallelAlignIndex w₁ w₂ ^ 2) (antiparallelAlignIndex w₁ w₂ ^ 2) := by
    rw [sali_def]
    rcases le_total (parallelAlignIndex w₁ w₂) (antiparallelAlignIndex w₁ w₂) with hle | hge
    · have h0 : 0 ≤ parallelAlignIndex w₁ w₂ := norm_nonneg _
      rw [min_eq_left hle, min_eq_left (pow_le_pow_left₀ h0 hle 2)]
    · have h0 : 0 ≤ antiparallelAlignIndex w₁ w₂ := norm_nonneg _
      rw [min_eq_right hge, min_eq_right (pow_le_pow_left₀ h0 hge 2)]
  rw [hmin_sq, parallelAlignIndex_sq_eq hw₁ hw₂, antiparallelAlignIndex_sq_eq hw₁ hw₂]
  rcases le_total 0 ⟪unitDirection w₁, unitDirection w₂⟫ with hpos | hneg
  · rw [abs_of_nonneg hpos, min_eq_left (by linarith)]
  · rw [abs_of_nonpos hneg, min_eq_right (by linarith)]; ring

/-- Sharp upper bound $\mathrm{SALI}(w_1, w_2) \le \sqrt{2}$ on any real inner product space. -/
theorem sali_le_sqrt_two (w₁ w₂ : E) : sali w₁ w₂ ≤ Real.sqrt 2 := by
  by_cases hw₁ : w₁ = 0
  · subst hw₁; by_cases hw₂ : w₂ = 0
    · simp [hw₂, Real.sqrt_nonneg]
    · have h1 : sali (0 : E) w₂ = 1 := by
        simp [sali_def, parallelAlignIndex_def, antiparallelAlignIndex_def, hw₂]
      exact h1 ▸ Real.le_sqrt_of_sq_le (by norm_num)
  · by_cases hw₂ : w₂ = 0
    · subst hw₂
      have h1 : sali w₁ (0 : E) = 1 := by
        simp [sali_def, parallelAlignIndex_def, antiparallelAlignIndex_def, hw₁]
      exact h1 ▸ Real.le_sqrt_of_sq_le (by norm_num)
    · exact Real.le_sqrt_of_sq_le
        (by rw [sali_sq_eq hw₁ hw₂]; linarith [abs_nonneg ⟪unitDirection w₁, unitDirection w₂⟫])

/-- For nonzero vectors $w_1, w_2 \in E$, $\mathrm{SALI}(w_1, w_2) = \sqrt{2}$ iff
$\langle w_1, w_2 \rangle = 0$. -/
theorem sali_eq_sqrt_two_iff {w₁ w₂ : E} (hw₁ : w₁ ≠ 0) (hw₂ : w₂ ≠ 0) :
    sali w₁ w₂ = Real.sqrt 2 ↔ ⟪w₁, w₂⟫ = 0 := by
  rw [← sq_eq_sq₀ (sali_nonneg w₁ w₂) (Real.sqrt_nonneg 2), sali_sq_eq hw₁ hw₂,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hinner : ⟪unitDirection w₁, unitDirection w₂⟫ = ‖w₁‖⁻¹ * (‖w₂‖⁻¹ * ⟪w₁, w₂⟫) := by
    rw [unitDirection_def, unitDirection_def, real_inner_smul_left, real_inner_smul_right]
  have hn₁ : ‖w₁‖⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.mpr hw₁)
  have hn₂ : ‖w₂‖⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.mpr hw₂)
  constructor
  · intro h
    have hu : ⟪unitDirection w₁, unitDirection w₂⟫ = 0 := abs_eq_zero.mp (by linarith)
    rw [hinner, mul_eq_zero, mul_eq_zero] at hu
    exact (hu.resolve_left hn₁).resolve_left hn₂
  · intro h0; rw [hinner, h0, mul_zero, mul_zero, abs_zero]; ring

/-- Logarithmic upper bound $\log_b(\mathrm{SALI}(w_1, w_2)) \le \log_b(\sqrt{2})$ for any base
$b > 1$ when $\mathrm{SALI}(w_1, w_2) > 0$. -/
theorem logb_sali_le {b : ℝ} (hb : 1 < b) {w₁ w₂ : E} (h : 0 < sali w₁ w₂) :
    Real.logb b (sali w₁ w₂) ≤ Real.logb b (Real.sqrt 2) :=
  Real.logb_le_logb_of_le hb h (sali_le_sqrt_two w₁ w₂)

/-- Base-$10$ logarithmic upper bound
$\log_{10}(\mathrm{SALI}(w_1, w_2)) \le \log_{10}(\sqrt{2})$ when $\mathrm{SALI}(w_1, w_2) > 0$. -/
theorem logb_ten_sali_le {w₁ w₂ : E} (h : 0 < sali w₁ w₂) :
    Real.logb 10 (sali w₁ w₂) ≤ Real.logb 10 (Real.sqrt 2) :=
  logb_sali_le (by norm_num : (1 : ℝ) < 10) h

end InnerProductGeometry
/-! ### Variational SALI evolution along flows and discrete maps -/
section VariationalEvolution
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Variational $\mathrm{SALI}$ along a continuous flow $\varphi : \mathrm{Flow}\;\mathbb{R}\;E$. -/
@[expose] noncomputable def flowSali (φ : Flow ℝ E) (x w₁ w₂ : E) (t : ℝ) : ℝ :=
  sali (fderiv ℝ (φ t) x w₁) (fderiv ℝ (φ t) x w₂)

/-- Unfolding identity for `flowSali`. -/
theorem flowSali_def (φ : Flow ℝ E) (x w₁ w₂ : E) (t : ℝ) :
    flowSali φ x w₁ w₂ t = sali (fderiv ℝ (φ t) x w₁) (fderiv ℝ (φ t) x w₂) := rfl

@[simp, grind =] theorem flowSali_zero (φ : Flow ℝ E) (x w₁ w₂ : E) :
    flowSali φ x w₁ w₂ 0 = sali w₁ w₂ := by simp [flowSali_def, φ.map_zero]

/-- Constancy of `flowSali` when the linearized time-$t$ map $D\varphi_t(x)$ is an isometry. -/
theorem flowSali_const_of_isometry {φ : Flow ℝ E} {x : E} {t : ℝ}
    (hiso : Isometry (fderiv ℝ (φ t) x)) (w₁ w₂ : E) :
    flowSali φ x w₁ w₂ t = sali w₁ w₂ :=
  sali_linearIsometry
    { toLinearMap := (fderiv ℝ (φ t) x).toLinearMap
      norm_map' := fun v ↦ hiso.norm_map_of_map_zero (map_zero _) v } w₁ w₂

/-- Discrete-time variational $\mathrm{SALI}$ along iterates $f^{[n]}$ of $f : E \to E$. -/
@[expose] noncomputable def iterateSali (f : E → E) (x w₁ w₂ : E) (n : ℕ) : ℝ :=
  sali (fderiv ℝ (f^[n]) x w₁) (fderiv ℝ (f^[n]) x w₂)

/-- Unfolding identity for `iterateSali`. -/
theorem iterateSali_def (f : E → E) (x w₁ w₂ : E) (n : ℕ) :
    iterateSali f x w₁ w₂ n = sali (fderiv ℝ (f^[n]) x w₁) (fderiv ℝ (f^[n]) x w₂) := rfl

@[simp, grind =] theorem iterateSali_zero (f : E → E) (x w₁ w₂ : E) :
    iterateSali f x w₁ w₂ 0 = sali w₁ w₂ := by simp [iterateSali_def]

@[simp, grind =] theorem iterateSali_continuousLinearMap (L : E →L[ℝ] E) (x w₁ w₂ : E) (n : ℕ) :
    iterateSali L x w₁ w₂ n = sali ((L ^ n) w₁) ((L ^ n) w₂) := by
  have hpow : (L : E → E)^[n] = ((L ^ n : E →L[ℝ] E) : E → E) := by
    induction n with
    | zero => rfl
    | succ k ih =>
      ext v
      rw [Function.iterate_succ_apply', ih, pow_succ', ContinuousLinearMap.mul_def,
        ContinuousLinearMap.comp_apply]
  rw [iterateSali_def, hpow, ContinuousLinearMap.fderiv]

/-- Along the global flow of a globally Lipschitz $C^1$ vector field on a Banach space, any nonzero
initial deviation vector remains nonzero for all $t \in \mathbb{R}$. -/
theorem fderiv_flowOfLipschitz_apply_ne_zero [CompleteSpace E] {v : E → E} {K : ℝ≥0}
    (hv : LipschitzWith K v) (hvs : ContDiff ℝ 1 v) (x : E) {w : E} (hw : w ≠ 0) (t : ℝ) :
    fderiv ℝ (TauCeti.flowOfLipschitz v hv t) x w ≠ 0 := by
  have ht := TauCeti.differentiable_flowOfLipschitz_apply hv hvs t x
  have hs := TauCeti.differentiable_flowOfLipschitz_apply hv hvs (-t)
    (TauCeti.flowOfLipschitz v hv t x)
  intro h0
  have hinv := DFunLike.congr_fun ((TauCeti.flowOfLipschitz v hv).fderiv_neg_comp hs ht) w
  simp [h0] at hinv; exact hw hinv.symm

end VariationalEvolution
section VariationalInnerProduct
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Constancy of `flowSali` when $D\varphi_t(x)$ preserves real inner products. -/
theorem flowSali_const_of_inner_preserving {φ : Flow ℝ E} {x : E} {t : ℝ}
    (hinner : ∀ u v : E, ⟪fderiv ℝ (φ t) x u, fderiv ℝ (φ t) x v⟫ = ⟪u, v⟫) (w₁ w₂ : E) :
    flowSali φ x w₁ w₂ t = sali w₁ w₂ :=
  sali_linearIsometry ((fderiv ℝ (φ t) x).toLinearMap.isometryOfInner hinner) w₁ w₂

/-- Derivative of the normalized unit direction $\widehat{\gamma}(\tau) = \|\gamma(\tau)\|^{-1}
\gamma(\tau)$ at a point where $\gamma(t) \ne 0$. -/
theorem hasDerivAt_unitDirection {γ : ℝ → E} {γ' : E} {t : ℝ}
    (hγ : HasDerivAt γ γ' t) (hne : γ t ≠ 0) :
    HasDerivAt (fun τ ↦ unitDirection (γ τ))
      (‖γ t‖⁻¹ • (γ' - ⟪unitDirection (γ t), γ'⟫ • unitDirection (γ t))) t := by
  have hn : ‖γ t‖ ≠ 0 := norm_ne_zero_iff.mpr hne
  have hnorm_sqrt := hγ.norm_sq.sqrt (pow_ne_zero 2 hn)
  have hnorm : HasDerivAt (fun τ ↦ ‖γ τ‖) (⟪unitDirection (γ t), γ'⟫) t := by
    have hfun : (fun τ ↦ Real.sqrt (‖γ τ‖ ^ 2)) = fun τ ↦ ‖γ τ‖ :=
      funext fun τ ↦ Real.sqrt_sq (norm_nonneg (γ τ))
    rw [hfun, Real.sqrt_sq (norm_nonneg (γ t))] at hnorm_sqrt
    exact hnorm_sqrt.congr_deriv (by rw [unitDirection_def, real_inner_smul_left]; field_simp [hn])
  refine ((hnorm.inv hn).smul hγ).congr_deriv ?_
  rw [Pi.inv_apply, unitDirection_def (γ t), smul_sub, smul_smul, smul_smul, sub_eq_add_neg]
  congr 1; rw [← neg_smul]; congr 1; field_simp [hn]

/-- **Tangent-sphere variational equation for normalized deviation vectors.** Along
$\varphi = \mathrm{flowOfLipschitz}(v, hv)$ for a globally Lipschitz $C^1$ vector field $v$ on a
real Hilbert space $E$ and $w \ne 0$, $u(\tau) = \widehat{D\varphi_\tau(x) w}$ satisfies
$u'(t) = Dv(\varphi_t x)\,u(t) - \langle u(t), Dv(\varphi_t x)\,u(t) \rangle\,u(t)$. -/
theorem hasDerivAt_unitDirection_flowOfLipschitz [CompleteSpace E] {v : E → E} {K : ℝ≥0}
    (hv : LipschitzWith K v) (hvs : ContDiff ℝ 1 v) (x : E) {w : E} (hw : w ≠ 0) (t : ℝ) :
    HasDerivAt (fun τ ↦ unitDirection (fderiv ℝ (TauCeti.flowOfLipschitz v hv τ) x w))
      (fderiv ℝ v (TauCeti.flowOfLipschitz v hv t x)
          (unitDirection (fderiv ℝ (TauCeti.flowOfLipschitz v hv t) x w)) -
        ⟪unitDirection (fderiv ℝ (TauCeti.flowOfLipschitz v hv t) x w),
          fderiv ℝ v (TauCeti.flowOfLipschitz v hv t x)
            (unitDirection (fderiv ℝ (TauCeti.flowOfLipschitz v hv t) x w))⟫ •
          unitDirection (fderiv ℝ (TauCeti.flowOfLipschitz v hv t) x w)) t := by
  have hW := TauCeti.hasDerivAt_fderiv_flowOfLipschitz_apply hv hvs x w t
  have hne := fderiv_flowOfLipschitz_apply_ne_zero hv hvs x hw t
  refine (hasDerivAt_unitDirection hW hne).congr_deriv ?_
  set W := fderiv ℝ (TauCeti.flowOfLipschitz v hv t) x w
  set A := fderiv ℝ v (TauCeti.flowOfLipschitz v hv t x)
  have huA : ‖W‖⁻¹ • A W = A (unitDirection W) := by rw [unitDirection_def, map_smul]
  rw [smul_sub, huA, smul_smul, ← real_inner_smul_right, huA]

end VariationalInnerProduct

/-! ### Asymptotic regimes of SALI for shear, hyperbolic, and integrable torus dynamics -/

section AsymptoticsInnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma tendsto_scale_mul_sali_of_perturbation {ι : Type*} {l : Filter ι} {e₁ : E}
    (he₁ : ‖e₁‖ = 1) {r₁ r₂ : ι → E} {scale : ι → ℝ} {d : E} {s : ℝ}
    (hscale : ∀ᶠ i in l, 0 ≤ scale i) (hr₁ : Tendsto r₁ l (𝓝 0)) (hr₂ : Tendsto r₂ l (𝓝 0))
    (hd : Tendsto (fun i ↦ scale i • (r₁ i - r₂ i)) l (𝓝 d))
    (hs : Tendsto (fun i ↦ scale i * (‖e₁ + r₂ i‖ ^ 2 - ‖e₁ + r₁ i‖ ^ 2)) l (𝓝 s)) :
    Tendsto (fun i ↦ scale i * sali (e₁ + r₁ i) (e₁ + r₂ i)) l (𝓝 ‖d + (s / 2) • e₁‖) := by
  have he₁_ne : e₁ ≠ 0 := fun h0 ↦ by simp [h0] at he₁
  have hv₁ : Tendsto (fun i ↦ e₁ + r₁ i) l (𝓝 e₁) := by simpa using tendsto_const_nhds.add hr₁
  have hv₂ : Tendsto (fun i ↦ e₁ + r₂ i) l (𝓝 e₁) := by simpa using tendsto_const_nhds.add hr₂
  have hu₁ : Tendsto (fun i ↦ unitDirection (e₁ + r₁ i)) l (𝓝 e₁) := by
    have h := (continuousAt_unitDirection he₁_ne).tendsto.comp hv₁
    rwa [Function.comp_def, unitDirection_def e₁, he₁, inv_one, one_smul] at h
  have hu₂ : Tendsto (fun i ↦ unitDirection (e₁ + r₂ i)) l (𝓝 e₁) := by
    have h := (continuousAt_unitDirection he₁_ne).tendsto.comp hv₂
    rwa [Function.comp_def, unitDirection_def e₁, he₁, inv_one, one_smul] at h
  have hdp : Tendsto (fun i ↦ parallelAlignIndex (e₁ + r₁ i) (e₁ + r₂ i)) l (𝓝 0) := by
    simpa [parallelAlignIndex_def] using (hu₁.sub hu₂).norm
  have hdm : Tendsto (fun i ↦ antiparallelAlignIndex (e₁ + r₁ i) (e₁ + r₂ i)) l (𝓝 2) := by
    have h2 : ‖e₁ + e₁‖ = (2 : ℝ) := by
      rw [← two_smul ℝ e₁, norm_smul, Real.norm_eq_abs, he₁, mul_one]; norm_num
    simpa [antiparallelAlignIndex_def, h2] using (hu₁.add hu₂).norm
  have hlt := Tendsto.eventually_lt hdp hdm (by norm_num)
  have hn₁_pos := Tendsto.eventually_lt tendsto_const_nhds hv₁.norm (he₁ ▸ zero_lt_one)
  have hn₂_pos := Tendsto.eventually_lt tendsto_const_nhds hv₂.norm (he₁ ▸ zero_lt_one)
  have hden : Tendsto
      (fun i ↦ ‖e₁ + r₁ i‖ * ‖e₁ + r₂ i‖ * (‖e₁ + r₁ i‖ + ‖e₁ + r₂ i‖)) l (𝓝 2) := by
    have h := (hv₁.norm.mul hv₂.norm).mul (hv₁.norm.add hv₂.norm); rw [he₁] at h; norm_num at h
    exact h
  have hterm₁ : Tendsto (fun i ↦ ‖e₁ + r₁ i‖⁻¹ • (scale i • (r₁ i - r₂ i))) l (𝓝 d) := by
    simpa [he₁] using (hv₁.norm.inv₀ (he₁ ▸ one_ne_zero)).smul hd
  refine ((hterm₁.add ((hs.div hden two_ne_zero).smul hv₂)).norm).congr' ?_
  filter_upwards [hscale, hlt, hn₁_pos, hn₂_pos] with i hsc hlti hn₁ hn₂
  set n₁ := ‖e₁ + r₁ i‖; set n₂ := ‖e₁ + r₂ i‖
  have hdiff_inv : n₁⁻¹ - n₂⁻¹ = (n₂ ^ 2 - n₁ ^ 2) / (n₁ * n₂ * (n₁ + n₂)) := by
    field_simp [hn₁.ne', hn₂.ne', (add_pos hn₁ hn₂).ne']; ring
  change ‖n₁⁻¹ • (scale i • (r₁ i - r₂ i)) +
      ((scale i * (n₂ ^ 2 - n₁ ^ 2)) / (n₁ * n₂ * (n₁ + n₂))) • (e₁ + r₂ i)‖ =
    scale i * sali (e₁ + r₁ i) (e₁ + r₂ i)
  have hvec_eq : n₁⁻¹ • (scale i • (r₁ i - r₂ i)) +
      ((scale i * (n₂ ^ 2 - n₁ ^ 2)) / (n₁ * n₂ * (n₁ + n₂))) • (e₁ + r₂ i) =
        scale i • (unitDirection (e₁ + r₁ i) - unitDirection (e₁ + r₂ i)) := by
    calc
      _ = scale i • (n₁⁻¹ • ((e₁ + r₁ i) - (e₁ + r₂ i)) + (n₁⁻¹ - n₂⁻¹) • (e₁ + r₂ i)) := by
          rw [add_sub_add_left_eq_sub, smul_add (scale i), smul_comm n₁⁻¹ (scale i), smul_smul,
            smul_smul, mul_div_assoc, ← hdiff_inv]
      _ = scale i • (unitDirection (e₁ + r₁ i) - unitDirection (e₁ + r₂ i)) := by
          congr 1; rw [unitDirection_def, unitDirection_def, smul_sub, sub_smul, sub_add_sub_cancel]
  rw [hvec_eq, norm_smul, Real.norm_of_nonneg hsc, sali_def, min_eq_left hlti.le,
    parallelAlignIndex_def]

/-- **Polynomial $n^{-2}$ decay of $\mathrm{SALI}$ for generic 2D twist/shear orbits.** For
orthonormal $e_1, e_2 \in E$, $\beta \ne 0$, $b_1 \ne 0, b_2 \ne 0$, and
$v_k(n) = (a_k + n \beta b_k) e_1 + b_k e_2$, $n^2 \mathrm{SALI}(v_1(n), v_2(n)) \to
|a_2 / b_2 - a_1 / b_1| / \beta^2$. -/
theorem tendsto_sq_mul_sali_shear {e₁ e₂ : E} (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1)
    (horth : ⟪e₁, e₂⟫ = 0) {β : ℝ} (hβ : β ≠ 0) (a₁ a₂ : ℝ) {b₁ b₂ : ℝ}
    (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 *
        sali ((a₁ + (n : ℝ) * β * b₁) • e₁ + b₁ • e₂) ((a₂ + (n : ℝ) * β * b₂) • e₁ + b₂ • e₂))
      atTop (𝓝 (|a₂ / b₂ - a₁ / b₁| / β ^ 2)) := by
  have hinv_nat : Tendsto (fun n : ℕ ↦ ((n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hnc : ∀ α : ℝ, Tendsto (fun n : ℕ ↦ (n : ℝ) * (α + (n : ℝ) * β)⁻¹) atTop (𝓝 β⁻¹) := by
    intro α
    have hden : Tendsto (fun n : ℕ ↦ α * ((n : ℝ))⁻¹ + β) atTop (𝓝 β) := by
      simpa using (tendsto_const_nhds.mul hinv_nat).add tendsto_const_nhds
    refine (hden.inv₀ hβ).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hfac : α + (n : ℝ) * β = (n : ℝ) * (α * ((n : ℝ))⁻¹ + β) := by field_simp [hnR]
    rw [hfac, mul_inv_rev, mul_comm ((α * ((n : ℝ))⁻¹ + β)⁻¹) (((n : ℝ))⁻¹), ← mul_assoc,
      mul_inv_cancel₀ hnR, one_mul]
  have hc_zero : ∀ α : ℝ, Tendsto (fun n : ℕ ↦ (α + (n : ℝ) * β)⁻¹) atTop (𝓝 0) := fun α ↦ by
    refine ((hinv_nat.mul (hnc α)).congr' ?_).trans (by simp)
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hn.ne') _
  have hc_ne : ∀ α : ℝ, ∀ᶠ n : ℕ in atTop, α + (n : ℝ) * β ≠ 0 := fun α ↦ by
    filter_upwards [(hnc α).eventually_ne (inv_ne_zero hβ)] with n hn h0; exact hn (by simp [h0])
  let α₁ := a₁ / b₁; let α₂ := a₂ / b₂
  set c₁ : ℕ → ℝ := fun n ↦ (α₁ + (n : ℝ) * β)⁻¹; set c₂ : ℕ → ℝ := fun n ↦ (α₂ + (n : ℝ) * β)⁻¹
  have hdiff_c : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * (c₁ n - c₂ n)) atTop
      (𝓝 ((α₂ - α₁) / β ^ 2)) := by
    have hprod : Tendsto (fun n : ℕ ↦ (α₂ - α₁) * ((n : ℝ) * c₁ n) * ((n : ℝ) * c₂ n)) atTop
        (𝓝 ((α₂ - α₁) / β ^ 2)) := by
      convert (tendsto_const_nhds.mul (hnc α₁)).mul (hnc α₂) using 2; field_simp [hβ]
    refine hprod.congr' ?_
    filter_upwards [hc_ne α₁, hc_ne α₂] with n h1 h2
    dsimp only [c₁, c₂]; rw [inv_eq_one_div, inv_eq_one_div]; field_simp [h1, h2]; ring
  have hd : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 • (c₁ n • e₂ - c₂ n • e₂)) atTop
      (𝓝 (((α₂ - α₁) / β ^ 2) • e₂)) :=
    (hdiff_c.smul_const e₂).congr fun n ↦ by rw [← sub_smul, smul_smul]
  have hs : Tendsto (fun n : ℕ ↦
      (n : ℝ) ^ 2 * (‖e₁ + c₂ n • e₂‖ ^ 2 - ‖e₁ + c₁ n • e₂‖ ^ 2)) atTop (𝓝 0) := by
    have hnorm_sq : ∀ t : ℝ, ‖e₁ + t • e₂‖ ^ 2 = 1 + t ^ 2 := fun t ↦ by
      rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, real_inner_smul_right, horth, he₁, he₂,
        mul_one, sq_abs]; ring
    have hprod : Tendsto (fun n : ℕ ↦ (-((n : ℝ) ^ 2 * (c₁ n - c₂ n))) * (c₂ n + c₁ n))
        atTop (𝓝 0) := by simpa using hdiff_c.neg.mul ((hc_zero _).add (hc_zero _))
    exact hprod.congr fun n ↦ by rw [hnorm_sq, hnorm_sq]; ring
  have hmain := tendsto_scale_mul_sali_of_perturbation he₁
    (Eventually.of_forall fun n : ℕ ↦ sq_nonneg (n : ℝ))
    (by simpa using (hc_zero α₁).smul_const e₂) (by simpa using (hc_zero α₂).smul_const e₂) hd hs
  have htarget : ‖((α₂ - α₁) / β ^ 2) • e₂ + ((0 : ℝ) / 2) • e₁‖ = |α₂ - α₁| / β ^ 2 := by
    rw [zero_div, zero_smul, add_zero, norm_smul, Real.norm_eq_abs, he₂, mul_one, abs_div,
      abs_of_pos (sq_pos_of_ne_zero hβ)]
  rw [htarget] at hmain
  refine hmain.congr' ?_
  filter_upwards [hc_ne α₁, hc_ne α₂] with n h1 h2
  have hresc : ∀ {a b : ℝ}, b ≠ 0 → a / b + (n : ℝ) * β ≠ 0 →
      a + (n : ℝ) * β * b ≠ 0 ∧ (a + (n : ℝ) * β * b)⁻¹ • ((a + (n : ℝ) * β * b) • e₁ + b • e₂) =
        e₁ + (a / b + (n : ℝ) * β)⁻¹ • e₂ := by
    intro a b hb h
    have hk : a + (n : ℝ) * β * b ≠ 0 := fun h0 ↦ h (by
      have hd0 : (a + (n : ℝ) * β * b) / b = 0 := by rw [h0, zero_div]
      rwa [add_div, mul_div_cancel_right₀ _ hb] at hd0)
    refine ⟨hk, ?_⟩
    rw [smul_add, smul_smul, inv_mul_cancel₀ hk, one_smul, smul_smul]
    congr 2; rw [inv_eq_one_div, inv_eq_one_div]; field_simp [hb, hk, h]
  obtain ⟨hk₁, hv₁_eq⟩ := hresc hb₁ h1; obtain ⟨hk₂, hv₂_eq⟩ := hresc hb₂ h2
  congr 1; rw [← hv₁_eq, ← hv₂_eq, sali_smul_smul (inv_ne_zero hk₁) (inv_ne_zero hk₂)]

/-- **Polynomial $n^{-1}$ decay of $\mathrm{SALI}$ when one initial deviation is tangent to the
invariant shear line ($b_1 = 0, a_1 \ne 0, b_2 \ne 0$).** -/
theorem tendsto_nat_mul_sali_shear_tangent {e₁ e₂ : E} (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1)
    (horth : ⟪e₁, e₂⟫ = 0) {β : ℝ} (hβ : β ≠ 0) {a₁ : ℝ} (ha₁ : a₁ ≠ 0) (a₂ : ℝ)
    {b₂ : ℝ} (hb₂ : b₂ ≠ 0) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * sali (a₁ • e₁) ((a₂ + (n : ℝ) * β * b₂) • e₁ + b₂ • e₂))
      atTop (𝓝 |β|⁻¹) := by
  have hinv_nat : Tendsto (fun n : ℕ ↦ ((n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  set z : E := (a₂ / (β * b₂)) • e₁ + β⁻¹ • e₂; set r₂ : ℕ → E := fun n ↦ ((n : ℝ))⁻¹ • z
  have hd : Tendsto (fun n : ℕ ↦ (n : ℝ) • ((0 : E) - r₂ n)) atTop (𝓝 (-z)) := by
    refine tendsto_const_nhds.congr' ?_; filter_upwards [eventually_gt_atTop 0] with n hn
    dsimp only [r₂]
    rw [zero_sub, smul_neg, smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), one_smul]
  have hs : Tendsto (fun n : ℕ ↦
      (n : ℝ) * (‖e₁ + r₂ n‖ ^ 2 - ‖e₁ + (0 : E)‖ ^ 2)) atTop (𝓝 (2 * (a₂ / (β * b₂)))) := by
    have hinner_z : ⟪e₁, z⟫ = a₂ / (β * b₂) := by
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, horth,
        real_inner_self_eq_norm_sq, he₁]; ring
    have hsub : Tendsto (fun n : ℕ ↦ 2 * (a₂ / (β * b₂)) + ((n : ℝ))⁻¹ * ‖z‖ ^ 2) atTop
        (𝓝 (2 * (a₂ / (β * b₂)))) := by
      simpa using tendsto_const_nhds.add (hinv_nat.mul tendsto_const_nhds)
    refine hsub.congr' ?_; filter_upwards [eventually_gt_atTop 0] with n hn
    have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    dsimp only [r₂]
    rw [add_zero, norm_add_sq_real e₁ (((n : ℝ))⁻¹ • z), norm_smul ((n : ℝ))⁻¹ z,
      Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)), real_inner_smul_right, hinner_z,
      inv_eq_one_div]; field_simp [hnR]; ring
  have hmain := tendsto_scale_mul_sali_of_perturbation he₁
    (Eventually.of_forall fun n : ℕ ↦ Nat.cast_nonneg n) tendsto_const_nhds
    (by simpa [r₂] using hinv_nat.smul_const z) hd hs
  rw [show ‖-z + ((2 * (a₂ / (β * b₂))) / 2) • e₁‖ = |β|⁻¹ by
    rw [show -z + ((2 * (a₂ / (β * b₂))) / 2) • e₁ = -(β⁻¹ • e₂) by
      dsimp only [z]; rw [mul_div_cancel_left₀ _ two_ne_zero]; abel]
    rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_inv, he₂, mul_one]] at hmain
  refine hmain.congr' ?_; filter_upwards [eventually_gt_atTop 0] with n hn
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hc₂ : (n : ℝ) * β * b₂ ≠ 0 := mul_ne_zero (mul_ne_zero hnR hβ) hb₂
  have hv₁_eq : a₁⁻¹ • (a₁ • e₁) = e₁ + (0 : E) := by simp [smul_smul, inv_mul_cancel₀ ha₁]
  have hv₂_eq : ((n : ℝ) * β * b₂)⁻¹ • ((a₂ + (n : ℝ) * β * b₂) • e₁ + b₂ • e₂) =
      e₁ + r₂ n := by
    dsimp only [r₂, z]; rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
    nth_rw 2 [← one_smul ℝ e₁]; rw [← add_assoc, ← add_smul]; congr 2
    · rw [inv_eq_one_div, inv_eq_one_div]; field_simp [hnR, hβ, hb₂]; ring
    · rw [inv_eq_one_div, inv_eq_one_div, inv_eq_one_div]; field_simp [hnR, hβ, hb₂]
  congr 1; rw [← hv₁_eq, ← hv₂_eq, sali_smul_smul (inv_ne_zero ha₁) (inv_ne_zero hc₂)]

private lemma tendsto_exp_mul_sali_hyperbolic_along {ι : Type*} {l : Filter ι} {τ : ι → ℝ}
    (hτ : Tendsto τ l atTop) {e₁ e₂ : E} (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (horth : ⟪e₁, e₂⟫ = 0)
    {μ₁ μ₂ : ℝ} (hμ : μ₂ < μ₁) {u₁ u₂ : ℝ} (hu₁ : u₁ ≠ 0) (hu₂ : u₂ ≠ 0) (s₁ s₂ : ℝ)
    {r₁ r₂ : ι → E} (hr₁ : Tendsto (fun i ↦ Real.exp (-μ₂ * τ i) • r₁ i) l (𝓝 0))
    (hr₂ : Tendsto (fun i ↦ Real.exp (-μ₂ * τ i) • r₂ i) l (𝓝 0)) :
    Tendsto (fun i ↦ Real.exp ((μ₁ - μ₂) * τ i) *
        sali ((u₁ * Real.exp (μ₁ * τ i)) • e₁ + (s₁ * Real.exp (μ₂ * τ i)) • e₂ + r₁ i)
          ((u₂ * Real.exp (μ₁ * τ i)) • e₁ + (s₂ * Real.exp (μ₂ * τ i)) • e₂ + r₂ i))
      l (𝓝 |s₁ / u₁ - s₂ / u₂|) := by
  have hexp_decay : Tendsto (fun i ↦ Real.exp (-(μ₁ - μ₂) * τ i)) l (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr (sub_pos.mpr hμ)) hτ)
  set z₁ : ι → E := fun i ↦ (s₁ / u₁) • e₂ + u₁⁻¹ • (Real.exp (-μ₂ * τ i) • r₁ i)
  set z₂ : ι → E := fun i ↦ (s₂ / u₂) • e₂ + u₂⁻¹ • (Real.exp (-μ₂ * τ i) • r₂ i)
  set p₁ : ι → E := fun i ↦ Real.exp (-(μ₁ - μ₂) * τ i) • z₁ i
  set p₂ : ι → E := fun i ↦ Real.exp (-(μ₁ - μ₂) * τ i) • z₂ i
  have hz₁ : Tendsto z₁ l (𝓝 ((s₁ / u₁) • e₂)) := by
    simpa [z₁] using tendsto_const_nhds.add (hr₁.const_smul u₁⁻¹)
  have hz₂ : Tendsto z₂ l (𝓝 ((s₂ / u₂) • e₂)) := by
    simpa [z₂] using tendsto_const_nhds.add (hr₂.const_smul u₂⁻¹)
  have hp₁ : Tendsto p₁ l (𝓝 0) := by simpa [p₁] using hexp_decay.smul hz₁
  have hp₂ : Tendsto p₂ l (𝓝 0) := by simpa [p₂] using hexp_decay.smul hz₂
  have hexp_cancel : ∀ i, Real.exp ((μ₁ - μ₂) * τ i) * Real.exp (-(μ₁ - μ₂) * τ i) = 1 :=
    fun i ↦ by rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  have hd : Tendsto (fun i ↦ Real.exp ((μ₁ - μ₂) * τ i) • (p₁ i - p₂ i)) l
      (𝓝 ((s₁ / u₁ - s₂ / u₂) • e₂)) :=
    (by simpa [sub_smul] using hz₁.sub hz₂ : Tendsto (fun i ↦ z₁ i - z₂ i) l _).congr fun i ↦ by
      dsimp only [p₁, p₂]; rw [← smul_sub, smul_smul, hexp_cancel i, one_smul]
  have hs : Tendsto (fun i ↦
      Real.exp ((μ₁ - μ₂) * τ i) * (‖e₁ + p₂ i‖ ^ 2 - ‖e₁ + p₁ i‖ ^ 2)) l (𝓝 0) := by
    have hsp₁ : Tendsto (fun i ↦ Real.exp ((μ₁ - μ₂) * τ i) • p₁ i) l (𝓝 ((s₁ / u₁) • e₂)) :=
      hz₁.congr fun i ↦ by dsimp only [p₁]; rw [smul_smul, hexp_cancel i, one_smul]
    have hsp₂ : Tendsto (fun i ↦ Real.exp ((μ₁ - μ₂) * τ i) • p₂ i) l (𝓝 ((s₂ / u₂) • e₂)) :=
      hz₂.congr fun i ↦ by dsimp only [p₂]; rw [smul_smul, hexp_cancel i, one_smul]
    have h1 : Tendsto (fun i ↦ 2 * ⟪e₁, -(Real.exp ((μ₁ - μ₂) * τ i) • (p₁ i - p₂ i))⟫)
        l (𝓝 0) := by
      simpa [innerSL_apply_apply, real_inner_smul_right, horth] using
        (((innerSL ℝ e₁).continuous.tendsto _).comp hd.neg).const_mul 2
    have h2 : Tendsto (fun i ↦ ‖Real.exp ((μ₁ - μ₂) * τ i) • p₂ i‖ * ‖p₂ i‖) l (𝓝 0) := by
      simpa using hsp₂.norm.mul hp₂.norm
    have h3 : Tendsto (fun i ↦ ‖Real.exp ((μ₁ - μ₂) * τ i) • p₁ i‖ * ‖p₁ i‖) l (𝓝 0) := by
      simpa using hsp₁.norm.mul hp₁.norm
    have hlin : Tendsto (fun i ↦ 2 * ⟪e₁, -(Real.exp ((μ₁ - μ₂) * τ i) • (p₁ i - p₂ i))⟫ +
        (‖Real.exp ((μ₁ - μ₂) * τ i) • p₂ i‖ * ‖p₂ i‖ -
          ‖Real.exp ((μ₁ - μ₂) * τ i) • p₁ i‖ * ‖p₁ i‖)) l (𝓝 0) := by
      simpa using h1.add (h2.sub h3)
    refine hlin.congr fun i ↦ ?_
    set c := Real.exp ((μ₁ - μ₂) * τ i)
    rw [norm_add_sq_real e₁ (p₂ i), norm_add_sq_real e₁ (p₁ i), norm_smul c (p₂ i),
      norm_smul c (p₁ i), Real.norm_of_nonneg (Real.exp_pos _).le, smul_sub, neg_sub,
      inner_sub_right, real_inner_smul_right e₁ (p₂ i) c, real_inner_smul_right e₁ (p₁ i) c]
    ring
  have hmain := tendsto_scale_mul_sali_of_perturbation he₁
    (Eventually.of_forall fun i ↦ (Real.exp_pos _).le) hp₁ hp₂ hd hs
  have htarget : ‖(s₁ / u₁ - s₂ / u₂) • e₂ + ((0 : ℝ) / 2) • e₁‖ = |s₁ / u₁ - s₂ / u₂| := by
    rw [zero_div, zero_smul, add_zero, norm_smul, Real.norm_eq_abs, he₂, mul_one]
  rw [htarget] at hmain
  refine hmain.congr fun i ↦ ?_
  have hresc : ∀ {u : ℝ}, u ≠ 0 → ∀ (s : ℝ) (r : E),
      (u * Real.exp (μ₁ * τ i))⁻¹ •
          ((u * Real.exp (μ₁ * τ i)) • e₁ + (s * Real.exp (μ₂ * τ i)) • e₂ + r) =
        e₁ + Real.exp (-(μ₁ - μ₂) * τ i) • ((s / u) • e₂ + u⁻¹ • (Real.exp (-μ₂ * τ i) • r)) := by
    intro u hu s r
    have hc : u * Real.exp (μ₁ * τ i) ≠ 0 := mul_ne_zero hu (Real.exp_ne_zero _)
    rw [smul_add, smul_add, smul_smul, inv_mul_cancel₀ hc, one_smul, smul_add, smul_smul,
      smul_smul, smul_smul, smul_smul, add_assoc]
    congr 2
    · congr 1
      have hexp_eq : Real.exp (-(μ₁ - μ₂) * τ i) =
          Real.exp (-(μ₁ * τ i)) * Real.exp (μ₂ * τ i) := by rw [← Real.exp_add]; congr 1; ring
      rw [mul_inv_rev, ← Real.exp_neg, hexp_eq, div_eq_mul_inv]; ring
    · congr 1
      have hexp_eq : Real.exp (-(μ₁ - μ₂) * τ i) * Real.exp (-μ₂ * τ i) =
          Real.exp (-(μ₁ * τ i)) := by rw [← Real.exp_add]; congr 1; ring
      rw [mul_inv_rev, ← Real.exp_neg, ← hexp_eq]; ring
  congr 1
  rw [← hresc hu₁ s₁ (r₁ i), ← hresc hu₂ s₂ (r₂ i),
    sali_smul_smul (inv_ne_zero (mul_ne_zero hu₁ (Real.exp_ne_zero _)))
      (inv_ne_zero (mul_ne_zero hu₂ (Real.exp_ne_zero _)))]

/-- **Exponential decay of $\mathrm{SALI}$ under hyperbolic splitting.** For orthonormal
$e_1, e_2 \in E$, $\mu_2 < \mu_1$, $u_1 \ne 0, u_2 \ne 0$, and $e^{-\mu_2 t} r_k(t) \to 0$,
$e^{(\mu_1 - \mu_2) t} \mathrm{SALI}(w_1(t), w_2(t)) \to |s_1 / u_1 - s_2 / u_2|$. -/
theorem tendsto_exp_mul_sali_hyperbolic {e₁ e₂ : E} (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1)
    (horth : ⟪e₁, e₂⟫ = 0) {μ₁ μ₂ : ℝ} (hμ : μ₂ < μ₁) {u₁ u₂ : ℝ}
    (hu₁ : u₁ ≠ 0) (hu₂ : u₂ ≠ 0) (s₁ s₂ : ℝ) {r₁ r₂ : ℝ → E}
    (hr₁ : Tendsto (fun t : ℝ ↦ Real.exp (-μ₂ * t) • r₁ t) atTop (𝓝 0))
    (hr₂ : Tendsto (fun t : ℝ ↦ Real.exp (-μ₂ * t) • r₂ t) atTop (𝓝 0)) :
    Tendsto (fun t : ℝ ↦ Real.exp ((μ₁ - μ₂) * t) *
        sali ((u₁ * Real.exp (μ₁ * t)) • e₁ + (s₁ * Real.exp (μ₂ * t)) • e₂ + r₁ t)
          ((u₂ * Real.exp (μ₁ * t)) • e₁ + (s₂ * Real.exp (μ₂ * t)) • e₂ + r₂ t))
      atTop (𝓝 |s₁ / u₁ - s₂ / u₂|) :=
  tendsto_exp_mul_sali_hyperbolic_along tendsto_id he₁ he₂ horth hμ hu₁ hu₂ s₁ s₂ hr₁ hr₂

/-- **Discrete-time $e^{-2\mu_1 n}$ decay of $\mathrm{SALI}$ for area-preserving hyperbolic maps**
($\mu_2 = -\mu_1 < 0 < \mu_1$). -/
theorem tendsto_exp_two_mul_sali_hyperbolic_nat {e₁ e₂ : E} (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1)
    (horth : ⟪e₁, e₂⟫ = 0) {μ₁ : ℝ} (hμ₁ : 0 < μ₁) {u₁ u₂ : ℝ}
    (hu₁ : u₁ ≠ 0) (hu₂ : u₂ ≠ 0) (s₁ s₂ : ℝ) {r₁ r₂ : ℕ → E}
    (hr₁ : Tendsto (fun n : ℕ ↦ Real.exp (μ₁ * (n : ℝ)) • r₁ n) atTop (𝓝 0))
    (hr₂ : Tendsto (fun n : ℕ ↦ Real.exp (μ₁ * (n : ℝ)) • r₂ n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ Real.exp (2 * μ₁ * (n : ℝ)) *
        sali ((u₁ * Real.exp (μ₁ * (n : ℝ))) • e₁ + (s₁ * Real.exp (-μ₁ * (n : ℝ))) • e₂ + r₁ n)
          ((u₂ * Real.exp (μ₁ * (n : ℝ))) • e₁ + (s₂ * Real.exp (-μ₁ * (n : ℝ))) • e₂ + r₂ n))
      atTop (𝓝 |s₁ / u₁ - s₂ / u₂|) := by
  have h := tendsto_exp_mul_sali_hyperbolic_along tendsto_natCast_atTop_atTop he₁ he₂ horth
    (by linarith : -μ₁ < μ₁) hu₁ hu₂ s₁ s₂ (by simpa using hr₁) (by simpa using hr₂)
  exact h.congr fun n ↦ by congr 2; ring

/-- **Continuous-time $e^{-\mu_1 t}$ decay of $\mathrm{SALI}$ with a neutral center direction
($\mu_2 = 0 < \mu_1$).** -/
theorem tendsto_exp_sali_hyperbolic_zero {e₁ e₂ : E} (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1)
    (horth : ⟪e₁, e₂⟫ = 0) {μ₁ : ℝ} (hμ₁ : 0 < μ₁) {u₁ u₂ : ℝ}
    (hu₁ : u₁ ≠ 0) (hu₂ : u₂ ≠ 0) (s₁ s₂ : ℝ) {r₁ r₂ : ℝ → E}
    (hr₁ : Tendsto r₁ atTop (𝓝 0)) (hr₂ : Tendsto r₂ atTop (𝓝 0)) :
    Tendsto (fun t : ℝ ↦ Real.exp (μ₁ * t) *
        sali ((u₁ * Real.exp (μ₁ * t)) • e₁ + s₁ • e₂ + r₁ t)
          ((u₂ * Real.exp (μ₁ * t)) • e₁ + s₂ • e₂ + r₂ t))
      atTop (𝓝 |s₁ / u₁ - s₂ / u₂|) := by
  have h := tendsto_exp_mul_sali_hyperbolic he₁ he₂ horth hμ₁ hu₁ hu₂ s₁ s₂
    (r₁ := r₁) (r₂ := r₂) (by simpa using hr₁) (by simpa using hr₂)
  simpa using h

end AsymptoticsInnerProduct
section IntegrableTorusAsymptotics

/-- **Constant asymptotic limit of $\mathrm{SALI}$ under linear tangent growth:** if
$t^{-1} w_k(t) \to v_k \ne 0$, then $\mathrm{SALI}(w_1(t), w_2(t)) \to \mathrm{SALI}(v_1, v_2)$. -/
theorem tendsto_sali_of_tendsto_inv_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w₁ w₂ : ℝ → E} {v₁ v₂ : E}
    (hw₁ : Tendsto (fun t : ℝ ↦ t⁻¹ • w₁ t) atTop (𝓝 v₁))
    (hw₂ : Tendsto (fun t : ℝ ↦ t⁻¹ • w₂ t) atTop (𝓝 v₂)) (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) :
    Tendsto (fun t : ℝ ↦ sali (w₁ t) (w₂ t)) atTop (𝓝 (sali v₁ v₂)) := by
  refine (tendsto_sali hw₁ hw₂ hv₁ hv₂).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  exact sali_smul_smul (inv_ne_zero ht.ne') (inv_ne_zero ht.ne') (w₁ t) (w₂ t)

/-- **Integrable action-angle torus limit of $\mathrm{SALI}$.** For $A(\delta I_1) \ne 0$ and
$A(\delta I_2) \ne 0$, $\mathrm{SALI}((\delta I_1, \delta\theta_1 + t A\delta I_1),
(\delta I_2, \delta\theta_2 + t A\delta I_2)) \to \mathrm{SALI}((0, A\delta I_1),
(0, A\delta I_2))$. -/
theorem tendsto_sali_integrable_torus {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {A : V → V} {δI₁ δI₂ : V} (δθ₁ δθ₂ : V) (h₁ : A δI₁ ≠ 0) (h₂ : A δI₂ ≠ 0) :
    Tendsto (fun t : ℝ ↦ sali (δI₁, δθ₁ + t • A δI₁) (δI₂, δθ₂ + t • A δI₂))
      atTop (𝓝 (sali ((0 : V), A δI₁) ((0 : V), A δI₂))) := by
  have hinv : Tendsto (fun t : ℝ ↦ t⁻¹) atTop (𝓝 (0 : ℝ)) := tendsto_inv_atTop_zero
  have hlim : ∀ (δI δθ : V),
      Tendsto (fun t : ℝ ↦ t⁻¹ • (δI, δθ + t • A δI)) atTop (𝓝 ((0 : V), A δI)) := fun δI δθ ↦ by
    have hfst : Tendsto (fun t : ℝ ↦ t⁻¹ • δI) atTop (𝓝 (0 : V)) := by
      simpa using hinv.smul_const δI
    have hsnd : Tendsto (fun t : ℝ ↦ t⁻¹ • δθ + A δI) atTop (𝓝 (A δI)) := by
      simpa using (hinv.smul_const δθ).add (tendsto_const_nhds (x := A δI))
    refine (hfst.prodMk_nhds hsnd).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    ext <;> simp [smul_add, smul_smul, inv_mul_cancel₀ ht.ne']
  exact tendsto_sali_of_tendsto_inv_smul (hlim δI₁ δθ₁) (hlim δI₂ δθ₂)
    (fun h0 ↦ h₁ (congrArg Prod.snd h0)) (fun h0 ↦ h₂ (congrArg Prod.snd h0))

end IntegrableTorusAsymptotics
/-! ### Canonical model flows and maps on $\mathbb{R}^2$ and $\mathbb{R}^4$ -/
section EuclideanWitnesses

private noncomputable abbrev eVec (d : ℕ) (i : Fin d) : EuclideanSpace ℝ (Fin d) :=
  EuclideanSpace.single i (1 : ℝ)

private lemma eVec_ne_zero {d : ℕ} (i : Fin d) : eVec d i ≠ 0 := fun h0 ↦ by
  have h1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)).1 i; simp [h0] at h1

/-- Diagonal continuous linear operator $x \mapsto \sum_i \mu_i x_i e_i$ on
`EuclideanSpace ℝ (Fin d)`. -/
@[expose] noncomputable def diagCLM {d : ℕ} (μ : Fin d → ℝ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  ∑ i : Fin d, (EuclideanSpace.proj i).smulRight (EuclideanSpace.single i (μ i))

private lemma fderiv_diagFlow_apply {d : ℕ} (μ : Fin d → ℝ) (t : ℝ)
    (x w : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (TauCeti.flowOfLipschitz (diagCLM μ) (diagCLM μ).lipschitzWith t) x w =
      ∑ i : Fin d, (w i * Real.exp (μ i * t)) • eVec d i := by
  let P := diagCLM (fun i ↦ Real.exp (μ i * t))
  have hφ : (TauCeti.flowOfLipschitz (diagCLM μ) (diagCLM μ).lipschitzWith t :
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) = P := by
    funext y
    let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun τ ↦
      ∑ i ∈ Finset.univ, (y i * Real.exp (μ i * τ)) • eVec d i
    have hγ0 : γ 0 = y := by ext j; simp [γ, eVec, Finset.sum_apply, Pi.single_apply]
    have hγ' : ∀ τ : ℝ, HasDerivAt γ (diagCLM μ (γ τ)) τ := fun τ ↦ by
      have hsum := HasDerivAt.sum fun (i : Fin d) (_ : i ∈ Finset.univ) ↦
        ((((hasDerivAt_id τ).const_mul (μ i)).exp).const_mul (y i)).smul_const (eVec d i)
      refine (hsum.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
        simp [γ, Finset.sum_apply])).congr_deriv ?_
      ext j; simp [diagCLM, γ, eVec, sum_apply, Finset.sum_apply, Pi.single_apply]; ring
    have heq := TauCeti.eq_flowOfLipschitz (diagCLM μ).lipschitzWith hγ' t
    rw [hγ0] at heq; rw [← heq]
    ext j; simp [γ, P, diagCLM, eVec, sum_apply, Finset.sum_apply, Pi.single_apply]
  rw [hφ, P.fderiv]; ext j; simp [P, diagCLM, eVec, sum_apply, Finset.sum_apply, Pi.single_apply]

/-- Orthonormality of canonical basis vectors on `EuclideanSpace ℝ (Fin 2)` yields
$\mathrm{SALI}(e_0, e_1) = \sqrt{2}$. -/
theorem sali_planarBasis_eq_sqrt_two :
    sali (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
      (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) = Real.sqrt 2 :=
  (sali_eq_sqrt_two_iff (eVec_ne_zero 0) (eVec_ne_zero 1)).mpr
    ((EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).2 (by decide))

/-- Global harmonic rotation flow $(q, p) \mapsto (q \cos t + p \sin t, -q \sin t + p \cos t)$ on
`EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def planarRotationFlow : Flow ℝ (EuclideanSpace ℝ (Fin 2)) :=
  let J : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (EuclideanSpace.proj 1).smulRight (EuclideanSpace.single 0 1) -
      (EuclideanSpace.proj 0).smulRight (EuclideanSpace.single 1 1)
  TauCeti.flowOfLipschitz J J.lipschitzWith

/-- Along `planarRotationFlow`, orthogonal initial deviations keep $\mathrm{flowSali} = \sqrt{2}$
for all $t \in \mathbb{R}$. -/
theorem flowSali_planarRotationFlow_eq_sqrt_two (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    flowSali planarRotationFlow x (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
      (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) t = Real.sqrt 2 := by
  let R : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    Real.cos t • (EuclideanSpace.proj 0).smulRight (eVec 2 0) +
      Real.sin t • (EuclideanSpace.proj 1).smulRight (eVec 2 0) +
      (-Real.sin t) • (EuclideanSpace.proj 0).smulRight (eVec 2 1) +
      Real.cos t • (EuclideanSpace.proj 1).smulRight (eVec 2 1)
  have hφ : (planarRotationFlow t : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) = R := by
    funext y
    let J : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (EuclideanSpace.proj 1).smulRight (eVec 2 0) - (EuclideanSpace.proj 0).smulRight (eVec 2 1)
    let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun τ ↦
      (Real.cos τ * y 0 + Real.sin τ * y 1) • eVec 2 0 +
        (-Real.sin τ * y 0 + Real.cos τ * y 1) • eVec 2 1
    have hγ0 : γ 0 = y := by ext i; fin_cases i <;> simp [γ, eVec]
    have hγ' : ∀ τ : ℝ, HasDerivAt γ (J (γ τ)) τ := fun τ ↦ by
      have hc := ((Real.hasDerivAt_cos τ).mul_const (y 0)).fun_add
        ((Real.hasDerivAt_sin τ).mul_const (y 1))
      have hs := (((Real.hasDerivAt_sin τ).neg.mul_const (y 0)).fun_add
        ((Real.hasDerivAt_cos τ).mul_const (y 1)))
      refine ((hc.smul_const _).fun_add (hs.smul_const _)).congr_deriv ?_
      ext i; fin_cases i; · simp [J, γ, eVec]
      · simp [J, γ, eVec]; ring
    have heq := TauCeti.eq_flowOfLipschitz J.lipschitzWith hγ' t
    rw [hγ0] at heq; rw [planarRotationFlow, ← heq]; ext i; fin_cases i <;> simp [γ, R, eVec]
  have hinner : ∀ u v : EuclideanSpace ℝ (Fin 2),
      ⟪fderiv ℝ (planarRotationFlow t) x u, fderiv ℝ (planarRotationFlow t) x v⟫ = ⟪u, v⟫ := by
    intro u v
    rw [hφ, R.fderiv, PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [R, eVec]; linear_combination (u 0 * v 0 + u 1 * v 1) * Real.cos_sq_add_sin_sq t
  rw [flowSali_const_of_inner_preserving hinner, sali_planarBasis_eq_sqrt_two]

/-- Symplectic linear shear map $(q, p) \mapsto (q + \beta p, p)$ on `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def planarShearCLM (β : ℝ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) +
    (EuclideanSpace.proj (1 : Fin 2)).smulRight (EuclideanSpace.single (0 : Fin 2) β)

private lemma planarShearCLM_pow_apply (β : ℝ) (n : ℕ) (v : EuclideanSpace ℝ (Fin 2)) :
    (planarShearCLM β ^ n) v = (v 0 + (n : ℝ) * β * v 1) • eVec 2 0 + v 1 • eVec 2 1 := by
  induction n with
  | zero => ext i; fin_cases i <;> simp [eVec]
  | succ k ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ih]
    ext i; fin_cases i; · simp [planarShearCLM, eVec, Nat.cast_add]; ring
    · simp [planarShearCLM, eVec]

/-- Generic $n^{-2}$ decay of `iterateSali` for `planarShearCLM β` ($\beta \ne 0$). -/
theorem tendsto_sq_mul_iterateSali_planarShearCLM {β : ℝ} (hβ : β ≠ 0)
    (x : EuclideanSpace ℝ (Fin 2)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * iterateSali (planarShearCLM β) x
        (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
        (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
          EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) n) atTop (𝓝 (1 / β ^ 2)) := by
  have horth : Orthonormal ℝ (eVec 2) := EuclideanSpace.orthonormal_single
  have h := tendsto_sq_mul_sali_shear (horth.1 0) (horth.1 1) (horth.2 (by decide))
    hβ 0 1 one_ne_zero one_ne_zero
  rw [show |1 / (1 : ℝ) - 0 / 1| / β ^ 2 = 1 / β ^ 2 by norm_num] at h
  exact h.congr fun n ↦ by
    rw [iterateSali_continuousLinearMap, planarShearCLM_pow_apply, planarShearCLM_pow_apply]
    congr 2; simp [eVec]

/-- Tangent-direction $n^{-1}$ decay of `iterateSali` for `planarShearCLM β` ($\beta \ne 0$). -/
theorem tendsto_nat_mul_iterateSali_planarShearCLM_tangent {β : ℝ} (hβ : β ≠ 0)
    (x : EuclideanSpace ℝ (Fin 2)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * iterateSali (planarShearCLM β) x
        (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
        (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) n) atTop (𝓝 |β|⁻¹) := by
  have horth : Orthonormal ℝ (eVec 2) := EuclideanSpace.orthonormal_single
  have h := tendsto_nat_mul_sali_shear_tangent (horth.1 0) (horth.1 1) (horth.2 (by decide))
    hβ one_ne_zero 0 one_ne_zero
  exact h.congr fun n ↦ by
    rw [iterateSali_continuousLinearMap, planarShearCLM_pow_apply, planarShearCLM_pow_apply]
    congr 2; simp [eVec]

/-- Global area-preserving hyperbolic saddle flow $(q, p) \mapsto (e^{\mu t} q, e^{-\mu t} p)$ on
`EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def planarSaddleFlow (μ : ℝ) : Flow ℝ (EuclideanSpace ℝ (Fin 2)) :=
  TauCeti.flowOfLipschitz (diagCLM ![μ, -μ]) (diagCLM ![μ, -μ]).lipschitzWith

/-- Exponential $e^{-2\mu t}$ decay of `flowSali` along `planarSaddleFlow μ` ($\mu > 0$). -/
theorem tendsto_exp_mul_flowSali_planarSaddleFlow {μ : ℝ} (hμ : 0 < μ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    Tendsto (fun t : ℝ ↦ Real.exp (2 * μ * t) * flowSali (planarSaddleFlow μ) x
        (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) + EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
        (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) - EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) t)
      atTop (𝓝 2) := by
  have horth : Orthonormal ℝ (eVec 2) := EuclideanSpace.orthonormal_single
  have h := tendsto_exp_mul_sali_hyperbolic (horth.1 0) (horth.1 1) (horth.2 (by decide))
    (by linarith : -μ < μ) one_ne_zero one_ne_zero 1 (-1)
    (r₁ := fun _ ↦ 0) (r₂ := fun _ ↦ 0) (by simp) (by simp)
  rw [show |(1 : ℝ) / 1 - (-1) / 1| = 2 by norm_num] at h
  refine h.congr fun t ↦ ?_
  dsimp only [planarSaddleFlow]
  rw [show (μ - -μ) * t = 2 * μ * t by ring, flowSali_def, fderiv_diagFlow_apply ![μ, -μ],
    fderiv_diagFlow_apply ![μ, -μ], Fin.sum_univ_two, Fin.sum_univ_two]
  congr 2 <;> simp [eVec]

/-- Discrete-time $e^{-2\mu n}$ decay of `iterateSali` for `planarSaddleFlow μ 1` ($\mu > 0$). -/
theorem tendsto_exp_mul_iterateSali_planarSaddleFlow {μ : ℝ} (hμ : 0 < μ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    Tendsto (fun n : ℕ ↦ Real.exp (2 * μ * (n : ℝ)) * iterateSali (planarSaddleFlow μ 1) x
        (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) + EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
        (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) - EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) n)
      atTop (𝓝 2) := by
  have hiter : ∀ n : ℕ, (planarSaddleFlow μ 1)^[n] = planarSaddleFlow μ (n : ℝ) := fun n ↦ by
    induction n with
    | zero => funext y; simp
    | succ k ih =>
      funext y; rw [Function.iterate_succ_apply', ih, ← (planarSaddleFlow μ).map_add, Nat.cast_add,
        Nat.cast_one, add_comm]
  exact ((tendsto_exp_mul_flowSali_planarSaddleFlow hμ x).comp tendsto_natCast_atTop_atTop).congr
    fun n ↦ by dsimp only [Function.comp_apply]; rw [iterateSali_def, flowSali_def, hiter n]

/-- Global linearized integrable torus flow $(I_1, I_2, \theta_1, \theta_2) \mapsto
(I_1, I_2, \theta_1 + t\omega_1 I_1, \theta_2 + t\omega_2 I_2)$ on `EuclideanSpace ℝ (Fin 4)`. -/
@[expose] noncomputable def torusShearFlow4D (ω₁ ω₂ : ℝ) : Flow ℝ (EuclideanSpace ℝ (Fin 4)) :=
  let S : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    (EuclideanSpace.proj 0).smulRight (EuclideanSpace.single 2 ω₁) +
      (EuclideanSpace.proj 1).smulRight (EuclideanSpace.single 3 ω₂)
  TauCeti.flowOfLipschitz S S.lipschitzWith

private lemma fderiv_torusShearFlow4D_apply (ω₁ ω₂ t : ℝ) (x w : EuclideanSpace ℝ (Fin 4)) :
    let S : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
      (EuclideanSpace.proj 0).smulRight (EuclideanSpace.single 2 ω₁) +
        (EuclideanSpace.proj 1).smulRight (EuclideanSpace.single 3 ω₂)
    fderiv ℝ (torusShearFlow4D ω₁ ω₂ t) x w = w + t • S w := by
  intro S; let P := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 4)) + t • S
  have hφ : (torusShearFlow4D ω₁ ω₂ t :
      EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)) = P := by
    funext y; let γ : ℝ → EuclideanSpace ℝ (Fin 4) := fun τ ↦ y + τ • S y
    have hnil : S (S y) = 0 := by ext i; fin_cases i <;> simp [S]
    have hγ' : ∀ τ : ℝ, HasDerivAt γ (S (γ τ)) τ := fun τ ↦
      ((hasDerivAt_const τ y).fun_add ((hasDerivAt_id τ).smul_const _)).congr_deriv
        (by simp [γ, map_add, map_smul, hnil])
    have heq := TauCeti.eq_flowOfLipschitz S.lipschitzWith hγ' t
    have hγ0 : γ 0 = y := by simp [γ]
    rw [hγ0] at heq; rw [torusShearFlow4D, ← heq]; simp [γ, P]
  rw [hφ, P.fderiv]; simp [P]

/-- **Positive constant asymptotic $\mathrm{SALI}$ on a 4D integrable torus** ($\omega_1 \ne 0$,
$\omega_2 \ne 0$). -/
theorem tendsto_flowSali_torusShearFlow4D {ω₁ ω₂ : ℝ} (hω₁ : ω₁ ≠ 0) (hω₂ : ω₂ ≠ 0)
    (x : EuclideanSpace ℝ (Fin 4)) :
    Tendsto (fun t : ℝ ↦ flowSali (torusShearFlow4D ω₁ ω₂) x
        (EuclideanSpace.single (0 : Fin 4) (1 : ℝ))
        (EuclideanSpace.single (1 : Fin 4) (1 : ℝ)) t) atTop (𝓝 (Real.sqrt 2)) := by
  let S : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    (EuclideanSpace.proj 0).smulRight (EuclideanSpace.single 2 ω₁) +
      (EuclideanSpace.proj 1).smulRight (EuclideanSpace.single 3 ω₂)
  let v₁ : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 2 ω₁
  let v₂ : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 3 ω₂
  have hv₁ : v₁ ≠ 0 := fun h0 ↦ hω₁ (by simpa [v₁] using congrFun (congrArg WithLp.ofLp h0) 2)
  have hv₂ : v₂ ≠ 0 := fun h0 ↦ hω₂ (by simpa [v₂] using congrFun (congrArg WithLp.ofLp h0) 3)
  have hinv : Tendsto (fun t : ℝ ↦ t⁻¹) atTop (𝓝 (0 : ℝ)) := tendsto_inv_atTop_zero
  have hw : ∀ (i j : Fin 4) (ω : ℝ), S (eVec 4 i) = EuclideanSpace.single j ω →
      Tendsto (fun t : ℝ ↦ t⁻¹ • fderiv ℝ (torusShearFlow4D ω₁ ω₂ t) x (eVec 4 i))
        atTop (𝓝 (EuclideanSpace.single j ω)) := fun i j ω hij ↦ by
    have hbase : Tendsto (fun t : ℝ ↦ t⁻¹ • eVec 4 i + EuclideanSpace.single j ω)
        atTop (𝓝 (EuclideanSpace.single j ω)) := by
      simpa using (hinv.smul_const (eVec 4 i)).add
        (tendsto_const_nhds (x := EuclideanSpace.single j ω))
    refine hbase.congr' ?_; filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [fderiv_torusShearFlow4D_apply, hij, smul_add, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
  rw [← (sali_eq_sqrt_two_iff hv₁ hv₂).mpr (by simp [v₁, v₂, EuclideanSpace.inner_single_left])]
  refine tendsto_sali_of_tendsto_inv_smul (hw 0 2 ω₁ ?_) (hw 1 3 ω₂ ?_) hv₁ hv₂ <;>
    · ext k; fin_cases k <;> simp [S, eVec]

/-- Global 4D saddle-center flow $(x_0, x_1, x_2, x_3) \mapsto
(e^{\mu t} x_0, e^{-\mu t} x_1, x_2, x_3)$ on `EuclideanSpace ℝ (Fin 4)`. -/
@[expose] noncomputable def saddleCenterFlow4D (μ : ℝ) : Flow ℝ (EuclideanSpace ℝ (Fin 4)) :=
  TauCeti.flowOfLipschitz (diagCLM ![μ, -μ, 0, 0]) (diagCLM ![μ, -μ, 0, 0]).lipschitzWith

/-- **Single-exponent $e^{-\mu t}$ decay of `flowSali` on a 4D saddle-center flow** ($\mu > 0$). -/
theorem tendsto_exp_mul_flowSali_saddleCenterFlow4D {μ : ℝ} (hμ : 0 < μ)
    (x : EuclideanSpace ℝ (Fin 4)) :
    Tendsto (fun t : ℝ ↦ Real.exp (μ * t) * flowSali (saddleCenterFlow4D μ) x
        (EuclideanSpace.single (0 : Fin 4) (1 : ℝ) + EuclideanSpace.single (1 : Fin 4) (1 : ℝ) +
          EuclideanSpace.single (2 : Fin 4) (1 : ℝ))
        (EuclideanSpace.single (0 : Fin 4) (1 : ℝ) - EuclideanSpace.single (1 : Fin 4) (1 : ℝ) -
          EuclideanSpace.single (2 : Fin 4) (1 : ℝ)) t) atTop (𝓝 2) := by
  have horth : Orthonormal ℝ (eVec 4) := EuclideanSpace.orthonormal_single
  have hexp_decay : Tendsto (fun t : ℝ ↦ Real.exp (-μ * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hμ) tendsto_id)
  let r₁ : ℝ → EuclideanSpace ℝ (Fin 4) := fun t ↦ Real.exp (-μ * t) • eVec 4 1
  let r₂ : ℝ → EuclideanSpace ℝ (Fin 4) := fun t ↦ (-Real.exp (-μ * t)) • eVec 4 1
  have hr₁ : Tendsto r₁ atTop (𝓝 0) := by
    simpa only [zero_smul] using hexp_decay.smul_const (eVec 4 1)
  have hr₂ : Tendsto r₂ atTop (𝓝 0) := by
    simpa only [neg_zero, zero_smul] using hexp_decay.neg.smul_const (eVec 4 1)
  have h := tendsto_exp_sali_hyperbolic_zero (horth.1 0) (horth.1 2) (horth.2 (by decide))
    hμ one_ne_zero one_ne_zero 1 (-1) hr₁ hr₂
  rw [show |(1 : ℝ) / 1 - (-1) / 1| = 2 by norm_num] at h
  refine h.congr fun t ↦ ?_
  dsimp only [saddleCenterFlow4D]
  rw [flowSali_def, fderiv_diagFlow_apply ![μ, -μ, 0, 0], fderiv_diagFlow_apply ![μ, -μ, 0, 0],
    Fin.sum_univ_four, Fin.sum_univ_four]
  congr 2 <;> · simp [r₁, r₂, eVec]; abel

end EuclideanWitnesses
end PaperLib.Dynamics
