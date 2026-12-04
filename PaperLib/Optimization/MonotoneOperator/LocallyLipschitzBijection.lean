module

public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.EMetricSpace.Lipschitz

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Locally Lipschitz Strongly Monotone Bijections and Radial Operators

In a complete real inner product space, every strongly monotone operator that is Lipschitz
continuous on every closed ball around the origin is globally bijective, proved by applying the
Banach contraction mapping principle to a damped residual map on a sufficiently large closed ball.
In addition, radial operators $j \mapsto F(\|j\|)\, u(j)$ are shown to admit a clean inner-product
comparison inequality and a ballwise $3L$-Lipschitz bound from scalar Lipschitz continuity of $F$,
and a planar cubic radial witness separates ballwise Lipschitzness from global Lipschitzness.

## Main declarations

- Radial unit direction and identities: `MonotoneOperator.radialUnit`,
  `MonotoneOperator.radialUnit_def`, `MonotoneOperator.radialUnit_zero`,
  `MonotoneOperator.radialUnit_of_ne_zero`, `MonotoneOperator.norm_radialUnit_of_ne_zero`,
  `MonotoneOperator.norm_radialUnit_le_one`, `MonotoneOperator.norm_smul_radialUnit`,
  `MonotoneOperator.inner_radialUnit_self`, `MonotoneOperator.inner_self_radialUnit`.
- Radial comparison and ballwise Lipschitz continuity:
  `MonotoneOperator.radial_sub_inner_le`, `MonotoneOperator.radial_lipschitzOn_closedBall`.
- Strong monotonicity inverse norm bound and global bijectivity:
  `MonotoneOperator.inv_norm_le_of_stronglyMonotone`,
  `MonotoneOperator.existsUnique_eq_of_stronglyMonotone_of_lipschitzOn_closedBall`,
  `MonotoneOperator.bijective_of_stronglyMonotone_of_lipschitzOn_closedBall`.
- Concrete planar cubic witness on `EuclideanSpace ℝ (Fin 2)`:
  `MonotoneOperator.cubicRadialOp`, `MonotoneOperator.cubicRadialOp_def`,
  `MonotoneOperator.cubicRadialOp_zero`, `MonotoneOperator.stronglyMonotone_cubicRadialOp`,
  `MonotoneOperator.lipschitzOn_closedBall_cubicRadialOp`,
  `MonotoneOperator.bijective_cubicRadialOp`, `MonotoneOperator.not_lipschitzWith_cubicRadialOp`.
-/

@[expose] public section

open Filter Set Topology
open scoped InnerProductSpace NNReal

namespace MonotoneOperator

/-! ### Radial Unit Vector -/

section RadialUnit

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The radial unit vector of $x \in E$, defined as $0$ when $x = 0$ and $\|x\|^{-1} x$
otherwise. -/
noncomputable def radialUnit (x : E) : E := by
  classical exact if x = 0 then 0 else ‖x‖⁻¹ • x

/-- Definitional unfolding of `MonotoneOperator.radialUnit`. -/
theorem radialUnit_def (x : E) :
    radialUnit x = (by classical exact if x = 0 then 0 else ‖x‖⁻¹ • x) :=
  rfl

/-- The radial unit vector of $0$ is $0$. -/
@[simp, grind =]
theorem radialUnit_zero : radialUnit (0 : E) = 0 := by
  classical
  simp [radialUnit_def]

/-- On a nonzero vector $x \ne 0$, `radialUnit x` equals $\|x\|^{-1} x$. -/
theorem radialUnit_of_ne_zero {x : E} (hx : x ≠ 0) : radialUnit x = ‖x‖⁻¹ • x := by
  classical
  rw [radialUnit_def]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hx

/-- Every nonzero vector has radial unit vector of norm $1$. -/
theorem norm_radialUnit_of_ne_zero {x : E} (hx : x ≠ 0) : ‖radialUnit x‖ = 1 := by
  rw [radialUnit_of_ne_zero hx, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

/-- The radial unit vector always has norm at most $1$. -/
theorem norm_radialUnit_le_one (x : E) : ‖radialUnit x‖ ≤ 1 := by
  by_cases hx : x = 0
  · subst hx
    simp
  · exact (norm_radialUnit_of_ne_zero hx).le

/-- Scaling `radialUnit x` by $\|x\|$ recovers $x$. -/
@[simp, grind =]
theorem norm_smul_radialUnit (x : E) : ‖x‖ • radialUnit x = x := by
  by_cases hx : x = 0
  · subst hx
    simp
  · rw [radialUnit_of_ne_zero hx, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), one_smul]

end RadialUnit

section RadialUnitInner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- In a real inner product space, $\langle \mathrm{radialUnit}(x), x \rangle = \|x\|$. -/
@[simp]
theorem inner_radialUnit_self (x : E) : ⟪radialUnit x, x⟫_ℝ = ‖x‖ := by
  by_cases hx : x = 0
  · subst hx
    simp
  · rw [radialUnit_of_ne_zero hx, real_inner_smul_left, real_inner_self_eq_norm_sq, sq,
      ← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx), one_mul]

/-- In a real inner product space, $\langle x, \mathrm{radialUnit}(x) \rangle = \|x\|$. -/
@[simp]
theorem inner_self_radialUnit (x : E) : ⟪x, radialUnit x⟫_ℝ = ‖x‖ := by
  rw [real_inner_comm, inner_radialUnit_self]

end RadialUnitInner

/-! ### Radial Comparison and Ballwise Lipschitz Continuity -/

section RadialComparison

/-- Inner-product comparison inequality for radial operators $j \mapsto F_i(\|j\|)\, u(j)$ with
nonnegative profiles $F_1, F_2$ vanishing at $0$:
$\langle F_1(\|j_1\|)\, u(j_1) - F_2(\|j_2\|)\, u(j_2), j_2 - j_1 \rangle \le
(F_1(\|j_1\|) - F_2(\|j_2\|))(\|j_2\| - \|j_1\|)$. -/
theorem radial_sub_inner_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F₁ F₂ : ℝ → ℝ} (hF₁_nonneg : ∀ t ≥ 0, 0 ≤ F₁ t) (hF₂_nonneg : ∀ t ≥ 0, 0 ≤ F₂ t)
    (hF₁_zero : F₁ 0 = 0) (hF₂_zero : F₂ 0 = 0) (j₁ j₂ : E) :
    ⟪F₁ ‖j₁‖ • radialUnit j₁ - F₂ ‖j₂‖ • radialUnit j₂, j₂ - j₁⟫_ℝ ≤
      (F₁ ‖j₁‖ - F₂ ‖j₂‖) * (‖j₂‖ - ‖j₁‖) := by
  have h1 : ⟪F₁ ‖j₁‖ • radialUnit j₁, j₁⟫_ℝ = F₁ ‖j₁‖ * ‖j₁‖ := by
    rw [real_inner_smul_left, inner_radialUnit_self]
  have h2 : ⟪F₂ ‖j₂‖ • radialUnit j₂, j₂⟫_ℝ = F₂ ‖j₂‖ * ‖j₂‖ := by
    rw [real_inner_smul_left, inner_radialUnit_self]
  have h12 : ⟪F₁ ‖j₁‖ • radialUnit j₁, j₂⟫_ℝ ≤ F₁ ‖j₁‖ * ‖j₂‖ := by
    rw [real_inner_smul_left]
    have ha : 0 ≤ F₁ ‖j₁‖ := by
      by_cases hj : j₁ = 0
      · subst hj
        simp [hF₁_zero]
      · exact hF₁_nonneg ‖j₁‖ (norm_nonneg j₁)
    have hcs : ⟪radialUnit j₁, j₂⟫_ℝ ≤ ‖j₂‖ := by
      calc
        ⟪radialUnit j₁, j₂⟫_ℝ ≤ ‖radialUnit j₁‖ * ‖j₂‖ := real_inner_le_norm _ _
        _ ≤ 1 * ‖j₂‖ := mul_le_mul_of_nonneg_right (norm_radialUnit_le_one j₁) (norm_nonneg j₂)
        _ = ‖j₂‖ := one_mul _
    exact mul_le_mul_of_nonneg_left hcs ha
  have h21 : ⟪F₂ ‖j₂‖ • radialUnit j₂, j₁⟫_ℝ ≤ F₂ ‖j₂‖ * ‖j₁‖ := by
    rw [real_inner_smul_left]
    have hb : 0 ≤ F₂ ‖j₂‖ := by
      by_cases hj : j₂ = 0
      · subst hj
        simp [hF₂_zero]
      · exact hF₂_nonneg ‖j₂‖ (norm_nonneg j₂)
    have hcs : ⟪radialUnit j₂, j₁⟫_ℝ ≤ ‖j₁‖ := by
      calc
        ⟪radialUnit j₂, j₁⟫_ℝ ≤ ‖radialUnit j₂‖ * ‖j₁‖ := real_inner_le_norm _ _
        _ ≤ 1 * ‖j₁‖ := mul_le_mul_of_nonneg_right (norm_radialUnit_le_one j₂) (norm_nonneg j₁)
        _ = ‖j₁‖ := one_mul _
    exact mul_le_mul_of_nonneg_left hcs hb
  rw [inner_sub_left, inner_sub_right, inner_sub_right, h1, h2]
  linarith

/-- If $F : \mathbb{R} \to \mathbb{R}$ satisfies $F(0) = 0$ and is $L$-Lipschitz on $[0, R]$
($0 \le L$, $0 \le R$), then $j \mapsto F(\|j\|)\, \mathrm{radialUnit}(j)$ is $(3L)$-Lipschitz on
the closed ball $\overline{B}(0, R)$. -/
theorem radial_lipschitzOn_closedBall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → ℝ} {L R : ℝ} (hL : 0 ≤ L) (hR : 0 ≤ R) (hF0 : F 0 = 0)
    (hFLip : ∀ s ∈ Set.Icc 0 R, ∀ t ∈ Set.Icc 0 R, |F s - F t| ≤ L * |s - t|) :
    LipschitzOnWith (⟨3 * L, mul_nonneg (by positivity) hL⟩ : ℝ≥0)
      (fun j : E ↦ F ‖j‖ • radialUnit j) (Metric.closedBall (0 : E) R) := by
  refine LipschitzOnWith.of_dist_le_mul fun j₁ hj₁ j₂ hj₂ ↦ ?_
  simp only [Metric.mem_closedBall, dist_zero_right] at hj₁ hj₂
  rw [dist_eq_norm, dist_eq_norm]
  have hj₁_mem : ‖j₁‖ ∈ Set.Icc 0 R := ⟨norm_nonneg j₁, hj₁⟩
  have hj₂_mem : ‖j₂‖ ∈ Set.Icc 0 R := ⟨norm_nonneg j₂, hj₂⟩
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 R := ⟨le_rfl, hR⟩
  have hsplit : F ‖j₁‖ • radialUnit j₁ - F ‖j₂‖ • radialUnit j₂ =
      (F ‖j₁‖ - F ‖j₂‖) • radialUnit j₁ + F ‖j₂‖ • (radialUnit j₁ - radialUnit j₂) := by
    rw [sub_smul, smul_sub]
    abel
  have hterm1 : ‖(F ‖j₁‖ - F ‖j₂‖) • radialUnit j₁‖ ≤ L * ‖j₁ - j₂‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    calc
      |F ‖j₁‖ - F ‖j₂‖| * ‖radialUnit j₁‖
        ≤ (L * |‖j₁‖ - ‖j₂‖|) * 1 := by
          gcongr
          · exact hFLip ‖j₁‖ hj₁_mem ‖j₂‖ hj₂_mem
          · exact norm_radialUnit_le_one j₁
      _ = L * |‖j₁‖ - ‖j₂‖| := mul_one _
      _ ≤ L * ‖j₁ - j₂‖ := mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le j₁ j₂) hL
  have hF_bound : |F ‖j₂‖| ≤ L * ‖j₂‖ := by
    have hsub := hFLip ‖j₂‖ hj₂_mem 0 h0_mem
    simpa [hF0, sub_zero, abs_of_nonneg (norm_nonneg j₂)] using hsub
  have hunit_diff : ‖‖j₂‖ • (radialUnit j₁ - radialUnit j₂)‖ ≤ 2 * ‖j₁ - j₂‖ := by
    have hvec : ‖j₂‖ • (radialUnit j₁ - radialUnit j₂) =
        (‖j₂‖ - ‖j₁‖) • radialUnit j₁ + (j₁ - j₂) := by
      rw [smul_sub, sub_smul, norm_smul_radialUnit j₂, norm_smul_radialUnit j₁]
      abel
    rw [hvec]
    calc
      ‖(‖j₂‖ - ‖j₁‖) • radialUnit j₁ + (j₁ - j₂)‖
        ≤ ‖(‖j₂‖ - ‖j₁‖) • radialUnit j₁‖ + ‖j₁ - j₂‖ := norm_add_le _ _
      _ = |‖j₂‖ - ‖j₁‖| * ‖radialUnit j₁‖ + ‖j₁ - j₂‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ‖j₂ - j₁‖ * 1 + ‖j₁ - j₂‖ := by
        gcongr
        · exact abs_norm_sub_norm_le j₂ j₁
        · exact norm_radialUnit_le_one j₁
      _ = 2 * ‖j₁ - j₂‖ := by rw [mul_one, norm_sub_rev, two_mul]
  have hterm2 : ‖F ‖j₂‖ • (radialUnit j₁ - radialUnit j₂)‖ ≤ 2 * L * ‖j₁ - j₂‖ := by
    calc
      ‖F ‖j₂‖ • (radialUnit j₁ - radialUnit j₂)‖
        = |F ‖j₂‖| * ‖radialUnit j₁ - radialUnit j₂‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ (L * ‖j₂‖) * ‖radialUnit j₁ - radialUnit j₂‖ :=
        mul_le_mul_of_nonneg_right hF_bound (norm_nonneg _)
      _ = L * ‖‖j₂‖ • (radialUnit j₁ - radialUnit j₂)‖ := by
        rw [norm_smul, Real.norm_of_nonneg (norm_nonneg j₂), mul_assoc]
      _ ≤ L * (2 * ‖j₁ - j₂‖) := mul_le_mul_of_nonneg_left hunit_diff hL
      _ = 2 * L * ‖j₁ - j₂‖ := by ring
  calc
    ‖F ‖j₁‖ • radialUnit j₁ - F ‖j₂‖ • radialUnit j₂‖
      ≤ ‖(F ‖j₁‖ - F ‖j₂‖) • radialUnit j₁‖ + ‖F ‖j₂‖ • (radialUnit j₁ - radialUnit j₂)‖ := by
        rw [hsplit]
        exact norm_add_le _ _
    _ ≤ L * ‖j₁ - j₂‖ + 2 * L * ‖j₁ - j₂‖ := add_le_add hterm1 hterm2
    _ = ((⟨3 * L, mul_nonneg (by positivity) hL⟩ : ℝ≥0) : ℝ) * ‖j₁ - j₂‖ := by
        change L * ‖j₁ - j₂‖ + 2 * L * ‖j₁ - j₂‖ = 3 * L * ‖j₁ - j₂‖
        ring

end RadialComparison

/-! ### Global Bijectivity under Strong Monotonicity and Ballwise Lipschitzness -/

section Bijection

/-- An $m$-strongly monotone operator on a real inner product space satisfies the coercive inverse
norm estimate $m \|u - v\| \le \|B(u) - B(v)\|$ for all $u, v \in E$. -/
theorem inv_norm_le_of_stronglyMonotone {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {B : E → E} {m : ℝ}
    (hstrong : ∀ u v : E, m * ‖u - v‖ ^ 2 ≤ ⟪B u - B v, u - v⟫_ℝ) (u v : E) :
    m * ‖u - v‖ ≤ ‖B u - B v‖ := by
  by_cases huv : u = v
  · subst huv
    simp
  · have hpos : 0 < ‖u - v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr huv)
    have hmul : m * ‖u - v‖ * ‖u - v‖ ≤ ‖B u - B v‖ * ‖u - v‖ := by
      calc
        m * ‖u - v‖ * ‖u - v‖ = m * ‖u - v‖ ^ 2 := by ring
        _ ≤ ⟪B u - B v, u - v⟫_ℝ := hstrong u v
        _ ≤ ‖B u - B v‖ * ‖u - v‖ := real_inner_le_norm _ _
    exact le_of_mul_le_mul_right hmul hpos

/-- Every $m$-strongly monotone ($0 < m$) operator $B : H \to H$ on a complete real inner product
space that is Lipschitz continuous on every closed ball $\overline{B}(0, R)$ solves $B(x) = y$
uniquely for every $y \in H$. -/
theorem existsUnique_eq_of_stronglyMonotone_of_lipschitzOn_closedBall
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {B : H → H} {m : ℝ} (hm : 0 < m)
    (hstrong : ∀ u v : H, m * ‖u - v‖ ^ 2 ≤ ⟪B u - B v, u - v⟫_ℝ)
    (hlocLip : ∀ R : ℝ, 0 ≤ R → ∃ K : ℝ≥0, LipschitzOnWith K B (Metric.closedBall (0 : H) R))
    (y : H) : ∃! x : H, B x = y := by
  set R : ℝ := m⁻¹ * ‖y - B 0‖ + 1
  have hR_ge : 1 ≤ R := le_add_of_nonneg_left (mul_nonneg (inv_nonneg.mpr hm.le) (norm_nonneg _))
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR_ge
  obtain ⟨K, hK⟩ := hlocLip R hR_pos.le
  set δ : ℝ := m / (2 * R)
  have hδ_pos : 0 < δ := by positivity
  have hδ_le : δ ≤ m / 2 := by
    have h2R : 2 ≤ 2 * R := by linarith
    exact div_le_div_of_nonneg_left hm.le zero_lt_two h2R
  have hmδ_pos : 0 < m - δ := by linarith
  set ε : ℝ := min (2 * δ / ((K : ℝ) ^ 2 + 1)) (1 / m)
  have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
  have hεK : ε * (K : ℝ) ^ 2 ≤ 2 * δ := by
    have hε1 : ε ≤ 2 * δ / ((K : ℝ) ^ 2 + 1) := min_le_left _ _
    have hK_le : (K : ℝ) ^ 2 ≤ (K : ℝ) ^ 2 + 1 := by linarith
    calc
      ε * (K : ℝ) ^ 2 ≤ (2 * δ / ((K : ℝ) ^ 2 + 1)) * (K : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right hε1 (sq_nonneg _)
      _ ≤ (2 * δ / ((K : ℝ) ^ 2 + 1)) * ((K : ℝ) ^ 2 + 1) :=
        mul_le_mul_of_nonneg_left hK_le (by positivity)
      _ = 2 * δ := div_mul_cancel₀ _ (by positivity)
  have hεm : ε * m ≤ 1 := by
    calc
      ε * m ≤ (1 / m) * m := mul_le_mul_of_nonneg_right (min_le_right _ _) hm.le
      _ = 1 := one_div_mul_cancel hm.ne'
  set c : ℝ := 1 - ε * (m - δ)
  have hc_nonneg : 0 ≤ c := by
    have h1 : ε * (m - δ) ≤ ε * m := mul_le_mul_of_nonneg_left (by linarith) hε_pos.le
    linarith
  have hc_lt_one : c < 1 := by
    have hpos : 0 < ε * (m - δ) := mul_pos hε_pos hmδ_pos
    linarith
  let c₀ : ℝ≥0 := ⟨c, hc_nonneg⟩
  have hc₀_lt : c₀ < 1 := hc_lt_one
  let T : H → H := fun x ↦ x - ε • (B x - y)
  have hT_dist : ∀ u ∈ Metric.closedBall (0 : H) R, ∀ v ∈ Metric.closedBall (0 : H) R,
      dist (T u) (T v) ≤ c * dist u v := by
    intro u hu v hv
    rw [dist_eq_norm, dist_eq_norm]
    have hdiff : T u - T v = (u - v) - ε • (B u - B v) := by
      dsimp only [T]
      rw [sub_sub_sub_comm, ← smul_sub, sub_sub_sub_cancel_right]
    have hLip_uv : ‖B u - B v‖ ≤ (K : ℝ) * ‖u - v‖ := by
      simpa only [dist_eq_norm] using (lipschitzOnWith_iff_dist_le_mul.mp hK) u hu v hv
    have hsq_bound : ‖T u - T v‖ ^ 2 ≤ (c * ‖u - v‖) ^ 2 := by
      have hexpand : ‖(u - v) - ε • (B u - B v)‖ ^ 2 =
          ‖u - v‖ ^ 2 - 2 * ε * ⟪B u - B v, u - v⟫_ℝ + ε ^ 2 * ‖B u - B v‖ ^ 2 := by
        rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm (u - v),
          norm_smul, Real.norm_of_nonneg hε_pos.le]
        ring
      have hBsq : ‖B u - B v‖ ^ 2 ≤ (K : ℝ) ^ 2 * ‖u - v‖ ^ 2 := by
        calc
          ‖B u - B v‖ ^ 2 ≤ ((K : ℝ) * ‖u - v‖) ^ 2 := by
            gcongr
          _ = (K : ℝ) ^ 2 * ‖u - v‖ ^ 2 := by ring
      have hquad : 1 - 2 * ε * m + ε ^ 2 * (K : ℝ) ^ 2 ≤ c ^ 2 := by
        have hεK2 : ε ^ 2 * (K : ℝ) ^ 2 ≤ 2 * ε * δ := by
          calc
            ε ^ 2 * (K : ℝ) ^ 2 = ε * (ε * (K : ℝ) ^ 2) := by ring
            _ ≤ ε * (2 * δ) := mul_le_mul_of_nonneg_left hεK hε_pos.le
            _ = 2 * ε * δ := by ring
        have hc_sq : c ^ 2 = 1 - 2 * ε * m + 2 * ε * δ + ε ^ 2 * (m - δ) ^ 2 := by
          dsimp only [c]
          ring
        linarith [mul_nonneg (sq_nonneg ε) (sq_nonneg (m - δ))]
      calc
        ‖T u - T v‖ ^ 2
          = ‖u - v‖ ^ 2 - 2 * ε * ⟪B u - B v, u - v⟫_ℝ + ε ^ 2 * ‖B u - B v‖ ^ 2 := by
            rw [hdiff, hexpand]
        _ ≤ ‖u - v‖ ^ 2 - 2 * ε * (m * ‖u - v‖ ^ 2) + ε ^ 2 * ((K : ℝ) ^ 2 * ‖u - v‖ ^ 2) := by
          gcongr
          exact hstrong u v
        _ = (1 - 2 * ε * m + ε ^ 2 * (K : ℝ) ^ 2) * ‖u - v‖ ^ 2 := by ring
        _ ≤ c ^ 2 * ‖u - v‖ ^ 2 := mul_le_mul_of_nonneg_right hquad (sq_nonneg _)
        _ = (c * ‖u - v‖) ^ 2 := by ring
    exact le_of_sq_le_sq hsq_bound (mul_nonneg hc_nonneg (norm_nonneg _))
  have hT_maps : MapsTo T (Metric.closedBall (0 : H) R) (Metric.closedBall (0 : H) R) := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have h0_mem : (0 : H) ∈ Metric.closedBall (0 : H) R := Metric.mem_closedBall_self hR_pos.le
    have hx_norm : ‖x‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using hx
    have hdiff0 : ‖T x - T 0‖ ≤ c * R := by
      have h := hT_dist x hx 0 h0_mem
      rw [dist_eq_norm, dist_zero_right] at h
      exact h.trans (mul_le_mul_of_nonneg_left hx_norm hc_nonneg)
    have hT0 : T 0 = ε • (y - B 0) := by
      dsimp only [T]
      rw [zero_sub, ← smul_neg, neg_sub]
    have hT0_norm : ‖T 0‖ = ε * ‖y - B 0‖ := by
      rw [hT0, norm_smul, Real.norm_of_nonneg hε_pos.le]
    have hmargin : (m - δ) * R - ‖y - B 0‖ = m / 2 := by
      have hmR : m * R = ‖y - B 0‖ + m := by
        dsimp only [R]
        rw [mul_add, mul_inv_cancel_left₀ hm.ne', mul_one]
      have hδR : δ * R = m / 2 := by
        dsimp only [δ]
        field_simp [hR_pos.ne']
      linarith
    calc
      ‖T x‖ = ‖(T x - T 0) + T 0‖ := by congr 1; abel
      _ ≤ ‖T x - T 0‖ + ‖T 0‖ := norm_add_le _ _
      _ ≤ c * R + ε * ‖y - B 0‖ := by linarith [hdiff0, hT0_norm]
      _ = R - ε * ((m - δ) * R - ‖y - B 0‖) := by dsimp only [c]; ring
      _ = R - ε * (m / 2) := by rw [hmargin]
      _ ≤ R := sub_le_self R (by positivity)
  let S := Metric.closedBall (0 : H) R
  have hS_complete : CompleteSpace S := Metric.isClosed_closedBall.completeSpace_coe
  have hS_nonempty : Nonempty S := ⟨⟨0, Metric.mem_closedBall_self hR_pos.le⟩⟩
  let T_S : S → S := hT_maps.restrict T S S
  have hT_contract : ContractingWith c₀ T_S := by
    refine ⟨hc₀_lt, lipschitzWith_iff_dist_le_mul.mpr fun u v ↦ ?_⟩
    exact hT_dist u.1 u.2 v.1 v.2
  let x₀ : S := hT_contract.fixedPoint T_S
  have hx₀_fix : T_S x₀ = x₀ := hT_contract.fixedPoint_isFixedPt
  have hx₀_eq : B x₀.1 = y := by
    have h1 : T x₀.1 = x₀.1 := congrArg Subtype.val hx₀_fix
    have h2 : ε • (B x₀.1 - y) = 0 := by
      have hsub : x₀.1 - T x₀.1 = ε • (B x₀.1 - y) := by
        simp only [T]
        abel
      rw [h1, sub_self] at hsub
      exact hsub.symm
    have h3 : B x₀.1 - y = 0 := (smul_eq_zero.mp h2).resolve_left hε_pos.ne'
    exact sub_eq_zero.mp h3
  refine ⟨x₀.1, hx₀_eq, fun x hx ↦ ?_⟩
  have hnorm : m * ‖x - x₀.1‖ ≤ ‖B x - B x₀.1‖ :=
    inv_norm_le_of_stronglyMonotone hstrong x x₀.1
  rw [hx, hx₀_eq, sub_self, norm_zero] at hnorm
  have hzero : ‖x - x₀.1‖ ≤ 0 := nonpos_of_mul_nonpos_right hnorm hm
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hzero)

/-- Every $m$-strongly monotone ($0 < m$) operator $B : H \to H$ on a complete real inner product
space that is Lipschitz continuous on every closed ball $\overline{B}(0, R)$ is bijective. -/
theorem bijective_of_stronglyMonotone_of_lipschitzOn_closedBall
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {B : H → H} {m : ℝ} (hm : 0 < m)
    (hstrong : ∀ u v : H, m * ‖u - v‖ ^ 2 ≤ ⟪B u - B v, u - v⟫_ℝ)
    (hlocLip : ∀ R : ℝ, 0 ≤ R → ∃ K : ℝ≥0, LipschitzOnWith K B (Metric.closedBall (0 : H) R)) :
    Function.Bijective B := by
  refine ⟨fun u v huv ↦ ?_, fun y ↦ ?_⟩
  · have hnorm : m * ‖u - v‖ ≤ ‖B u - B v‖ :=
      inv_norm_le_of_stronglyMonotone hstrong u v
    rw [huv, sub_self, norm_zero] at hnorm
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right hnorm hm))
  · obtain ⟨x, hx, _⟩ :=
      existsUnique_eq_of_stronglyMonotone_of_lipschitzOn_closedBall hm hstrong hlocLip y
    exact ⟨x, hx⟩

end Bijection

/-! ### Concrete Planar Cubic Radial Witness -/

section Witness

/-- The planar cubic radial operator $B(x) = x + \|x\|^2 x$ on $\mathbb{R}^2$, which is
$1$-strongly monotone and Lipschitz on every closed ball (hence bijective), yet fails global
Lipschitz continuity. -/
noncomputable def cubicRadialOp (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  x + ‖x‖ ^ 2 • x

/-- Definitional unfolding of `MonotoneOperator.cubicRadialOp`. -/
theorem cubicRadialOp_def (x : EuclideanSpace ℝ (Fin 2)) :
    cubicRadialOp x = x + ‖x‖ ^ 2 • x :=
  rfl

/-- Evaluating `MonotoneOperator.cubicRadialOp` at $0$ yields $0$. -/
@[simp, grind =]
theorem cubicRadialOp_zero : cubicRadialOp 0 = 0 := by
  simp [cubicRadialOp]

/-- `MonotoneOperator.cubicRadialOp` is $1$-strongly monotone on `EuclideanSpace ℝ (Fin 2)`. -/
theorem stronglyMonotone_cubicRadialOp (u v : EuclideanSpace ℝ (Fin 2)) :
    1 * ‖u - v‖ ^ 2 ≤ ⟪cubicRadialOp u - cubicRadialOp v, u - v⟫_ℝ := by
  have hsplit : cubicRadialOp u - cubicRadialOp v = (u - v) + (‖u‖ ^ 2 • u - ‖v‖ ^ 2 • v) := by
    simp only [cubicRadialOp]
    abel
  rw [hsplit, inner_add_left, real_inner_self_eq_norm_sq, one_mul]
  have hrad : ∀ x : EuclideanSpace ℝ (Fin 2), ‖x‖ ^ 2 • x = (‖x‖ ^ 3) • radialUnit x := fun x ↦ by
    rw [show (‖x‖ ^ 3 : ℝ) = ‖x‖ ^ 2 * ‖x‖ by ring, mul_smul, norm_smul_radialUnit]
  have hcomp := radial_sub_inner_le (E := EuclideanSpace ℝ (Fin 2))
    (F₁ := fun t ↦ t ^ 3) (F₂ := fun t ↦ t ^ 3)
    (fun t ht ↦ pow_nonneg ht 3) (fun t ht ↦ pow_nonneg ht 3) (by norm_num) (by norm_num) u v
  rw [← hrad u, ← hrad v] at hcomp
  have hrhs : (‖u‖ ^ 3 - ‖v‖ ^ 3) * (‖v‖ - ‖u‖) ≤ 0 := by
    have hfac : (‖u‖ ^ 3 - ‖v‖ ^ 3) * (‖v‖ - ‖u‖) =
        -((‖u‖ - ‖v‖) ^ 2 * (‖u‖ ^ 2 + ‖u‖ * ‖v‖ + ‖v‖ ^ 2)) := by ring
    rw [hfac]
    exact neg_nonpos.mpr (mul_nonneg (sq_nonneg _) (by positivity))
  have hneg : ⟪‖u‖ ^ 2 • u - ‖v‖ ^ 2 • v, v - u⟫_ℝ ≤ 0 := hcomp.trans hrhs
  have hpos : 0 ≤ ⟪‖u‖ ^ 2 • u - ‖v‖ ^ 2 • v, u - v⟫_ℝ := by
    have hrev : ⟪‖u‖ ^ 2 • u - ‖v‖ ^ 2 • v, u - v⟫_ℝ =
        -⟪‖u‖ ^ 2 • u - ‖v‖ ^ 2 • v, v - u⟫_ℝ := by
      rw [← inner_neg_right, neg_sub]
    linarith
  linarith

/-- `MonotoneOperator.cubicRadialOp` is Lipschitz on every closed ball $\overline{B}(0, R)$
($0 \le R$). -/
theorem lipschitzOn_closedBall_cubicRadialOp {R : ℝ} (hR : 0 ≤ R) :
    ∃ K : ℝ≥0, LipschitzOnWith K cubicRadialOp (Metric.closedBall 0 R) := by
  refine ⟨⟨3 * (1 + 3 * R ^ 2), by positivity⟩, ?_⟩
  have hrep : cubicRadialOp = fun x ↦ (‖x‖ + ‖x‖ ^ 3) • radialUnit x := by
    ext x
    rw [cubicRadialOp_def, add_smul, norm_smul_radialUnit,
      show (‖x‖ ^ 3 : ℝ) = ‖x‖ ^ 2 * ‖x‖ by ring, mul_smul, norm_smul_radialUnit]
  rw [hrep]
  refine radial_lipschitzOn_closedBall (E := EuclideanSpace ℝ (Fin 2))
    (F := fun t ↦ t + t ^ 3) (L := 1 + 3 * R ^ 2) (R := R)
    (by positivity) hR (by norm_num) fun s hs t ht ↦ ?_
  have hs0 : 0 ≤ s := hs.1
  have hsR : s ≤ R := hs.2
  have ht0 : 0 ≤ t := ht.1
  have htR : t ≤ R := ht.2
  have hfac : s + s ^ 3 - (t + t ^ 3) = (s - t) * (1 + s ^ 2 + s * t + t ^ 2) := by ring
  rw [hfac, abs_mul]
  have hpoly : |1 + s ^ 2 + s * t + t ^ 2| ≤ 1 + 3 * R ^ 2 := by
    have hnonneg : 0 ≤ 1 + s ^ 2 + s * t + t ^ 2 := by positivity
    rw [abs_of_nonneg hnonneg]
    have h1 : s ^ 2 ≤ R ^ 2 := sq_le_sq' (by linarith) hsR
    have h2 : t ^ 2 ≤ R ^ 2 := sq_le_sq' (by linarith) htR
    have h3 : s * t ≤ R ^ 2 := by
      calc
        s * t ≤ R * R := mul_le_mul hsR htR ht0 hR
        _ = R ^ 2 := (sq R).symm
    linarith
  calc
    |s - t| * |1 + s ^ 2 + s * t + t ^ 2|
      ≤ |s - t| * (1 + 3 * R ^ 2) := mul_le_mul_of_nonneg_left hpoly (abs_nonneg _)
    _ = (1 + 3 * R ^ 2) * |s - t| := mul_comm _ _

/-- `MonotoneOperator.cubicRadialOp` is globally bijective on `EuclideanSpace ℝ (Fin 2)`. -/
theorem bijective_cubicRadialOp : Function.Bijective cubicRadialOp :=
  bijective_of_stronglyMonotone_of_lipschitzOn_closedBall
    (H := EuclideanSpace ℝ (Fin 2)) (B := cubicRadialOp) (m := 1)
    one_pos stronglyMonotone_cubicRadialOp fun _ hR ↦ lipschitzOn_closedBall_cubicRadialOp hR

/-- `MonotoneOperator.cubicRadialOp` is not globally $L$-Lipschitz for any
$L : \mathbb{R}_{\ge 0}$. -/
theorem not_lipschitzWith_cubicRadialOp (L : ℝ≥0) : ¬ LipschitzWith L cubicRadialOp := by
  intro hLip
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  set r : ℝ := (L : ℝ) + 1
  have hr_pos : 0 < r := by positivity
  have hdist := (lipschitzWith_iff_dist_le_mul.mp hLip) (r • e₀) 0
  rw [cubicRadialOp_zero, dist_zero_right, dist_zero_right] at hdist
  have hnorm_re : ‖r • e₀‖ = r := by
    rw [norm_smul, Real.norm_of_nonneg hr_pos.le, he₀, mul_one]
  have hnorm_cub : ‖cubicRadialOp (r • e₀)‖ = r + r ^ 3 := by
    have hval : cubicRadialOp (r • e₀) = (r + r ^ 3) • e₀ := by
      rw [cubicRadialOp_def, hnorm_re]
      module
    rw [hval, norm_smul, Real.norm_of_nonneg (by positivity), he₀, mul_one]
  rw [hnorm_cub, hnorm_re] at hdist
  have hL_eq : (L : ℝ) = r - 1 := by
    dsimp only [r]
    ring
  rw [hL_eq] at hdist
  nlinarith [sq_nonneg r]

end Witness

end MonotoneOperator
