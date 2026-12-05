module

public import PaperLib.Geometry.Integral.BuffonNeedle

import PaperLib.Geometry.Integral.IntervalUnion

/-!
# Metric Thickenings, Disk-Union Dilation, Vanishing Criteria, and Hausdorff Line Projections

Metric-neighborhood, kinematic-conditioning, vanishing, and geometric Hausdorff-projection theory
for planar Favard length (`favardLengthENNReal`, `favardLength`): finite closed-disk union $R / r$
dilation and $1 + \varepsilon / r$ thickening bounds, Bochner integral formulas for thickenings,
unconditional Crofton identities and closed-disk Buffon bounds, monotone radial continuity as
$\varepsilon \to 0^+$, null-projection and neighborhood-decay characterizations of vanishing Favard
length, and $1$-dimensional Hausdorff measure formulas along `lineProj`.

## Main declarations

- `volume_image_lineProjCoord_iUnion_closedBall_le_mul`,
  `favardLengthENNReal_iUnion_closedBall_le_mul`, `favardLength_iUnion_closedBall_le_mul`,
  `favardLengthENNReal_cthickening_iUnion_closedBall_le`,
  `favardLength_cthickening_iUnion_closedBall_le`: finite closed-disk union dilation bounds.
- `favardLength_cthickening_eq_integral_of_isBounded`,
  `favardLength_thickening_eq_integral_of_isBounded`,
  `favardLength_cthickening_eq_integral_of_isCompact`,
  `favardLength_thickening_eq_integral_of_isCompact`: Bochner integral formulas for thickenings.
- `kinematicMeasure_planarLineHitSet_cthickening`, `kinematicMeasure_planarLineHitSet_thickening`,
  `diskHitCondMeasure_planarLineHitSet_le`, `diskHitCondMeasure_real_planarLineHitSet_le`,
  `diskHitCondMeasure_real_unitDisk_planarLineHitSet_cthickening_le`,
  `diskHitCondMeasure_real_unitDisk_planarLineHitSet_thickening_le`: unconditional Crofton
  identities and closed-disk conditional hitting bounds.
- `tendsto_favardLengthENNReal_cthickening_of_isCompact`,
  `tendsto_favardLength_cthickening_of_isCompact`,
  `tendsto_favardLengthENNReal_thickening_of_isCompact`,
  `tendsto_favardLength_thickening_of_isCompact`, `favardLengthENNReal_eq_zero_iff`,
  `favardLength_eq_zero_iff`, `tendsto_favardLength_cthickening_zero_iff`,
  `tendsto_favardLength_thickening_zero_iff`: radial limits and vanishing characterizations.
- `favardLengthENNReal_eq_lintegral_hausdorffMeasure_lineProj`,
  `favardLengthENNReal_eq_lintegral_hausdorffMeasure_lineProj_two_pi`,
  `integrableOn_hausdorffMeasure_real_image_lineProj_of_isCompact`,
  `favardLength_eq_integral_hausdorffMeasure_lineProj_of_isCompact`,
  `favardLengthENNReal_eq_zero_iff_ae_hausdorffMeasure_lineProj_eq_zero`,
  `favardLength_eq_zero_iff_ae_hausdorffMeasure_lineProj_eq_zero`: Hausdorff line projections.
-/

@[expose] public section

section ClosedDiskUnionDilation

open MeasureTheory Metric Set

/-- Directional projection length of $\bigcup_i \overline{B}(c_i, R)$ scales by at most $R / r$
relative to $\bigcup_i \overline{B}(c_i, r)$ when $0 < r \le R$. -/
theorem volume_image_lineProjCoord_iUnion_closedBall_le_mul {ι : Type*} [Finite ι]
    (c : ι → ℂ) (θ : ℝ) {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    volume (lineProjCoord θ '' (⋃ i : ι, closedBall (c i) R)) ≤
      ENNReal.ofReal (R / r) * volume (lineProjCoord θ '' (⋃ i : ι, closedBall (c i) r)) := by
  simp_rw [image_iUnion, image_lineProjCoord_closedBall]
  exact volume_iUnion_Icc_le_mul_of_le (fun i ↦ lineProjCoord θ (c i)) hr hrR

/-- **Favard radial dilation bound for finite closed-disk unions** (extended-real form). -/
theorem favardLengthENNReal_iUnion_closedBall_le_mul {ι : Type*} [Finite ι] (c : ι → ℂ)
    {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    favardLengthENNReal (⋃ i : ι, closedBall (c i) R) ≤
      ENNReal.ofReal (R / r) * favardLengthENNReal (⋃ i : ι, closedBall (c i) r) := by
  rw [favardLengthENNReal_def, favardLengthENNReal_def, ← mul_assoc,
    mul_comm (ENNReal.ofReal (R / r)) (ENNReal.ofReal Real.pi⁻¹), mul_assoc,
    ← lintegral_const_mul' (ENNReal.ofReal (R / r)) _ ENNReal.ofReal_ne_top]
  gcongr with θ
  exact volume_image_lineProjCoord_iUnion_closedBall_le_mul c θ hr hrR

/-- **Favard radial dilation bound for finite closed-disk unions** (real-valued form). -/
theorem favardLength_iUnion_closedBall_le_mul {ι : Type*} [Finite ι] (c : ι → ℂ) {r R : ℝ}
    (hr : 0 < r) (hrR : r ≤ R) :
    favardLength (⋃ i : ι, closedBall (c i) R) ≤
      (R / r) * favardLength (⋃ i : ι, closedBall (c i) r) := by
  have hfin : favardLengthENNReal (⋃ i : ι, closedBall (c i) r) ≠ ⊤ :=
    favardLengthENNReal_ne_top_of_isCompact
      (isCompact_iUnion fun i ↦ isCompact_closedBall (c i) r)
  have hrhs := ENNReal.mul_ne_top (a := ENNReal.ofReal (R / r)) ENNReal.ofReal_ne_top hfin
  have htr := ENNReal.toReal_mono hrhs (favardLengthENNReal_iUnion_closedBall_le_mul c hr hrR)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (div_nonneg (hr.le.trans hrR) hr.le),
    ← favardLength_def, ← favardLength_def] at htr

/-- Closed $\varepsilon$-thickening ($\varepsilon \ge 0$) of a finite union of radius-$r$ closed
disks ($r > 0$) increases `favardLengthENNReal` by at most $1 + \varepsilon / r$. -/
theorem favardLengthENNReal_cthickening_iUnion_closedBall_le {ι : Type*} [Finite ι]
    (c : ι → ℂ) {r ε : ℝ} (hr : 0 < r) (hε : 0 ≤ ε) :
    favardLengthENNReal (cthickening ε (⋃ i : ι, closedBall (c i) r)) ≤
      ENNReal.ofReal (1 + ε / r) * favardLengthENNReal (⋃ i : ι, closedBall (c i) r) := by
  rw [cthickening_iUnion_closedBall c hr.le hε,
    show 1 + ε / r = (r + ε) / r by rw [add_div, div_self hr.ne']]
  exact favardLengthENNReal_iUnion_closedBall_le_mul c hr (by linarith)

/-- Closed $\varepsilon$-thickening ($\varepsilon \ge 0$) of a finite union of radius-$r$ closed
disks ($r > 0$) increases `favardLength` by at most $1 + \varepsilon / r$. -/
theorem favardLength_cthickening_iUnion_closedBall_le {ι : Type*} [Finite ι] (c : ι → ℂ)
    {r ε : ℝ} (hr : 0 < r) (hε : 0 ≤ ε) :
    favardLength (cthickening ε (⋃ i : ι, closedBall (c i) r)) ≤
      (1 + ε / r) * favardLength (⋃ i : ι, closedBall (c i) r) := by
  rw [cthickening_iUnion_closedBall c hr.le hε,
    show 1 + ε / r = (r + ε) / r by rw [add_div, div_self hr.ne']]
  exact favardLength_iUnion_closedBall_le_mul c hr (by linarith)

end ClosedDiskUnionDilation

section ThickeningIntegralFormulas

open MeasureTheory Metric Set

/-- Integrability of the real projection profile of `Metric.cthickening ε E` for bounded $E$. -/
theorem integrableOn_volume_real_image_lineProjCoord_cthickening_of_isBounded {E : Set ℂ}
    (hE : Bornology.IsBounded E) (ε : ℝ) :
    IntegrableOn (fun θ : ℝ ↦ volume.real (lineProjCoord θ '' cthickening ε E))
      (Icc 0 Real.pi) volume :=
  integrableOn_volume_real_image_lineProjCoord_of_isCompact
    (isCompact_cthickening_of_isBounded hE ε)

/-- Integrability of the real projection profile of `Metric.thickening ε E` for bounded $E$. -/
theorem integrableOn_volume_real_image_lineProjCoord_thickening_of_isBounded {E : Set ℂ}
    (hE : Bornology.IsBounded E) (ε : ℝ) :
    IntegrableOn (fun θ : ℝ ↦ volume.real (lineProjCoord θ '' thickening ε E))
      (Icc 0 Real.pi) volume :=
  integrableOn_volume_real_image_lineProjCoord_of_isBounded_isSigmaCompact
    hE.thickening (isSigmaCompact_thickening E ε)

/-- **Bochner integral formula for Favard length of closed thickenings** on bounded sets. -/
theorem favardLength_cthickening_eq_integral_of_isBounded {E : Set ℂ}
    (hE : Bornology.IsBounded E) (ε : ℝ) :
    favardLength (cthickening ε E) =
      Real.pi⁻¹ * ∫ θ in Icc 0 Real.pi, volume.real (lineProjCoord θ '' cthickening ε E) :=
  favardLength_eq_integral_of_isCompact (isCompact_cthickening_of_isBounded hE ε)

/-- **Bochner integral formula for Favard length of open thickenings** on bounded sets. -/
theorem favardLength_thickening_eq_integral_of_isBounded {E : Set ℂ}
    (hE : Bornology.IsBounded E) (ε : ℝ) :
    favardLength (thickening ε E) =
      Real.pi⁻¹ * ∫ θ in Icc 0 Real.pi, volume.real (lineProjCoord θ '' thickening ε E) :=
  favardLength_eq_integral_of_isBounded_isSigmaCompact hE.thickening
    (isSigmaCompact_thickening E ε)

/-- Bochner integral formula for `favardLength (Metric.cthickening ε K)` for compact $K$. -/
theorem favardLength_cthickening_eq_integral_of_isCompact {K : Set ℂ} (hK : IsCompact K)
    (ε : ℝ) :
    favardLength (cthickening ε K) =
      Real.pi⁻¹ * ∫ θ in Icc 0 Real.pi, volume.real (lineProjCoord θ '' cthickening ε K) :=
  favardLength_cthickening_eq_integral_of_isBounded hK.isBounded ε

/-- Bochner integral formula for `favardLength (Metric.thickening ε K)` for compact $K$. -/
theorem favardLength_thickening_eq_integral_of_isCompact {K : Set ℂ} (hK : IsCompact K)
    (ε : ℝ) :
    favardLength (thickening ε K) =
      Real.pi⁻¹ * ∫ θ in Icc 0 Real.pi, volume.real (lineProjCoord θ '' thickening ε K) :=
  favardLength_thickening_eq_integral_of_isBounded hK.isBounded ε

end ThickeningIntegralFormulas

section KinematicAndCondMeasureThickening

open MeasureTheory Metric Set

/-- `favardLengthENNReal (Metric.cthickening ε E) < ⊤` when $E \subseteq \mathbb{C}$ is
bounded. -/
theorem favardLengthENNReal_cthickening_lt_top_of_isBounded {E : Set ℂ}
    (hE : Bornology.IsBounded E) (ε : ℝ) : favardLengthENNReal (cthickening ε E) < ⊤ :=
  favardLengthENNReal_lt_top_of_isCompact (isCompact_cthickening_of_isBounded hE ε)

/-- `favardLengthENNReal (Metric.thickening ε E) < ⊤` when $E \subseteq \mathbb{C}$ is
bounded. -/
theorem favardLengthENNReal_thickening_lt_top_of_isBounded {E : Set ℂ}
    (hE : Bornology.IsBounded E) (ε : ℝ) : favardLengthENNReal (thickening ε E) < ⊤ :=
  favardLengthENNReal_lt_top_of_isBounded hE.thickening

/-- **Crofton kinematic identity for closed thickenings** (extended-real) on arbitrary $E$. -/
theorem kinematicMeasure_planarLineHitSet_cthickening (E : Set ℂ) (ε : ℝ) :
    OrientedLine.kinematicMeasure (EuclideanSpace ℝ (Fin 2))
        (planarLineHitSet (cthickening ε E)) =
      ENNReal.ofReal (2 * Real.pi) * favardLengthENNReal (cthickening ε E) :=
  kinematicMeasure_planarLineHitSet (isSigmaCompact_cthickening E ε)

/-- **Crofton kinematic identity for open thickenings** (extended-real) on arbitrary $E$. -/
theorem kinematicMeasure_planarLineHitSet_thickening (E : Set ℂ) (ε : ℝ) :
    OrientedLine.kinematicMeasure (EuclideanSpace ℝ (Fin 2))
        (planarLineHitSet (thickening ε E)) =
      ENNReal.ofReal (2 * Real.pi) * favardLengthENNReal (thickening ε E) :=
  kinematicMeasure_planarLineHitSet (isSigmaCompact_thickening E ε)

/-- **Crofton kinematic identity for closed thickenings** (real-valued) on arbitrary $E$. -/
theorem kinematicMeasure_real_planarLineHitSet_cthickening (E : Set ℂ) (ε : ℝ) :
    (OrientedLine.kinematicMeasure (EuclideanSpace ℝ (Fin 2))).real
      (planarLineHitSet (cthickening ε E)) = 2 * Real.pi * favardLength (cthickening ε E) :=
  kinematicMeasure_real_planarLineHitSet (isSigmaCompact_cthickening E ε)

/-- **Crofton kinematic identity for open thickenings** (real-valued) on arbitrary $E$. -/
theorem kinematicMeasure_real_planarLineHitSet_thickening (E : Set ℂ) (ε : ℝ) :
    (OrientedLine.kinematicMeasure (EuclideanSpace ℝ (Fin 2))).real
      (planarLineHitSet (thickening ε E)) = 2 * Real.pi * favardLength (thickening ε E) :=
  kinematicMeasure_real_planarLineHitSet (isSigmaCompact_thickening E ε)

/-- Kinematic measure of `planarLineHitSet (Metric.cthickening ε E)` is finite for bounded $E$. -/
theorem kinematicMeasure_planarLineHitSet_cthickening_lt_top_of_isBounded {E : Set ℂ}
    (hE : Bornology.IsBounded E) (ε : ℝ) :
    OrientedLine.kinematicMeasure (EuclideanSpace ℝ (Fin 2))
      (planarLineHitSet (cthickening ε E)) < ⊤ := by
  rw [kinematicMeasure_planarLineHitSet_cthickening]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (favardLengthENNReal_cthickening_lt_top_of_isBounded hE ε)

/-- Kinematic measure of `planarLineHitSet (Metric.thickening ε E)` is finite for bounded $E$. -/
theorem kinematicMeasure_planarLineHitSet_thickening_lt_top_of_isBounded {E : Set ℂ}
    (hE : Bornology.IsBounded E) (ε : ℝ) :
    OrientedLine.kinematicMeasure (EuclideanSpace ℝ (Fin 2))
      (planarLineHitSet (thickening ε E)) < ⊤ := by
  rw [kinematicMeasure_planarLineHitSet_thickening]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (favardLengthENNReal_thickening_lt_top_of_isBounded hE ε)

/-- **Unconditional closed-disk Buffon hitting bound** (extended-real form): for $c \in \mathbb{C}$,
$r > 0$, and *any* $\sigma$-compact $S \subseteq \mathbb{C}$,
$\mathbb{P}_{c, r}(\mathcal{H}(S)) \le \mathrm{Fav}_\infty(S) / (2 r)$. -/
theorem diskHitCondMeasure_planarLineHitSet_le (c : ℂ) {r : ℝ} (hr : 0 < r) {S : Set ℂ}
    (hS : IsSigmaCompact S) :
    diskHitCondMeasure c r (planarLineHitSet S) ≤
      favardLengthENNReal S / ENNReal.ofReal (2 * r) := by
  rw [diskHitCondMeasure_apply]
  refine (ENNReal.div_le_div_right (measure_mono inter_subset_right) _).trans_eq ?_
  rw [kinematicMeasure_planarLineHitSet hS,
    show ENNReal.ofReal (4 * Real.pi * r) =
        ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal (2 * r) by
      rw [← ENNReal.ofReal_mul' (by positivity : 0 ≤ 2 * r)]; congr 1; ring,
    ENNReal.mul_div_mul_left _ _ (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne'
      ENNReal.ofReal_ne_top]

/-- **Unconditional closed-disk Buffon hitting bound** (real-valued form): for $r > 0$ and any
$\sigma$-compact $S \subseteq \mathbb{C}$ with $\mathrm{Fav}_\infty(S) \neq \infty$,
$\mathbb{P}_{c, r}^{\mathbb{R}}(\mathcal{H}(S)) \le \mathrm{Fav}(S) / (2 r)$. -/
theorem diskHitCondMeasure_real_planarLineHitSet_le (c : ℂ) {r : ℝ} (hr : 0 < r) {S : Set ℂ}
    (hS : IsSigmaCompact S) (hfin : favardLengthENNReal S ≠ ⊤) :
    (diskHitCondMeasure c r).real (planarLineHitSet S) ≤ favardLength S / (2 * r) := by
  have hrhs_fin : favardLengthENNReal S / ENNReal.ofReal (2 * r) ≠ ⊤ :=
    ENNReal.div_ne_top hfin (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have htr := ENNReal.toReal_mono hrhs_fin (diskHitCondMeasure_planarLineHitSet_le c hr hS)
  rwa [ENNReal.toReal_div, ENNReal.toReal_ofReal (by positivity), ← measureReal_def,
    ← favardLength_def] at htr

/-- Unconditional unit-disk hitting bound for `Metric.cthickening ε E` on bounded $E$. -/
theorem diskHitCondMeasure_real_unitDisk_planarLineHitSet_cthickening_le {E : Set ℂ}
    (hE : Bornology.IsBounded E) (ε : ℝ) :
    (diskHitCondMeasure 0 1).real (planarLineHitSet (cthickening ε E)) ≤
      favardLength (cthickening ε E) / 2 := by
  simpa only [mul_one] using diskHitCondMeasure_real_planarLineHitSet_le 0 zero_lt_one
    (isSigmaCompact_cthickening E ε) (favardLengthENNReal_cthickening_lt_top_of_isBounded hE ε).ne

/-- Unconditional unit-disk hitting bound for `Metric.thickening ε E` on bounded $E$. -/
theorem diskHitCondMeasure_real_unitDisk_planarLineHitSet_thickening_le {E : Set ℂ}
    (hE : Bornology.IsBounded E) (ε : ℝ) :
    (diskHitCondMeasure 0 1).real (planarLineHitSet (thickening ε E)) ≤
      favardLength (thickening ε E) / 2 := by
  simpa only [mul_one] using diskHitCondMeasure_real_planarLineHitSet_le 0 zero_lt_one
    (isSigmaCompact_thickening E ε) (favardLengthENNReal_thickening_lt_top_of_isBounded hE ε).ne

end KinematicAndCondMeasureThickening

section TendstoFavardThickening

open MeasureTheory Filter Metric Set
open scoped Topology

/-- **Radial monotone continuity of extended Favard length along closed thickenings** on
$[0, \infty)$ for compact $K \subseteq \mathbb{C}$. -/
theorem tendsto_favardLengthENNReal_cthickening_of_isCompact {K : Set ℂ} (hK : IsCompact K) :
    Tendsto (fun ε : ℝ ↦ favardLengthENNReal (cthickening ε K))
      (𝓝[≥] (0 : ℝ)) (𝓝 (favardLengthENNReal K)) := by
  let a : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have ha_pos : ∀ n : ℕ, 0 < a n := fun _ ↦ by positivity
  have ha_anti : Antitone a := fun _ _ hmn ↦
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
  have hiInter : (⋂ n : ℕ, cthickening (a n) K) = K := by
    have hcl := closure_eq_iInter_cthickening' K (range a) fun ε hε ↦ by
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      exact ⟨a n, ⟨n, rfl⟩, ha_pos n, hn.le⟩
    rwa [hK.isClosed.closure_eq, biInter_range, eq_comm] at hcl
  have hseq := hiInter ▸ tendsto_favardLengthENNReal_iInter_of_antitone_isCompact
    (fun _ _ hmn ↦ cthickening_mono (ha_anti hmn) K)
    fun n ↦ isCompact_cthickening_of_isBounded hK.isBounded (a n)
  refine tendsto_order.mpr ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · exact Eventually.of_forall fun _ ↦
      hb.trans_le (favardLengthENNReal_mono (self_subset_cthickening _))
  · obtain ⟨N, hN⟩ := ((tendsto_order.mp hseq).2 b hb).exists
    refine mem_of_superset (Ico_mem_nhdsGE (ha_pos N)) fun ε hε ↦ ?_
    exact (favardLengthENNReal_mono (cthickening_mono hε.2.le K)).trans_lt hN

/-- **Radial monotone continuity of real Favard length along closed thickenings** on $[0, \infty)$
for compact $K \subseteq \mathbb{C}$. -/
theorem tendsto_favardLength_cthickening_of_isCompact {K : Set ℂ} (hK : IsCompact K) :
    Tendsto (fun ε : ℝ ↦ favardLength (cthickening ε K))
      (𝓝[≥] (0 : ℝ)) (𝓝 (favardLength K)) :=
  (ENNReal.tendsto_toReal (favardLengthENNReal_ne_top_of_isCompact hK)).comp
    (tendsto_favardLengthENNReal_cthickening_of_isCompact hK)

/-- Convergence of `favardLengthENNReal (Metric.cthickening ε K)` along `𝓝[>] 0` for compact
$K$. -/
theorem tendsto_favardLengthENNReal_cthickening_nhdsGT_of_isCompact {K : Set ℂ}
    (hK : IsCompact K) :
    Tendsto (fun ε : ℝ ↦ favardLengthENNReal (cthickening ε K))
      (𝓝[>] (0 : ℝ)) (𝓝 (favardLengthENNReal K)) :=
  (tendsto_favardLengthENNReal_cthickening_of_isCompact hK).mono_left
    (nhdsWithin_mono 0 Ioi_subset_Ici_self)

/-- Convergence of `favardLength (Metric.cthickening ε K)` along `𝓝[>] 0` for compact $K$. -/
theorem tendsto_favardLength_cthickening_nhdsGT_of_isCompact {K : Set ℂ} (hK : IsCompact K) :
    Tendsto (fun ε : ℝ ↦ favardLength (cthickening ε K))
      (𝓝[>] (0 : ℝ)) (𝓝 (favardLength K)) :=
  (tendsto_favardLength_cthickening_of_isCompact hK).mono_left
    (nhdsWithin_mono 0 Ioi_subset_Ici_self)

/-- **Radial continuity of extended Favard length along open thickenings** on $(0, \infty)$ for
compact $K \subseteq \mathbb{C}$. -/
theorem tendsto_favardLengthENNReal_thickening_of_isCompact {K : Set ℂ} (hK : IsCompact K) :
    Tendsto (fun ε : ℝ ↦ favardLengthENNReal (thickening ε K))
      (𝓝[>] (0 : ℝ)) (𝓝 (favardLengthENNReal K)) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_favardLengthENNReal_cthickening_nhdsGT_of_isCompact hK)
    (mem_of_superset self_mem_nhdsWithin fun _ hε ↦
      favardLengthENNReal_mono (self_subset_thickening hε K))
    (Eventually.of_forall fun ε ↦ favardLengthENNReal_mono (thickening_subset_cthickening ε K))

/-- **Radial continuity of real Favard length along open thickenings** on $(0, \infty)$ for compact
$K \subseteq \mathbb{C}$. -/
theorem tendsto_favardLength_thickening_of_isCompact {K : Set ℂ} (hK : IsCompact K) :
    Tendsto (fun ε : ℝ ↦ favardLength (thickening ε K))
      (𝓝[>] (0 : ℝ)) (𝓝 (favardLength K)) :=
  (ENNReal.tendsto_toReal (favardLengthENNReal_ne_top_of_isCompact hK)).comp
    (tendsto_favardLengthENNReal_thickening_of_isCompact hK)

end TendstoFavardThickening

section ZeroCharacterizations

open MeasureTheory Filter Metric Set
open scoped Topology

/-- **Null-projection characterization of vanishing extended Favard length** under
a.e.-measurability on $[0, \pi]$. -/
theorem favardLengthENNReal_eq_zero_iff {E : Set ℂ}
    (hmeas : AEMeasurable (fun θ : ℝ ↦ volume (lineProjCoord θ '' E))
      (volume.restrict (Icc 0 Real.pi))) :
    favardLengthENNReal E = 0 ↔
      ∀ᵐ θ ∂volume.restrict (Icc 0 Real.pi), volume (lineProjCoord θ '' E) = 0 := by
  have hpi : ENNReal.ofReal Real.pi⁻¹ ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (inv_pos.mpr Real.pi_pos)).ne'
  rw [favardLengthENNReal_def, mul_eq_zero, or_iff_right hpi, lintegral_eq_zero_iff' hmeas]
  rfl

/-- For $\sigma$-compact $S \subseteq \mathbb{C}$, $\mathrm{Fav}_\infty(S) = 0$ iff
$\lambda_1(\pi_\theta(S)) = 0$ for $\lambda_1$-a.e. $\theta \in [0, \pi]$. -/
theorem favardLengthENNReal_eq_zero_iff_of_isSigmaCompact {S : Set ℂ} (hS : IsSigmaCompact S) :
    favardLengthENNReal S = 0 ↔
      ∀ᵐ θ ∂volume.restrict (Icc 0 Real.pi), volume (lineProjCoord θ '' S) = 0 :=
  favardLengthENNReal_eq_zero_iff
    (measurable_volume_image_lineProjCoord_of_isSigmaCompact hS).aemeasurable

/-- For compact $K \subseteq \mathbb{C}$, $\mathrm{Fav}_\infty(K) = 0$ iff
$\lambda_1(\pi_\theta(K)) = 0$ for $\lambda_1$-a.e. $\theta \in [0, \pi]$. -/
theorem favardLengthENNReal_eq_zero_iff_of_isCompact {K : Set ℂ} (hK : IsCompact K) :
    favardLengthENNReal K = 0 ↔
      ∀ᵐ θ ∂volume.restrict (Icc 0 Real.pi), volume (lineProjCoord θ '' K) = 0 :=
  favardLengthENNReal_eq_zero_iff
    (measurable_volume_image_lineProjCoord_of_isCompact hK).aemeasurable

/-- **Null-projection characterization of vanishing real Favard length** when
$\mathrm{Fav}_\infty(E) \neq \infty$ and $\theta \mapsto \lambda_1(\pi_\theta(E))$ is
a.e.-measurable on $[0, \pi]$. -/
theorem favardLength_eq_zero_iff {E : Set ℂ} (hfin : favardLengthENNReal E ≠ ⊤)
    (hmeas : AEMeasurable (fun θ : ℝ ↦ volume (lineProjCoord θ '' E))
      (volume.restrict (Icc 0 Real.pi))) :
    favardLength E = 0 ↔
      ∀ᵐ θ ∂volume.restrict (Icc 0 Real.pi), volume (lineProjCoord θ '' E) = 0 := by
  rw [favardLength_def, ENNReal.toReal_eq_zero_iff, or_iff_left hfin,
    favardLengthENNReal_eq_zero_iff hmeas]

/-- Null-projection characterization of `favardLength E = 0` for bounded $E$ with a.e.-measurable
projection profile on $[0, \pi]$. -/
theorem favardLength_eq_zero_iff_of_isBounded {E : Set ℂ} (hbdd : Bornology.IsBounded E)
    (hmeas : AEMeasurable (fun θ : ℝ ↦ volume (lineProjCoord θ '' E))
      (volume.restrict (Icc 0 Real.pi))) :
    favardLength E = 0 ↔
      ∀ᵐ θ ∂volume.restrict (Icc 0 Real.pi), volume (lineProjCoord θ '' E) = 0 :=
  favardLength_eq_zero_iff (favardLengthENNReal_ne_top_of_isBounded hbdd) hmeas

/-- For bounded $\sigma$-compact $E \subseteq \mathbb{C}$, $\mathrm{Fav}(E) = 0$ iff
$\lambda_1(\pi_\theta(E)) = 0$ for $\lambda_1$-a.e. $\theta \in [0, \pi]$. -/
theorem favardLength_eq_zero_iff_of_isBounded_isSigmaCompact {E : Set ℂ}
    (hbdd : Bornology.IsBounded E) (hE : IsSigmaCompact E) :
    favardLength E = 0 ↔
      ∀ᵐ θ ∂volume.restrict (Icc 0 Real.pi), volume (lineProjCoord θ '' E) = 0 :=
  favardLength_eq_zero_iff_of_isBounded hbdd
    (measurable_volume_image_lineProjCoord_of_isSigmaCompact hE).aemeasurable

/-- For compact $K \subseteq \mathbb{C}$, $\mathrm{Fav}(K) = 0$ iff $\lambda_1(\pi_\theta(K)) = 0$
for $\lambda_1$-a.e. $\theta \in [0, \pi]$. -/
theorem favardLength_eq_zero_iff_of_isCompact {K : Set ℂ} (hK : IsCompact K) :
    favardLength K = 0 ↔
      ∀ᵐ θ ∂volume.restrict (Icc 0 Real.pi), volume (lineProjCoord θ '' K) = 0 :=
  favardLength_eq_zero_iff (favardLengthENNReal_ne_top_of_isCompact hK)
    (measurable_volume_image_lineProjCoord_of_isCompact hK).aemeasurable

/-- **Closed-neighborhood decay characterization of vanishing Favard length** along `𝓝[>] 0` for
compact $K \subseteq \mathbb{C}$. -/
theorem tendsto_favardLength_cthickening_zero_iff {K : Set ℂ} (hK : IsCompact K) :
    Tendsto (fun ε : ℝ ↦ favardLength (cthickening ε K)) (𝓝[>] (0 : ℝ)) (𝓝 0) ↔
      favardLength K = 0 :=
  ⟨tendsto_nhds_unique (tendsto_favardLength_cthickening_nhdsGT_of_isCompact hK),
    fun h0 ↦ h0 ▸ tendsto_favardLength_cthickening_nhdsGT_of_isCompact hK⟩

/-- Closed-neighborhood decay characterization of vanishing Favard length along `𝓝[≥] 0` for
compact $K \subseteq \mathbb{C}$. -/
theorem tendsto_favardLength_cthickening_nhdsGE_zero_iff {K : Set ℂ} (hK : IsCompact K) :
    Tendsto (fun ε : ℝ ↦ favardLength (cthickening ε K)) (𝓝[≥] (0 : ℝ)) (𝓝 0) ↔
      favardLength K = 0 :=
  ⟨tendsto_nhds_unique (tendsto_favardLength_cthickening_of_isCompact hK),
    fun h0 ↦ h0 ▸ tendsto_favardLength_cthickening_of_isCompact hK⟩

/-- **Open-neighborhood decay characterization of vanishing Favard length** along `𝓝[>] 0` for
compact $K \subseteq \mathbb{C}$. -/
theorem tendsto_favardLength_thickening_zero_iff {K : Set ℂ} (hK : IsCompact K) :
    Tendsto (fun ε : ℝ ↦ favardLength (thickening ε K)) (𝓝[>] (0 : ℝ)) (𝓝 0) ↔
      favardLength K = 0 :=
  ⟨tendsto_nhds_unique (tendsto_favardLength_thickening_of_isCompact hK),
    fun h0 ↦ h0 ▸ tendsto_favardLength_thickening_of_isCompact hK⟩

/-- Equivalence of closed- and open-neighborhood Favard decay to $0$ along `𝓝[>] 0` for compact
$K \subseteq \mathbb{C}$. -/
theorem tendsto_favardLength_cthickening_zero_iff_thickening {K : Set ℂ} (hK : IsCompact K) :
    Tendsto (fun ε : ℝ ↦ favardLength (cthickening ε K)) (𝓝[>] (0 : ℝ)) (𝓝 0) ↔
      Tendsto (fun ε : ℝ ↦ favardLength (thickening ε K)) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
  (tendsto_favardLength_cthickening_zero_iff hK).trans
    (tendsto_favardLength_thickening_zero_iff hK).symm

/-- Positive witness for compact neighborhood Favard decay on $\{0\} \subseteq \mathbb{C}$. -/
theorem tendsto_favardLength_cthickening_singleton_zero :
    Tendsto (fun ε : ℝ ↦ favardLength (cthickening ε ({0} : Set ℂ)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) :=
  (tendsto_favardLength_cthickening_zero_iff isCompact_singleton).mpr (favardLength_singleton 0)

/-- Negative witness for compact neighborhood Favard decay on `horizSegment 1`. -/
theorem not_tendsto_favardLength_cthickening_horizSegment_one_zero :
    ¬ Tendsto (fun ε : ℝ ↦ favardLength (cthickening ε (horizSegment 1)))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  rw [tendsto_favardLength_cthickening_zero_iff (isCompact_horizSegment 1)]
  exact (favardLength_horizSegment_pos zero_lt_one).ne'

end ZeroCharacterizations

section HausdorffLineProjection

open MeasureTheory Set

/-- Real $1$-dimensional Hausdorff measure of `lineProj θ '' E` equals
`volume.real (lineProjCoord θ '' E)`. -/
@[simp, grind =]
theorem hausdorffMeasure_one_real_image_lineProj (θ : ℝ) (E : Set ℂ) :
    (μH[1] : Measure ℂ).real (lineProj θ '' E) = volume.real (lineProjCoord θ '' E) := by
  rw [measureReal_def, measureReal_def, hausdorffMeasure_one_image_lineProj]

/-- **Hausdorff line-projection representation of extended Favard length** over $[0, \pi]$. -/
theorem favardLengthENNReal_eq_lintegral_hausdorffMeasure_lineProj (E : Set ℂ) :
    favardLengthENNReal E =
      ENNReal.ofReal Real.pi⁻¹ * ∫⁻ θ in Icc 0 Real.pi, μH[1] (lineProj θ '' E) := by
  rw [favardLengthENNReal_def]
  simp_rw [hausdorffMeasure_one_image_lineProj]

/-- **Hausdorff line-projection representation of extended Favard length** over $[0, 2\pi]$. -/
theorem favardLengthENNReal_eq_lintegral_hausdorffMeasure_lineProj_two_pi (E : Set ℂ) :
    favardLengthENNReal E =
      ENNReal.ofReal (2 * Real.pi)⁻¹ *
        ∫⁻ θ in Icc 0 (2 * Real.pi), μH[1] (lineProj θ '' E) := by
  rw [favardLengthENNReal_eq_lintegral_Icc_two_pi]
  simp_rw [hausdorffMeasure_one_image_lineProj]

/-- For compact $K \subseteq \mathbb{C}$, $\theta \mapsto \mu_H^{1,\mathbb{R}}(P_\theta(K))$ is
integrable on $[0, \pi]$. -/
theorem integrableOn_hausdorffMeasure_real_image_lineProj_of_isCompact {K : Set ℂ}
    (hK : IsCompact K) :
    IntegrableOn (fun θ : ℝ ↦ (μH[1] : Measure ℂ).real (lineProj θ '' K))
      (Icc 0 Real.pi) volume := by
  simp_rw [hausdorffMeasure_one_real_image_lineProj]
  exact integrableOn_volume_real_image_lineProjCoord_of_isCompact hK

/-- **Bochner integral formula for Favard length via Hausdorff line projections** on compact $K$. -/
theorem favardLength_eq_integral_hausdorffMeasure_lineProj_of_isCompact {K : Set ℂ}
    (hK : IsCompact K) :
    favardLength K =
      Real.pi⁻¹ * ∫ θ in Icc 0 Real.pi, (μH[1] : Measure ℂ).real (lineProj θ '' K) := by
  simp_rw [hausdorffMeasure_one_real_image_lineProj]
  exact favardLength_eq_integral_of_isCompact hK

/-- For $\sigma$-compact $S \subseteq \mathbb{C}$, $\mathrm{Fav}_\infty(S) = 0$ iff
$\mu_H^1(P_\theta(S)) = 0$ for $\lambda_1$-a.e. $\theta \in [0, \pi]$. -/
theorem favardLengthENNReal_eq_zero_iff_ae_hausdorffMeasure_lineProj_eq_zero {S : Set ℂ}
    (hS : IsSigmaCompact S) :
    favardLengthENNReal S = 0 ↔
      ∀ᵐ θ ∂volume.restrict (Icc 0 Real.pi), μH[1] (lineProj θ '' S) = 0 := by
  simp_rw [hausdorffMeasure_one_image_lineProj]
  exact favardLengthENNReal_eq_zero_iff_of_isSigmaCompact hS

/-- For compact $K \subseteq \mathbb{C}$, $\mathrm{Fav}(K) = 0$ iff $\mu_H^1(P_\theta(K)) = 0$ for
$\lambda_1$-a.e. $\theta \in [0, \pi]$. -/
theorem favardLength_eq_zero_iff_ae_hausdorffMeasure_lineProj_eq_zero {K : Set ℂ}
    (hK : IsCompact K) :
    favardLength K = 0 ↔
      ∀ᵐ θ ∂volume.restrict (Icc 0 Real.pi), μH[1] (lineProj θ '' K) = 0 := by
  simp_rw [hausdorffMeasure_one_image_lineProj]
  exact favardLength_eq_zero_iff_of_isCompact hK

end HausdorffLineProjection
