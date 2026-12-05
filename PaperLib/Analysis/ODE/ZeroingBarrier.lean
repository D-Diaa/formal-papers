module

public import PaperLib.Analysis.ODE.ControlBarrier
public import PaperLib.Analysis.ODE.ExtendedClassK
public import PaperLib.Analysis.ODE.NagumoViability
public import PaperLib.Analysis.ODE.OptimalDecayBarrier
public import PaperLib.Analysis.ODE.ZeroingControlBarrier
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Extended Comparison Functions, Regular Superlevel Nagumo Invariance, and Zeroing CBFs

Two-sided comparison-function extensions and order/topological equivalences, open-domain and
regular superlevel-set Nagumo viability theory, regularity-free Zeroing Control Barrier Functions
(ZCBFs), and Hilbert-space Control Barrier Quadratic Programs (CBF-QPs) for autonomous and
control-affine ODEs on real normed and Hilbert spaces (building on `ODE.IsExtendedClassK`,
`ODE.IsExtendedClassKInf`, and `ODE.lieDeriv` from `PaperLib.Analysis.ODE`):

1. **Extended class $\mathcal{K}$ and $\mathcal{K}_\infty$ extensions and equivalences**:
   strict sign equivalences (`pos_iff`, `neg_iff`, `eq_zero_iff`, `nonneg_iff`, `nonpos_iff`),
   restriction `ODE.IsExtendedClassKInf.isExtendedClassK`, odd extension `ODE.oddExtendClassK`,
   `ODE.IsExtendedClassKInf.toOrderIso` / `toHomeomorph` / `ODE.isExtendedClassKInf_symm`, and
   separation witnesses.
2. **Lie-derivative calculus, open-domain Nagumo viability, and regular superlevel-set `iff`
   criteria**: linearity and curve chain rules for `ODE.lieDeriv`
   (`ODE.HasDerivWithinAt.lieDeriv_comp`, `ODE.HasDerivAt.lieDeriv_comp`), locally Lipschitz
   viability on relatively closed subsets of open domains in proper normed spaces
   (`ODE.nagumo_viability_locallyLipschitzOn`,
   `ODE.isForwardInvariantOn_of_locallyLipschitzOn_tangentConeAt`), regular superlevel-set
   Bouligand tangent-cone and relative-frontier characterizations
   (`ODE.mem_tangentConeAt_superlevel_iff_fderiv_nonneg`,
   `ODE.inter_frontier_superlevel_eq_zero_locus`), exact local and global Nagumo `iff` theorems
   (`ODE.localForwardInvariant_superlevel_iff_lieDeriv_nonneg`,
   `ODE.isForwardInvariantOn_superlevel_iff_lieDeriv_nonneg`), and sharpness of boundary regularity
   (`ODE.nagumo_superlevel_regularity_sharp`).
3. **Zeroing Control Barrier Functions and Hilbert-space CBF-QPs**:
   minimum-point scalar sign preservation (`ODE.nonneg_of_hasDerivWithinAt_ge_neg`), the
   `EReal`-valued control supremum `ODE.cbfSupremum` with strict-bound, compact-attainment, and
   bounded-`sSup` equivalences, `ODE.IsZeroingCBFWith` and `ODE.IsZeroingCBF`, boundary Nagumo
   reduction (`ODE.zero_le_cbfSupremum_of_eq_zero`), regularity-free closed-loop forward invariance
   (`ODE.mem_superlevel_of_zeroingCBF_feedback`,
   `ODE.isForwardInvariantOn_of_zeroingCBF_feedback`), and existence, uniqueness, and variational
   characterization of the Hilbert-space CBF-QP (`ODE.cbfQPFeasibleSet`,
   `ODE.isMinOn_cbfQP_iff_inner_nonneg`, `ODE.existsUnique_isMinOn_cbfQP`).
4. **Planar non-vacuity and synthesis witness**:
   open-loop unstable radial drift on `EuclideanSpace ℝ (Fin 2)` stabilized on the closed unit disk
   inside `Metric.ball 0 2` under compact input constraints `Metric.closedBall 0 3`
   (`ODE.exists_zeroingCBF_and_cbfQP_witness_fin_two`).

## Main declarations

* `ODE.IsExtendedClassKInf.isExtendedClassK`, `ODE.oddExtendClassK`,
  `ODE.isExtendedClassK_oddExtendClassK`, `ODE.isExtendedClassKInf_oddExtendClassK`,
  `ODE.IsExtendedClassKInf.toOrderIso`, `ODE.IsExtendedClassKInf.toHomeomorph`,
  `ODE.isExtendedClassKInf_symm`
* `ODE.HasDerivWithinAt.lieDeriv_comp`, `ODE.HasDerivAt.lieDeriv_comp`,
  `ODE.nagumo_viability_locallyLipschitzOn`,
  `ODE.isForwardInvariantOn_of_locallyLipschitzOn_tangentConeAt`
* `ODE.mem_tangentConeAt_superlevel_iff_fderiv_nonneg`,
  `ODE.inter_frontier_superlevel_eq_zero_locus`,
  `ODE.localForwardInvariant_superlevel_iff_lieDeriv_nonneg`,
  `ODE.localForwardInvariant_superlevel_iff_frontier_lieDeriv_nonneg`,
  `ODE.isForwardInvariantOn_superlevel_iff_lieDeriv_nonneg`,
  `ODE.isForwardInvariantOn_superlevel_iff_frontier_lieDeriv_nonneg`,
  `ODE.nagumo_superlevel_regularity_sharp`
* `ODE.nonneg_of_hasDerivWithinAt_ge_neg`, `ODE.cbfSupremum`, `ODE.coe_le_cbfSupremum_iff`,
  `ODE.coe_le_cbfSupremum_iff_exists_of_isCompact`, `ODE.coe_le_cbfSupremum_iff_le_csSup`
* `ODE.IsZeroingCBFWith`, `ODE.IsZeroingCBF`, `ODE.zero_le_cbfSupremum_of_eq_zero`,
  `ODE.mem_superlevel_of_zeroingCBF_feedback`, `ODE.isForwardInvariantOn_of_zeroingCBF_feedback`
* `ODE.cbfQPFeasibleSet`, `ODE.isClosed_cbfQPFeasibleSet`, `ODE.convex_cbfQPFeasibleSet`,
  `ODE.isMinOn_cbfQP_iff_inner_nonneg`, `ODE.existsUnique_isMinOn_cbfQP`,
  `ODE.existsUnique_cbfQP_variational`
* `ODE.exists_zeroingCBF_and_cbfQP_witness_fin_two`
-/

@[expose] public section

open Filter Function Metric Set
open scoped NNReal Topology

namespace ODE

/-! ## 1. Extended Class $\mathcal{K}$ and $\mathcal{K}_\infty$ Extensions & Equivalences -/

section ExtendedComparisonFunctions

namespace IsExtendedClassK
variable {α : ℝ → ℝ}

theorem injective (h : IsExtendedClassK α) : Injective α := h.strictMono.injective

theorem pos_iff (h : IsExtendedClassK α) {r : ℝ} : 0 < α r ↔ 0 < r := by
  nth_rw 1 [← h.map_zero]; exact h.strictMono.lt_iff_lt

theorem neg_iff (h : IsExtendedClassK α) {r : ℝ} : α r < 0 ↔ r < 0 := by
  nth_rw 1 [← h.map_zero]; exact h.strictMono.lt_iff_lt

theorem eq_zero_iff (h : IsExtendedClassK α) {r : ℝ} : α r = 0 ↔ r = 0 := by
  nth_rw 1 [← h.map_zero]; exact h.injective.eq_iff

theorem nonneg_iff (h : IsExtendedClassK α) {r : ℝ} : 0 ≤ α r ↔ 0 ≤ r := by
  nth_rw 1 [← h.map_zero]; exact h.strictMono.le_iff_le

theorem nonpos_iff (h : IsExtendedClassK α) {r : ℝ} : α r ≤ 0 ↔ r ≤ 0 := by
  nth_rw 1 [← h.map_zero]; exact h.strictMono.le_iff_le
end IsExtendedClassK

namespace IsExtendedClassKInf
variable {α : ℝ → ℝ}

/-- Every extended class-$\mathcal{K}_\infty$ function belongs to `ODE.IsExtendedClassK`. -/
theorem isExtendedClassK (h : IsExtendedClassKInf α) : IsExtendedClassK α :=
  ⟨h.continuous, h.map_zero, h.strictMono⟩

theorem injective (h : IsExtendedClassKInf α) : Injective α := h.strictMono.injective

theorem pos_iff (h : IsExtendedClassKInf α) {r : ℝ} : 0 < α r ↔ 0 < r := h.isExtendedClassK.pos_iff

theorem neg_iff (h : IsExtendedClassKInf α) {r : ℝ} : α r < 0 ↔ r < 0 := h.isExtendedClassK.neg_iff

theorem eq_zero_iff (h : IsExtendedClassKInf α) {r : ℝ} : α r = 0 ↔ r = 0 :=
  h.isExtendedClassK.eq_zero_iff

theorem nonneg_iff (h : IsExtendedClassKInf α) {r : ℝ} : 0 ≤ α r ↔ 0 ≤ r :=
  h.isExtendedClassK.nonneg_iff

theorem nonpos_iff (h : IsExtendedClassKInf α) {r : ℝ} : α r ≤ 0 ↔ r ≤ 0 :=
  h.isExtendedClassK.nonpos_iff

/-- Every extended class-$\mathcal{K}_\infty$ function is surjective on `ℝ`. -/
theorem surjective (h : IsExtendedClassKInf α) : Surjective α := fun y ↦ by
  obtain ⟨a, ha⟩ := Filter.eventually_atBot.mp (h.tendsto_atBot.eventually_le_atBot y)
  obtain ⟨b, hb⟩ := Filter.eventually_atTop.mp (h.tendsto_atTop.eventually_ge_atTop y)
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc (min_le_max (a := a) (b := b))
    h.continuous.continuousOn
    ⟨ha (min a b) (min_le_left a b), hb (Max.max a b) (le_max_right a b)⟩
  exact ⟨x, hx⟩

/-- Order isomorphism `ℝ ≃o ℝ` induced by an extended class-$\mathcal{K}_\infty$ function. -/
noncomputable def toOrderIso (h : IsExtendedClassKInf α) : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfSurjective α h.strictMono h.surjective

@[simp, grind =] theorem toOrderIso_apply (h : IsExtendedClassKInf α) (r : ℝ) :
    h.toOrderIso r = α r := rfl

@[simp] theorem toOrderIso_symm_zero (h : IsExtendedClassKInf α) : h.toOrderIso.symm 0 = 0 :=
  (h.toOrderIso.symm_apply_eq).mpr h.map_zero.symm

/-- Homeomorphism `ℝ ≃ₜ ℝ` induced by an extended class-$\mathcal{K}_\infty$ function. -/
noncomputable def toHomeomorph (h : IsExtendedClassKInf α) : ℝ ≃ₜ ℝ := h.toOrderIso.toHomeomorph

@[simp, grind =] theorem toHomeomorph_apply (h : IsExtendedClassKInf α) (r : ℝ) :
    h.toHomeomorph r = α r := rfl

@[simp, grind =] theorem toHomeomorph_symm_apply (h : IsExtendedClassKInf α) (r : ℝ) :
    h.toHomeomorph.symm r = h.toOrderIso.symm r := rfl
end IsExtendedClassKInf

/-- The inverse of any extended class-$\mathcal{K}_\infty$ order isomorphism belongs to
`ODE.IsExtendedClassKInf`. -/
theorem isExtendedClassKInf_symm {α : ℝ → ℝ} (h : IsExtendedClassKInf α) :
    IsExtendedClassKInf h.toOrderIso.symm :=
  ⟨h.toHomeomorph.symm.continuous, h.toOrderIso_symm_zero, h.toOrderIso.symm.strictMono,
    Filter.tendsto_atTop.mpr fun M ↦ by
      filter_upwards [Ici_mem_atTop (α M)] with y hy; exact (h.toOrderIso.le_symm_apply).mpr hy,
    Filter.tendsto_atBot.mpr fun M ↦ by
      filter_upwards [Iic_mem_atBot (α M)] with y hy; exact (h.toOrderIso.symm_apply_le).mpr hy⟩

/-- Odd powers `r ↦ r ^ n` (`Odd n`) belong to `ODE.IsExtendedClassKInf`. -/
theorem isExtendedClassKInf_odd_pow {n : ℕ} (hn : Odd n) :
    IsExtendedClassKInf (fun r : ℝ ↦ r ^ n) := by
  have hbot : Tendsto (fun r : ℝ ↦ r ^ n) atBot atBot :=
    (tendsto_neg_atTop_atBot.comp ((tendsto_pow_atTop hn.pos.ne').comp
      tendsto_neg_atBot_atTop)).congr fun r ↦ by simp [hn.neg_pow]
  exact ⟨continuous_pow n, zero_pow hn.pos.ne', hn.strictMono_pow,
    tendsto_pow_atTop hn.pos.ne', hbot⟩

/-- Odd extension of `γ : ℝ → ℝ` from `[0, ∞)` to `ℝ`: `if 0 ≤ r then γ r else -γ (-r)`. -/
noncomputable def oddExtendClassK (γ : ℝ → ℝ) (r : ℝ) : ℝ := if 0 ≤ r then γ r else -γ (-r)

theorem oddExtendClassK_def (γ : ℝ → ℝ) (r : ℝ) :
    oddExtendClassK γ r = if 0 ≤ r then γ r else -γ (-r) := rfl

@[simp, grind =] theorem oddExtendClassK_of_nonneg (γ : ℝ → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    oddExtendClassK γ r = γ r := ite_eq_left hr

@[simp, grind =] theorem oddExtendClassK_of_neg (γ : ℝ → ℝ) {r : ℝ} (hr : r < 0) :
    oddExtendClassK γ r = -γ (-r) := ite_eq_right (not_le.mpr hr)

/-- Extending any `ODE.IsClassK` function oddly yields an `ODE.IsExtendedClassK` function. -/
theorem isExtendedClassK_oddExtendClassK {γ : ℝ → ℝ} (hγ : IsClassK γ) :
    IsExtendedClassK (oddExtendClassK γ) := by
  have hcont_right : ContinuousOn (oddExtendClassK γ) (Ici 0) :=
    hγ.continuousOn.congr fun _ hr ↦ oddExtendClassK_of_nonneg γ hr
  have hcont_left : ContinuousOn (oddExtendClassK γ) (Iic 0) :=
    ((hγ.continuousOn.comp continuousOn_neg fun _ hr ↦ neg_nonneg.mpr hr).neg).congr fun r hr ↦
      (mem_Iic.mp hr).eq_or_lt.elim (fun h0 ↦ by simp [h0, hγ.map_zero]) (oddExtendClassK_of_neg γ)
  have hcont : Continuous (oddExtendClassK γ) := continuous_iff_continuousAt.mpr fun x ↦ by
    rcases lt_trichotomy x 0 with hlt | rfl | hgt
    · exact (hcont_left x hlt.le).continuousAt (Iic_mem_nhds hlt)
    · exact continuousAt_iff_continuous_left_right.mpr ⟨hcont_left 0 le_rfl, hcont_right 0 le_rfl⟩
    · exact (hcont_right x hgt.le).continuousAt (Ici_mem_nhds hgt)
  refine ⟨hcont, by simp [hγ.map_zero], fun a b hab ↦ ?_⟩
  rcases le_or_gt 0 a with ha | ha
  · rw [oddExtendClassK_of_nonneg γ ha, oddExtendClassK_of_nonneg γ (ha.trans hab.le)]
    exact hγ.strictMonoOn ha (ha.trans hab.le) hab
  · rcases le_or_gt 0 b with hb | hb
    · rw [oddExtendClassK_of_neg γ ha, oddExtendClassK_of_nonneg γ hb]
      exact (neg_neg_of_pos (hγ.pos (neg_pos.mpr ha))).trans_le (hγ.nonneg hb)
    · rw [oddExtendClassK_of_neg γ ha, oddExtendClassK_of_neg γ hb]
      exact neg_lt_neg (hγ.strictMonoOn (neg_nonneg.mpr hb.le) (neg_nonneg.mpr ha.le)
        (neg_lt_neg hab))

/-- Extending any `ODE.IsClassKInf` function oddly yields an `ODE.IsExtendedClassKInf` function. -/
theorem isExtendedClassKInf_oddExtendClassK {γ : ℝ → ℝ} (hγ : IsClassKInf γ) :
    IsExtendedClassKInf (oddExtendClassK γ) := by
  have hext := isExtendedClassK_oddExtendClassK hγ.isClassK
  refine ⟨hext.continuous, hext.map_zero, hext.strictMono,
    hγ.tendsto_atTop.congr' ?_,
    (tendsto_neg_atTop_atBot.comp (hγ.tendsto_atTop.comp tendsto_neg_atBot_atTop)).congr' ?_⟩
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
    exact (oddExtendClassK_of_nonneg γ hr).symm
  · filter_upwards [eventually_lt_atBot (0 : ℝ)] with r hr; exact (oddExtendClassK_of_neg γ hr).symm

/-- Positive separation witness: `oddExtendClassK (fun r ↦ r / (1 + r))` is in
`ODE.IsExtendedClassK`. -/
theorem isExtendedClassK_oddExtend_div_one_add :
    IsExtendedClassK (oddExtendClassK (fun r : ℝ ↦ r / (1 + r))) :=
  isExtendedClassK_oddExtendClassK isClassK_div_one_add

/-- Negative separation witness: `oddExtendClassK (fun r ↦ r / (1 + r))` is not in
`ODE.IsExtendedClassKInf`. -/
theorem not_isExtendedClassKInf_oddExtend_div_one_add :
    ¬ IsExtendedClassKInf (oddExtendClassK (fun r : ℝ ↦ r / (1 + r))) := fun h ↦
  not_isClassKInf_div_one_add ⟨isClassK_div_one_add, h.tendsto_atTop.congr' (by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr; exact oddExtendClassK_of_nonneg _ hr)⟩

end ExtendedComparisonFunctions

/-! ## 2. Lie Derivatives, Open-Domain Nagumo Viability, and Regular Superlevel-Set Invariance -/

section LieDeriv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Linearity of `ODE.lieDeriv` in the vector field (addition). -/
theorem lieDeriv_add_left (v₁ v₂ : E → E) (h : E → ℝ) (x : E) :
    lieDeriv (fun z ↦ v₁ z + v₂ z) h x = lieDeriv v₁ h x + lieDeriv v₂ h x :=
  map_add (fderiv ℝ h x) (v₁ x) (v₂ x)

/-- Linearity of `ODE.lieDeriv` in the vector field (scalar multiplication). -/
theorem lieDeriv_smul_left (c : ℝ) (v : E → E) (h : E → ℝ) (x : E) :
    lieDeriv (fun z ↦ c • v z) h x = c * lieDeriv v h x := by
  simpa only [lieDeriv_apply, smul_eq_mul] using map_smul (fderiv ℝ h x) c (v x)

/-- `ODE.lieDeriv` along the zero vector field vanishes everywhere. -/
theorem lieDeriv_zero_left (h : E → ℝ) (x : E) : lieDeriv (fun _ ↦ (0 : E)) h x = 0 :=
  map_zero (fderiv ℝ h x)

/-- Linearity of `ODE.lieDeriv` in the scalar function (addition) at differentiable points. -/
theorem lieDeriv_add_right {v : E → E} {h₁ h₂ : E → ℝ} {x : E}
    (hh₁ : DifferentiableAt ℝ h₁ x) (hh₂ : DifferentiableAt ℝ h₂ x) :
    lieDeriv v (fun z ↦ h₁ z + h₂ z) x = lieDeriv v h₁ x + lieDeriv v h₂ x := by
  rw [lieDeriv_apply, (hh₁.hasFDerivAt.fun_add hh₂.hasFDerivAt).fderiv]; rfl

/-- Linearity of `ODE.lieDeriv` in the scalar function (scalar multiplication) at differentiable
points. -/
theorem lieDeriv_const_mul_right (c : ℝ) {v : E → E} {h : E → ℝ} {x : E}
    (hh : DifferentiableAt ℝ h x) :
    lieDeriv v (fun z ↦ c * h z) x = c * lieDeriv v h x := by
  rw [lieDeriv_apply, (hh.hasFDerivAt.const_mul c).fderiv]; rfl

/-- **Chain rule along a within-differentiable curve**: if `γ` has derivative `v (γ t)` within `s`
at `t` and `h` is differentiable at `γ t`, then `h ∘ γ` has derivative `lieDeriv v h (γ t)` within
`s` at `t`. -/
theorem HasDerivWithinAt.lieDeriv_comp {v : E → E} {h : E → ℝ} {γ : ℝ → E} {s : Set ℝ} {t : ℝ}
    (hγ : HasDerivWithinAt γ (v (γ t)) s t) (hh : DifferentiableAt ℝ h (γ t)) :
    HasDerivWithinAt (h ∘ γ) (lieDeriv v h (γ t)) s t :=
  hh.hasFDerivAt.comp_hasDerivWithinAt t hγ

/-- **Chain rule along a differentiable curve**: if `γ` has derivative `v (γ t)` at `t` and `h` is
differentiable at `γ t`, then `h ∘ γ` has derivative `lieDeriv v h (γ t)` at `t`. -/
theorem HasDerivAt.lieDeriv_comp {v : E → E} {h : E → ℝ} {γ : ℝ → E} {t : ℝ}
    (hγ : HasDerivAt γ (v (γ t)) t) (hh : DifferentiableAt ℝ h (γ t)) :
    HasDerivAt (h ∘ γ) (lieDeriv v h (γ t)) t :=
  hh.hasFDerivAt.comp_hasDerivAt t hγ

end LieDeriv

section LocallyLipschitzNagumo

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma tendsto_pt_of_inv_smul_sub {t : ℕ → ℝ} {y : ℕ → E} {x w : E}
    (ht_pos : ∀ k, 0 < t k) (ht0 : Tendsto t atTop (𝓝 0))
    (hlim : Tendsto (fun k ↦ (t k)⁻¹ • (y k - x)) atTop (𝓝 w)) :
    Tendsto y atTop (𝓝 x) := by
  have hsub : Tendsto (fun k ↦ y k - x) atTop (𝓝 0) :=
    (by simpa only [zero_smul] using ht0.smul hlim :
      Tendsto (fun k ↦ t k • ((t k)⁻¹ • (y k - x))) atTop (𝓝 0)).congr fun k ↦ by
        rw [smul_smul, mul_inv_cancel₀ (ht_pos k).ne', one_smul]
  simpa only [zero_add, sub_add_cancel] using hsub.add_const x

private lemma mem_tangentConeAt_inter_closedBall {S : Set E} {z p w : E} {R : ℝ}
    (hp : dist p z < R) (hw : w ∈ tangentConeAt ℝ≥0 S p) :
    w ∈ tangentConeAt ℝ≥0 (S ∩ closedBall z R) p := by
  rcases mem_tangentConeAt_nnreal_iff_seq.mp hw with ⟨h, q, hh_pos, hh0, hqS, hlim⟩
  have hq_lim := tendsto_pt_of_inv_smul_sub hh_pos hh0 hlim
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hq_lim.eventually (isOpen_ball.mem_nhds hp))
  exact mem_tangentConeAt_nnreal_iff_seq.mpr
    ⟨fun k ↦ h (k + N), fun k ↦ q (k + N), fun k ↦ hh_pos (k + N),
      hh0.comp (tendsto_add_atTop_nat N),
      fun k ↦ ⟨hqS (k + N), ball_subset_closedBall (hN (k + N) (Nat.le_add_left N k))⟩,
      hlim.comp (tendsto_add_atTop_nat N)⟩

private lemma exp_dini_step_of_lipschitzOn [ProperSpace E] {U S_loc : Set E} {v : E → E} {L : ℝ≥0}
    (hSloc_closed : IsClosed S_loc) (hSloc_ne : S_loc.Nonempty) (hSloc_U : S_loc ⊆ U)
    (hL : LipschitzOnWith L v U) {γ : ℝ → E} {tstar s ε η : ℝ} (hs0 : 0 ≤ s)
    (hy_U : γ (tstar + s) ∈ U)
    (hd_right : HasDerivWithinAt γ (v (γ (tstar + s))) (Ioi (tstar + s)) (tstar + s))
    (htan_loc : ∀ p ∈ S_loc, dist (γ (tstar + s)) p = infDist (γ (tstar + s)) S_loc →
      v p ∈ tangentConeAt ℝ≥0 S_loc p)
    (hε : 0 < ε) (hη : 0 < η) :
    ∃ h ∈ Ioo 0 η,
      Real.exp (-(L : ℝ) * (s + h)) * infDist (γ (tstar + (s + h))) S_loc ≤
        Real.exp (-(L : ℝ) * s) * infDist (γ (tstar + s)) S_loc + ε * h := by
  let y : E := γ (tstar + s)
  obtain ⟨p, hpSloc, hp_dist⟩ := hSloc_closed.exists_infDist_eq_dist hSloc_ne y
  rcases mem_tangentConeAt_nnreal_iff_seq.mp (htan_loc p hpSloc hp_dist.symm) with
    ⟨h, q, hh_pos, hh0, hqS, hq_lim⟩
  have hslope_nhds : Tendsto (slope γ (tstar + s)) (𝓝[>] (tstar + s)) (𝓝 (v y)) := by
    have h1 := hasDerivWithinAt_iff_tendsto_slope.mp hd_right
    rwa [show Ioi (tstar + s) \ {tstar + s} = Ioi (tstar + s) by ext u; simp] at h1
  have hγ_slope : Tendsto (fun k ↦ (h k)⁻¹ • (γ (tstar + s + h k) - y)) atTop (𝓝 (v y)) := by
    have harg : Tendsto (fun k ↦ tstar + s + h k) atTop (𝓝[>] (tstar + s)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa only [add_zero] using (tendsto_const_nhds (x := tstar + s)).add hh0)
        (.of_forall fun k ↦ mem_Ioi.mpr (lt_add_of_pos_right _ (hh_pos k)))
    exact (hslope_nhds.comp harg).congr fun k ↦ by
      simp only [Function.comp_def, slope_def_module, add_sub_cancel_left, y]
  let rem : ℕ → ℝ := fun k ↦
    ‖(h k)⁻¹ • (γ (tstar + s + h k) - y) - v y‖ + ‖(h k)⁻¹ • (q k - p) - v p‖
  have hrem0 : Tendsto rem atTop (𝓝 0) := by
    simpa only [add_zero] using (tendsto_iff_norm_sub_tendsto_zero.mp hγ_slope).add
      (tendsto_iff_norm_sub_tendsto_zero.mp hq_lim)
  obtain ⟨k, hhk_lt, hrem_lt⟩ :=
    ((hh0.eventually (gt_mem_nhds hη)).and (hrem0.eventually (gt_mem_nhds hε))).exists
  have hhk_pos : 0 < h k := hh_pos k
  refine ⟨h k, ⟨hhk_pos, hhk_lt⟩, ?_⟩
  have hsplit : γ (tstar + (s + h k)) - q k = (y - p) + h k • (v y - v p) +
      h k • (((h k)⁻¹ • (γ (tstar + s + h k) - y) - v y) - ((h k)⁻¹ • (q k - p) - v p)) := by
    rw [← add_assoc tstar s (h k)]
    simp only [smul_sub, smul_smul, mul_inv_cancel₀ hhk_pos.ne', one_smul]; abel
  have hφ_le : infDist (γ (tstar + (s + h k))) S_loc ≤
      (1 + (L : ℝ) * h k) * infDist y S_loc + h k * rem k := by
    have h1 : infDist (γ (tstar + (s + h k))) S_loc ≤ ‖γ (tstar + (s + h k)) - q k‖ := by
      simpa only [dist_eq_norm] using infDist_le_dist_of_mem (hqS k)
    have htri2 : ‖h k • (((h k)⁻¹ • (γ (tstar + s + h k) - y) - v y) -
        ((h k)⁻¹ • (q k - p) - v p))‖ ≤ h k * rem k := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hhk_pos]
      exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) hhk_pos.le
    have htri1 := (norm_add_le _ _).trans
      (add_le_add (norm_add_le (y - p) (h k • (v y - v p))) htri2)
    rw [← hsplit, norm_smul, Real.norm_eq_abs, abs_of_pos hhk_pos] at htri1
    have hnorm_p : ‖y - p‖ = infDist y S_loc := by rw [← dist_eq_norm, ← hp_dist]
    have hlip : ‖v y - v p‖ ≤ (L : ℝ) * infDist y S_loc := by
      simpa only [dist_eq_norm, hp_dist] using hL.dist_le_mul y hy_U p (hSloc_U hpSloc)
    linarith [mul_le_mul_of_nonneg_left hlip hhk_pos.le]
  have hexp_fac : Real.exp (-(L : ℝ) * h k) * (1 + (L : ℝ) * h k) ≤ 1 := by
    calc Real.exp (-(L : ℝ) * h k) * (1 + (L : ℝ) * h k)
        ≤ Real.exp (-(L : ℝ) * h k) * Real.exp ((L : ℝ) * h k) :=
          mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp ((L : ℝ) * h k)])
            (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; simp
  have hterm1 : Real.exp (-(L : ℝ) * (s + h k)) * ((1 + (L : ℝ) * h k) * infDist y S_loc) ≤
      Real.exp (-(L : ℝ) * s) * infDist y S_loc := by
    have hsplit_exp : Real.exp (-(L : ℝ) * (s + h k)) =
        Real.exp (-(L : ℝ) * s) * Real.exp (-(L : ℝ) * h k) := by rw [← Real.exp_add]; ring_nf
    calc Real.exp (-(L : ℝ) * (s + h k)) * ((1 + (L : ℝ) * h k) * infDist y S_loc)
        = (Real.exp (-(L : ℝ) * h k) * (1 + (L : ℝ) * h k)) *
            (Real.exp (-(L : ℝ) * s) * infDist y S_loc) := by rw [hsplit_exp]; ring
      _ ≤ 1 * (Real.exp (-(L : ℝ) * s) * infDist y S_loc) :=
          mul_le_mul_of_nonneg_right hexp_fac (mul_nonneg (Real.exp_pos _).le infDist_nonneg)
      _ = Real.exp (-(L : ℝ) * s) * infDist y S_loc := one_mul _
  have hterm2 : Real.exp (-(L : ℝ) * (s + h k)) * (h k * rem k) ≤ ε * h k := by
    have hexp1 : Real.exp (-(L : ℝ) * (s + h k)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [L.coe_nonneg, hs0, hhk_pos])
    calc Real.exp (-(L : ℝ) * (s + h k)) * (h k * rem k)
        ≤ 1 * (h k * rem k) := mul_le_mul_of_nonneg_right hexp1
          (mul_nonneg hhk_pos.le (add_nonneg (norm_nonneg _) (norm_nonneg _)))
      _ ≤ h k * ε := by rw [one_mul]; exact mul_le_mul_of_nonneg_left hrem_lt.le hhk_pos.le
      _ = ε * h k := mul_comm _ _
  have hmul_φ := mul_le_mul_of_nonneg_left hφ_le (Real.exp_pos (-(L : ℝ) * (s + h k))).le
  linarith [mul_add (Real.exp (-(L : ℝ) * (s + h k)))
    ((1 + (L : ℝ) * h k) * infDist y S_loc) (h k * rem k)]

/-- **Open-domain locally Lipschitz Nagumo viability theorem**: on a proper real normed space `E`,
if `Ω` is open, `S ⊆ E` is relatively closed in `Ω` (`∀ z ∈ Ω, z ∈ closure S → z ∈ S`), and `v` is
locally Lipschitz on `Ω` with `v x ∈ tangentConeAt ℝ≥0 S x` for all `x ∈ S`, then every local
forward ODE solution in `Ω` starting at `x₀ ∈ S` remains in `S` on `[0, T]`. -/
theorem nagumo_viability_locallyLipschitzOn [ProperSpace E] {Ω S : Set E} {v : E → E}
    (hΩ : IsOpen Ω) (hS_rel : ∀ z ∈ Ω, z ∈ closure S → z ∈ S)
    (hv : LocallyLipschitzOn Ω v) (htan : ∀ x ∈ S, v x ∈ tangentConeAt ℝ≥0 S x)
    {x₀ : E} (hx₀ : x₀ ∈ S) {T : ℝ} {γ : ℝ → E} (hγ : IsLocalForwardODESol v Ω x₀ T γ) :
    ∀ t ∈ Icc 0 T, γ t ∈ S := by
  rcases hγ.nonneg.eq_or_lt with rfl | hT_pos
  · intro t ht; rw [le_antisymm ht.2 ht.1, hγ.apply_zero]; exact hx₀
  let K : Set E := γ '' Icc 0 T
  have hK_comp : IsCompact K := isCompact_Icc.image_of_continuousOn hγ.continuousOn
  have hK_sub : K ⊆ Ω := by rintro _ ⟨t, ht, rfl⟩; exact hγ.mem_domain ht
  obtain ⟨R, hR_pos, hR_sub⟩ := hK_comp.exists_cthickening_subset_open hΩ hK_sub
  let r : ℝ := R / 3
  have hr_pos : 0 < r := by positivity
  let U : Set E := cthickening (3 * r) K
  have hU_sub : U ⊆ Ω := by dsimp [U]; rwa [show 3 * r = R by dsimp [r]; ring]
  have hU_comp : IsCompact U :=
    Metric.isCompact_of_isClosed_isBounded isClosed_cthickening hK_comp.isBounded.cthickening
  obtain ⟨L, hL⟩ := (hv.mono hU_sub).exists_lipschitzOnWith_of_compact hU_comp
  let A : Set ℝ := {t ∈ Icc 0 T | ∀ s ∈ Icc 0 t, γ s ∈ S}
  have h0A : (0 : ℝ) ∈ A := ⟨⟨le_rfl, hT_pos.le⟩, fun s hs ↦ by
    rw [le_antisymm hs.2 hs.1, hγ.apply_zero]; exact hx₀⟩
  have hA_ne : A.Nonempty := ⟨0, h0A⟩
  have hA_bdd : BddAbove A := ⟨T, fun _ ht ↦ ht.1.2⟩
  let tstar : ℝ := sSup A
  have htstar_Icc : tstar ∈ Icc 0 T := ⟨le_csSup hA_bdd h0A, csSup_le hA_ne fun _ ht ↦ ht.1.2⟩
  have htstar_before : ∀ s ∈ Ico 0 tstar, γ s ∈ S := fun s hs ↦ by
    obtain ⟨u, huA, hsu⟩ := exists_lt_of_lt_csSup hA_ne hs.2; exact huA.2 s ⟨hs.1, hsu.le⟩
  have hγ_tstar_S : γ tstar ∈ S := by
    rcases htstar_Icc.1.eq_or_lt with heq | hpos
    · rw [← heq, hγ.apply_zero]; exact hx₀
    · refine hS_rel (γ tstar) (hγ.mem_domain htstar_Icc) ?_
      have hne : (𝓝[Ico 0 tstar] tstar).NeBot := by
        rw [nhdsWithin_Ico_eq_nhdsLT hpos]; infer_instance
      exact isClosed_closure.mem_of_tendsto
        ((hγ.continuousOn tstar htstar_Icc).mono fun _ (hs : _ ∈ Ico 0 tstar) ↦
          ⟨hs.1, hs.2.le.trans htstar_Icc.2⟩)
        (eventually_nhdsWithin_of_forall fun s hs ↦ subset_closure (htstar_before s hs))
  have htstar_A : tstar ∈ A := ⟨htstar_Icc, fun s hs ↦
    hs.2.lt_or_eq.elim (fun hlt ↦ htstar_before s ⟨hs.1, hlt⟩) (fun heq ↦ heq ▸ hγ_tstar_S)⟩
  have htstar_eq : tstar = T := by
    by_contra hne
    have htstar_lt : tstar < T := lt_of_le_of_ne htstar_Icc.2 hne
    obtain ⟨δ₁, hδ₁_pos, hδ₁_ball⟩ :=
      Metric.continuousWithinAt_iff.mp (hγ.continuousOn tstar htstar_Icc) r hr_pos
    let δ : ℝ := min (T - tstar) (δ₁ / 2)
    have htstar_δ_le : tstar + δ ≤ T := by have : δ ≤ T - tstar := min_le_left _ _; linarith
    have hγ_near : ∀ s ∈ Icc 0 δ, dist (γ (tstar + s)) (γ tstar) < r := fun s hs ↦ by
      refine hδ₁_ball ⟨by linarith [htstar_Icc.1, hs.1], by linarith [hs.2]⟩ ?_
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_nonneg hs.1]
      have : δ ≤ δ₁ / 2 := min_le_right _ _; linarith [hs.2]
    let S_loc : Set E := S ∩ closedBall (γ tstar) (2 * r)
    have h_tstar_Sloc : γ tstar ∈ S_loc := ⟨hγ_tstar_S, mem_closedBall_self (by positivity)⟩
    have hSloc_ne : S_loc.Nonempty := ⟨γ tstar, h_tstar_Sloc⟩
    have h_tstar_K : γ tstar ∈ K := ⟨tstar, htstar_Icc, rfl⟩
    have hball_U : closedBall (γ tstar) (2 * r) ⊆ U :=
      (closedBall_subset_closedBall (by linarith)).trans
        (closedBall_subset_cthickening h_tstar_K (3 * r))
    have hSloc_closed : IsClosed S_loc := closure_subset_iff_isClosed.mp fun z hz ↦ by
      have hz_ball : z ∈ closedBall (γ tstar) (2 * r) :=
        isClosed_closedBall.closure_subset_iff.mpr inter_subset_right hz
      exact ⟨hS_rel z (hU_sub (hball_U hz_ball)) (closure_mono inter_subset_left hz), hz_ball⟩
    let g : ℝ → ℝ := fun s ↦ Real.exp (-(L : ℝ) * s) * infDist (γ (tstar + s)) S_loc
    have hg_cont : ContinuousOn g (Icc 0 δ) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
        ((continuous_infDist_pt S_loc).comp_continuousOn <|
          hγ.continuousOn.comp (continuousOn_const.add continuousOn_id) fun s hs ↦
            ⟨by linarith [htstar_Icc.1, hs.1], by linarith [hs.2]⟩)
    have hdini : ∀ s ∈ Ico 0 δ, ∀ ε > 0, ∀ η > 0, ∃ h ∈ Ioo 0 η, g (s + h) ≤ g s + ε * h := by
      intro s hs ε hε η hη
      refine exp_dini_step_of_lipschitzOn hSloc_closed hSloc_ne
        (inter_subset_right.trans hball_U) hL hs.1
        (hball_U (ball_subset_closedBall
          (mem_ball.mpr ((hγ_near s ⟨hs.1, hs.2.le⟩).trans (by linarith)))))
        ((hγ.hasDerivWithinAt_Ici ⟨by linarith [htstar_Icc.1, hs.1], by linarith [hs.2]⟩).mono
          Ioi_subset_Ici_self)
        (fun p hpSloc hp_dist ↦ mem_tangentConeAt_inter_closedBall ?_ (htan p hpSloc.1)) hε hη
      have h1 : dist (γ (tstar + s)) p < r := by
        rw [hp_dist]
        exact (infDist_le_dist_of_mem h_tstar_Sloc).trans_lt (hγ_near s ⟨hs.1, hs.2.le⟩)
      calc dist p (γ tstar) ≤ dist p (γ (tstar + s)) + dist (γ (tstar + s)) (γ tstar) :=
            dist_triangle _ _ _
        _ < r + r := add_lt_add (by rwa [dist_comm]) (hγ_near s ⟨hs.1, hs.2.le⟩)
        _ = 2 * r := by ring
    have hg0 : g 0 = 0 := by
      simp only [g, mul_zero, Real.exp_zero, add_zero, infDist_zero_of_mem h_tstar_Sloc]
    have hstay_δ : ∀ s ∈ Icc 0 δ, γ (tstar + s) ∈ S := fun s hs ↦
      ((hSloc_closed.mem_iff_infDist_zero hSloc_ne).mpr (le_antisymm
        (nonpos_of_mul_nonpos_right (hg0 ▸ le_of_lower_dini_nonpos hg_cont hdini s hs)
          (Real.exp_pos _)) infDist_nonneg)).1
    have hδ_pos : 0 < δ := lt_min (sub_pos.mpr htstar_lt) (half_pos hδ₁_pos)
    have hmem_ext : tstar + δ ∈ A := ⟨⟨by linarith [htstar_Icc.1], htstar_δ_le⟩, fun u hu ↦ by
      by_cases hle : u ≤ tstar
      · exact htstar_A.2 u ⟨hu.1, hle⟩
      · simpa only [add_sub_cancel] using hstay_δ (u - tstar) ⟨by linarith, by linarith [hu.2]⟩⟩
    linarith [le_csSup hA_bdd hmem_ext]
  exact htstar_eq ▸ htstar_A.2

/-- **Global forward invariance on open domains**: on a proper real normed space `E`, if `Ω` is
open, `S` is relatively closed in `Ω`, and `v` is locally Lipschitz on `Ω` with
`v x ∈ tangentConeAt ℝ≥0 S x` for all `x ∈ S`, then `IsForwardInvariantOn v Ω S`. -/
theorem isForwardInvariantOn_of_locallyLipschitzOn_tangentConeAt [ProperSpace E]
    {Ω S : Set E} {v : E → E}
    (hΩ : IsOpen Ω) (hS_rel : ∀ z ∈ Ω, z ∈ closure S → z ∈ S)
    (hv : LocallyLipschitzOn Ω v) (htan : ∀ x ∈ S, v x ∈ tangentConeAt ℝ≥0 S x) :
    IsForwardInvariantOn v Ω S :=
  isForwardInvariantOn_iff.mpr fun _ hx₀ _ hγ t ht ↦
    nagumo_viability_locallyLipschitzOn hΩ hS_rel hv htan hx₀ (hγ.restrict_Icc ht) t
      ⟨ht, le_rfl⟩

end LocallyLipschitzNagumo

section SuperlevelNagumo

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma tendsto_slope_comp_ray {h : E → ℝ} {x v : E} (hdiff : DifferentiableAt ℝ h x) :
    Tendsto (slope (fun t : ℝ ↦ h (x + t • v)) 0) (𝓝[>] 0) (𝓝 (fderiv ℝ h x v)) := by
  have hc : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
  have hf : HasFDerivAt h (fderiv ℝ h x) (x + (0 : ℝ) • v) := by
    simpa only [zero_smul, add_zero] using hdiff.hasFDerivAt
  have h1 := hasDerivWithinAt_iff_tendsto_slope.mp
    ((hf.comp_hasDerivAt 0 hc).hasDerivWithinAt (s := Ioi 0))
  rwa [show Ioi (0 : ℝ) \ {0} = Ioi 0 by ext t; simp] at h1

private lemma fderiv_nonneg_of_mem_tangentConeAt_superlevel {Ω : Set E} {h : E → ℝ} {x w : E}
    (hx0 : h x = 0) (hdiff : DifferentiableAt ℝ h x)
    (hw : w ∈ tangentConeAt ℝ≥0 {z ∈ Ω | 0 ≤ h z} x) :
    0 ≤ fderiv ℝ h x w := by
  rcases mem_tangentConeAt_nnreal_iff_seq.mp hw with ⟨t, y, ht_pos, ht0, hyS, hlim⟩
  have hy_lim := tendsto_pt_of_inv_smul_sub ht_pos ht0 hlim
  have hrem : Tendsto (fun k ↦ (t k)⁻¹ * (h (y k) - h x - fderiv ℝ h x (y k - x)))
      atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    let M : ℝ := ‖w‖ + 1
    have hM_pos : 0 < M := by positivity
    have hsmall := (hdiff.hasFDerivAt.isLittleO.comp_tendsto hy_lim).bound (div_pos hε hM_pos)
    have hnorm_bdd : ∀ᶠ k in atTop, ‖(t k)⁻¹ • (y k - x)‖ < M :=
      hlim.norm.eventually (gt_mem_nhds (by dsimp [M]; linarith))
    filter_upwards [hsmall, hnorm_bdd] with k hk₁ hk₂
    rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos (inv_pos.mpr (ht_pos k))]
    have hk₁' : |h (y k) - h x - fderiv ℝ h x (y k - x)| ≤ (ε / M) * ‖y k - x‖ := by
      simpa only [Function.comp_def, Real.norm_eq_abs] using hk₁
    calc (t k)⁻¹ * |h (y k) - h x - fderiv ℝ h x (y k - x)|
        ≤ (t k)⁻¹ * ((ε / M) * ‖y k - x‖) :=
          mul_le_mul_of_nonneg_left hk₁' (inv_nonneg.mpr (ht_pos k).le)
      _ = (ε / M) * ‖(t k)⁻¹ • (y k - x)‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (ht_pos k))]; ring
      _ < (ε / M) * M := mul_lt_mul_of_pos_left hk₂ (div_pos hε hM_pos)
      _ = ε := div_mul_cancel₀ ε hM_pos.ne'
  have hlin : Tendsto (fun k ↦ fderiv ℝ h x ((t k)⁻¹ • (y k - x))) atTop (𝓝 (fderiv ℝ h x w)) :=
    (fderiv ℝ h x).continuous.continuousAt.tendsto.comp hlim
  have htot : Tendsto (fun k ↦ (t k)⁻¹ * h (y k)) atTop (𝓝 (fderiv ℝ h x w)) := by
    have hsum : Tendsto (fun k ↦ fderiv ℝ h x ((t k)⁻¹ • (y k - x)) +
        (t k)⁻¹ * (h (y k) - h x - fderiv ℝ h x (y k - x))) atTop (𝓝 (fderiv ℝ h x w)) := by
      simpa only [add_zero] using hlin.add hrem
    exact hsum.congr fun k ↦ by rw [hx0, sub_zero, map_smul, smul_eq_mul]; ring
  exact ge_of_tendsto' htot fun k ↦ mul_nonneg (inv_nonneg.mpr (ht_pos k).le) (hyS k).2

/-- **Regular superlevel-set Bouligand tangent cone**: at a boundary point `x ∈ Ω` with `h x = 0`,
`DifferentiableAt ℝ h x`, and `fderiv ℝ h x ≠ 0` inside an open set `Ω`, the Bouligand tangent cone
to `{z ∈ Ω | 0 ≤ h z}` is the closed half-space `{w | 0 ≤ fderiv ℝ h x w}`. -/
theorem mem_tangentConeAt_superlevel_iff_fderiv_nonneg {Ω : Set E} {h : E → ℝ} {x w : E}
    (hΩ : IsOpen Ω) (hx : x ∈ Ω) (hx0 : h x = 0)
    (hdiff : DifferentiableAt ℝ h x) (hreg : fderiv ℝ h x ≠ 0) :
    w ∈ tangentConeAt ℝ≥0 {z ∈ Ω | 0 ≤ h z} x ↔ 0 ≤ fderiv ℝ h x w := by
  let S : Set E := {z ∈ Ω | 0 ≤ h z}
  refine ⟨fderiv_nonneg_of_mem_tangentConeAt_superlevel hx0 hdiff, fun hw ↦ ?_⟩
  obtain ⟨e₀, he₀⟩ := DFunLike.ne_iff.mp hreg
  change fderiv ℝ h x e₀ ≠ 0 at he₀
  let u : E := (fderiv ℝ h x e₀)⁻¹ • e₀
  have hu : fderiv ℝ h x u = 1 := by simp only [u, map_smul, smul_eq_mul, inv_mul_cancel₀ he₀]
  have hstrict : ∀ v : E, 0 < fderiv ℝ h x v → v ∈ tangentConeAt ℝ≥0 S x := fun v hv ↦ by
    have hpos_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ h (x + t • v) := by
      filter_upwards [self_mem_nhdsWithin,
        (tendsto_slope_comp_ray hdiff).eventually (lt_mem_nhds hv)] with t ht hst
      simp only [slope_def_field, zero_smul, add_zero, hx0, sub_zero] at hst
      exact ((div_pos_iff_of_pos_right (mem_Ioi.mp ht)).mp hst).le
    have hcont_ray : Continuous (fun t : ℝ ↦ x + t • v) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hΩ_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), x + t • v ∈ Ω :=
      (hcont_ray.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
        (by simpa using hΩ.mem_nhds hx)
    have hseq : Tendsto (fun k : ℕ ↦ (1 : ℝ) / (k + 1 : ℝ)) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        tendsto_one_div_add_atTop_nhds_zero_nat (.of_forall fun _ ↦ mem_Ioi.mpr (by positivity))
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hseq.eventually (hΩ_ev.and hpos_ev))
    refine mem_tangentConeAt_nnreal_iff_seq.mpr
      ⟨fun k ↦ (1 : ℝ) / (k + N + 1 : ℝ), fun k ↦ x + ((1 : ℝ) / (k + N + 1 : ℝ)) • v,
        fun _ ↦ by positivity,
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat N)).congr
          (fun k ↦ by change 1 / (((k + N : ℕ) : ℝ) + 1) = _; push_cast; ring),
        fun k ↦ by
          have hk := hN (k + N) (Nat.le_add_left N k)
          have heq : ((k + N : ℕ) : ℝ) + 1 = (k : ℝ) + (N : ℝ) + 1 := by push_cast; ring
          exact ⟨by simpa only [heq] using hk.1, by simpa only [heq] using hk.2⟩,
        tendsto_const_nhds.congr fun k ↦ ?_⟩
    have hpos : (0 : ℝ) < (1 : ℝ) / (k + N + 1 : ℝ) := by positivity
    rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]
  have hv_mem : ∀ m : ℕ, w + ((1 : ℝ) / (m + 1 : ℝ)) • u ∈ tangentConeAt ℝ≥0 S x := fun m ↦
    hstrict _ (by
      rw [map_add, map_smul, smul_eq_mul, hu, mul_one]
      have : 0 < (1 : ℝ) / (m + 1 : ℝ) := by positivity
      linarith)
  have h0_lim : Tendsto (fun m : ℕ ↦ ((1 : ℝ) / (m + 1 : ℝ)) • u) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.smul_const u).trans (by simp)
  have hv_lim : Tendsto (fun m : ℕ ↦ w + ((1 : ℝ) / (m + 1 : ℝ)) • u) atTop (𝓝 w) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := w)).add h0_lim
  exact (isClosed_tangentConeAt S x).mem_of_tendsto hv_lim (.of_forall hv_mem)

omit [NormedSpace ℝ E] in
private lemma superlevel_rel_closed {Ω : Set E} {h : E → ℝ} (hh_cont : ContinuousOn h Ω) :
    ∀ z ∈ Ω, z ∈ closure {y ∈ Ω | 0 ≤ h y} → z ∈ {y ∈ Ω | 0 ≤ h y} := fun z hzΩ hzcl ↦ by
  refine ⟨hzΩ, le_of_forall_pos_lt_add fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp (hh_cont z hzΩ) ε hε
  obtain ⟨y, hyS, hyz⟩ := Metric.mem_closure_iff.mp hzcl δ hδ_pos
  have hdist : |h y - h z| < ε := by simpa only [Real.dist_eq] using hδ hyS.1 (by rwa [dist_comm])
  linarith [hyS.2, (abs_lt.mp hdist).2]

/-- **Relative frontier of a regular superlevel set**: if `Ω` is open, `h` is differentiable on `Ω`,
and `fderiv ℝ h x ≠ 0` whenever `x ∈ Ω` and `h x = 0`, then `Ω ∩ frontier {z ∈ Ω | 0 ≤ h z}`
coincides with the zero locus `{x ∈ Ω | h x = 0}`. -/
theorem inter_frontier_superlevel_eq_zero_locus {Ω : Set E} {h : E → ℝ}
    (hΩ : IsOpen Ω) (hdiff : ∀ x ∈ Ω, DifferentiableAt ℝ h x)
    (hreg : ∀ x ∈ Ω, h x = 0 → fderiv ℝ h x ≠ 0) :
    Ω ∩ frontier {z ∈ Ω | 0 ≤ h z} = {x ∈ Ω | h x = 0} := by
  let S : Set E := {z ∈ Ω | 0 ≤ h z}
  have hh_cont : ContinuousOn h Ω := fun x hx ↦ (hdiff x hx).continuousAt.continuousWithinAt
  ext x
  refine ⟨fun ⟨hxΩ, hxcl, hxint⟩ ↦ ⟨hxΩ, ?_⟩,
    fun ⟨hxΩ, hx0⟩ ↦ ⟨hxΩ, subset_closure ⟨hxΩ, hx0.ge⟩, ?_⟩⟩
  · refine le_antisymm (not_lt.mp fun hpos ↦ hxint ?_) (superlevel_rel_closed hh_cont x hxΩ hxcl).2
    exact mem_interior_iff_mem_nhds.mpr <| Filter.mem_of_superset
      (inter_mem (hΩ.mem_nhds hxΩ)
        ((hdiff x hxΩ).continuousAt.preimage_mem_nhds (Ioi_mem_nhds hpos)))
      fun z hz ↦ ⟨hz.1, (mem_Ioi.mp hz.2).le⟩
  · intro hxint
    obtain ⟨e₀, he₀⟩ := DFunLike.ne_iff.mp (hreg x hxΩ hx0)
    change fderiv ℝ h x e₀ ≠ 0 at he₀
    let w : E := -((fderiv ℝ h x e₀)⁻¹ • e₀)
    have hw_neg : fderiv ℝ h x w < 0 := by
      simp only [w, map_neg, map_smul, smul_eq_mul, inv_mul_cancel₀ he₀]; norm_num
    have hneg_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), h (x + t • w) < 0 := by
      filter_upwards [self_mem_nhdsWithin,
        (tendsto_slope_comp_ray (hdiff x hxΩ)).eventually (gt_mem_nhds hw_neg)] with t ht hst
      simp only [slope_def_field, zero_smul, add_zero, hx0, sub_zero] at hst
      have hlt : h (x + t • w) < 0 * t := (div_lt_iff₀ (mem_Ioi.mp ht)).mp hst
      linarith
    have hcont_ray : Continuous (fun t : ℝ ↦ x + t • w) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hS_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), x + t • w ∈ S :=
      (hcont_ray.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
        (by simpa using mem_interior_iff_mem_nhds.mp hxint)
    obtain ⟨t, ht_neg, ht_S⟩ := (hneg_ev.and hS_ev).exists
    linarith [ht_S.2]

/-- **Local forward-invariance Nagumo `iff` for regular superlevel sets (zero-locus form)**: on a
proper real normed space `E` with open `Ω`, `LocallyLipschitzOn Ω v`, `DifferentiableAt ℝ h` on `Ω`,
and `fderiv ℝ h x ≠ 0` whenever `x ∈ Ω` and `h x = 0`, all local forward ODE solutions in `Ω`
starting in `{z ∈ Ω | 0 ≤ h z}` remain in `{z ∈ Ω | 0 ≤ h z}` if and only if `0 ≤ lieDeriv v h x`
for every `x ∈ Ω` with `h x = 0`. -/
theorem localForwardInvariant_superlevel_iff_lieDeriv_nonneg [ProperSpace E]
    {Ω : Set E} {v : E → E} {h : E → ℝ}
    (hΩ : IsOpen Ω) (hv : LocallyLipschitzOn Ω v)
    (hdiff : ∀ x ∈ Ω, DifferentiableAt ℝ h x)
    (hreg : ∀ x ∈ Ω, h x = 0 → fderiv ℝ h x ≠ 0) :
    (∀ x₀ ∈ {z ∈ Ω | 0 ≤ h z}, ∀ T γ,
      IsLocalForwardODESol v Ω x₀ T γ → ∀ t ∈ Icc 0 T, γ t ∈ {z ∈ Ω | 0 ≤ h z}) ↔
      ∀ x ∈ Ω, h x = 0 → 0 ≤ lieDeriv v h x := by
  constructor
  · intro hinv x hxΩ hx0
    obtain ⟨δ, hδ, γ, hγ⟩ := exists_localForwardODESol hΩ hv hxΩ
    have hicc : Icc 0 δ ∈ 𝓝[≥] (0 : ℝ) :=
      mem_of_superset (inter_mem_nhdsWithin (Ici 0) (Iio_mem_nhds hδ))
        fun _ ht ↦ ⟨ht.1, ht.2.le⟩
    have hmem : ∀ᶠ t in 𝓝[≥] (0 : ℝ), γ t ∈ {z ∈ Ω | 0 ≤ h z} :=
      Filter.mem_of_superset hicc (fun t ht ↦ hinv x ⟨hxΩ, hx0.ge⟩ δ γ hγ t ht)
    have hderiv0 : HasDerivWithinAt γ (v x) (Ici 0) 0 := by
      simpa only [hγ.apply_zero] using hγ.hasDerivWithinAt_Ici ⟨le_rfl, hδ⟩
    exact fderiv_nonneg_of_mem_tangentConeAt_superlevel hx0 (hdiff x hxΩ)
      (hasDerivWithinAt_mem_tangentConeAt hγ.apply_zero hderiv0 hmem)
  · intro hlie x₀ hx₀ T γ hγ
    have hh_cont : ContinuousOn h Ω := fun x hx ↦ (hdiff x hx).continuousAt.continuousWithinAt
    refine nagumo_viability_locallyLipschitzOn (S := {z ∈ Ω | 0 ≤ h z}) hΩ
      (superlevel_rel_closed hh_cont) hv (fun x hx ↦ ?_) hx₀ hγ
    rcases hx.2.eq_or_lt with hx0 | hxpos
    · exact (mem_tangentConeAt_superlevel_iff_fderiv_nonneg hΩ hx.1 hx0.symm
        (hdiff x hx.1) (hreg x hx.1 hx0.symm)).mpr (hlie x hx.1 hx0.symm)
    · have hxint : x ∈ interior {z ∈ Ω | 0 ≤ h z} := mem_interior_iff_mem_nhds.mpr <|
        Filter.mem_of_superset (inter_mem (hΩ.mem_nhds hx.1)
          ((hdiff x hx.1).continuousAt.preimage_mem_nhds (Ioi_mem_nhds hxpos)))
          fun z hz ↦ ⟨hz.1, (mem_Ioi.mp hz.2).le⟩
      rw [tangentConeAt_eq_univ_of_mem_interior hxint]; trivial

/-- **Local forward-invariance Nagumo `iff` for regular superlevel sets (relative-frontier form)**:
under the hypotheses of `ODE.localForwardInvariant_superlevel_iff_lieDeriv_nonneg`, local forward
invariance of `{z ∈ Ω | 0 ≤ h z}` in `Ω` is equivalent to `0 ≤ lieDeriv v h x` on
`Ω ∩ frontier {z ∈ Ω | 0 ≤ h z}`. -/
theorem localForwardInvariant_superlevel_iff_frontier_lieDeriv_nonneg [ProperSpace E]
    {Ω : Set E} {v : E → E} {h : E → ℝ}
    (hΩ : IsOpen Ω) (hv : LocallyLipschitzOn Ω v)
    (hdiff : ∀ x ∈ Ω, DifferentiableAt ℝ h x)
    (hreg : ∀ x ∈ Ω, h x = 0 → fderiv ℝ h x ≠ 0) :
    (∀ x₀ ∈ {z ∈ Ω | 0 ≤ h z}, ∀ T γ,
      IsLocalForwardODESol v Ω x₀ T γ → ∀ t ∈ Icc 0 T, γ t ∈ {z ∈ Ω | 0 ≤ h z}) ↔
      ∀ x ∈ Ω ∩ frontier {z ∈ Ω | 0 ≤ h z}, 0 ≤ lieDeriv v h x := by
  rw [localForwardInvariant_superlevel_iff_lieDeriv_nonneg hΩ hv hdiff hreg,
    inter_frontier_superlevel_eq_zero_locus hΩ hdiff hreg]
  exact ⟨fun h x hx ↦ h x hx.1 hx.2, fun h x hxΩ hx0 ↦ h x ⟨hxΩ, hx0⟩⟩

/-- **Global forward-invariance Nagumo `iff` for regular superlevel sets (zero-locus form)**: on a
proper real normed space `E` with open `Ω`, `LocallyLipschitzOn Ω v`, `DifferentiableAt ℝ h` on `Ω`,
`fderiv ℝ h x ≠ 0` whenever `x ∈ Ω` and `h x = 0`, and global forward solution existence from every
`x₀ ∈ {z ∈ Ω | 0 ≤ h z}`, `IsForwardInvariantOn v Ω {z ∈ Ω | 0 ≤ h z}` holds if and only if
`0 ≤ lieDeriv v h x` for all `x ∈ Ω` with `h x = 0`. -/
theorem isForwardInvariantOn_superlevel_iff_lieDeriv_nonneg [ProperSpace E]
    {Ω : Set E} {v : E → E} {h : E → ℝ}
    (hΩ : IsOpen Ω) (hv : LocallyLipschitzOn Ω v)
    (hdiff : ∀ x ∈ Ω, DifferentiableAt ℝ h x)
    (hreg : ∀ x ∈ Ω, h x = 0 → fderiv ℝ h x ≠ 0)
    (hex : ∀ x₀ ∈ {z ∈ Ω | 0 ≤ h z}, ∃ γ, IsGlobalForwardODESol v Ω x₀ γ) :
    IsForwardInvariantOn v Ω {z ∈ Ω | 0 ≤ h z} ↔
      ∀ x ∈ Ω, h x = 0 → 0 ≤ lieDeriv v h x := by
  constructor
  · intro hinv x hxΩ hx0
    obtain ⟨γ, hγ⟩ := hex x ⟨hxΩ, hx0.ge⟩
    have hmem : ∀ᶠ t in 𝓝[≥] (0 : ℝ), γ t ∈ {z ∈ Ω | 0 ≤ h z} := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact isForwardInvariantOn_iff.mp hinv x ⟨hxΩ, hx0.ge⟩ γ hγ t ht
    have hderiv0 : HasDerivWithinAt γ (v x) (Ici 0) 0 := by
      simpa only [hγ.apply_zero] using hγ.hasDerivWithinAt le_rfl
    exact fderiv_nonneg_of_mem_tangentConeAt_superlevel hx0 (hdiff x hxΩ)
      (hasDerivWithinAt_mem_tangentConeAt hγ.apply_zero hderiv0 hmem)
  · intro hlie
    exact isForwardInvariantOn_iff.mpr fun x₀ hx₀ γ hγ t ht ↦
      (localForwardInvariant_superlevel_iff_lieDeriv_nonneg hΩ hv hdiff hreg).mpr hlie
        x₀ hx₀ t γ (hγ.restrict_Icc ht) t ⟨ht, le_rfl⟩

/-- **Global forward-invariance Nagumo `iff` for regular superlevel sets (relative-frontier form)**:
under the hypotheses of `ODE.isForwardInvariantOn_superlevel_iff_lieDeriv_nonneg`,
`IsForwardInvariantOn v Ω {z ∈ Ω | 0 ≤ h z}` is equivalent to `0 ≤ lieDeriv v h x` on
`Ω ∩ frontier {z ∈ Ω | 0 ≤ h z}`. -/
theorem isForwardInvariantOn_superlevel_iff_frontier_lieDeriv_nonneg [ProperSpace E]
    {Ω : Set E} {v : E → E} {h : E → ℝ}
    (hΩ : IsOpen Ω) (hv : LocallyLipschitzOn Ω v)
    (hdiff : ∀ x ∈ Ω, DifferentiableAt ℝ h x)
    (hreg : ∀ x ∈ Ω, h x = 0 → fderiv ℝ h x ≠ 0)
    (hex : ∀ x₀ ∈ {z ∈ Ω | 0 ≤ h z}, ∃ γ, IsGlobalForwardODESol v Ω x₀ γ) :
    IsForwardInvariantOn v Ω {z ∈ Ω | 0 ≤ h z} ↔
      ∀ x ∈ Ω ∩ frontier {z ∈ Ω | 0 ≤ h z}, 0 ≤ lieDeriv v h x := by
  rw [isForwardInvariantOn_superlevel_iff_lieDeriv_nonneg hΩ hv hdiff hreg hex,
    inter_frontier_superlevel_eq_zero_locus hΩ hdiff hreg]
  exact ⟨fun h x hx ↦ h x hx.1 hx.2, fun h x hxΩ hx0 ↦ h x ⟨hxΩ, hx0⟩⟩

/-- **Sharpness of boundary regularity (`fderiv ℝ h x ≠ 0`)**: on `E = ℝ`, `v x = 1`,
`h x = -x ^ 3`, and `S = {x | 0 ≤ h x}`, `h` is smooth, `v` is `0`-Lipschitz with globally unique
trajectories, `frontier S = {x | h x = 0}` and `interior S = {x | 0 < h x}`, and
`0 ≤ lieDeriv v h x` whenever `h x = 0`, yet `S` is not forward-invariant under `v`. -/
theorem nagumo_superlevel_regularity_sharp :
    let v : ℝ → ℝ := fun _ ↦ 1
    let h : ℝ → ℝ := fun x ↦ -x ^ 3
    let S : Set ℝ := {x : ℝ | 0 ≤ h x}
    ContDiff ℝ ⊤ h ∧ LipschitzWith 0 v ∧
      frontier S = {x | h x = 0} ∧ interior S = {x | 0 < h x} ∧
      (∀ x₀ : ℝ, ∃! γ : ℝ → ℝ, (∀ t, HasDerivAt γ (v (γ t)) t) ∧ γ 0 = x₀) ∧
      (∀ x, h x = 0 → 0 ≤ lieDeriv v h x) ∧ ¬ IsForwardInvariant v S := by
  dsimp only
  have hcube : IsExtendedClassKInf (fun x : ℝ ↦ x ^ 3) :=
    isExtendedClassKInf_odd_pow ⟨1, by ring⟩
  have hS_eq : {x : ℝ | 0 ≤ -x ^ 3} = Iic 0 := by
    ext x; simp only [mem_ofPred_eq, mem_Iic, Left.nonneg_neg_iff, hcube.nonpos_iff]
  have hzero_eq : {x : ℝ | -x ^ 3 = 0} = {0} := by
    ext x; simp only [mem_ofPred_eq, mem_singleton_iff, neg_eq_zero, hcube.eq_zero_iff]
  have hpos_eq : {x : ℝ | 0 < -x ^ 3} = Iio 0 := by
    ext x; simp only [mem_ofPred_eq, mem_Iio, Left.neg_pos_iff, hcube.neg_iff]
  refine ⟨(contDiff_id.pow 3).neg, LipschitzWith.const 1,
    by rw [hS_eq, hzero_eq, frontier_Iic], by rw [hS_eq, hpos_eq, interior_Iic], ?_, ?_, ?_⟩
  · intro x₀
    refine ⟨fun t ↦ x₀ + t, ⟨fun t ↦ (hasDerivAt_id' t).const_add x₀, add_zero x₀⟩, fun γ hγ ↦ ?_⟩
    funext t
    have hconst := is_const_of_deriv_eq_zero (f := fun s ↦ γ s - (x₀ + s))
      (fun s ↦ ((hγ.1 s).fun_sub ((hasDerivAt_id' s).const_add x₀)).differentiableAt)
      (fun s ↦ by
        simpa only [sub_self] using ((hγ.1 s).fun_sub ((hasDerivAt_id' s).const_add x₀)).deriv) t 0
    linarith [hconst, hγ.2]
  · intro x hx0
    obtain rfl : x = 0 := by
      simpa only [mem_ofPred_eq, mem_singleton_iff] using (Set.ext_iff.mp hzero_eq x).mp hx0
    have hd : HasDerivAt (fun z : ℝ ↦ -z ^ 3) 0 0 := by
      simpa using ((hasDerivAt_pow 3 (0 : ℝ)).fun_neg)
    rw [lieDeriv_apply, hd.hasFDerivAt.fderiv]; simp
  · intro hinv
    have hsol : IsGlobalForwardODESol (fun _ : ℝ ↦ (1 : ℝ)) univ 0 id :=
      isGlobalForwardODESol_iff.mpr ⟨rfl, fun _ _ ↦ mem_univ _,
        fun t _ ↦ (hasDerivAt_id t).hasDerivWithinAt⟩
    have hmem := isForwardInvariant_iff.mp hinv 0 (by norm_num) id hsol 1 zero_le_one
    norm_num at hmem

end SuperlevelNagumo

/-! ## 3. Zeroing Control Barrier Functions and Hilbert-Space CBF Quadratic Programs -/

section ScalarBarrierComparison

/-- **Minimum-point sign-preservation principle**: if `φ : ℝ → ℝ` is continuous on `[0, T]` with
`0 ≤ φ 0`, `α : ℝ → ℝ` satisfies `α r < 0` for all `r < 0`, and at every `t ∈ (0, T]` where
`φ t < 0` there exists `d ≥ -α (φ t)` with `HasDerivWithinAt φ d (Icc 0 T) t`, then `0 ≤ φ t` for
all `t ∈ [0, T]`. -/
theorem nonneg_of_hasDerivWithinAt_ge_neg {φ α : ℝ → ℝ} {T : ℝ}
    (hφ_cont : ContinuousOn φ (Icc 0 T)) (hφ0 : 0 ≤ φ 0) (hα_neg : ∀ r < 0, α r < 0)
    (hderiv : ∀ t ∈ Ioc 0 T, φ t < 0 → ∃ d : ℝ, HasDerivWithinAt φ d (Icc 0 T) t ∧ -α (φ t) ≤ d) :
    ∀ t ∈ Icc 0 T, 0 ≤ φ t := by
  intro t₁ ht₁; by_contra hnot
  obtain ⟨tmin, htmin_Icc, htmin_min⟩ := isCompact_Icc.exists_isMinOn ⟨0, le_rfl, ht₁.1⟩
    (hφ_cont.mono (Icc_subset_Icc_right ht₁.2))
  have hφ_tmin_neg : φ tmin < 0 := (htmin_min ⟨ht₁.1, le_rfl⟩).trans_lt (not_le.mp hnot)
  have htmin_pos : 0 < tmin := lt_of_le_of_ne htmin_Icc.1 fun h0 ↦ by
    linarith [h0 ▸ hφ0, hφ_tmin_neg]
  have htmin_le_T : tmin ≤ T := htmin_Icc.2.trans ht₁.2
  obtain ⟨d, hd, hd_ge⟩ := hderiv tmin ⟨htmin_pos, htmin_le_T⟩ hφ_tmin_neg
  have hd_pos : 0 < d := (neg_pos.mpr (hα_neg (φ tmin) hφ_tmin_neg)).trans_le hd_ge
  have hslope_lim : Tendsto (slope φ tmin) (𝓝[Ico 0 tmin] tmin) (𝓝 d) := by
    have h1 := hasDerivWithinAt_iff_tendsto_slope.mp
      (hd.mono fun _ (hs : _ ∈ Ico 0 tmin) ↦ ⟨hs.1, hs.2.le.trans htmin_le_T⟩)
    rwa [show Ico 0 tmin \ {tmin} = Ico 0 tmin by ext s; simp] at h1
  have hne : (𝓝[Ico 0 tmin] tmin).NeBot := by
    rw [nhdsWithin_Ico_eq_nhdsLT htmin_pos]; infer_instance
  have hd_nonpos : d ≤ 0 := le_of_tendsto hslope_lim <|
    eventually_nhdsWithin_of_forall fun s hs ↦ by
      rw [slope_def_field]
      exact div_nonpos_of_nonneg_of_nonpos
        (sub_nonneg.mpr (htmin_min ⟨hs.1, hs.2.le.trans htmin_Icc.2⟩)) (sub_nonpos.mpr hs.2.le)
  linarith

end ScalarBarrierComparison

section ZeroingCBF

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- **Extended-real CBF supremum** `⨆ u ∈ U_adm, ((fderiv ℝ h x (f x + g x u) : ℝ) : EReal)` in
`EReal`, avoiding degenerate `0` defaults when `U_adm = ∅` or when unbounded above. -/
noncomputable def cbfSupremum (f : E → E) (g : E → U →L[ℝ] E) (U_adm : Set U) (h : E → ℝ)
    (x : E) : EReal :=
  ⨆ u ∈ U_adm, ((fderiv ℝ h x (f x + g x u) : ℝ) : EReal)

theorem cbfSupremum_def (f : E → E) (g : E → U →L[ℝ] E) (U_adm : Set U) (h : E → ℝ) (x : E) :
    cbfSupremum f g U_adm h x =
      ⨆ u ∈ U_adm, ((fderiv ℝ h x (f x + g x u) : ℝ) : EReal) := rfl

@[simp, grind =] theorem cbfSupremum_empty (f : E → E) (g : E → U →L[ℝ] E) (h : E → ℝ) (x : E) :
    cbfSupremum f g ∅ h x = ⊥ := by simp [cbfSupremum_def]

/-- Strict lower-bound characterization of `(c : EReal) ≤ cbfSupremum f g U_adm h x`. -/
theorem coe_le_cbfSupremum_iff {f : E → E} {g : E → U →L[ℝ] E} {U_adm : Set U} {h : E → ℝ}
    {x : E} {c : ℝ} :
    (c : EReal) ≤ cbfSupremum f g U_adm h x ↔
      ∀ b : ℝ, b < c → ∃ u ∈ U_adm, b < fderiv ℝ h x (f x + g x u) := by
  rw [cbfSupremum_def]
  constructor
  · intro hle b hbc
    obtain ⟨u, hbu⟩ := lt_iSup_iff.mp ((EReal.coe_lt_coe_iff.mpr hbc).trans_le hle)
    obtain ⟨hu, hbu'⟩ := lt_iSup_iff.mp hbu
    exact ⟨u, hu, EReal.coe_lt_coe_iff.mp hbu'⟩
  · intro hgt; by_contra hnot
    have hlt : (⨆ u ∈ U_adm, ((fderiv ℝ h x (f x + g x u) : ℝ) : EReal)) < (c : EReal) :=
      not_le.mp hnot
    generalize hS : (⨆ u ∈ U_adm, ((fderiv ℝ h x (f x + g x u) : ℝ) : EReal)) = S at hlt
    induction S using EReal.rec with
    | bot =>
      obtain ⟨u, hu, _⟩ := hgt (c - 1) (by linarith)
      exact EReal.coe_ne_bot _ (le_bot_iff.mp
        (hS ▸ le_biSup (fun v ↦ ((fderiv ℝ h x (f x + g x v) : ℝ) : EReal)) hu))
    | coe r =>
      have hrc : r < c := EReal.coe_lt_coe_iff.mp hlt
      obtain ⟨u, hu, hbu⟩ := hgt ((r + c) / 2) (by linarith)
      linarith [EReal.coe_le_coe_iff.mp
        (hS ▸ le_biSup (fun v ↦ ((fderiv ℝ h x (f x + g x v) : ℝ) : EReal)) hu)]
    | top => exact not_top_lt hlt

/-- **Compact attainment**: when `U_adm` is compact, `(c : EReal) ≤ cbfSupremum f g U_adm h x`
holds if and only if there exists `u ∈ U_adm` attaining `c ≤ fderiv ℝ h x (f x + g x u)`. -/
theorem coe_le_cbfSupremum_iff_exists_of_isCompact {f : E → E} {g : E → U →L[ℝ] E}
    {U_adm : Set U} {h : E → ℝ} {x : E} (hU : IsCompact U_adm) {c : ℝ} :
    (c : EReal) ≤ cbfSupremum f g U_adm h x ↔
      ∃ u ∈ U_adm, c ≤ fderiv ℝ h x (f x + g x u) := by
  refine ⟨fun hle ↦ ?_, fun ⟨u, hu, hcu⟩ ↦ ?_⟩
  · rcases U_adm.eq_empty_or_nonempty with rfl | hne
    · rw [cbfSupremum_empty] at hle; exact False.elim (EReal.coe_ne_bot c (le_bot_iff.mp hle))
    · have hψ_cont : Continuous (fun u ↦ fderiv ℝ h x (f x + g x u)) :=
        (fderiv ℝ h x).continuous.comp (continuous_const.add (g x).continuous)
      obtain ⟨umax, humax, hmax⟩ := hU.exists_isMaxOn hne hψ_cont.continuousOn
      have hsup_le : cbfSupremum f g U_adm h x ≤ (fderiv ℝ h x (f x + g x umax) : EReal) := by
        rw [cbfSupremum_def]; exact iSup₂_le fun u hu ↦ EReal.coe_le_coe_iff.mpr (hmax hu)
      exact ⟨umax, humax, EReal.coe_le_coe_iff.mp (hle.trans hsup_le)⟩
  · rw [cbfSupremum_def]
    exact (EReal.coe_le_coe_iff.mpr hcu).trans
      (le_biSup (fun v ↦ ((fderiv ℝ h x (f x + g x v) : ℝ) : EReal)) hu)

/-- When `U_adm` is nonempty and bounded above under the affine map, `ODE.cbfSupremum` coincides
with the coerced real `sSup`. -/
theorem cbfSupremum_eq_coe_csSup {f : E → E} {g : E → U →L[ℝ] E} {U_adm : Set U} {h : E → ℝ}
    {x : E} (hne : U_adm.Nonempty)
    (hbdd : BddAbove ((fun u ↦ fderiv ℝ h x (f x + g x u)) '' U_adm)) :
    cbfSupremum f g U_adm h x =
      ((sSup ((fun u ↦ fderiv ℝ h x (f x + g x u)) '' U_adm) : ℝ) : EReal) := by
  refine le_antisymm
    (by rw [cbfSupremum_def]; exact iSup₂_le fun u hu ↦
      EReal.coe_le_coe_iff.mpr (le_csSup hbdd ⟨u, hu, rfl⟩)) ?_
  rw [coe_le_cbfSupremum_iff]; intro b hb
  obtain ⟨_, ⟨u, hu, rfl⟩, hbu⟩ := exists_lt_of_lt_csSup (hne.image _) hb
  exact ⟨u, hu, hbu⟩

/-- Equivalence between `(c : EReal) ≤ cbfSupremum f g U_adm h x` and `c ≤ sSup (...)` when `U_adm`
is nonempty and bounded above under the affine map. -/
theorem coe_le_cbfSupremum_iff_le_csSup {f : E → E} {g : E → U →L[ℝ] E} {U_adm : Set U}
    {h : E → ℝ} {x : E} (hne : U_adm.Nonempty)
    (hbdd : BddAbove ((fun u ↦ fderiv ℝ h x (f x + g x u)) '' U_adm)) {c : ℝ} :
    (c : EReal) ≤ cbfSupremum f g U_adm h x ↔
      c ≤ sSup ((fun u ↦ fderiv ℝ h x (f x + g x u)) '' U_adm) := by
  rw [cbfSupremum_eq_coe_csSup hne hbdd, EReal.coe_le_coe_iff]

/-- **Zeroing Control Barrier Function (ZCBF) with explicit extended class-$\mathcal{K}_\infty$
gain `α`** on `D ⊆ E`: `ContDiffOn ℝ 1 h D`, `IsExtendedClassKInf α`, and
`((-α (h x) : ℝ) : EReal) ≤ cbfSupremum f g U_adm h x` for all `x ∈ D`. -/
def IsZeroingCBFWith (f : E → E) (g : E → U →L[ℝ] E) (U_adm : Set U) (D : Set E)
    (h : E → ℝ) (α : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 h D ∧ IsExtendedClassKInf α ∧
    ∀ x ∈ D, ((-α (h x) : ℝ) : EReal) ≤ cbfSupremum f g U_adm h x

theorem isZeroingCBFWith_def (f : E → E) (g : E → U →L[ℝ] E) (U_adm : Set U) (D : Set E)
    (h : E → ℝ) (α : ℝ → ℝ) :
    IsZeroingCBFWith f g U_adm D h α = (ContDiffOn ℝ 1 h D ∧ IsExtendedClassKInf α ∧
      ∀ x ∈ D, ((-α (h x) : ℝ) : EReal) ≤ cbfSupremum f g U_adm h x) := rfl

@[simp, grind =] theorem isZeroingCBFWith_iff {f : E → E} {g : E → U →L[ℝ] E} {U_adm : Set U}
    {D : Set E} {h : E → ℝ} {α : ℝ → ℝ} :
    IsZeroingCBFWith f g U_adm D h α ↔ ContDiffOn ℝ 1 h D ∧ IsExtendedClassKInf α ∧
      ∀ x ∈ D, ((-α (h x) : ℝ) : EReal) ≤ cbfSupremum f g U_adm h x := Iff.rfl

/-- **Zeroing Control Barrier Function (ZCBF)** on `D ⊆ E`: `ContDiffOn ℝ 1 h D` together with some
`α` in `ODE.IsExtendedClassKInf` satisfying `((-α (h x) : ℝ) : EReal) ≤ cbfSupremum f g U_adm h x`
for all `x ∈ D`. -/
def IsZeroingCBF (f : E → E) (g : E → U →L[ℝ] E) (U_adm : Set U) (D : Set E) (h : E → ℝ) : Prop :=
  ContDiffOn ℝ 1 h D ∧ ∃ α : ℝ → ℝ, IsExtendedClassKInf α ∧
    ∀ x ∈ D, ((-α (h x) : ℝ) : EReal) ≤ cbfSupremum f g U_adm h x

theorem isZeroingCBF_def (f : E → E) (g : E → U →L[ℝ] E) (U_adm : Set U) (D : Set E) (h : E → ℝ) :
    IsZeroingCBF f g U_adm D h = (ContDiffOn ℝ 1 h D ∧ ∃ α : ℝ → ℝ, IsExtendedClassKInf α ∧
      ∀ x ∈ D, ((-α (h x) : ℝ) : EReal) ≤ cbfSupremum f g U_adm h x) := rfl

@[simp, grind =] theorem isZeroingCBF_iff {f : E → E} {g : E → U →L[ℝ] E} {U_adm : Set U}
    {D : Set E} {h : E → ℝ} :
    IsZeroingCBF f g U_adm D h ↔ ContDiffOn ℝ 1 h D ∧ ∃ α : ℝ → ℝ, IsExtendedClassKInf α ∧
      ∀ x ∈ D, ((-α (h x) : ℝ) : EReal) ≤ cbfSupremum f g U_adm h x := Iff.rfl

/-- Equivalence between `ODE.IsZeroingCBF` and `∃ α, ODE.IsZeroingCBFWith ... α`. -/
theorem isZeroingCBF_iff_exists {f : E → E} {g : E → U →L[ℝ] E} {U_adm : Set U} {D : Set E}
    {h : E → ℝ} :
    IsZeroingCBF f g U_adm D h ↔ ∃ α, IsZeroingCBFWith f g U_adm D h α :=
  ⟨fun ⟨hc, α, hα, hsup⟩ ↦ ⟨α, hc, hα, hsup⟩, fun ⟨α, hc, hα, hsup⟩ ↦ ⟨hc, α, hα, hsup⟩⟩

/-- Forgetting the explicit gain sends `ODE.IsZeroingCBFWith` to `ODE.IsZeroingCBF`. -/
theorem IsZeroingCBFWith.isZeroingCBF {f : E → E} {g : E → U →L[ℝ] E} {U_adm : Set U}
    {D : Set E} {h : E → ℝ} {α : ℝ → ℝ} (hz : IsZeroingCBFWith f g U_adm D h α) :
    IsZeroingCBF f g U_adm D h := isZeroingCBF_iff_exists.mpr ⟨α, hz⟩

/-- **Boundary Nagumo reduction**: at any `x ∈ D` with `h x = 0`,
`(0 : EReal) ≤ cbfSupremum f g U_adm h x`. -/
theorem zero_le_cbfSupremum_of_eq_zero {f : E → E} {g : E → U →L[ℝ] E} {U_adm : Set U}
    {D : Set E} {h : E → ℝ} (hz : IsZeroingCBF f g U_adm D h) {x : E} (hx : x ∈ D)
    (hx0 : h x = 0) :
    (0 : EReal) ≤ cbfSupremum f g U_adm h x := by
  obtain ⟨_, α, hα, hsup⟩ := hz
  simpa only [hx0, hα.map_zero, neg_zero, EReal.coe_zero] using hsup x hx

/-- **Regularity-free local closed-loop ZCBF forward invariance**: if `h` is differentiable on `D`,
`α r < 0` for all `r < 0`, and `-α (h x) ≤ fderiv ℝ h x (f x + g x (k x))` on `D`, then every local
forward ODE solution of `x ↦ f x + g x (k x)` in `D` starting in `{x ∈ D | 0 ≤ h x}` remains in
`{x ∈ D | 0 ≤ h x}` (without requiring `fderiv ℝ h x ≠ 0`). -/
theorem mem_superlevel_of_zeroingCBF_feedback {f : E → E} {g : E → U →L[ℝ] E} {D : Set E}
    {h : E → ℝ} {α : ℝ → ℝ} {k : E → U}
    (hh_diff : ∀ x ∈ D, DifferentiableAt ℝ h x) (hα_neg : ∀ r < 0, α r < 0)
    (hk : ∀ x ∈ D, -α (h x) ≤ fderiv ℝ h x (f x + g x (k x)))
    {x₀ : E} (hx₀ : x₀ ∈ {x ∈ D | 0 ≤ h x}) {T : ℝ} {γ : ℝ → E}
    (hγ : IsLocalForwardODESol (fun x ↦ f x + g x (k x)) D x₀ T γ) :
    ∀ t ∈ Icc 0 T, γ t ∈ {x ∈ D | 0 ≤ h x} := by
  have hd : ∀ t ∈ Icc 0 T,
      HasDerivWithinAt (h ∘ γ) (fderiv ℝ h (γ t) (f (γ t) + g (γ t) (k (γ t)))) (Icc 0 T) t :=
    fun t ht ↦ (hh_diff (γ t) (hγ.mem_domain ht)).hasFDerivAt.comp_hasDerivWithinAt t
      (hγ.hasDerivWithinAt ht)
  have hnonneg : ∀ t ∈ Icc 0 T, 0 ≤ h (γ t) :=
    nonneg_of_hasDerivWithinAt_ge_neg (φ := h ∘ γ) (fun t ht ↦ (hd t ht).continuousWithinAt)
      (by simpa only [Function.comp_def, hγ.apply_zero] using hx₀.2) hα_neg fun t ht _ ↦
        ⟨_, hd t (Ioc_subset_Icc_self ht), hk (γ t) (hγ.mem_domain (Ioc_subset_Icc_self ht))⟩
  exact fun t ht ↦ ⟨hγ.mem_domain ht, hnonneg t ht⟩

/-- **Regularity-free global closed-loop ZCBF forward invariance**: if `h` is differentiable on `D`,
`α r < 0` for all `r < 0`, and `-α (h x) ≤ fderiv ℝ h x (f x + g x (k x))` on `D`, then
`{x ∈ D | 0 ≤ h x}` is forward-invariant on `D` under `x ↦ f x + g x (k x)`. -/
theorem isForwardInvariantOn_of_zeroingCBF_feedback {f : E → E} {g : E → U →L[ℝ] E} {D : Set E}
    {h : E → ℝ} {α : ℝ → ℝ} {k : E → U}
    (hh_diff : ∀ x ∈ D, DifferentiableAt ℝ h x) (hα_neg : ∀ r < 0, α r < 0)
    (hk : ∀ x ∈ D, -α (h x) ≤ fderiv ℝ h x (f x + g x (k x))) :
    IsForwardInvariantOn (fun x ↦ f x + g x (k x)) D {x ∈ D | 0 ≤ h x} :=
  isForwardInvariantOn_iff.mpr fun _ hx₀ _ hγ t ht ↦
    mem_superlevel_of_zeroingCBF_feedback hh_diff hα_neg hk hx₀ (hγ.restrict_Icc ht) t
      ⟨ht, le_rfl⟩

end ZeroingCBF

section CBFQPFeasible

variable {U ι : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- **Affine CBF-QP feasible set** `{u ∈ U_adm | ∀ i, 0 ≤ ϕ i + γ i u}`. -/
def cbfQPFeasibleSet (U_adm : Set U) (ϕ : ι → ℝ) (γ : ι → U →L[ℝ] ℝ) : Set U :=
  {u ∈ U_adm | ∀ i, 0 ≤ ϕ i + γ i u}

theorem cbfQPFeasibleSet_def (U_adm : Set U) (ϕ : ι → ℝ) (γ : ι → U →L[ℝ] ℝ) :
    cbfQPFeasibleSet U_adm ϕ γ = {u ∈ U_adm | ∀ i, 0 ≤ ϕ i + γ i u} := rfl

@[simp, grind =] theorem mem_cbfQPFeasibleSet_iff {U_adm : Set U} {ϕ : ι → ℝ}
    {γ : ι → U →L[ℝ] ℝ} {u : U} :
    u ∈ cbfQPFeasibleSet U_adm ϕ γ ↔ u ∈ U_adm ∧ ∀ i, 0 ≤ ϕ i + γ i u := Iff.rfl

/-- `ODE.cbfQPFeasibleSet U_adm ϕ γ` is closed whenever `U_adm` is closed. -/
theorem isClosed_cbfQPFeasibleSet {U_adm : Set U} (hU : IsClosed U_adm)
    (ϕ : ι → ℝ) (γ : ι → U →L[ℝ] ℝ) :
    IsClosed (cbfQPFeasibleSet U_adm ϕ γ) := by
  rw [show cbfQPFeasibleSet U_adm ϕ γ = U_adm ∩ ⋂ i, (fun u ↦ ϕ i + γ i u) ⁻¹' Ici 0 by ext; simp]
  exact hU.inter (isClosed_iInter fun i ↦
    isClosed_Ici.preimage (continuous_const.add (γ i).continuous))

/-- `ODE.cbfQPFeasibleSet U_adm ϕ γ` is convex whenever `U_adm` is convex. -/
theorem convex_cbfQPFeasibleSet {U_adm : Set U} (hU : Convex ℝ U_adm)
    (ϕ : ι → ℝ) (γ : ι → U →L[ℝ] ℝ) :
    Convex ℝ (cbfQPFeasibleSet U_adm ϕ γ) := fun u₁ hu₁ u₂ hu₂ a b ha hb hab ↦
  ⟨hU hu₁.1 hu₂.1 ha hb hab, fun i ↦
    (add_nonneg (mul_nonneg ha (hu₁.2 i)) (mul_nonneg hb (hu₂.2 i))).trans_eq <| by
      calc a * (ϕ i + γ i u₁) + b * (ϕ i + γ i u₂)
          = (a + b) * ϕ i + (a * γ i u₁ + b * γ i u₂) := by ring
        _ = ϕ i + γ i (a • u₁ + b • u₂) := by
            rw [hab, one_mul, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]⟩

end CBFQPFeasible

section HilbertCBFQP

variable {U ι : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

omit [InnerProductSpace ℝ U] in
private lemma isMinOn_half_norm_sub_sq_iff_norm_eq_iInf {K : Set U} {u₀ u_star : U}
    (hu : u_star ∈ K) :
    IsMinOn (fun u ↦ (1 / 2 : ℝ) * ‖u - u₀‖ ^ 2) K u_star ↔
      ‖u₀ - u_star‖ = ⨅ w : K, ‖u₀ - w‖ := by
  let _ : Nonempty K := ⟨⟨u_star, hu⟩⟩
  have hbdd : BddBelow (range fun w : K ↦ ‖u₀ - w‖) :=
    ⟨0, Set.forall_mem_range.mpr fun _ ↦ norm_nonneg _⟩
  refine ⟨fun hmin ↦ le_antisymm ?_ (ciInf_le hbdd (⟨u_star, hu⟩ : K)), fun heq v hv ↦ ?_⟩
  · refine le_ciInf fun w ↦ nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) ?_
    have hle : (1 / 2 : ℝ) * ‖u_star - u₀‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖(w : U) - u₀‖ ^ 2 := hmin w.2
    rw [norm_sub_rev u₀ u_star, norm_sub_rev u₀ w]; nlinarith
  · have hle : ‖u₀ - u_star‖ ≤ ‖u₀ - v‖ := heq ▸ ciInf_le hbdd (⟨v, hv⟩ : K)
    rw [norm_sub_rev u₀ u_star, norm_sub_rev u₀ v] at hle
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hle 2) (by positivity)

/-- **Variational inequality characterization of the CBF-QP**: on a real inner product space `U`
with convex `U_adm`, `u_star ∈ cbfQPFeasibleSet U_adm ϕ γ` minimizes
`u ↦ (1 / 2) * ‖u - u₀‖ ^ 2` over `cbfQPFeasibleSet U_adm ϕ γ` if and only if
`0 ≤ inner ℝ (u_star - u₀) (v - u_star)` for every feasible `v`. -/
theorem isMinOn_cbfQP_iff_inner_nonneg {U_adm : Set U} {ϕ : ι → ℝ} {γ : ι → U →L[ℝ] ℝ}
    (hU_conv : Convex ℝ U_adm) {u₀ u_star : U} (hu : u_star ∈ cbfQPFeasibleSet U_adm ϕ γ) :
    IsMinOn (fun u ↦ (1 / 2 : ℝ) * ‖u - u₀‖ ^ 2) (cbfQPFeasibleSet U_adm ϕ γ) u_star ↔
      ∀ v ∈ cbfQPFeasibleSet U_adm ϕ γ, 0 ≤ inner ℝ (u_star - u₀) (v - u_star) := by
  rw [isMinOn_half_norm_sub_sq_iff_norm_eq_iInf hu,
    norm_eq_iInf_iff_real_inner_le_zero (convex_cbfQPFeasibleSet hU_conv ϕ γ) hu]
  exact forall₂_congr fun v _ ↦ by
    rw [show u₀ - u_star = -(u_star - u₀) by abel, inner_neg_left, neg_nonpos]

/-- **Existence and uniqueness of the Hilbert-space CBF-QP**: in a real Hilbert space `U`, whenever
`U_adm` is closed and convex and `cbfQPFeasibleSet U_adm ϕ γ` is nonempty, every nominal control
`u₀ : U` admits a unique minimizer `u_star` of `u ↦ (1 / 2) * ‖u - u₀‖ ^ 2` over
`cbfQPFeasibleSet U_adm ϕ γ`. -/
theorem existsUnique_isMinOn_cbfQP [CompleteSpace U] {U_adm : Set U} {ϕ : ι → ℝ}
    {γ : ι → U →L[ℝ] ℝ} (hU_closed : IsClosed U_adm) (hU_conv : Convex ℝ U_adm)
    (hne : (cbfQPFeasibleSet U_adm ϕ γ).Nonempty) (u₀ : U) :
    ∃! u_star, u_star ∈ cbfQPFeasibleSet U_adm ϕ γ ∧
      IsMinOn (fun u ↦ (1 / 2 : ℝ) * ‖u - u₀‖ ^ 2) (cbfQPFeasibleSet U_adm ϕ γ) u_star := by
  let K := cbfQPFeasibleSet U_adm ϕ γ
  obtain ⟨u_star, hu_mem, hu_norm⟩ := exists_norm_eq_iInf_of_complete_convex hne
    (isClosed_cbfQPFeasibleSet hU_closed ϕ γ).isComplete
    (convex_cbfQPFeasibleSet hU_conv ϕ γ) u₀
  have hu_min : IsMinOn (fun u ↦ (1 / 2 : ℝ) * ‖u - u₀‖ ^ 2) K u_star :=
    (isMinOn_half_norm_sub_sq_iff_norm_eq_iInf hu_mem).mpr hu_norm
  refine ⟨u_star, ⟨hu_mem, hu_min⟩, fun u₁ ⟨hu₁_mem, hu₁_min⟩ ↦ ?_⟩
  have hvi₁ := (isMinOn_cbfQP_iff_inner_nonneg hU_conv hu₁_mem).mp hu₁_min u_star hu_mem
  have hvi₂ := (isMinOn_cbfQP_iff_inner_nonneg hU_conv hu_mem).mp hu_min u₁ hu₁_mem
  have hid : inner ℝ (u₁ - u₀) (u_star - u₁) + inner ℝ (u_star - u₀) (u₁ - u_star) =
      -‖u₁ - u_star‖ ^ 2 := by
    have hsub : inner ℝ (u₁ - u_star) (u₁ - u_star) =
        inner ℝ (u₁ - u₀) (u₁ - u_star) - inner ℝ (u_star - u₀) (u₁ - u_star) := by
      rw [← inner_sub_left, show (u₁ - u₀) - (u_star - u₀) = u₁ - u_star by abel]
    rw [show u_star - u₁ = -(u₁ - u_star) by abel, inner_neg_right, ← real_inner_self_eq_norm_sq]
    linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp
    (sq_eq_zero_iff.mp (le_antisymm (by linarith [add_nonneg hvi₁ hvi₂]) (sq_nonneg _))))

/-- **Variational form of Hilbert CBF-QP existence and uniqueness**. -/
theorem existsUnique_cbfQP_variational [CompleteSpace U] {U_adm : Set U} {ϕ : ι → ℝ}
    {γ : ι → U →L[ℝ] ℝ} (hU_closed : IsClosed U_adm) (hU_conv : Convex ℝ U_adm)
    (hne : (cbfQPFeasibleSet U_adm ϕ γ).Nonempty) (u₀ : U) :
    ∃! u_star, u_star ∈ cbfQPFeasibleSet U_adm ϕ γ ∧
      ∀ v ∈ cbfQPFeasibleSet U_adm ϕ γ, 0 ≤ inner ℝ (u_star - u₀) (v - u_star) := by
  simpa only [and_congr_right fun hu ↦ isMinOn_cbfQP_iff_inner_nonneg hU_conv hu] using
    existsUnique_isMinOn_cbfQP hU_closed hU_conv hne u₀

end HilbertCBFQP

/-! ## 4. Planar Actuated Disk ZCBF and CBF-QP Synthesis Witness -/

section PlanarWitness

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private noncomputable def p₀ : E2 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)

private noncomputable def p₁ : E2 →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)

private lemma norm_sq_eq_proj (x : E2) : ‖x‖ ^ 2 = p₀ x ^ 2 + p₁ x ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [p₀, p₁]

private lemma hasFDerivAt_one_sub_norm_sq_fin_two (x : E2) :
    HasFDerivAt (fun z : E2 ↦ 1 - ‖z‖ ^ 2) (-((2 * p₀ x) • p₀ + (2 * p₁ x) • p₁)) x := by
  rw [show (fun z : E2 ↦ 1 - ‖z‖ ^ 2) = fun z ↦ 1 - (p₀ z ^ 2 + p₁ z ^ 2) by
    ext z; rw [norm_sq_eq_proj]]
  have hd0 : HasFDerivAt (fun z : E2 ↦ p₀ z ^ 2) ((2 * p₀ x) • p₀) x := by
    simpa only [Function.comp_def, Nat.add_one_sub_one, pow_one, Nat.cast_ofNat] using
      (hasDerivAt_pow 2 (p₀ x)).comp_hasFDerivAt x p₀.hasFDerivAt
  have hd1 : HasFDerivAt (fun z : E2 ↦ p₁ z ^ 2) ((2 * p₁ x) • p₁) x := by
    simpa only [Function.comp_def, Nat.add_one_sub_one, pow_one, Nat.cast_ofNat] using
      (hasDerivAt_pow 2 (p₁ x)).comp_hasFDerivAt x p₁.hasFDerivAt
  simpa only [zero_sub] using (hasFDerivAt_const (1 : ℝ) x).fun_sub (hd0.fun_add hd1)

private lemma contDiff_one_sub_norm_sq_fin_two : ContDiff ℝ ⊤ (fun z : E2 ↦ 1 - ‖z‖ ^ 2) := by
  rw [show (fun z : E2 ↦ 1 - ‖z‖ ^ 2) = fun z ↦ 1 - (p₀ z ^ 2 + p₁ z ^ 2) by
    ext z; rw [norm_sq_eq_proj]]
  exact contDiff_const.sub ((p₀.contDiff.pow 2).add (p₁.contDiff.pow 2))

/-- **Concrete `EuclideanSpace ℝ (Fin 2)` ZCBF and CBF-QP synthesis witness**: on the open
operating ball `D = ball 0 2` with compact convex input constraint ball `U_adm = closedBall 0 3`,
open-loop unstable drift `f x = x`, identity actuation `g x = id`, and quadratic barrier
`h x = 1 - ‖x‖ ^ 2`:
1. the safe closed unit disk `{x ∈ D | 0 ≤ h x}` is nonempty, proper in `D`, and **not**
   forward-invariant under the open-loop drift `f`;
2. `h` satisfies `ODE.IsZeroingCBFWith` (hence `ODE.IsZeroingCBF`) with `α = id` and compact
   `U_adm`;
3. at every `x ∈ D` and nominal control `u₀`, the single-constraint CBF-QP feasible set is
   nonempty, closed, and convex and admits a unique minimum-norm safe control;
4. the admissible feedback `k x = -(3 / 2) • x` renders `{x ∈ D | 0 ≤ h x}` forward-invariant on
   `D` with explicit global closed-loop trajectories from every `x₀ ∈ D`. -/
theorem exists_zeroingCBF_and_cbfQP_witness_fin_two :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (g : EuclideanSpace ℝ (Fin 2) →
        EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (U_adm D : Set (EuclideanSpace ℝ (Fin 2)))
      (h : EuclideanSpace ℝ (Fin 2) → ℝ)
      (k : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
      IsOpen D ∧ IsCompact U_adm ∧ Convex ℝ U_adm ∧
      {x ∈ D | 0 ≤ h x}.Nonempty ∧ {x ∈ D | 0 ≤ h x} ≠ D ∧
      ¬ IsForwardInvariant f {x ∈ D | 0 ≤ h x} ∧
      IsZeroingCBFWith f g U_adm D h id ∧ IsZeroingCBF f g U_adm D h ∧
      (∀ x ∈ D, ∀ u₀ : EuclideanSpace ℝ (Fin 2),
        ∃! u_star, u_star ∈ cbfQPFeasibleSet U_adm
            (fun _ : Unit ↦ lieDeriv f h x + h x)
            (fun _ : Unit ↦ (fderiv ℝ h x).comp (g x)) ∧
          IsMinOn (fun u ↦ (1 / 2 : ℝ) * ‖u - u₀‖ ^ 2)
            (cbfQPFeasibleSet U_adm
              (fun _ : Unit ↦ lieDeriv f h x + h x)
              (fun _ : Unit ↦ (fderiv ℝ h x).comp (g x))) u_star) ∧
      (∀ x ∈ D, k x ∈ U_adm) ∧
      IsForwardInvariantOn (fun x ↦ f x + g x (k x)) D {x ∈ D | 0 ≤ h x} ∧
      (∀ x₀ ∈ D, ∃ γ, IsGlobalForwardODESol (fun x ↦ f x + g x (k x)) D x₀ γ) := by
  let f : E2 → E2 := id
  let g : E2 → E2 →L[ℝ] E2 := fun _ ↦ ContinuousLinearMap.id ℝ E2
  let U_adm : Set E2 := closedBall 0 3
  let D : Set E2 := ball 0 2
  let h : E2 → ℝ := fun x ↦ 1 - ‖x‖ ^ 2
  let k : E2 → E2 := fun x ↦ (-(3 / 2 : ℝ)) • x
  have hk_adm : ∀ x ∈ D, k x ∈ U_adm := fun x hx ↦ by
    rw [mem_ball_zero_iff] at hx; rw [mem_closedBall_zero_iff]
    dsimp [k]; rw [norm_smul, Real.norm_eq_abs]; norm_num; linarith
  have hclosed_eq : ∀ x : E2, f x + g x (k x) = (-(1 / 2 : ℝ)) • x := fun x ↦ by
    change x + (-(3 / 2 : ℝ)) • x = (-(1 / 2 : ℝ)) • x
    nth_rw 1 [← one_smul ℝ x]; rw [← add_smul]; norm_num
  have hk_cbf : ∀ x : E2, -h x ≤ fderiv ℝ h x (f x + g x (k x)) := fun x ↦ by
    rw [hclosed_eq x, (hasFDerivAt_one_sub_norm_sq_fin_two x).fderiv]
    change -(1 - ‖x‖ ^ 2) ≤
      -((2 * p₀ x) * p₀ ((-(1 / 2 : ℝ)) • x) + (2 * p₁ x) * p₁ ((-(1 / 2 : ℝ)) • x))
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, norm_sq_eq_proj x]; linarith
  have hzcbfWith : IsZeroingCBFWith f g U_adm D h id := by
    refine ⟨(contDiff_one_sub_norm_sq_fin_two.of_le le_top).contDiffOn, isExtendedClassKInf_id,
      fun x hx ↦ ?_⟩
    rw [coe_le_cbfSupremum_iff_exists_of_isCompact (isCompact_closedBall 0 3)]
    exact ⟨k x, hk_adm x hx, hk_cbf x⟩
  have hnot_open : ¬ IsForwardInvariant f {x ∈ D | 0 ≤ h x} := fun hinv ↦ by
    let e₀ : E2 := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
    let γ : ℝ → E2 := fun t ↦ Real.exp t • e₀
    have hsol : IsGlobalForwardODESol f univ e₀ γ :=
      isGlobalForwardODESol_iff.mpr ⟨by simp [γ], fun _ _ ↦ mem_univ _, fun t _ ↦ by
        simpa [γ, f] using ((Real.hasDerivAt_exp t).smul_const e₀).hasDerivWithinAt⟩
    have h1 := isForwardInvariant_iff.mp hinv e₀ (by simp [D, h, he₀_norm]) γ hsol 1 zero_le_one
    have hnorm1 : ‖γ 1‖ = Real.exp 1 := by
      simp [γ, norm_smul, abs_of_pos (Real.exp_pos 1), he₀_norm]
    have hgt : 1 < Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hle : 0 ≤ 1 - Real.exp 1 ^ 2 := by simpa [h, hnorm1] using h1.2
    nlinarith
  have hS_ne_D : {x ∈ D | 0 ≤ h x} ≠ D := fun heq ↦ by
    let p : E2 := (3 / 2 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    have hp_norm : ‖p‖ = 3 / 2 := by simp [p, norm_smul, PiLp.norm_single]
    have hp_S : p ∈ {x ∈ D | 0 ≤ h x} := heq.symm ▸ (by simp [D, hp_norm]; norm_num)
    have hle : 0 ≤ 1 - (3 / 2 : ℝ) ^ 2 := by simpa [h, hp_norm] using hp_S.2
    norm_num at hle
  refine ⟨f, g, U_adm, D, h, k, isOpen_ball, isCompact_closedBall 0 3, convex_closedBall 0 3,
    ⟨0, by simp [D, h]⟩, hS_ne_D, hnot_open, hzcbfWith, hzcbfWith.isZeroingCBF,
    fun x hx u₀ ↦ ?_, hk_adm,
    isForwardInvariantOn_of_zeroingCBF_feedback
      (fun x _ ↦ (hasFDerivAt_one_sub_norm_sq_fin_two x).differentiableAt)
      (fun r hr ↦ hr) (fun x _ ↦ hk_cbf x),
    fun x₀ hx₀ ↦ ?_⟩
  · refine existsUnique_isMinOn_cbfQP isClosed_closedBall (convex_closedBall 0 3) ⟨k x, ?_⟩ u₀
    refine ⟨hk_adm x hx, fun _ ↦ ?_⟩
    have h1 := hk_cbf x
    simp only [lieDeriv_apply, ContinuousLinearMap.comp_apply, map_add] at h1 ⊢; linarith
  · let γ : ℝ → E2 := fun t ↦ Real.exp (-(1 / 2 : ℝ) * t) • x₀
    refine ⟨γ, isGlobalForwardODESol_iff.mpr ⟨by simp [γ], fun t ht ↦ ?_, fun t _ ↦ ?_⟩⟩
    · have ht0 : 0 ≤ t := ht
      rw [mem_ball_zero_iff] at hx₀ ⊢
      dsimp [γ]; rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact (mul_le_of_le_one_left (norm_nonneg x₀)
        (Real.exp_le_one_iff.mpr (by linarith))).trans_lt hx₀
    · have hderiv : HasDerivAt γ ((Real.exp (-(1 / 2 : ℝ) * t) * (-(1 / 2 : ℝ))) • x₀) t := by
        have he : HasDerivAt (fun s : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * s))
            (Real.exp (-(1 / 2 : ℝ) * t) * (-(1 / 2 : ℝ))) t := by
          simpa only [mul_one] using ((hasDerivAt_id' t).const_mul (-(1 / 2 : ℝ))).exp
        exact he.smul_const x₀
      refine hderiv.hasDerivWithinAt.congr_deriv ?_
      rw [hclosed_eq (γ t)]; dsimp [γ]; rw [smul_smul, mul_comm]

end PlanarWitness

end ODE
