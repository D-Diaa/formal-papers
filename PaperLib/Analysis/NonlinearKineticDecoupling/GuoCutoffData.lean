module

public import PaperLib.Analysis.NonlinearKineticDecoupling.GuoHypoTame

/-!
# Smooth Velocity Cutoffs and Phase-Space Sobolev Truncation Convergence

Utilities for compactly supported velocity cutoffs and $H^k(\mathbb{T}^d \times \mathbb{R}^d)$
approximation by radial smooth truncations `velRadCutoff`:
1. `phasePartialDeriv_vanish_outside_ball` and `phaseSobolevENorm_lt_top_of_smooth_compact`.
2. Rescaled smooth radial bump `velRadCutoff R v = velUnitBump (R⁻¹ • v)` with
   uniform-in-$R \ge 1$ derivative bounds.
3. Product differentiation `phasePartialDeriv_velFun_mul` and $H^k$ convergence
   `tendsto_phaseNormSq_velRadCutoff_sub`.
-/

@[expose] public section

open Real Filter Set
open scoped ENNReal ContDiff RealInnerProductSpace Topology

namespace MeasureTheory

section SmoothCompactSupportTools

variable {d : ℕ}

lemma integrable_of_vanish_outside_ball
    {F : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF_cont : Continuous (Function.uncurry F))
    {R0 : ℝ} (hF_supp : ∀ x v, R0 < ‖v‖ → F x v = 0) :
    Integrable (Function.uncurry F) (volume.prod volume) := by
  have hcs : HasCompactSupport (Function.uncurry F) := by
    refine HasCompactSupport.of_support_subset_isCompact
      ((isCompact_univ : IsCompact (Set.univ : Set (UnitAddTorus (Fin d)))).prod
        (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) (max R0 0))) ?_
    intro q hq
    refine ⟨Set.mem_univ _, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hlt
    push Not at hlt
    exact hq (hF_supp q.1 q.2 (lt_of_le_of_lt (le_max_left _ _) hlt))
  exact hF_cont.integrable_of_hasCompactSupport hcs

private lemma torusDeriv_vanish_outside_ball (i : Fin d)
    {F : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {R0 : ℝ} (hF : ∀ x v, R0 < ‖v‖ → F x v = 0) :
    ∀ x v, R0 < ‖v‖ → torusDeriv i F x v = 0 := by
  intro x v hv
  rw [torusDeriv_def]
  have hzero : (fun s : ℝ ↦ F (x + toUnitAddTorus (s • EuclideanSpace.single i 1)) v) = 0 :=
    funext fun s ↦ hF _ v hv
  rw [hzero]
  simp

private lemma velDeriv_vanish_outside_ball (i : Fin d)
    {F : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {R0 : ℝ} (hF : ∀ x v, R0 < ‖v‖ → F x v = 0) :
    ∀ x v, R0 < ‖v‖ → velDeriv i F x v = 0 := by
  intro x v hv
  rw [velDeriv_def]
  have hev : (fun s : ℝ ↦ F x (v + s • EuclideanSpace.single i 1)) =ᶠ[nhds 0] 0 := by
    have hcont : Continuous (fun s : ℝ ↦ ‖v + s • EuclideanSpace.single i (1 : ℝ)‖) :=
      (continuous_const.add (continuous_id.smul continuous_const)).norm
    have hopen : IsOpen {s : ℝ | R0 < ‖v + s • EuclideanSpace.single i (1 : ℝ)‖} :=
      isOpen_lt continuous_const hcont
    have hmem :
        (0 : ℝ) ∈ {s : ℝ | R0 < ‖v + s • EuclideanSpace.single i (1 : ℝ)‖} := by
      simpa using hv
    filter_upwards [hopen.mem_nhds hmem] with s hs
    exact hF x _ hs
  rw [hev.deriv_eq]
  simp

private lemma iterate_torusDeriv_vanish_outside_ball (i : Fin d) (k : ℕ)
    {F : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {R0 : ℝ} (hF : ∀ x v, R0 < ‖v‖ → F x v = 0) :
    ∀ x v, R0 < ‖v‖ → (torusDeriv i)^[k] F x v = 0 := by
  induction k generalizing F with
  | zero => exact hF
  | succ k ih =>
    intro x v hv
    rw [Function.iterate_succ_apply']
    exact torusDeriv_vanish_outside_ball i (ih hF) x v hv

private lemma iterate_velDeriv_vanish_outside_ball (i : Fin d) (k : ℕ)
    {F : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {R0 : ℝ} (hF : ∀ x v, R0 < ‖v‖ → F x v = 0) :
    ∀ x v, R0 < ‖v‖ → (velDeriv i)^[k] F x v = 0 := by
  induction k generalizing F with
  | zero => exact hF
  | succ k ih =>
    intro x v hv
    rw [Function.iterate_succ_apply']
    exact velDeriv_vanish_outside_ball i (ih hF) x v hv

private lemma foldr_vanish_outside_ball
    (D : Fin d → (UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) →
      UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (hD : ∀ (i : Fin d) (k : ℕ)
      (F : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (R0 : ℝ),
      (∀ x v, R0 < ‖v‖ → F x v = 0) → ∀ x v, R0 < ‖v‖ → (D i)^[k] F x v = 0)
    (n : ℕ) (m : Fin n → ℕ) (idx : Fin n → Fin d)
    {F : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (R0 : ℝ) (hF : ∀ x v, R0 < ‖v‖ → F x v = 0) :
    ∀ x v, R0 < ‖v‖ → Fin.foldr n (fun i g ↦ (D (idx i))^[m i] g) F x v = 0 := by
  induction n generalizing F with
  | zero => exact hF
  | succ n ih =>
    intro x v hv
    rw [Fin.foldr_succ]
    exact hD (idx 0) (m 0) _ R0
      (ih (fun i ↦ m i.succ) (fun i ↦ idx i.succ) hF) x v hv

lemma phasePartialDeriv_vanish_outside_ball (α β : Fin d → ℕ)
    {F : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {R0 : ℝ} (hF : ∀ x v, R0 < ‖v‖ → F x v = 0) :
    ∀ x v, R0 < ‖v‖ → phasePartialDeriv α β F x v = 0 := by
  intro x v hv
  rw [phasePartialDeriv_eq_foldr]
  refine foldr_vanish_outside_ball torusDeriv
    (fun i k F R0 h ↦ iterate_torusDeriv_vanish_outside_ball i k h)
    d α id R0 ?_ x v hv
  exact foldr_vanish_outside_ball velDeriv
    (fun i k F R0 h ↦ iterate_velDeriv_vanish_outside_ball i k h)
    d β id R0 hF

lemma phaseSobolevENorm_lt_top_of_smooth_compact
    {F : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF_sm : IsPhaseSmooth d ∞ F)
    {R0 : ℝ} (hF_supp : ∀ x v, R0 < ‖v‖ → F x v = 0) (k : ℕ) :
    phaseSobolevENorm k F < ⊤ := by
  refine phaseSobolevENorm_lt_top_of_l2 hF_sm.of_infty fun p _ ↦ ?_
  have hcont : Continuous (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (phasePartialDeriv p.1 p.2 F q.1 q.2) ^ 2) :=
    (IsPhaseSmooth.phasePartialDeriv_smooth (k := 0) p.1 p.2
      hF_sm.of_infty).continuous.pow 2
  refine integrable_of_vanish_outside_ball
    (F := fun x v ↦ (phasePartialDeriv p.1 p.2 F x v) ^ 2) (R0 := R0) hcont
    fun x v hv ↦ ?_
  rw [phasePartialDeriv_vanish_outside_ball p.1 p.2 hF_supp x v hv]
  ring

end SmoothCompactSupportTools

section RadialCutoffAndScaling

variable {d : ℕ}

/-- Fixed 1D smooth bump equal to `1` on `[-1, 1]` and supported in `(-2, 2)`. -/
noncomputable def unitBump1D : ContDiffBump (0 : ℝ) :=
  ⟨1, 2, zero_lt_one, one_lt_two⟩

/-- Fixed smooth radial velocity bump equal to `1` on `‖v‖ ≤ 1` and `0` on `2 ≤ ‖v‖`. -/
noncomputable def velUnitBump (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  unitBump1D (‖v‖ ^ 2)

/-- Rescaled smooth radial velocity cutoff `velUnitBump (R⁻¹ • v)` equal to `1` on
`‖v‖ ≤ R` and `0` on `2 * R ≤ ‖v‖`. -/
noncomputable def velRadCutoff (R : ℝ) (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  velUnitBump (R⁻¹ • v)

@[simp]
lemma unitBump1D_rIn : unitBump1D.rIn = 1 := rfl

@[simp]
lemma unitBump1D_rOut : unitBump1D.rOut = 2 := rfl

lemma velUnitBump_apply (v : EuclideanSpace ℝ (Fin d)) :
    velUnitBump v = unitBump1D (‖v‖ ^ 2) := rfl

lemma velRadCutoff_apply (R : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    velRadCutoff R v = velUnitBump (R⁻¹ • v) := rfl

private lemma foldr_torusDeriv_zero
    (F : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    Fin.foldr d (fun i g ↦ (torusDeriv i)^[(0 : Fin d → ℕ) i] g) F = F := by
  have h : ∀ n (idx : Fin n → Fin d)
      (G : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ),
      Fin.foldr n (fun i g ↦ (torusDeriv (idx i))^[0] g) G = G := by
    intro n
    induction n with
    | zero => intro _ _; rfl
    | succ n ih => intro idx G; rw [Fin.foldr_succ, ih (fun i ↦ idx i.succ) G]; rfl
  exact h d id F

lemma contDiff_velUnitBump : ContDiff ℝ ∞ (velUnitBump (d := d)) := by
  have hsq : ContDiff ℝ ∞ (fun v : EuclideanSpace ℝ (Fin d) ↦ ‖v‖ ^ 2) := by
    have heq : (fun v : EuclideanSpace ℝ (Fin d) ↦ ‖v‖ ^ 2) =
        fun v ↦ inner ℝ v v := funext fun v ↦ (real_inner_self_eq_norm_sq v).symm
    rw [heq]
    exact contDiff_inner.comp (contDiff_id.prodMk contDiff_id)
  exact unitBump1D.contDiff.comp hsq

lemma contDiff_velRadCutoff (R : ℝ) : ContDiff ℝ ∞ (velRadCutoff (d := d) R) :=
  contDiff_velUnitBump.comp (contDiff_id.const_smul R⁻¹)

lemma velUnitBump_nonneg (v : EuclideanSpace ℝ (Fin d)) : 0 ≤ velUnitBump v :=
  unitBump1D.nonneg

lemma velUnitBump_le_one (v : EuclideanSpace ℝ (Fin d)) : velUnitBump v ≤ 1 :=
  unitBump1D.le_one

lemma velUnitBump_eq_one {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ ≤ 1) :
    velUnitBump v = 1 := by
  refine unitBump1D.one_of_mem_closedBall ?_
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)]
  have hr : unitBump1D.rIn = 1 := rfl
  rw [hr]
  nlinarith [norm_nonneg v]

lemma velUnitBump_eq_zero {v : EuclideanSpace ℝ (Fin d)} (hv : 2 ≤ ‖v‖) :
    velUnitBump v = 0 := by
  by_contra hne
  have hmem : ‖v‖ ^ 2 ∈ Function.support unitBump1D := Function.mem_support.mpr hne
  rw [unitBump1D.support_eq, Metric.mem_ball, Real.dist_eq, sub_zero,
    abs_of_nonneg (sq_nonneg _)] at hmem
  have hr : unitBump1D.rOut = 2 := rfl
  rw [hr] at hmem
  nlinarith

lemma velRadCutoff_nonneg {R : ℝ} (v : EuclideanSpace ℝ (Fin d)) : 0 ≤ velRadCutoff R v :=
  velUnitBump_nonneg _

lemma velRadCutoff_le_one {R : ℝ} (v : EuclideanSpace ℝ (Fin d)) : velRadCutoff R v ≤ 1 :=
  velUnitBump_le_one _

lemma velRadCutoff_eq_one {R : ℝ} (hR : 0 < R) {v : EuclideanSpace ℝ (Fin d)}
    (hv : ‖v‖ ≤ R) : velRadCutoff R v = 1 := by
  refine velUnitBump_eq_one ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hR.le)]
  exact (inv_mul_le_one₀ hR).mpr hv

lemma velRadCutoff_eq_zero {R : ℝ} (hR : 0 < R) {v : EuclideanSpace ℝ (Fin d)}
    (hv : 2 * R ≤ ‖v‖) : velRadCutoff R v = 0 := by
  refine velUnitBump_eq_zero ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hR.le)]
  exact (le_inv_mul_iff₀ hR).mpr (by linarith)

private lemma iterate_velDeriv_smooth {k : ℕ} (i : Fin d) (m : ℕ)
    {h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hh : IsPhaseSmooth d (k + m : ℕ) h) :
    IsPhaseSmooth d (k : ℕ) ((velDeriv i)^[m] h) := by
  induction m generalizing k with
  | zero => simpa using hh
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    have hh' : IsPhaseSmooth d ((k + 1) + m : ℕ) h :=
      hh.of_le (by exact_mod_cast (by omega : k + 1 + m ≤ k + (m + 1)))
    exact (ih (k := k + 1) hh').velDeriv_smooth i

private lemma iterate_velDeriv_smooth_infty (i : Fin d) (m : ℕ)
    {h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hh : IsPhaseSmooth d ∞ h) :
    IsPhaseSmooth d ∞ ((velDeriv i)^[m] h) := by
  intro x₀
  refine contDiff_infty.mpr fun k ↦ ?_
  exact (iterate_velDeriv_smooth (k := k) i m hh.of_infty) x₀

private lemma velDeriv_const_smul_arg (c : ℝ) (i : Fin d)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContDiff ℝ 1 g)
    (v : EuclideanSpace ℝ (Fin d)) :
    velDeriv i (fun _ w ↦ g (c • w)) 0 v = c * velDeriv i (fun _ w ↦ g w) 0 (c • v) := by
  rw [velDeriv_def, velDeriv_def]
  have hline : HasDerivAt (fun s : ℝ ↦ c • v + (c * s) • EuclideanSpace.single i (1 : ℝ))
      (c • EuclideanSpace.single i (1 : ℝ)) 0 := by
    have h0 := (((hasDerivAt_id (0 : ℝ)).const_mul c).smul_const
      (EuclideanSpace.single i (1 : ℝ))).const_add (c • v)
    simpa only [id_eq, mul_one, one_mul, zero_mul, zero_smul, add_zero] using h0
  have hg1 : DifferentiableAt ℝ g (c • v) :=
    (hg.differentiable one_ne_zero).differentiableAt
  have heq0_c : c • v + (c * (0 : ℝ)) • EuclideanSpace.single i (1 : ℝ) = c • v := by simp
  have hg1_c : HasFDerivAt g (fderiv ℝ g (c • v))
      (c • v + (c * (0 : ℝ)) • EuclideanSpace.single i (1 : ℝ)) := by
    rw [heq0_c]; exact hg1.hasFDerivAt
  have hc1 : HasDerivAt (g ∘ fun s : ℝ ↦ c • v + (c * s) • EuclideanSpace.single i 1)
      ((fderiv ℝ g (c • v)) (c • EuclideanSpace.single i 1)) 0 :=
    hg1_c.comp_hasDerivAt 0 hline
  have hline3 : HasDerivAt (fun s : ℝ ↦ c • v + s • EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single i 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
      (EuclideanSpace.single i (1 : ℝ))).const_add (c • v)
  have heq0_3 : c • v + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ) = c • v := by simp
  have hg1_3 : HasFDerivAt g (fderiv ℝ g (c • v))
      (c • v + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ)) := by
    rw [heq0_3]; exact hg1.hasFDerivAt
  have hc2 : HasDerivAt (g ∘ fun s : ℝ ↦ c • v + s • EuclideanSpace.single i 1)
      ((fderiv ℝ g (c • v)) (EuclideanSpace.single i 1)) 0 :=
    hg1_3.comp_hasDerivAt 0 hline3
  have heq : (fun s : ℝ ↦ g (c • (v + s • EuclideanSpace.single i (1 : ℝ)))) =
      g ∘ fun s ↦ c • v + (c * s) • EuclideanSpace.single i (1 : ℝ) := by
    ext s; rw [Function.comp_apply, smul_add, smul_smul]
  rw [heq]
  change deriv (g ∘ fun s : ℝ ↦ c • v + (c * s) • EuclideanSpace.single i 1) 0 =
    c * deriv (g ∘ fun s : ℝ ↦ c • v + s • EuclideanSpace.single i 1) 0
  rw [hc1.deriv, hc2.deriv, map_smul, smul_eq_mul]

private lemma iterate_velDeriv_const_smul_arg (c : ℝ) (i : Fin d) (k : ℕ)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContDiff ℝ ∞ g)
    (v : EuclideanSpace ℝ (Fin d)) :
    (velDeriv i)^[k] (fun _ w ↦ g (c • w)) 0 v =
      c ^ k * (velDeriv i)^[k] (fun _ w ↦ g w) 0 (c • v) := by
  induction k generalizing v with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hsm : IsPhaseSmooth d ∞ (fun _ w ↦ g w) := fun _ ↦ hg.comp contDiff_snd
    have hiter_sm : IsPhaseSmooth d ∞ ((velDeriv i)^[k] (fun _ w ↦ g w)) :=
      iterate_velDeriv_smooth_infty i k hsm
    have hg_indep : ∀ (h0 : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ),
        (∀ x₁ x₂ w, h0 x₁ w = h0 x₂ w) →
        ∀ x₁ x₂ w, velDeriv i h0 x₁ w = velDeriv i h0 x₂ w := by
      intro h0 hh x₁ x₂ w
      simp only [velDeriv_def, hh x₁ x₂]
    have hconst_c : ∀ (m : ℕ) (x₁ x₂ w),
        (velDeriv i)^[m] (fun _ u ↦ g (c • u)) x₁ w =
          (velDeriv i)^[m] (fun _ u ↦ g (c • u)) x₂ w := by
      intro m
      induction m with
      | zero => intro _ _ _; rfl
      | succ m ihm =>
        intro x₁ x₂ w
        rw [Function.iterate_succ_apply']
        exact hg_indep _ ihm x₁ x₂ w
    have hconst : ∀ (m : ℕ) (x₁ x₂ w),
        (velDeriv i)^[m] (fun _ u ↦ g u) x₁ w =
          (velDeriv i)^[m] (fun _ u ↦ g u) x₂ w := by
      intro m
      induction m with
      | zero => intro _ _ _; rfl
      | succ m ihm =>
        intro x₁ x₂ w
        rw [Function.iterate_succ_apply']
        exact hg_indep _ ihm x₁ x₂ w
    have h1 : velDeriv i ((velDeriv i)^[k] (fun _ w ↦ g (c • w))) 0 v =
        velDeriv i (fun _ w ↦ c ^ k * (velDeriv i)^[k] (fun _ u ↦ g u) 0 (c • w)) 0 v := by
      rw [velDeriv_def, velDeriv_def]
      congr 1
      ext s
      rw [hconst_c k 0 0 (v + s • EuclideanSpace.single i 1),
        ih (v + s • EuclideanSpace.single i 1)]
    have hgk_cd : ContDiff ℝ 1 (fun w ↦ (velDeriv i)^[k] (fun _ u ↦ g u) 0 w) := by
      have h0 := ((hiter_sm.of_infty (k := 1)) 0).comp
        (contDiff_const (c := (0 : EuclideanSpace ℝ (Fin d))) |>.prodMk contDiff_id)
      simpa only [Function.comp_def, id_eq, add_zero, toUnitAddTorus_zero,
        Nat.cast_one] using h0
    rw [h1, velDeriv_const_mul (c ^ k) _ i]
    dsimp only
    rw [velDeriv_const_smul_arg c i hgk_cd v]
    have h2 : velDeriv i (fun _ u ↦ (velDeriv i)^[k] (fun _ y ↦ g y) 0 u) 0 (c • v) =
        velDeriv i ((velDeriv i)^[k] (fun _ y ↦ g y)) 0 (c • v) := rfl
    rw [h2]
    ring

private lemma velOnlyMultiDeriv_const_smul_arg (c : ℝ) (β : Fin d → ℕ)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContDiff ℝ ∞ g)
    (v : EuclideanSpace ℝ (Fin d)) :
    velOnlyMultiDeriv β (fun w ↦ g (c • w)) v =
      c ^ (∑ i, β i) * velOnlyMultiDeriv β g (c • v) := by
  rw [velOnlyMultiDeriv_eq_phasePartialDeriv β (fun _ w ↦ g (c • w)) 0 v,
    velOnlyMultiDeriv_eq_phasePartialDeriv β (fun _ w ↦ g w) 0 (c • v),
    phasePartialDeriv_eq_foldr, phasePartialDeriv_eq_foldr]
  rw [foldr_torusDeriv_zero, foldr_torusDeriv_zero]
  have hfold : ∀ (n : ℕ) (m : Fin n → ℕ) (idx : Fin n → Fin d)
      (g : EuclideanSpace ℝ (Fin d) → ℝ), ContDiff ℝ ∞ g →
      ∀ v, Fin.foldr n (fun i f ↦ (velDeriv (idx i))^[m i] f) (fun _ w ↦ g (c • w)) 0 v =
        c ^ (∑ i, m i) *
          Fin.foldr n (fun i f ↦ (velDeriv (idx i))^[m i] f) (fun _ w ↦ g w) 0 (c • v) := by
    intro n
    induction n with
    | zero => intro _ _ _ _ v; simp
    | succ n ih =>
      intro m idx g hg v
      rw [Fin.foldr_succ, Fin.foldr_succ, Fin.sum_univ_succ]
      let G : EuclideanSpace ℝ (Fin d) → ℝ :=
        fun w ↦ Fin.foldr n (fun i f ↦ (velDeriv (idx i.succ))^[m i.succ] f)
          (fun _ u ↦ g u) 0 w
      have hG_cd : ContDiff ℝ ∞ G := by
        have hrec_cd : ∀ (k : ℕ) (m' : Fin k → ℕ) (idx' : Fin k → Fin d)
            (F : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ),
            IsPhaseSmooth d ∞ F →
            IsPhaseSmooth d ∞ (Fin.foldr k (fun i f ↦ (velDeriv (idx' i))^[m' i] f) F) := by
          intro k
          induction k with
          | zero => intro _ _ F hF; exact hF
          | succ k ihk =>
            intro m' idx' F hF
            rw [Fin.foldr_succ]
            exact iterate_velDeriv_smooth_infty (idx' 0) (m' 0)
              (ihk (fun i ↦ m' i.succ) (fun i ↦ idx' i.succ) F hF)
        have hsm_all : IsPhaseSmooth d ∞ (fun (_ : UnitAddTorus (Fin d)) u ↦ g u) :=
          fun _ ↦ hg.comp contDiff_snd
        refine contDiff_infty.mpr fun r ↦ ?_
        have h0 := (((hrec_cd n (fun i ↦ m i.succ) (fun i ↦ idx i.succ)
          (fun _ u ↦ g u) hsm_all).of_infty (k := r)) 0).comp
          (contDiff_const (c := (0 : EuclideanSpace ℝ (Fin d))) |>.prodMk contDiff_id)
        simpa only [Function.comp_def, id_eq, add_zero, toUnitAddTorus_zero] using h0
      have hG_indep : ∀ (k : ℕ) (m' : Fin k → ℕ) (idx' : Fin k → Fin d)
          (F : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ),
          (∀ x₁ x₂ w, F x₁ w = F x₂ w) →
          ∀ x₁ x₂ w, Fin.foldr k (fun i f ↦ (velDeriv (idx' i))^[m' i] f) F x₁ w =
            Fin.foldr k (fun i f ↦ (velDeriv (idx' i))^[m' i] f) F x₂ w := by
        intro k
        induction k with
        | zero => intro _ _ F hF; exact hF
        | succ k ihk =>
          intro m' idx' F hF
          have hiter : ∀ (a : ℕ) (j : Fin d)
              (H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ),
              (∀ x₁ x₂ w, H x₁ w = H x₂ w) →
              ∀ x₁ x₂ w, (velDeriv j)^[a] H x₁ w = (velDeriv j)^[a] H x₂ w := by
            intro a j
            induction a with
            | zero => intro H hH; exact hH
            | succ a iha =>
              intro H hH x₁ x₂ w
              rw [Function.iterate_succ_apply']
              simp only [velDeriv_def, iha H hH x₁ x₂]
          intro x₁ x₂ w
          rw [Fin.foldr_succ]
          exact hiter (m' 0) (idx' 0) _ (ihk (fun i ↦ m' i.succ) (fun i ↦ idx' i.succ) F hF)
            x₁ x₂ w
      have hstep : ∀ a (F₁ F₂ : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ),
          (∀ w, F₁ 0 w = F₂ 0 w) → (∀ x₁ x₂ w, F₁ x₁ w = F₁ x₂ w) →
          (∀ x₁ x₂ w, F₂ x₁ w = F₂ x₂ w) →
          ∀ w, (velDeriv (idx 0))^[a] F₁ 0 w = (velDeriv (idx 0))^[a] F₂ 0 w := by
        intro a
        induction a with
        | zero => intro F₁ F₂ h12 _ _ w; exact h12 w
        | succ a iha =>
          intro F₁ F₂ h12 h1 h2 w
          simp only [Function.iterate_succ_apply', velDeriv_def]
          have h1' : ∀ x₁ x₂ u, (velDeriv (idx 0))^[a] F₁ x₁ u =
              (velDeriv (idx 0))^[a] F₁ x₂ u := by
            intro x₁ x₂ u
            clear h12 h2 w iha F₂
            induction a generalizing u with
            | zero => exact h1 x₁ x₂ u
            | succ a ia =>
              rw [Function.iterate_succ_apply', velDeriv_def, velDeriv_def]
              congr 1; ext s; exact ia (u + s • EuclideanSpace.single (idx 0) 1)
          have h2' : ∀ x₁ x₂ u, (velDeriv (idx 0))^[a] F₂ x₁ u =
              (velDeriv (idx 0))^[a] F₂ x₂ u := by
            intro x₁ x₂ u
            clear h12 h1 w iha F₁ h1'
            induction a generalizing u with
            | zero => exact h2 x₁ x₂ u
            | succ a ia =>
              rw [Function.iterate_succ_apply', velDeriv_def, velDeriv_def]
              congr 1; ext s; exact ia (u + s • EuclideanSpace.single (idx 0) 1)
          congr 1; ext s; rw [h1' 0 0, h2' 0 0]; exact iha F₁ F₂ h12 h1 h2 _
      have hcongr_lhs := hstep (m 0)
        (Fin.foldr n (fun i f ↦ (velDeriv (idx i.succ))^[m i.succ] f) (fun _ w ↦ g (c • w)))
        (fun _ w ↦ c ^ (∑ i : Fin n, m i.succ) * G (c • w))
        (fun w ↦ ih (fun i ↦ m i.succ) (fun i ↦ idx i.succ) g hg w)
        (hG_indep n (fun i ↦ m i.succ) (fun i ↦ idx i.succ) (fun _ w ↦ g (c • w))
          fun _ _ _ ↦ rfl)
        (fun _ _ _ ↦ rfl) v
      have hcongr_rhs := hstep (m 0)
        (Fin.foldr n (fun i f ↦ (velDeriv (idx i.succ))^[m i.succ] f) (fun _ w ↦ g w))
        (fun _ w ↦ G w) (fun _ ↦ rfl)
        (hG_indep n (fun i ↦ m i.succ) (fun i ↦ idx i.succ) (fun _ w ↦ g w) fun _ _ _ ↦ rfl)
        (fun _ _ _ ↦ rfl) (c • v)
      have hconst_mul_iter : ∀ (a : ℕ) (k0 : ℝ) (F0 : EuclideanSpace ℝ (Fin d) → ℝ),
          ContDiff ℝ ∞ F0 →
          ∀ w, (velDeriv (idx 0))^[a] (fun _ u ↦ k0 * F0 u) 0 w =
            k0 * (velDeriv (idx 0))^[a] (fun _ u ↦ F0 u) 0 w := by
        intro a k0 F0 hF0 w
        induction a generalizing w with
        | zero => rfl
        | succ a iha =>
          rw [Function.iterate_succ_apply']
          have hsm_F0 : IsPhaseSmooth d ∞ (fun _ u ↦ F0 u) := fun _ ↦ hF0.comp contDiff_snd
          have heq : (velDeriv (idx 0))^[a] (fun _ u ↦ k0 * F0 u) =
              fun _ u ↦ k0 * (velDeriv (idx 0))^[a] (fun _ u ↦ F0 u) 0 u := by
            clear w iha
            have hindep : ∀ (m : ℕ) x₁ x₂ u,
                (velDeriv (idx 0))^[m] (fun _ y ↦ F0 y) x₁ u =
                  (velDeriv (idx 0))^[m] (fun _ y ↦ F0 y) x₂ u := by
              intro m; induction m with | zero => exact fun _ _ _ ↦ rfl | succ m im =>
                intro x₁ x₂ u; rw [Function.iterate_succ_apply', velDeriv_def, velDeriv_def]
                congr 1; ext s; exact im x₁ x₂ _
            induction a with
            | zero => ext x u; rfl
            | succ a ia =>
              ext x u
              simp only [Function.iterate_succ_apply', ia, velDeriv_def]
              have hsm_a := (iterate_velDeriv_smooth_infty (idx 0) a hsm_F0).of_infty (k := 1)
              exact deriv_const_mul k0 (hsm_a.hasDerivAt_vel (idx 0) 0 u 0).differentiableAt
          simp only [heq, velDeriv_def]
          have hsm_a := (iterate_velDeriv_smooth_infty (idx 0) a hsm_F0).of_infty (k := 1)
          rw [deriv_const_mul k0 (hsm_a.hasDerivAt_vel (idx 0) 0 w 0).differentiableAt]
          simp only [Function.iterate_succ_apply', velDeriv_def]
      have hGc_cd : ContDiff ℝ ∞ (fun u ↦ G (c • u)) :=
        hG_cd.comp (contDiff_id.const_smul c)
      rw [hcongr_lhs, hcongr_rhs,
        hconst_mul_iter (m 0) (c ^ (∑ i : Fin n, m i.succ)) (fun u ↦ G (c • u)) hGc_cd v,
        iterate_velDeriv_const_smul_arg c (idx 0) (m 0) hG_cd v, pow_add]
      ring
  simpa only [id_eq] using hfold d β id g hg v

lemma exists_velRadCutoff_deriv_bound (d : ℕ) (β : Fin d → ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ {R : ℝ}, 1 ≤ R → ∀ v : EuclideanSpace ℝ (Fin d),
      |velOnlyMultiDeriv β (velRadCutoff (d := d) R) v| ≤ M := by
  have hsm_ub : IsPhaseSmooth d ∞ (fun _ w ↦ velUnitBump (d := d) w) :=
    fun _ ↦ contDiff_velUnitBump.comp contDiff_snd
  have hsm_d : IsPhaseSmooth d 0
      (phasePartialDeriv 0 β (fun _ w ↦ velUnitBump (d := d) w)) :=
    IsPhaseSmooth.phasePartialDeriv_smooth (k := 0) 0 β hsm_ub.of_infty
  have hcd : ContDiff ℝ 0 (velOnlyMultiDeriv β (velUnitBump (d := d))) := by
    have heq : (velOnlyMultiDeriv β (velUnitBump (d := d))) =
        fun v ↦ phasePartialDeriv 0 β (fun _ w ↦ velUnitBump w) 0 v := by
      ext v; exact velOnlyMultiDeriv_eq_phasePartialDeriv β (fun _ w ↦ velUnitBump w) 0 v
    rw [heq]
    have h0 := (hsm_d 0).comp
      (contDiff_const (c := (0 : EuclideanSpace ℝ (Fin d))) |>.prodMk contDiff_id)
    simpa only [Function.comp_def, id_eq, add_zero, toUnitAddTorus_zero] using h0
  have hne : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 2).Nonempty :=
    ⟨0, Metric.mem_closedBall_self (by norm_num)⟩
  obtain ⟨v0, _, hv0⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) 2).exists_isMaxOn
      hne hcd.continuous.abs.continuousOn
  let M : ℝ := max 1 |velOnlyMultiDeriv β (velUnitBump (d := d)) v0|
  refine ⟨M, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun {R} hR v ↦ ?_⟩
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hinv_nn : 0 ≤ R⁻¹ := inv_nonneg.mpr hRpos.le
  have hinv_le : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR
  have hpow_le : (R⁻¹) ^ (∑ i, β i) ≤ 1 := pow_le_one₀ hinv_nn hinv_le
  have heq : velOnlyMultiDeriv β (velRadCutoff R) v =
      (R⁻¹) ^ (∑ i, β i) * velOnlyMultiDeriv β velUnitBump (R⁻¹ • v) :=
    velOnlyMultiDeriv_const_smul_arg R⁻¹ β contDiff_velUnitBump v
  rw [heq, abs_mul, abs_of_nonneg (pow_nonneg hinv_nn _)]
  have hmax : |velOnlyMultiDeriv β velUnitBump (R⁻¹ • v)| ≤ M := by
    by_cases hmem : ‖R⁻¹ • v‖ ≤ 2
    · exact (hv0 (by simpa [Metric.mem_closedBall, dist_zero_right] using hmem)).trans
        (le_max_right _ _)
    · push Not at hmem
      rw [velOnlyMultiDeriv_eq_phasePartialDeriv β (fun _ w ↦ velUnitBump w) 0 (R⁻¹ • v),
        phasePartialDeriv_vanish_outside_ball 0 β
          (fun _ w hw ↦ velUnitBump_eq_zero hw.le) 0 (R⁻¹ • v) hmem,
        abs_zero]
      exact (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).le
  calc (R⁻¹) ^ (∑ i, β i) * |velOnlyMultiDeriv β velUnitBump (R⁻¹ • v)|
      ≤ 1 * M := mul_le_mul hpow_le hmax (abs_nonneg _) zero_le_one
    _ = M := one_mul M

private lemma velOnlyMultiDeriv_velRadCutoff_sub_one_eq_zero {R : ℝ} (hR : 0 < R)
    (β : Fin d → ℕ) {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ < R) :
    velOnlyMultiDeriv β (fun w ↦ velRadCutoff R w - 1) v = 0 := by
  have hev : (fun w ↦ velRadCutoff R w - 1) =ᶠ[nhds v] 0 := by
    have hopen : IsOpen {w : EuclideanSpace ℝ (Fin d) | ‖w‖ < R} :=
      isOpen_lt continuous_norm continuous_const
    filter_upwards [hopen.mem_nhds hv] with w hw
    dsimp only [Pi.zero_apply]
    rw [velRadCutoff_eq_one hR hw.le, sub_self]
  rw [velOnlyMultiDeriv_eq_phasePartialDeriv β (fun _ w ↦ velRadCutoff R w - 1) 0 v,
    phasePartialDeriv_eq_foldr]
  rw [foldr_torusDeriv_zero]
  have hloc : ∀ (F : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
      (n : ℕ) (m : Fin n → ℕ) (idx : Fin n → Fin d) (w : EuclideanSpace ℝ (Fin d)),
      (fun u ↦ F 0 u) =ᶠ[nhds w] 0 →
      (∀ x₁ x₂ u, F x₁ u = F x₂ u) →
      (fun u ↦ Fin.foldr n (fun i f ↦ (velDeriv (idx i))^[m i] f) F 0 u) =ᶠ[nhds w] 0 := by
    intro F n
    induction n with
    | zero => intro _ _ _ hF _; exact hF
    | succ n ih =>
      intro m idx w hF hFindep
      rw [Fin.foldr_succ]
      have hG : (fun u ↦ Fin.foldr n (fun i f ↦ (velDeriv (idx i.succ))^[m i.succ] f)
          F 0 u) =ᶠ[nhds w] 0 := ih (fun i ↦ m i.succ) (fun i ↦ idx i.succ) w hF hFindep
      have hGindep : ∀ x₁ x₂ u,
          Fin.foldr n (fun i f ↦ (velDeriv (idx i.succ))^[m i.succ] f) F x₁ u =
          Fin.foldr n (fun i f ↦ (velDeriv (idx i.succ))^[m i.succ] f) F x₂ u := by
        intro x₁ x₂ u
        clear hF hG w
        suffices ∀ k (m' : Fin k → ℕ) (idx' : Fin k → Fin d),
            ∀ x₁ x₂ u, Fin.foldr k (fun i f ↦ (velDeriv (idx' i))^[m' i] f) F x₁ u =
              Fin.foldr k (fun i f ↦ (velDeriv (idx' i))^[m' i] f) F x₂ u from
          this n (fun i ↦ m i.succ) (fun i ↦ idx i.succ) x₁ x₂ u
        intro k; induction k with | zero => exact fun _ _ ↦ hFindep | succ k ihk =>
          intro m' idx'
          suffices ∀ a j (H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ),
              (∀ x₁ x₂ u, H x₁ u = H x₂ u) →
              ∀ x₁ x₂ u, (velDeriv j)^[a] H x₁ u = (velDeriv j)^[a] H x₂ u by
            intro x₁ x₂ u; rw [Fin.foldr_succ]
            exact this (m' 0) (idx' 0) _ (ihk (fun i ↦ m' i.succ) (fun i ↦ idx' i.succ))
              x₁ x₂ u
          intro a j H hH; induction a with | zero => exact hH | succ a iha =>
            intro x₁ x₂ u; rw [Function.iterate_succ_apply', velDeriv_def, velDeriv_def]
            congr 1; ext s; exact iha x₁ x₂ _
      suffices ∀ a (G0 : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ),
          (fun u ↦ G0 0 u) =ᶠ[nhds w] 0 → (∀ x₁ x₂ u, G0 x₁ u = G0 x₂ u) →
          (fun u ↦ (velDeriv (idx 0))^[a] G0 0 u) =ᶠ[nhds w] 0 from
        this (m 0) _ hG hGindep
      intro a
      induction a with
      | zero => intro G0 hG0 _; exact hG0
      | succ a iha =>
        intro G0 hG0 hG0_indep
        have hprev := iha G0 hG0 hG0_indep
        obtain ⟨U, hU_nhds, hU_eq⟩ := hprev.exists_mem
        obtain ⟨V, hVU, hV_open, hwV⟩ := mem_nhds_iff.mp hU_nhds
        filter_upwards [hV_open.mem_nhds hwV] with u huV
        rw [Function.iterate_succ_apply', velDeriv_def]
        have hev_s : (fun s : ℝ ↦ (velDeriv (idx 0))^[a] G0 0
            (u + s • EuclideanSpace.single (idx 0) 1)) =ᶠ[nhds 0] 0 := by
          have hcont :
              Continuous (fun s : ℝ ↦ u + s • EuclideanSpace.single (idx 0) (1 : ℝ)) :=
            continuous_const.add (continuous_id.smul continuous_const)
          have hopen_s :
              IsOpen {s : ℝ | u + s • EuclideanSpace.single (idx 0) (1 : ℝ) ∈ V} :=
            hV_open.preimage hcont
          have h0_s : (0 : ℝ) ∈
              {s : ℝ | u + s • EuclideanSpace.single (idx 0) (1 : ℝ) ∈ V} := by
            simpa using huV
          filter_upwards [hopen_s.mem_nhds h0_s] with s hs
          exact hU_eq (hVU hs)
        rw [hev_s.deriv_eq]; simp
  exact (hloc _ d β id v hev (fun _ _ _ ↦ rfl)).self_of_nhds

end RadialCutoffAndScaling

section PhaseLeibnizAndConvergence

variable {d : ℕ}

private lemma phasePartialDeriv_velFun_mul_zero_left (β : Fin d → ℕ) :
    ∃ (S : Finset ((Fin d → ℕ) × (Fin d → ℕ)))
      (c : (Fin d → ℕ) × (Fin d → ℕ) → ℝ),
      (∀ p ∈ S, ∑ i, p.2 i < ∑ i, β i) ∧
      ∀ {g : EuclideanSpace ℝ (Fin d) → ℝ}
        {h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ},
        ContDiff ℝ ∞ g → IsPhaseSmooth d ∞ h → ∀ x v,
          phasePartialDeriv 0 β (fun y w ↦ g w * h y w) x v =
            g v * phasePartialDeriv 0 β h x v +
              ∑ p ∈ S, c p * velOnlyMultiDeriv p.1 g v * phasePartialDeriv 0 p.2 h x v := by
  obtain ⟨S, c, hS_lt, hS_eq⟩ := exists_leibniz_velOnlyMultiDeriv_mul d β
  refine ⟨S, c, hS_lt, fun {g h} hg hh x v ↦ ?_⟩
  have hgx : ContDiff ℝ ∞ (fun w ↦ h x w) := by
    refine contDiff_infty.mpr fun n ↦ ?_
    have h0 := ((hh.of_infty (k := n)) x).comp
      (contDiff_const (c := (0 : EuclideanSpace ℝ (Fin d))) |>.prodMk contDiff_id)
    simpa only [Function.comp_def, id_eq, add_zero, toUnitAddTorus_zero] using h0
  rw [← velOnlyMultiDeriv_eq_phasePartialDeriv β (fun y w ↦ g w * h y w) x v,
    ← velOnlyMultiDeriv_eq_phasePartialDeriv β h x v]
  have heq := hS_eq hg hgx v
  refine heq.trans ?_
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [velOnlyMultiDeriv_eq_phasePartialDeriv p.2 h x v]

private lemma torusDeriv_velFun_mul (i : Fin d) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    {F : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : IsPhaseSmooth d 1 F) (x : UnitAddTorus (Fin d)) (v : EuclideanSpace ℝ (Fin d)) :
    torusDeriv i (fun y w ↦ f w * F y w) x v = f v * torusDeriv i F x v := by
  rw [torusDeriv_def, torusDeriv_def]
  have hd_F := (hF.hasDerivAt_torus i x v 0).differentiableAt
  exact deriv_const_mul (f v) hd_F

lemma phasePartialDeriv_velFun_mul (α β : Fin d → ℕ) :
    ∃ (S : Finset ((Fin d → ℕ) × (Fin d → ℕ)))
      (c : (Fin d → ℕ) × (Fin d → ℕ) → ℝ),
      (∀ p ∈ S, ∑ i, p.2 i < ∑ i, β i) ∧
      ∀ {g : EuclideanSpace ℝ (Fin d) → ℝ}
        {h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ},
        ContDiff ℝ ∞ g → IsPhaseSmooth d ∞ h → ∀ x v,
          phasePartialDeriv α β (fun y w ↦ g w * h y w) x v =
            g v * phasePartialDeriv α β h x v +
              ∑ p ∈ S, c p * velOnlyMultiDeriv p.1 g v * phasePartialDeriv α p.2 h x v := by
  obtain ⟨S, c, hS_lt, hS_zero⟩ := phasePartialDeriv_velFun_mul_zero_left (d := d) β
  refine ⟨S, c, hS_lt, ?_⟩
  intro g h hg hh
  suffices ∀ (n : ℕ) (γ : Fin d → ℕ), ∑ i, γ i = n →
      ∀ x v, phasePartialDeriv γ β (fun y w ↦ g w * h y w) x v =
        g v * phasePartialDeriv γ β h x v +
          ∑ p ∈ S, c p * velOnlyMultiDeriv p.1 g v * phasePartialDeriv γ p.2 h x v from
    this (∑ i, α i) α rfl
  intro n
  induction n with
  | zero =>
    intro γ hγ x v
    have hγ0 : γ = 0 := by
      ext i; exact (Finset.sum_eq_zero_iff.mp hγ) i (Finset.mem_univ i)
    subst hγ0
    exact hS_zero hg hh x v
  | succ n ih =>
    intro γ hγ x v
    have hex : ∃ j : Fin d, γ j ≠ 0 := by
      by_contra hall; push Not at hall
      have hz : ∑ i, γ i = 0 := Finset.sum_eq_zero fun i _ ↦ hall i
      omega
    obtain ⟨j, hj⟩ := hex
    let γ' : Fin d → ℕ := fun i ↦ if i = j then γ i - 1 else γ i
    have hγ_eq : γ = γ' + Pi.single j 1 := by
      ext i; simp only [Pi.add_apply, Pi.single_apply, γ']
      split_ifs with h1 <;> [subst h1; simp]; omega
    have hsum' : ∑ i, γ' i = n := by
      have hs := Finset.add_sum_erase Finset.univ γ (Finset.mem_univ j)
      have hs' := Finset.add_sum_erase Finset.univ γ' (Finset.mem_univ j)
      have hrest : ∑ i ∈ Finset.univ.erase j, γ' i = ∑ i ∈ Finset.univ.erase j, γ i :=
        Finset.sum_congr rfl fun i hi ↦ by simp [γ', (Finset.mem_erase.mp hi).1]
      have hgj : 1 ≤ γ j := Nat.one_le_iff_ne_zero.mpr hj
      have hgj' : γ' j = γ j - 1 := by simp [γ']
      omega
    have hg_sm : IsPhaseSmooth d ∞ (fun _ w ↦ g w) := fun _ ↦ hg.comp contDiff_snd
    have hgh_sm : IsPhaseSmooth d ∞ (fun y w ↦ g w * h y w) := hg_sm.mul hh
    have h1 : phasePartialDeriv γ β (fun y w ↦ g w * h y w) x v =
        torusDeriv j (phasePartialDeriv γ' β (fun y w ↦ g w * h y w)) x v := by
      rw [hγ_eq, ← phasePartialDeriv_add_single_left_sharp γ' β j hgh_sm.of_infty]
    have hih_fun : phasePartialDeriv γ' β (fun y w ↦ g w * h y w) =
        fun y w ↦ g w * phasePartialDeriv γ' β h y w +
          ∑ p ∈ S, (c p * velOnlyMultiDeriv p.1 g w) * phasePartialDeriv γ' p.2 h y w := by
      ext y w
      rw [ih γ' hsum' y w]
    have h_p1 : IsPhaseSmooth d 1 (fun y w ↦ g w * phasePartialDeriv γ' β h y w) :=
      hg_sm.of_infty.mul (IsPhaseSmooth.phasePartialDeriv_smooth γ' β hh.of_infty)
    have h_p2 : ∀ p ∈ S, IsPhaseSmooth d 1
        (fun y w ↦ (c p * velOnlyMultiDeriv p.1 g w) * phasePartialDeriv γ' p.2 h y w) := by
      intro p _
      have hvp : IsPhaseSmooth d ∞ (fun _ w ↦ velOnlyMultiDeriv p.1 g w) := by
        have heq : (fun y w ↦ velOnlyMultiDeriv p.1 g w) =
            phasePartialDeriv 0 p.1 (fun _ w ↦ g w) := by
          ext y w; exact velOnlyMultiDeriv_eq_phasePartialDeriv p.1 (fun _ w ↦ g w) y w
        rw [heq]
        intro x₀
        refine contDiff_infty.mpr fun m ↦ ?_
        exact (IsPhaseSmooth.phasePartialDeriv_smooth 0 p.1 hg_sm.of_infty) x₀
      exact ((IsPhaseSmooth.const (c p)).mul hvp).of_infty.mul
        (IsPhaseSmooth.phasePartialDeriv_smooth γ' p.2 hh.of_infty)
    have h_sum_sm : IsPhaseSmooth d 1 (fun y w ↦
        ∑ p ∈ S, (c p * velOnlyMultiDeriv p.1 g w) * phasePartialDeriv γ' p.2 h y w) :=
      IsPhaseSmooth.sum S _ h_p2
    rw [h1, hih_fun]
    change torusDeriv j ((fun y w ↦ g w * phasePartialDeriv γ' β h y w) +
        (fun y w ↦ ∑ p ∈ S, (c p * velOnlyMultiDeriv p.1 g w) *
          phasePartialDeriv γ' p.2 h y w)) x v = _
    rw [torusDeriv_add h_p1 h_sum_sm j]
    change torusDeriv j (fun y w ↦ g w * phasePartialDeriv γ' β h y w) x v +
        torusDeriv j (fun y w ↦ ∑ p ∈ S, (c p * velOnlyMultiDeriv p.1 g w) *
          phasePartialDeriv γ' p.2 h y w) x v = _
    rw [torusDeriv_velFun_mul j g (IsPhaseSmooth.phasePartialDeriv_smooth γ' β hh.of_infty)
      x v]
    have htor_sum : torusDeriv j (fun y w ↦
          ∑ p ∈ S, (c p * velOnlyMultiDeriv p.1 g w) * phasePartialDeriv γ' p.2 h y w) x v =
        ∑ p ∈ S, (c p * velOnlyMultiDeriv p.1 g v) *
          torusDeriv j (phasePartialDeriv γ' p.2 h) x v := by
      have htor_s : ∀ (U : Finset ((Fin d → ℕ) × (Fin d → ℕ)))
          (F : ((Fin d → ℕ) × (Fin d → ℕ)) →
            UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ),
          (∀ p ∈ U, IsPhaseSmooth d 1 (F p)) →
          torusDeriv j (fun y w ↦ ∑ p ∈ U, F p y w) x v =
            ∑ p ∈ U, torusDeriv j (F p) x v := by
        intro U F hFU
        induction U using Finset.induction with
        | empty => simp [torusDeriv_def]
        | @insert a U ha ihU =>
          have hadd : (fun y w ↦ ∑ p ∈ insert a U, F p y w) =
              F a + fun y w ↦ ∑ p ∈ U, F p y w := by
            ext y w; exact Finset.sum_insert ha
          rw [hadd, torusDeriv_add (hFU a (Finset.mem_insert_self a U))
            (IsPhaseSmooth.sum U F fun p hp ↦ hFU p (Finset.mem_insert_of_mem hp)) j]
          change torusDeriv j (F a) x v +
            torusDeriv j (fun y w ↦ ∑ p ∈ U, F p y w) x v = _
          rw [ihU fun p hp ↦ hFU p (Finset.mem_insert_of_mem hp), Finset.sum_insert ha]
      rw [htor_s S
        (fun p y w ↦ (c p * velOnlyMultiDeriv p.1 g w) * phasePartialDeriv γ' p.2 h y w) h_p2]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      exact torusDeriv_velFun_mul j (fun w ↦ c p * velOnlyMultiDeriv p.1 g w)
        (IsPhaseSmooth.phasePartialDeriv_smooth γ' p.2 hh.of_infty) x v
    rw [htor_sum, hγ_eq]
    have hL1 : phasePartialDeriv (γ' + Pi.single j 1) β h x v =
        torusDeriv j (phasePartialDeriv γ' β h) x v :=
      (phasePartialDeriv_add_single_left_sharp γ' β j hh.of_infty).symm ▸ rfl
    rw [← hL1]
    congr 1
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hLp : phasePartialDeriv (γ' + Pi.single j 1) p.2 h x v =
        torusDeriv j (phasePartialDeriv γ' p.2 h) x v :=
      (phasePartialDeriv_add_single_left_sharp γ' p.2 j hh.of_infty).symm ▸ rfl
    rw [← hLp]

lemma velOnlyMultiDeriv_const_eq_zero (β : Fin d → ℕ) (hβ : β ≠ 0) (c : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    velOnlyMultiDeriv β (fun _ ↦ c) v = 0 := by
  obtain ⟨j, hj⟩ : ∃ j : Fin d, β j ≠ 0 := by
    by_contra hall; push Not at hall; exact hβ (funext hall)
  let β' : Fin d → ℕ := fun i ↦ if i = j then β i - 1 else β i
  have hβ_eq : β = β' + Pi.single j 1 := by
    ext i; simp only [Pi.add_apply, Pi.single_apply, β']
    split_ifs with h1 <;> [subst h1; simp]; omega
  rw [velOnlyMultiDeriv_eq_phasePartialDeriv β (fun _ _ ↦ c) 0 v, hβ_eq,
    phasePartialDeriv_add_single_right 0 β' j (IsPhaseSmooth.const c), velDeriv_def]
  have hconst : ∀ y u₁ u₂, phasePartialDeriv 0 β' (fun _ _ ↦ c) y u₁ =
      phasePartialDeriv 0 β' (fun _ _ ↦ c) y u₂ := by
    have hgen : ∀ (n : ℕ) (m : Fin n → ℕ) (idx : Fin n → Fin d)
        (F : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ),
        (∀ y u₁ u₂, F y u₁ = F y u₂) →
        ∀ y u₁ u₂, Fin.foldr n (fun i f ↦ (velDeriv (idx i))^[m i] f) F y u₁ =
          Fin.foldr n (fun i f ↦ (velDeriv (idx i))^[m i] f) F y u₂ := by
      intro n
      induction n with
      | zero => intro _ _ F hF; exact hF
      | succ n ih =>
        intro m idx F hF
        have hstep : ∀ a (G : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ),
            (∀ y u₁ u₂, G y u₁ = G y u₂) →
            ∀ y u₁ u₂, (velDeriv (idx 0))^[a] G y u₁ = (velDeriv (idx 0))^[a] G y u₂ := by
          intro a
          induction a with
          | zero => intro G hG; exact hG
          | succ a iha =>
            intro G hG y u₁ u₂
            rw [Function.iterate_succ_apply', velDeriv_def, velDeriv_def]
            have hc1 : (fun s : ℝ ↦ (velDeriv (idx 0))^[a] G y
                (u₁ + s • EuclideanSpace.single (idx 0) 1)) =
                fun _ ↦ (velDeriv (idx 0))^[a] G y u₁ := funext fun s ↦ iha G hG y _ u₁
            have hc2 : (fun s : ℝ ↦ (velDeriv (idx 0))^[a] G y
                (u₂ + s • EuclideanSpace.single (idx 0) 1)) =
                fun _ ↦ (velDeriv (idx 0))^[a] G y u₁ := funext fun s ↦ iha G hG y _ u₁
            rw [hc1, hc2]
        intro y u₁ u₂
        rw [Fin.foldr_succ]
        exact hstep (m 0) _ (ih (fun i ↦ m i.succ) (fun i ↦ idx i.succ) F hF) y u₁ u₂
    intro y u₁ u₂
    rw [phasePartialDeriv_eq_foldr]
    rw [foldr_torusDeriv_zero]
    exact hgen d β' id (fun _ _ ↦ c) (fun _ _ _ ↦ rfl) y u₁ u₂
  have heqc : (fun s : ℝ ↦ phasePartialDeriv 0 β' (fun _ _ ↦ c) 0
      (v + s • EuclideanSpace.single j 1)) =
      fun _ ↦ phasePartialDeriv 0 β' (fun _ _ ↦ c) 0 v := funext fun s ↦ hconst 0 _ v
  rw [heqc]
  simp

private lemma tendsto_finset_sum_zero {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (nhds 0)) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (nhds 0) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    have hsum : (fun n ↦ ∑ i ∈ insert a s, f i n) = fun n ↦ f a n + ∑ i ∈ s, f i n :=
      funext fun n ↦ Finset.sum_insert ha
    rw [hsum, show (0 : ℝ) = 0 + 0 by ring]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

lemma integrable_sq_phasePartialDeriv_of_phaseSobolevENorm_lt_top {d k : ℕ}
    {h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hh_sm : IsPhaseSmooth d k h) (hh_fin : phaseSobolevENorm k h < ⊤)
    {α β : Fin d → ℕ} (hord : ∑ i, α i + ∑ i, β i ≤ k) :
    Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (phasePartialDeriv α β h q.1 q.2) ^ 2) (volume.prod volume) := by
  have hp : (α, β) ∈ phaseMultiIndices d k := mem_phaseMultiIndices.mpr hord
  rw [phaseSobolevENorm_def] at hh_fin
  have hlt : eLpNorm (Function.uncurry (phasePartialDeriv α β h)) 2 (volume.prod volume) < ⊤ :=
    (ENNReal.sum_lt_top.mp hh_fin) (α, β) hp
  have hsm_p : IsPhaseSmooth d 0 (phasePartialDeriv α β h) :=
    IsPhaseSmooth.phasePartialDeriv_smooth α β
      (hh_sm.of_le (by exact_mod_cast (by omega : 0 + ∑ i, α i + ∑ i, β i ≤ k)))
  have hmem : MemLp (Function.uncurry (phasePartialDeriv α β h)) 2 (volume.prod volume) := hlt
  exact (memLp_two_iff_integrable_sq hsm_p.continuous.aestronglyMeasurable).mp hmem

lemma tendsto_phaseNormSq_velRadCutoff_sub {d : ℕ}
    {h₀ : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hh₀_sm : IsPhaseSmooth d ∞ h₀)
    (hh₀_fin : ∀ k : ℕ, phaseSobolevENorm k h₀ < ⊤) (k : ℕ) :
    Tendsto (fun n : ℕ ↦
      phaseNormSq d k (fun x v ↦ velRadCutoff (n + 4 : ℝ) v * h₀ x v - h₀ x v))
      atTop (nhds 0) := by
  simp_rw [phaseNormSq_def]
  refine tendsto_finset_sum_zero _ fun p hp ↦ ?_
  have hp_ord := mem_phaseMultiIndices.mp hp
  obtain ⟨S, c, hS_lt, hS_eq⟩ := phasePartialDeriv_velFun_mul (d := d) p.1 p.2
  have hS_bd : ∀ q : (Fin d → ℕ) × (Fin d → ℕ), ∃ Mq : ℝ, 0 < Mq ∧
      ∀ (n : ℕ) (w : EuclideanSpace ℝ (Fin d)),
        |velOnlyMultiDeriv q.1 (fun u ↦ velRadCutoff (n + 4 : ℝ) u - 1) w| ≤ Mq := by
    intro q
    by_cases hq0 : q.1 = 0
    · refine ⟨2, by norm_num, fun n w ↦ ?_⟩
      rw [hq0, velOnlyMultiDeriv_zero]
      have h1 : |velRadCutoff (n + 4 : ℝ) w - 1| ≤ |velRadCutoff (n + 4 : ℝ) w| + 1 :=
        (abs_sub _ _).trans (by norm_num)
      have h2 : |velRadCutoff (n + 4 : ℝ) w| ≤ 1 := by
        rw [abs_of_nonneg (velRadCutoff_nonneg _)]; exact velRadCutoff_le_one _
      linarith
    · obtain ⟨Mq, hMq_pos, hMq⟩ := exists_velRadCutoff_deriv_bound d q.1
      refine ⟨Mq, hMq_pos, fun n w ↦ ?_⟩
      have heq : velOnlyMultiDeriv q.1 (fun u ↦ velRadCutoff (n + 4 : ℝ) u - 1) w =
          velOnlyMultiDeriv q.1 (velRadCutoff (n + 4 : ℝ)) w := by
        have hsm_cut : IsPhaseSmooth d ∞ (fun _ u ↦ velRadCutoff (n + 4 : ℝ) u) :=
          fun _ ↦ (contDiff_velRadCutoff _).comp contDiff_snd
        have hsm_one : IsPhaseSmooth d ∞ (fun (_ : UnitAddTorus (Fin d))
            (_ : EuclideanSpace ℝ (Fin d)) ↦ (1 : ℝ)) := IsPhaseSmooth.const 1
        rw [velOnlyMultiDeriv_eq_phasePartialDeriv q.1
            (fun _ u ↦ velRadCutoff (n + 4 : ℝ) u - 1) 0 w,
          velOnlyMultiDeriv_eq_phasePartialDeriv q.1 (fun _ u ↦ velRadCutoff (n + 4 : ℝ) u) 0 w]
        have hsub_fn : (fun (_ : UnitAddTorus (Fin d)) (u : EuclideanSpace ℝ (Fin d)) ↦
              velRadCutoff (n + 4 : ℝ) u - 1) =
            (fun (_ : UnitAddTorus (Fin d)) (u : EuclideanSpace ℝ (Fin d)) ↦
              velRadCutoff (n + 4 : ℝ) u) -
            (fun (_ : UnitAddTorus (Fin d)) (_ : EuclideanSpace ℝ (Fin d)) ↦ (1 : ℝ)) := rfl
        rw [hsub_fn, phasePartialDeriv_sub 0 q.1 hsm_cut.of_infty hsm_one.of_infty]
        have h0c : phasePartialDeriv 0 q.1 (fun (_ : UnitAddTorus (Fin d))
            (_ : EuclideanSpace ℝ (Fin d)) ↦ (1 : ℝ)) 0 w = 0 := by
          rw [← velOnlyMultiDeriv_eq_phasePartialDeriv q.1 (fun _ _ ↦ (1 : ℝ)) 0 w]
          exact velOnlyMultiDeriv_const_eq_zero q.1 hq0 1 w
        simp [h0c]
      rw [heq]
      exact hMq (by linarith) w
  choose Mq hMq_pos hMq_le using hS_bd
  let K0 : ℝ := 1 + ∑ q ∈ S, |c q| * Mq q
  have hh_l2 : ∀ q ∈ phaseMultiIndices d k,
      Integrable (fun r : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (phasePartialDeriv q.1 q.2 h₀ r.1 r.2) ^ 2) (volume.prod volume) :=
    fun q hq ↦ integrable_sq_phasePartialDeriv_of_phaseSobolevENorm_lt_top
      hh₀_sm.of_infty (hh₀_fin k) (mem_phaseMultiIndices.mp hq)
  let T : Finset ((Fin d → ℕ) × (Fin d → ℕ)) :=
    insert p (S.image fun q ↦ (p.1, q.2))
  have hT_sub : T ⊆ phaseMultiIndices d k := by
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr'
    · exact hp
    · obtain ⟨q, hqS, rfl⟩ := Finset.mem_image.mp hr'
      exact mem_phaseMultiIndices.mpr (by dsimp; have := hS_lt q hqS; omega)
  let B0 : ℝ := K0 ^ 2 * ((T.card : ℝ) + 1)
  let dom : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun r ↦
    B0 * ∑ t ∈ T, (phasePartialDeriv t.1 t.2 h₀ r.1 r.2) ^ 2
  have hdom_int : Integrable dom (volume.prod volume) :=
    (integrable_finset_sum_macro T fun t ht ↦ hh_l2 t (hT_sub ht)).const_mul B0
  refine (tendsto_integral_of_dominated_convergence (f := fun _ ↦ (0 : ℝ))
    dom ?_ hdom_int ?_ ?_).trans (by simp)
  · intro n
    have hcut_sm : IsPhaseSmooth d ∞ (fun _ v ↦ velRadCutoff (n + 4 : ℝ) v) :=
      fun _ ↦ (contDiff_velRadCutoff _).comp contDiff_snd
    have hsm : IsPhaseSmooth d ∞
        (fun x v ↦ velRadCutoff (n + 4 : ℝ) v * h₀ x v - h₀ x v) :=
      (hcut_sm.mul hh₀_sm).sub hh₀_sm
    exact ((IsPhaseSmooth.phasePartialDeriv_smooth (k := 0) p.1 p.2
      hsm.of_infty).continuous.pow 2).aestronglyMeasurable
  · intro n
    refine .of_forall fun r ↦ ?_
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hgn : ContDiff ℝ ∞ (fun w : EuclideanSpace ℝ (Fin d) ↦
        velRadCutoff (n + 4 : ℝ) w - 1) :=
      (contDiff_velRadCutoff _).sub contDiff_const
    have hfn_eq : (fun x v ↦ velRadCutoff (n + 4 : ℝ) v * h₀ x v - h₀ x v) =
        fun x v ↦ (velRadCutoff (n + 4 : ℝ) v - 1) * h₀ x v := by
      ext x v; ring
    have hval : |phasePartialDeriv p.1 p.2
          (fun x v ↦ velRadCutoff (n + 4 : ℝ) v * h₀ x v - h₀ x v) r.1 r.2| ≤
        K0 * ∑ t ∈ T, |phasePartialDeriv t.1 t.2 h₀ r.1 r.2| := by
      rw [hfn_eq, hS_eq hgn hh₀_sm r.1 r.2]
      have hfirst : |velRadCutoff (n + 4 : ℝ) r.2 - 1| ≤ 1 := by
        have h0 := velRadCutoff_nonneg (d := d) (R := n + 4) r.2
        have h1 := velRadCutoff_le_one (d := d) (R := n + 4) r.2
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      calc |(velRadCutoff (n + 4 : ℝ) r.2 - 1) * phasePartialDeriv p.1 p.2 h₀ r.1 r.2 +
            ∑ q ∈ S, c q * velOnlyMultiDeriv q.1
              (fun u ↦ velRadCutoff (n + 4 : ℝ) u - 1) r.2 *
              phasePartialDeriv p.1 q.2 h₀ r.1 r.2|
          ≤ |(velRadCutoff (n + 4 : ℝ) r.2 - 1) * phasePartialDeriv p.1 p.2 h₀ r.1 r.2| +
            ∑ q ∈ S, |c q * velOnlyMultiDeriv q.1
              (fun u ↦ velRadCutoff (n + 4 : ℝ) u - 1) r.2 *
              phasePartialDeriv p.1 q.2 h₀ r.1 r.2| :=
            (abs_add_le _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
        _ ≤ 1 * |phasePartialDeriv p.1 p.2 h₀ r.1 r.2| +
            ∑ q ∈ S, (|c q| * Mq q) *
              |phasePartialDeriv p.1 q.2 h₀ r.1 r.2| := by
            refine add_le_add ?_ (Finset.sum_le_sum fun q _ ↦ ?_)
            · rw [abs_mul]
              exact mul_le_mul_of_nonneg_right hfirst (abs_nonneg _)
            · rw [abs_mul, abs_mul]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (hMq_le q n r.2) (abs_nonneg _)) (abs_nonneg _)
        _ ≤ 1 * (∑ t ∈ T, |phasePartialDeriv t.1 t.2 h₀ r.1 r.2|) +
            ∑ q ∈ S, (|c q| * Mq q) *
              (∑ t ∈ T, |phasePartialDeriv t.1 t.2 h₀ r.1 r.2|) := by
            refine add_le_add ?_ (Finset.sum_le_sum fun q hq ↦ ?_)
            · refine mul_le_mul_of_nonneg_left ?_ zero_le_one
              exact Finset.single_le_sum
                (f := fun t ↦ |phasePartialDeriv t.1 t.2 h₀ r.1 r.2|)
                (fun _ _ ↦ abs_nonneg _) (Finset.mem_insert_self p _)
            · refine mul_le_mul_of_nonneg_left ?_
                (mul_nonneg (abs_nonneg _) (hMq_pos q).le)
              exact Finset.single_le_sum
                (f := fun (t : (Fin d → ℕ) × (Fin d → ℕ)) ↦
                  |phasePartialDeriv t.1 t.2 h₀ r.1 r.2|)
                (fun _ _ ↦ abs_nonneg _)
                (Finset.mem_insert_of_mem
                  (Finset.mem_image_of_mem (fun q ↦ (p.1, q.2)) hq))
        _ = K0 * ∑ t ∈ T, |phasePartialDeriv t.1 t.2 h₀ r.1 r.2| := by
            rw [← Finset.sum_mul, ← add_mul]
    have hsq1 : (phasePartialDeriv p.1 p.2
          (fun x v ↦ velRadCutoff (n + 4 : ℝ) v * h₀ x v - h₀ x v) r.1 r.2) ^ 2 ≤
        (K0 * ∑ t ∈ T, |phasePartialDeriv t.1 t.2 h₀ r.1 r.2|) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hval 2
    have hsq2 : (∑ t ∈ T, |phasePartialDeriv t.1 t.2 h₀ r.1 r.2|) ^ 2 ≤
        ((T.card : ℝ) + 1) * ∑ t ∈ T, (phasePartialDeriv t.1 t.2 h₀ r.1 r.2) ^ 2 := by
      have hcs : ∀ (s : Finset ((Fin d → ℕ) × (Fin d → ℕ)))
          (f : (Fin d → ℕ) × (Fin d → ℕ) → ℝ),
          (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := by
        intro s f
        classical
        induction s using Finset.induction with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha,
            Nat.cast_add, Nat.cast_one]
          have h2 : 2 * f a * ∑ i ∈ s, f i ≤
              (s.card : ℝ) * f a ^ 2 + (∑ i ∈ s, f i ^ 2) := by
            have hsum_nn : 0 ≤ ∑ i ∈ s, (f a - f i) ^ 2 :=
              Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
            have hexp : ∑ i ∈ s, (f a - f i) ^ 2 =
                (s.card : ℝ) * f a ^ 2 - 2 * f a * ∑ i ∈ s, f i + ∑ i ∈ s, f i ^ 2 := by
              simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
                Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
            linarith
          nlinarith [sq_nonneg (f a), Finset.sum_nonneg fun i (_ : i ∈ s) ↦ sq_nonneg (f i)]
      have hcsT := hcs T (fun t ↦ |phasePartialDeriv t.1 t.2 h₀ r.1 r.2|)
      have hsum_eq : ∑ t ∈ T, |phasePartialDeriv t.1 t.2 h₀ r.1 r.2| ^ 2 =
          ∑ t ∈ T, (phasePartialDeriv t.1 t.2 h₀ r.1 r.2) ^ 2 :=
        Finset.sum_congr rfl fun t _ ↦ sq_abs _
      rw [hsum_eq] at hcsT
      refine hcsT.trans (mul_le_mul_of_nonneg_right (by linarith) ?_)
      exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    calc (phasePartialDeriv p.1 p.2
          (fun x v ↦ velRadCutoff (n + 4 : ℝ) v * h₀ x v - h₀ x v) r.1 r.2) ^ 2
        ≤ K0 ^ 2 * (∑ t ∈ T, |phasePartialDeriv t.1 t.2 h₀ r.1 r.2|) ^ 2 := by
          linarith [hsq1, show (K0 * ∑ t ∈ T, |phasePartialDeriv t.1 t.2 h₀ r.1 r.2|) ^ 2 =
            K0 ^ 2 * (∑ t ∈ T, |phasePartialDeriv t.1 t.2 h₀ r.1 r.2|) ^ 2 from by ring]
      _ ≤ K0 ^ 2 * (((T.card : ℝ) + 1) *
            ∑ t ∈ T, (phasePartialDeriv t.1 t.2 h₀ r.1 r.2) ^ 2) :=
          mul_le_mul_of_nonneg_left hsq2 (sq_nonneg _)
      _ = dom r := by dsimp only [dom, B0]; ring
  · refine .of_forall fun r ↦ ?_
    obtain ⟨N0, hN0⟩ := exists_nat_gt ‖r.2‖
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N0, fun n hn ↦ ?_⟩)
    have hR : 0 < (n + 4 : ℝ) := by positivity
    have hlt : ‖r.2‖ < (n + 4 : ℝ) :=
      hN0.trans_le (by exact_mod_cast Nat.le_add_right_of_le hn)
    have hgn : ContDiff ℝ ∞ (fun w : EuclideanSpace ℝ (Fin d) ↦
        velRadCutoff (n + 4 : ℝ) w - 1) :=
      (contDiff_velRadCutoff _).sub contDiff_const
    have hfn_eq : (fun x v ↦ velRadCutoff (n + 4 : ℝ) v * h₀ x v - h₀ x v) =
        fun x v ↦ (velRadCutoff (n + 4 : ℝ) v - 1) * h₀ x v := by
      ext x v; ring
    have hval0 : phasePartialDeriv p.1 p.2
        (fun x v ↦ velRadCutoff (n + 4 : ℝ) v * h₀ x v - h₀ x v) r.1 r.2 = 0 := by
      rw [hfn_eq, hS_eq hgn hh₀_sm r.1 r.2, velRadCutoff_eq_one hR hlt.le, sub_self, zero_mul,
        zero_add]
      exact Finset.sum_eq_zero fun q _ ↦ by
        rw [velOnlyMultiDeriv_velRadCutoff_sub_one_eq_zero hR q.1 hlt, mul_zero, zero_mul]
    dsimp only
    rw [hval0]
    ring

end PhaseLeibnizAndConvergence

end MeasureTheory
