module

public import PaperLib.Analysis.NonlinearKineticDecoupling.GuoNonlin

/-!
# Higher-Order Regularity and Weighted Bilinear Estimates for $\Gamma_\theta$

1. Higher-order smoothness `isPhaseSmooth_guoGammaPhaseShiftOp` and multi-index Leibniz expansion
   `exists_phasePartialDeriv_guoGammaPhaseShiftOp` for `guoGammaPhaseShiftOp`.
2. Equivalence `guoGammaRawWith_eq_phaseShift` expressing `guoGammaRawWith` as the difference of
   gain and loss `guoGammaPhaseShiftOp`s, and induced $C^k$ / Leibniz formulas for `guoGammaWith`
   and `guoGamma`.
3. Velocity-space weighted $L^2_\nu$ bilinear estimates (uniform in $0 \le \theta \le 1$) and
   unweighted $L^2_v$ estimates (for $\theta_R$) for gain, loss, `guoGammaWith`, and `guoGamma`.
4. Phase-space $H^N$ ($N \ge d + 2$) and inductive $H^m$ ($m \ge N + 1$) nonlinear inner-product
   estimates via `integral_vel_sq_le_torus` and `integral_nu_mul_sq_le_torus`.
-/

@[expose] public section

open Real Filter Set
open scoped ENNReal ContDiff RealInnerProductSpace Topology

namespace MeasureTheory

/-! ### Section 1: Higher-Order Smoothness and Leibniz Expansion for `guoGammaPhaseShiftOp` -/

section PhaseShiftSmoothLeibniz

private noncomputable def phaseTorusProj (d : ℕ) (i : Fin d) :
    (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).comp
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).toContinuousLinearMap.comp
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))))

private noncomputable def phaseVelProj (d : ℕ) (j : Fin d) :
    (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j).comp
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).toContinuousLinearMap.comp
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))))

private lemma fderiv_guoGammaPhaseShiftOp_lift_eq {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) {φ : ℝ → ℝ} (hφ_meas : Measurable φ)
    (hφ_int : IntegrableOn (fun s ↦ |φ s| * gradProfileWeight d s) (Set.Icc (-1) 1) volume)
    {θ : EuclideanSpace ℝ (Fin d) → ℝ} (hθ_meas : Measurable θ)
    {Mθ : ℝ} (hθ_bd : ∀ w, |θ w| ≤ Mθ)
    {a b₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d)}
    (ha_cont : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      a p.1 p.2))
    (hb_cont : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      b₀ p.1 p.2))
    {f₁ : EuclideanSpace ℝ (Fin d) → ℝ} (hf₁ : HasQMDecay d f₁)
    {A B : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hA : HasPhaseBoundedDerivs d 1 A) (hB : HasPhaseBoundedDerivs d 1 B)
    (x₀ : UnitAddTorus (Fin d)) :
    let G := guoGammaPhaseShiftOp d γ φ θ a b₀ f₁ A B
    let Glift : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
      fun q ↦ G (x₀ + toUnitAddTorus q.1) q.2
    Differentiable ℝ Glift ∧
    ∀ q, fderiv ℝ Glift q =
      (∑ i : Fin d, torusDeriv i G (x₀ + toUnitAddTorus q.1) q.2 • phaseTorusProj d i) +
      (∑ j : Fin d, velDeriv j G (x₀ + toUnitAddTorus q.1) q.2 • phaseVelProj d j) := by
  intro G Glift
  have hdiff : Differentiable ℝ Glift := fun q ↦
    (hasFDerivAt_guoGammaPhaseShiftOp_lift hd hγ₀ hγ₁ hφ_meas hφ_int hθ_meas hθ_bd
      ha_cont hb_cont hf₁ hA hB x₀ q).differentiableAt
  refine ⟨hdiff, fun q ↦ ContinuousLinearMap.ext fun ⟨du, dv⟩ ↦ ?_⟩
  have htor : ∀ i : Fin d, fderiv ℝ Glift q (EuclideanSpace.single i 1, 0) =
      torusDeriv i G (x₀ + toUnitAddTorus q.1) q.2 := fun i ↦ by
    have hline : HasFDerivAt
        (fun s : ℝ ↦ (q.1 + s • EuclideanSpace.single i (1 : ℝ), q.2))
        (ContinuousLinearMap.toSpanSingleton ℝ
          (EuclideanSpace.single i (1 : ℝ), (0 : EuclideanSpace ℝ (Fin d)))) 0 := by
      have h1' := ((hasDerivAt_const (0 : ℝ) q.1).add
        ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ)))).hasFDerivAt
      have h1 : HasFDerivAt (fun s : ℝ ↦ q.1 + s • EuclideanSpace.single i (1 : ℝ))
          (ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single i (1 : ℝ))) 0 := by
        refine (h1'.congr_of_eventuallyEq (.of_forall fun s ↦ by
          simp only [Pi.add_apply, id_eq])).congr_fderiv ?_
        simp
      have h2 : HasFDerivAt (fun _ : ℝ ↦ q.2)
          (0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin d)) 0 :=
        hasFDerivAt_const q.2 0
      refine (h1.prodMk h2).congr_fderiv (ContinuousLinearMap.ext fun s ↦ ?_)
      ext <;> simp
    have hd_line : HasDerivAt
        (fun s : ℝ ↦ G ((x₀ + toUnitAddTorus q.1) +
          toUnitAddTorus (s • EuclideanSpace.single i 1)) q.2)
        (fderiv ℝ Glift q (EuclideanSpace.single i 1, 0)) 0 := by
      have hpt : (q.1 + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ), q.2) = q := by simp
      have hc := ((hdiff (q.1 + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ), q.2)).hasFDerivAt
        |>.comp (0 : ℝ) hline).hasDerivAt
      rw [hpt] at hc
      refine (hc.congr_of_eventuallyEq (.of_forall fun s ↦ ?_)).congr_deriv ?_
      · simp only [Function.comp_apply, Glift, toUnitAddTorus_add, add_assoc]
      · simp only [ContinuousLinearMap.comp_toSpanSingleton,
          ContinuousLinearMap.toSpanSingleton_apply, one_smul]
    rw [torusDeriv_def, hd_line.deriv]
  have hvel : ∀ j : Fin d, fderiv ℝ Glift q (0, EuclideanSpace.single j 1) =
      velDeriv j G (x₀ + toUnitAddTorus q.1) q.2 := fun j ↦ by
    have hline : HasFDerivAt
        (fun s : ℝ ↦ (q.1, q.2 + s • EuclideanSpace.single j (1 : ℝ)))
        (ContinuousLinearMap.toSpanSingleton ℝ
          ((0 : EuclideanSpace ℝ (Fin d)), EuclideanSpace.single j (1 : ℝ))) 0 := by
      have h1 : HasFDerivAt (fun _ : ℝ ↦ q.1)
          (0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin d)) 0 :=
        hasFDerivAt_const q.1 0
      have h2' := ((hasDerivAt_const (0 : ℝ) q.2).add
        ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single j (1 : ℝ)))).hasFDerivAt
      have h2 : HasFDerivAt (fun s : ℝ ↦ q.2 + s • EuclideanSpace.single j (1 : ℝ))
          (ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single j (1 : ℝ))) 0 := by
        refine (h2'.congr_of_eventuallyEq (.of_forall fun s ↦ by
          simp only [Pi.add_apply, id_eq])).congr_fderiv ?_
        simp
      refine (h1.prodMk h2).congr_fderiv (ContinuousLinearMap.ext fun s ↦ ?_)
      ext <;> simp
    have hd_line : HasDerivAt
        (fun s : ℝ ↦ G (x₀ + toUnitAddTorus q.1) (q.2 + s • EuclideanSpace.single j 1))
        (fderiv ℝ Glift q (0, EuclideanSpace.single j 1)) 0 := by
      have hpt : (q.1, q.2 + (0 : ℝ) • EuclideanSpace.single j (1 : ℝ)) = q := by simp
      have hc := ((hdiff (q.1, q.2 + (0 : ℝ) • EuclideanSpace.single j (1 : ℝ))).hasFDerivAt
        |>.comp (0 : ℝ) hline).hasDerivAt
      rw [hpt] at hc
      refine hc.congr_deriv ?_
      simp only [ContinuousLinearMap.comp_toSpanSingleton,
        ContinuousLinearMap.toSpanSingleton_apply, one_smul]
    rw [velDeriv_def, hd_line.deriv]
  have hdecomp : (du, dv) =
      (∑ i : Fin d,
        du i • (EuclideanSpace.single i (1 : ℝ), (0 : EuclideanSpace ℝ (Fin d)))) +
      (∑ j : Fin d,
        dv j • ((0 : EuclideanSpace ℝ (Fin d)), EuclideanSpace.single j (1 : ℝ))) := by
    have hdu : du = ∑ i : Fin d, du i • EuclideanSpace.single i (1 : ℝ) := by
      apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).injective
      ext k
      simp [EuclideanSpace.single, Pi.single_apply]
    have hdv : dv = ∑ j : Fin d, dv j • EuclideanSpace.single j (1 : ℝ) := by
      apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).injective
      ext k
      simp [EuclideanSpace.single, Pi.single_apply]
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_add, Prod.fst_sum, Prod.fst_sum]
      simp only [Prod.smul_mk, smul_zero, Finset.sum_const_zero, add_zero]
      exact hdu
    · rw [Prod.snd_add, Prod.snd_sum, Prod.snd_sum]
      simp only [Prod.smul_mk, smul_zero, Finset.sum_const_zero, zero_add]
      exact hdv
  conv_lhs => rw [hdecomp]
  rw [map_add, map_sum, map_sum]
  simp only [map_smul, smul_eq_mul, htor, hvel, add_apply,
    FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    change du i * _ = _ * du i
    ring
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    change dv j * _ = _ * dv j
    ring

theorem isPhaseSmooth_guoGammaPhaseShiftOp {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) {φ : ℝ → ℝ} (hφ_meas : Measurable φ)
    (hφ_int : IntegrableOn (fun s ↦ |φ s| * gradProfileWeight d s) (Set.Icc (-1) 1) volume)
    {θ : EuclideanSpace ℝ (Fin d) → ℝ} (hθ_meas : Measurable θ)
    {Mθ : ℝ} (hθ_bd : ∀ w, |θ w| ≤ Mθ)
    {a b₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d)}
    (ha_cont : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      a p.1 p.2))
    (hb_cont : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      b₀ p.1 p.2)) :
    ∀ (k : ℕ) {f₁ : EuclideanSpace ℝ (Fin d) → ℝ}
      {A B : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ},
      HasQMDecay d f₁ →
      HasPhaseBoundedDerivs d (2 * k) A → HasPhaseBoundedDerivs d (2 * k) B →
      IsPhaseSmooth d k (guoGammaPhaseShiftOp d γ φ θ a b₀ f₁ A B)
  | 0, f₁, A, B, hf₁, hA, hB, x₀ => by
    change ContDiff ℝ (0 : ℕ∞) _
    exact contDiff_zero.mpr (continuous_guoGammaPhaseShiftOp_lift hd hγ₀ hγ₁ hφ_meas hφ_int
      hθ_meas hθ_bd ha_cont hb_cont hf₁ hA hB x₀)
  | k + 1, f₁, A, B, hf₁, hA, hB, x₀ => by
    have hA1 : HasPhaseBoundedDerivs d 1 A := hA.of_le (by omega)
    have hB1 : HasPhaseBoundedDerivs d 1 B := hB.of_le (by omega)
    have hfd := fderiv_guoGammaPhaseShiftOp_lift_eq hd hγ₀ hγ₁ hφ_meas hφ_int hθ_meas
      hθ_bd ha_cont hb_cont hf₁ hA1 hB1 x₀
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_fderiv]
    refine ⟨hfd.1, fun hk ↦ absurd hk WithTop.coe_ne_top, ?_⟩
    have hfun : fderiv ℝ (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        guoGammaPhaseShiftOp d γ φ θ a b₀ f₁ A B (x₀ + toUnitAddTorus q.1) q.2) =
        fun q ↦ (∑ i : Fin d, torusDeriv i (guoGammaPhaseShiftOp d γ φ θ a b₀ f₁ A B)
          (x₀ + toUnitAddTorus q.1) q.2 • phaseTorusProj d i) +
        (∑ j : Fin d, velDeriv j (guoGammaPhaseShiftOp d γ φ θ a b₀ f₁ A B)
          (x₀ + toUnitAddTorus q.1) q.2 • phaseVelProj d j) :=
      funext hfd.2
    rw [hfun]
    have hS1 : ContDiff ℝ (k : ℕ∞)
        (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          ∑ i : Fin d, torusDeriv i (guoGammaPhaseShiftOp d γ φ θ a b₀ f₁ A B)
            (x₀ + toUnitAddTorus q.1) q.2 • phaseTorusProj d i) := by
      refine ContDiff.sum fun i _ ↦ ?_
      have htor_eq : (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          torusDeriv i (guoGammaPhaseShiftOp d γ φ θ a b₀ f₁ A B)
            (x₀ + toUnitAddTorus q.1) q.2) =
          fun q ↦ guoGammaPhaseShiftOp d γ φ θ a b₀ f₁ (torusDeriv i A) B
            (x₀ + toUnitAddTorus q.1) q.2 +
            guoGammaPhaseShiftOp d γ φ θ a b₀ f₁ A (torusDeriv i B)
            (x₀ + toUnitAddTorus q.1) q.2 := by
        ext q
        rw [torusDeriv_guoGammaPhaseShiftOp hd hγ₀ hγ₁ hφ_meas hφ_int hθ_meas hθ_bd
          ha_cont hb_cont hf₁ hA1 hB1 i]
      have hcd1 := isPhaseSmooth_guoGammaPhaseShiftOp hd hγ₀ hγ₁ hφ_meas hφ_int hθ_meas
        hθ_bd ha_cont hb_cont k hf₁ (hA.torusDeriv_bdd i) (hB.of_le (by omega)) x₀
      have hcd2 := isPhaseSmooth_guoGammaPhaseShiftOp hd hγ₀ hγ₁ hφ_meas hφ_int hθ_meas
        hθ_bd ha_cont hb_cont k hf₁ (hA.of_le (by omega)) (hB.torusDeriv_bdd i) x₀
      have hadd : ContDiff ℝ (k : ℕ∞)
          (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            torusDeriv i (guoGammaPhaseShiftOp d γ φ θ a b₀ f₁ A B)
              (x₀ + toUnitAddTorus q.1) q.2) := by
        rw [htor_eq]
        exact hcd1.add hcd2
      exact hadd.smul contDiff_const
    have hS2 : ContDiff ℝ (k : ℕ∞)
        (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          ∑ j : Fin d, velDeriv j (guoGammaPhaseShiftOp d γ φ θ a b₀ f₁ A B)
            (x₀ + toUnitAddTorus q.1) q.2 • phaseVelProj d j) := by
      refine ContDiff.sum fun j _ ↦ ?_
      have hvel_eq : (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          velDeriv j (guoGammaPhaseShiftOp d γ φ θ a b₀ f₁ A B)
            (x₀ + toUnitAddTorus q.1) q.2) =
          fun q ↦ (guoGammaPhaseShiftOp d γ φ θ a b₀ (velOnlyDeriv j f₁) A B
            (x₀ + toUnitAddTorus q.1) q.2 +
            guoGammaPhaseShiftOp d γ φ θ a b₀ f₁ (velDeriv j A) B
            (x₀ + toUnitAddTorus q.1) q.2) +
            guoGammaPhaseShiftOp d γ φ θ a b₀ f₁ A (velDeriv j B)
            (x₀ + toUnitAddTorus q.1) q.2 := by
        ext q
        rw [velDeriv_guoGammaPhaseShiftOp hd hγ₀ hγ₁ hφ_meas hφ_int hθ_meas hθ_bd
          ha_cont hb_cont hf₁ hA1 hB1 j]
      have hcd1 := isPhaseSmooth_guoGammaPhaseShiftOp hd hγ₀ hγ₁ hφ_meas hφ_int hθ_meas
        hθ_bd ha_cont hb_cont k (hf₁.velOnlyDeriv j) (hA.of_le (by omega))
        (hB.of_le (by omega)) x₀
      have hcd2 := isPhaseSmooth_guoGammaPhaseShiftOp hd hγ₀ hγ₁ hφ_meas hφ_int hθ_meas
        hθ_bd ha_cont hb_cont k hf₁ (hA.velDeriv_bdd j) (hB.of_le (by omega)) x₀
      have hcd3 := isPhaseSmooth_guoGammaPhaseShiftOp hd hγ₀ hγ₁ hφ_meas hφ_int hθ_meas
        hθ_bd ha_cont hb_cont k hf₁ (hA.of_le (by omega)) (hB.velDeriv_bdd j) x₀
      have hadd : ContDiff ℝ (k : ℕ∞)
          (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            velDeriv j (guoGammaPhaseShiftOp d γ φ θ a b₀ f₁ A B)
              (x₀ + toUnitAddTorus q.1) q.2) := by
        rw [hvel_eq]
        exact (hcd1.add hcd2).add hcd3
      exact hadd.smul contDiff_const
    exact hS1.add hS2

private lemma isPhaseSmooth_list_sum {d : ℕ} {ι : Type*} (L : List ι)
    (F : ι → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (hF : ∀ t ∈ L, IsPhaseSmooth d (1 : ℕ) (F t)) :
    IsPhaseSmooth d (1 : ℕ) (fun x v ↦ (L.map fun t ↦ F t x v).sum) := by
  induction L with
  | nil => simpa using IsPhaseSmooth.const (d := d) (k := (1 : ℕ)) 0
  | cons a L ih =>
    have ha := hF a (by simp)
    have hL := ih fun t ht ↦ hF t (by simp [ht])
    have heq : (fun x v ↦ ((a :: L).map fun t ↦ F t x v).sum) =
        F a + fun x v ↦ (L.map fun t ↦ F t x v).sum := by
      ext x v; simp
    rw [heq]
    exact ha.add hL

private lemma torusDeriv_list_sum {d : ℕ} (i : Fin d) {ι : Type*} (L : List ι)
    (F : ι → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (hF : ∀ t ∈ L, IsPhaseSmooth d (1 : ℕ) (F t)) :
    torusDeriv i (fun x v ↦ (L.map fun t ↦ F t x v).sum) =
      fun x v ↦ (L.map fun t ↦ torusDeriv i (F t) x v).sum := by
  induction L with
  | nil => ext x v; simp [torusDeriv_def]
  | cons a L ih =>
    have ha := hF a (by simp)
    have hL : ∀ t ∈ L, IsPhaseSmooth d (1 : ℕ) (F t) := fun t ht ↦ hF t (by simp [ht])
    have heq : (fun x v ↦ ((a :: L).map fun t ↦ F t x v).sum) =
        F a + fun x v ↦ (L.map fun t ↦ F t x v).sum := by
      ext x v; simp
    rw [heq, torusDeriv_add ha (isPhaseSmooth_list_sum L F hL) i, ih hL]
    ext x v; simp

private lemma velDeriv_list_sum {d : ℕ} (j : Fin d) {ι : Type*} (L : List ι)
    (F : ι → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (hF : ∀ t ∈ L, IsPhaseSmooth d (1 : ℕ) (F t)) :
    velDeriv j (fun x v ↦ (L.map fun t ↦ F t x v).sum) =
      fun x v ↦ (L.map fun t ↦ velDeriv j (F t) x v).sum := by
  induction L with
  | nil => ext x v; simp [velDeriv_def]
  | cons a L ih =>
    have ha := hF a (by simp)
    have hL : ∀ t ∈ L, IsPhaseSmooth d (1 : ℕ) (F t) := fun t ht ↦ hF t (by simp [ht])
    have heq : (fun x v ↦ ((a :: L).map fun t ↦ F t x v).sum) =
        F a + fun x v ↦ (L.map fun t ↦ F t x v).sum := by
      ext x v; simp
    rw [heq, velDeriv_add ha (isPhaseSmooth_list_sum L F hL) j, ih hL]
    ext x v; simp

/-- Multi-index Leibniz expansion for `phasePartialDeriv α β (guoGammaPhaseShiftOp ...)`
when `1 ≤ |α| + |β|`: separates out the two top-order terms `(α, β), (0, 0)` and
`(0, 0), (α, β)` and collects all strictly lower-order terms in a list `L` depending only on
`(α, β)`. -/
theorem exists_phasePartialDeriv_guoGammaPhaseShiftOp {d : ℕ}
    (α β : Fin d → ℕ) (hαβ : 1 ≤ ∑ i, α i + ∑ i, β i) :
    ∃ L : List ((Fin d → ℕ) ×
        ((Fin d → ℕ) × (Fin d → ℕ)) × ((Fin d → ℕ) × (Fin d → ℕ))),
      (∀ t ∈ L, t.2.1.1 + t.2.2.1 = α ∧ t.1 + t.2.1.2 + t.2.2.2 = β ∧
        ∑ i, t.2.1.1 i + ∑ i, t.2.1.2 i < ∑ i, α i + ∑ i, β i ∧
        ∑ i, t.2.2.1 i + ∑ i, t.2.2.2 i < ∑ i, α i + ∑ i, β i) ∧
      (2 ≤ d →
        ∀ {γ : ℝ}, 0 ≤ γ → γ ≤ 1 →
        ∀ {φ : ℝ → ℝ}, Measurable φ →
          IntegrableOn (fun s ↦ |φ s| * gradProfileWeight d s) (Set.Icc (-1) 1) volume →
        ∀ {θ : EuclideanSpace ℝ (Fin d) → ℝ}, Measurable θ →
        ∀ {Mθ : ℝ}, (∀ w, |θ w| ≤ Mθ) →
        ∀ {a b₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
            EuclideanSpace ℝ (Fin d)},
          Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            a p.1 p.2) →
          Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            b₀ p.1 p.2) →
          ∀ {f₁ : EuclideanSpace ℝ (Fin d) → ℝ}
            {A B : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ},
            HasQMDecay d f₁ →
            HasPhaseBoundedDerivs d (2 * (∑ i, α i + ∑ i, β i + 1)) A →
            HasPhaseBoundedDerivs d (2 * (∑ i, α i + ∑ i, β i + 1)) B →
            ∀ x v,
              phasePartialDeriv α β (guoGammaPhaseShiftOp d γ φ θ a b₀ f₁ A B) x v =
                guoGammaPhaseShiftOp d γ φ θ a b₀ f₁ (phasePartialDeriv α β A) B x v +
                guoGammaPhaseShiftOp d γ φ θ a b₀ f₁ A (phasePartialDeriv α β B) x v +
                (L.map fun t ↦ guoGammaPhaseShiftOp d γ φ θ a b₀
                  (velOnlyMultiDeriv t.1 f₁)
                  (phasePartialDeriv t.2.1.1 t.2.1.2 A)
                  (phasePartialDeriv t.2.2.1 t.2.2.2 B) x v).sum) := by
  suffices h : ∀ (n : ℕ) (α' β' : Fin d → ℕ), ∑ i, α' i + ∑ i, β' i = n + 1 →
      ∃ L : List ((Fin d → ℕ) ×
          ((Fin d → ℕ) × (Fin d → ℕ)) × ((Fin d → ℕ) × (Fin d → ℕ))),
        (∀ t ∈ L, t.2.1.1 + t.2.2.1 = α' ∧ t.1 + t.2.1.2 + t.2.2.2 = β' ∧
          ∑ i, t.2.1.1 i + ∑ i, t.2.1.2 i < n + 1 ∧
          ∑ i, t.2.2.1 i + ∑ i, t.2.2.2 i < n + 1) ∧
        (2 ≤ d →
          ∀ {γ : ℝ}, 0 ≤ γ → γ ≤ 1 →
          ∀ {φ : ℝ → ℝ}, Measurable φ →
            IntegrableOn (fun s ↦ |φ s| * gradProfileWeight d s) (Set.Icc (-1) 1) volume →
          ∀ {θ : EuclideanSpace ℝ (Fin d) → ℝ}, Measurable θ →
          ∀ {Mθ : ℝ}, (∀ w, |θ w| ≤ Mθ) →
          ∀ {a b₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
              EuclideanSpace ℝ (Fin d)},
            Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
              a p.1 p.2) →
            Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
              b₀ p.1 p.2) →
            ∀ {f₁ : EuclideanSpace ℝ (Fin d) → ℝ}
              {A B : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ},
              HasQMDecay d f₁ →
              HasPhaseBoundedDerivs d (2 * (n + 2)) A →
              HasPhaseBoundedDerivs d (2 * (n + 2)) B →
              ∀ x v,
                phasePartialDeriv α' β' (guoGammaPhaseShiftOp d γ φ θ a b₀ f₁ A B) x v =
                  guoGammaPhaseShiftOp d γ φ θ a b₀ f₁ (phasePartialDeriv α' β' A) B x v +
                  guoGammaPhaseShiftOp d γ φ θ a b₀ f₁ A (phasePartialDeriv α' β' B) x v +
                  (L.map fun t ↦ guoGammaPhaseShiftOp d γ φ θ a b₀
                    (velOnlyMultiDeriv t.1 f₁)
                    (phasePartialDeriv t.2.1.1 t.2.1.2 A)
                    (phasePartialDeriv t.2.2.1 t.2.2.2 B) x v).sum) by
    obtain ⟨L, hL_prop, hL_eq⟩ := h (∑ i, α i + ∑ i, β i - 1) α β (by omega)
    refine ⟨L, fun t ht ↦ ?_, ?_⟩
    · rcases hL_prop t ht with ⟨h1, h2, h3, h4⟩
      exact ⟨h1, h2, by omega, by omega⟩
    · intro hd γ hγ₀ hγ₁ φ hφ_meas hφ_int θ hθ_meas Mθ hθ_bd a b₀ ha_cont hb_cont
        f₁ A B hf₁ hA hB
      exact hL_eq hd hγ₀ hγ₁ hφ_meas hφ_int hθ_meas hθ_bd ha_cont hb_cont hf₁
        (hA.of_le (by omega)) (hB.of_le (by omega))
  intro n
  induction n with
  | zero =>
    intro α' β' hsum
    by_cases hα_pos : 0 < ∑ i, α' i
    · have hα_one : ∑ i, α' i = 0 + 1 := by omega
      obtain ⟨i₀, α₀, hα_eq, hα₀_sum⟩ := exists_split_multiIndex hα_one
      have hα₀ : α₀ = 0 := by
        ext r; exact (Finset.sum_eq_zero_iff.mp hα₀_sum) r (Finset.mem_univ r)
      have hβ₀ : β' = 0 := by
        ext r; exact (Finset.sum_eq_zero_iff.mp (by omega : ∑ i, β' i = 0)) r (Finset.mem_univ r)
      subst hα₀; subst hβ₀
      rw [zero_add] at hα_eq
      subst hα_eq
      refine ⟨[], fun _ hm ↦ absurd hm List.not_mem_nil, ?_⟩
      intro hd γ hγ₀ hγ₁ φ hφ_meas hφ_int θ hθ_meas Mθ hθ_bd a b₀ ha_cont hb_cont
        f₁ A B hf₁ hA hB x v
      simp_rw [phasePartialDeriv_single_left]
      rw [torusDeriv_guoGammaPhaseShiftOp hd hγ₀ hγ₁ hφ_meas hφ_int hθ_meas hθ_bd
        ha_cont hb_cont hf₁ (hA.of_le (by omega)) (hB.of_le (by omega)) i₀]
      simp
    · have hβ_one : ∑ i, β' i = 0 + 1 := by omega
      obtain ⟨j₀, β₀, hβ_eq, hβ₀_sum⟩ := exists_split_multiIndex hβ_one
      have hβ₀ : β₀ = 0 := by
        ext r; exact (Finset.sum_eq_zero_iff.mp hβ₀_sum) r (Finset.mem_univ r)
      have hα₀ : α' = 0 := by
        ext r; exact (Finset.sum_eq_zero_iff.mp (by omega : ∑ i, α' i = 0)) r (Finset.mem_univ r)
      subst hβ₀; subst hα₀
      rw [zero_add] at hβ_eq
      subst hβ_eq
      refine ⟨[(Pi.single j₀ 1, (0, 0), (0, 0))], fun t ht ↦ ?_, ?_⟩
      · simp only [List.mem_singleton] at ht; subst ht
        simp
      · intro hd γ hγ₀ hγ₁ φ hφ_meas hφ_int θ hθ_meas Mθ hθ_bd a b₀ ha_cont hb_cont
          f₁ A B hf₁ hA hB x v
        simp_rw [phasePartialDeriv_single_right]
        rw [velDeriv_guoGammaPhaseShiftOp hd hγ₀ hγ₁ hφ_meas hφ_int hθ_meas hθ_bd
          ha_cont hb_cont hf₁ (hA.of_le (by omega)) (hB.of_le (by omega)) j₀]
        have hf1_eq : velOnlyDeriv j₀ f₁ = velOnlyMultiDeriv (Pi.single j₀ 1) f₁ := by
          have hv := velOnlyMultiDeriv_velOnlyDeriv (0 : Fin d → ℕ) j₀ hf₁.1
          simpa [velOnlyMultiDeriv_zero] using hv
        simp only [List.map_singleton, List.sum_singleton, phasePartialDeriv_zero_zero,
          ← hf1_eq]
        ring
  | succ n ih =>
    intro α' β' hsum
    by_cases hα_pos : 0 < ∑ i, α' i
    · have hα_split : ∑ i, α' i = (∑ i, α' i - 1) + 1 := by omega
      obtain ⟨i₀, α₀, hα_eq, hα₀_sum⟩ := exists_split_multiIndex hα_split
      have hsum₀ : ∑ i, α₀ i + ∑ i, β' i = n + 1 := by omega
      obtain ⟨L₀, hL₀_prop, hL₀_eq⟩ := ih α₀ β' hsum₀
      let ei : Fin d → ℕ := Pi.single i₀ 1
      let step : ((Fin d → ℕ) ×
          ((Fin d → ℕ) × (Fin d → ℕ)) × ((Fin d → ℕ) × (Fin d → ℕ))) →
          List ((Fin d → ℕ) ×
            ((Fin d → ℕ) × (Fin d → ℕ)) × ((Fin d → ℕ) × (Fin d → ℕ))) :=
        fun t ↦ [(t.1, (t.2.1.1 + ei, t.2.1.2), t.2.2), (t.1, t.2.1, (t.2.2.1 + ei, t.2.2.2))]
      let L := (0, (α₀, β'), (ei, 0)) :: (0, (ei, 0), (α₀, β')) :: (L₀.flatMap step)
      refine ⟨L, fun t ht ↦ ?_, ?_⟩
      · simp only [L, List.mem_cons, List.mem_flatMap, step] at ht
        rcases ht with rfl | rfl | ⟨q, hq, hmem⟩
        · dsimp only
          refine ⟨?_, ?_, by omega, ?_⟩
          · rw [hα_eq]
          · simp
          · simp [ei, Finset.sum_pi_single']
        · dsimp only
          refine ⟨?_, ?_, ?_, by omega⟩
          · rw [hα_eq]; exact add_comm _ _
          · simp
          · simp [ei, Finset.sum_pi_single']
        · rcases hL₀_prop q hq with ⟨hq1, hq2, hq3, hq4⟩
          simp only [List.not_mem_nil, or_false] at hmem
          rcases hmem with rfl | rfl
          · dsimp only
            refine ⟨?_, hq2, ?_, by omega⟩
            · rw [hα_eq, ← hq1]; ext r; simp [ei, Pi.add_apply]; ring
            · simp only [ei, Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single',
                Finset.mem_univ, ↓reduceIte]; omega
          · dsimp only
            refine ⟨?_, hq2, by omega, ?_⟩
            · rw [hα_eq, ← hq1]; ext r; simp [ei, Pi.add_apply]; ring
            · simp only [ei, Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single',
                Finset.mem_univ, ↓reduceIte]; omega
      · intro hd γ hγ₀ hγ₁ φ hφ_meas hφ_int θ hθ_meas Mθ hθ_bd a b₀ ha_cont hb_cont
          f₁ A B hf₁ hA hB x v
        have hG_sm : IsPhaseSmooth d (∑ r, α₀ r + ∑ r, β' r + 2 : ℕ)
            (guoGammaPhaseShiftOp d γ φ θ a b₀ f₁ A B) :=
          (isPhaseSmooth_guoGammaPhaseShiftOp hd hγ₀ hγ₁ hφ_meas hφ_int hθ_meas hθ_bd
            ha_cont hb_cont (n + 3) hf₁ (hA.of_le (by omega)) (hB.of_le (by omega))).of_le
            (by exact_mod_cast (by omega : ∑ r, α₀ r + ∑ r, β' r + 2 ≤ n + 3))
        have hA_sm : IsPhaseSmooth d (∑ r, α₀ r + ∑ r, β' r + 2 : ℕ) A :=
          hA.1.of_le (by exact_mod_cast
            (by omega : ∑ r, α₀ r + ∑ r, β' r + 2 ≤ 2 * (n + 1 + 2)))
        have hB_sm : IsPhaseSmooth d (∑ r, α₀ r + ∑ r, β' r + 2 : ℕ) B :=
          hB.1.of_le (by exact_mod_cast
            (by omega : ∑ r, α₀ r + ∑ r, β' r + 2 ≤ 2 * (n + 1 + 2)))
        have hA₀_bdd : HasPhaseBoundedDerivs d 1 (phasePartialDeriv α₀ β' A) :=
          (hA.of_le (by omega)).phasePartialDeriv_bdd α₀ β'
        have hB₀_bdd : HasPhaseBoundedDerivs d 1 (phasePartialDeriv α₀ β' B) :=
          (hB.of_le (by omega)).phasePartialDeriv_bdd α₀ β'
        have hA1_bdd : HasPhaseBoundedDerivs d 1 A := hA.of_le (by omega)
        have hB1_bdd : HasPhaseBoundedDerivs d 1 B := hB.of_le (by omega)
        have hsm1 : IsPhaseSmooth d 1 (guoGammaPhaseShiftOp d γ φ θ a b₀ f₁
            (phasePartialDeriv α₀ β' A) B) :=
          isPhaseSmooth_guoGammaPhaseShiftOp hd hγ₀ hγ₁ hφ_meas hφ_int hθ_meas hθ_bd
            ha_cont hb_cont 1 hf₁ ((hA.of_le (by omega)).phasePartialDeriv_bdd α₀ β')
            (hB.of_le (by omega))
        have hsm2 : IsPhaseSmooth d 1 (guoGammaPhaseShiftOp d γ φ θ a b₀ f₁
            A (phasePartialDeriv α₀ β' B)) :=
          isPhaseSmooth_guoGammaPhaseShiftOp hd hγ₀ hγ₁ hφ_meas hφ_int hθ_meas hθ_bd
            ha_cont hb_cont 1 hf₁ (hA.of_le (by omega))
            ((hB.of_le (by omega)).phasePartialDeriv_bdd α₀ β')
        have hsmL : ∀ t ∈ L₀, IsPhaseSmooth d 1 (guoGammaPhaseShiftOp d γ φ θ a b₀
            (velOnlyMultiDeriv t.1 f₁) (phasePartialDeriv t.2.1.1 t.2.1.2 A)
            (phasePartialDeriv t.2.2.1 t.2.2.2 B)) := fun t ht ↦ by
          rcases hL₀_prop t ht with ⟨_, _, hq3, hq4⟩
          exact isPhaseSmooth_guoGammaPhaseShiftOp hd hγ₀ hγ₁ hφ_meas hφ_int hθ_meas hθ_bd
            ha_cont hb_cont 1 (hf₁.velOnlyMultiDeriv t.1)
            ((hA.of_le (by omega)).phasePartialDeriv_bdd t.2.1.1 t.2.1.2)
            ((hB.of_le (by omega)).phasePartialDeriv_bdd t.2.2.1 t.2.2.2)
        have hfun : phasePartialDeriv α₀ β' (guoGammaPhaseShiftOp d γ φ θ a b₀ f₁ A B) =
            (guoGammaPhaseShiftOp d γ φ θ a b₀ f₁ (phasePartialDeriv α₀ β' A) B +
              guoGammaPhaseShiftOp d γ φ θ a b₀ f₁ A (phasePartialDeriv α₀ β' B)) +
              fun y w ↦ (L₀.map fun t ↦ guoGammaPhaseShiftOp d γ φ θ a b₀
                (velOnlyMultiDeriv t.1 f₁) (phasePartialDeriv t.2.1.1 t.2.1.2 A)
                (phasePartialDeriv t.2.2.1 t.2.2.2 B) y w).sum := by
          ext y w
          exact hL₀_eq hd hγ₀ hγ₁ hφ_meas hφ_int hθ_meas hθ_bd ha_cont hb_cont hf₁
            (hA.of_le (by omega)) (hB.of_le (by omega)) y w
        rw [hα_eq, phasePartialDeriv_add_single_left α₀ β' i₀ hG_sm, hfun,
          torusDeriv_add (hsm1.add hsm2) (isPhaseSmooth_list_sum L₀ _ hsmL) i₀,
          torusDeriv_add hsm1 hsm2 i₀, torusDeriv_list_sum i₀ L₀ _ hsmL]
        dsimp only [Pi.add_apply]
        rw [torusDeriv_guoGammaPhaseShiftOp hd hγ₀ hγ₁ hφ_meas hφ_int hθ_meas hθ_bd
          ha_cont hb_cont hf₁ hA₀_bdd hB1_bdd i₀,
          torusDeriv_guoGammaPhaseShiftOp hd hγ₀ hγ₁ hφ_meas hφ_int hθ_meas hθ_bd
          ha_cont hb_cont hf₁ hA1_bdd hB₀_bdd i₀]
        rw [← phasePartialDeriv_add_single_left α₀ β' i₀ hA_sm,
          ← phasePartialDeriv_add_single_left α₀ β' i₀ hB_sm,
          ← phasePartialDeriv_single_left i₀ A, ← phasePartialDeriv_single_left i₀ B]
        have hL0_eval : (L₀.map fun t ↦ torusDeriv i₀ (guoGammaPhaseShiftOp d γ φ θ a b₀
            (velOnlyMultiDeriv t.1 f₁) (phasePartialDeriv t.2.1.1 t.2.1.2 A)
            (phasePartialDeriv t.2.2.1 t.2.2.2 B)) x v).sum =
            ((L₀.flatMap step).map fun t ↦ guoGammaPhaseShiftOp d γ φ θ a b₀
              (velOnlyMultiDeriv t.1 f₁) (phasePartialDeriv t.2.1.1 t.2.1.2 A)
              (phasePartialDeriv t.2.2.1 t.2.2.2 B) x v).sum := by
          clear hL₀_eq hG_sm hsm1 hsm2 hsmL hfun
          induction L₀ with
          | nil => simp
          | cons q L' ih' =>
            rcases hL₀_prop q (by simp) with ⟨_, _, hq3, hq4⟩
            have hAq_bdd : HasPhaseBoundedDerivs d 1 (phasePartialDeriv q.2.1.1 q.2.1.2 A) :=
              (hA.of_le (by omega)).phasePartialDeriv_bdd q.2.1.1 q.2.1.2
            have hBq_bdd : HasPhaseBoundedDerivs d 1 (phasePartialDeriv q.2.2.1 q.2.2.2 B) :=
              (hB.of_le (by omega)).phasePartialDeriv_bdd q.2.2.1 q.2.2.2
            have hAq_sm : IsPhaseSmooth d (∑ r, q.2.1.1 r + ∑ r, q.2.1.2 r + 2 : ℕ) A :=
              hA.1.of_le (by exact_mod_cast (by omega :
                ∑ r, q.2.1.1 r + ∑ r, q.2.1.2 r + 2 ≤ 2 * (n + 1 + 2)))
            have hBq_sm : IsPhaseSmooth d (∑ r, q.2.2.1 r + ∑ r, q.2.2.2 r + 2 : ℕ) B :=
              hB.1.of_le (by exact_mod_cast (by omega :
                ∑ r, q.2.2.1 r + ∑ r, q.2.2.2 r + 2 ≤ 2 * (n + 1 + 2)))
            simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append,
              List.sum_append]
            rw [torusDeriv_guoGammaPhaseShiftOp hd hγ₀ hγ₁ hφ_meas hφ_int hθ_meas hθ_bd
              ha_cont hb_cont (hf₁.velOnlyMultiDeriv q.1) hAq_bdd hBq_bdd i₀,
              ← phasePartialDeriv_add_single_left q.2.1.1 q.2.1.2 i₀ hAq_sm,
              ← phasePartialDeriv_add_single_left q.2.2.1 q.2.2.2 i₀ hBq_sm,
              ih' (fun r hr ↦ hL₀_prop r (by simp [hr]))]
            simp only [step, ei, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
              add_zero]
        rw [hL0_eval]
        simp only [L, ei, List.map_cons, List.sum_cons, velOnlyMultiDeriv_zero]
        ring
    · have hβ_split : ∑ i, β' i = (∑ i, β' i - 1) + 1 := by omega
      obtain ⟨j₀, β₀, hβ_eq, hβ₀_sum⟩ := exists_split_multiIndex hβ_split
      have hsum₀ : ∑ i, α' i + ∑ i, β₀ i = n + 1 := by omega
      obtain ⟨L₀, hL₀_prop, hL₀_eq⟩ := ih α' β₀ hsum₀
      let ej : Fin d → ℕ := Pi.single j₀ 1
      let step : ((Fin d → ℕ) ×
          ((Fin d → ℕ) × (Fin d → ℕ)) × ((Fin d → ℕ) × (Fin d → ℕ))) →
          List ((Fin d → ℕ) ×
            ((Fin d → ℕ) × (Fin d → ℕ)) × ((Fin d → ℕ) × (Fin d → ℕ))) :=
        fun t ↦ [(t.1 + ej, t.2.1, t.2.2), (t.1, (t.2.1.1, t.2.1.2 + ej), t.2.2),
          (t.1, t.2.1, (t.2.2.1, t.2.2.2 + ej))]
      let L := (ej, (α', β₀), (0, 0)) :: (ej, (0, 0), (α', β₀)) ::
        (0, (α', β₀), (0, ej)) :: (0, (0, ej), (α', β₀)) :: (L₀.flatMap step)
      refine ⟨L, fun t ht ↦ ?_, ?_⟩
      · simp only [L, List.mem_cons, List.mem_flatMap, step] at ht
        rcases ht with rfl | rfl | rfl | rfl | ⟨q, hq, hmem⟩
        · dsimp only
          refine ⟨add_zero _, ?_, by omega, by simp⟩
          rw [hβ_eq]; ext r; simp [ej, Pi.add_apply]; ring
        · dsimp only
          refine ⟨zero_add _, ?_, by simp, by omega⟩
          rw [hβ_eq]; ext r; simp [ej, Pi.add_apply]; ring
        · dsimp only
          refine ⟨add_zero _, ?_, by omega, ?_⟩
          · rw [hβ_eq]; ext r; simp [ej, Pi.add_apply]
          · simp [ej, Finset.sum_pi_single']
        · dsimp only
          refine ⟨zero_add _, ?_, ?_, by omega⟩
          · rw [hβ_eq]; ext r; simp [ej, Pi.add_apply]; ring
          · simp [ej, Finset.sum_pi_single']
        · rcases hL₀_prop q hq with ⟨hq1, hq2, hq3, hq4⟩
          simp only [List.not_mem_nil, or_false] at hmem
          rcases hmem with rfl | rfl | rfl
          · dsimp only
            refine ⟨hq1, ?_, by omega, by omega⟩
            rw [hβ_eq, ← hq2]; ext r; simp [ej, Pi.add_apply]; ring
          · dsimp only
            refine ⟨hq1, ?_, ?_, by omega⟩
            · rw [hβ_eq, ← hq2]; ext r; simp [ej, Pi.add_apply]; ring
            · simp only [ej, Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single',
                Finset.mem_univ, ↓reduceIte]; omega
          · dsimp only
            refine ⟨hq1, ?_, by omega, ?_⟩
            · rw [hβ_eq, ← hq2]; ext r; simp [ej, Pi.add_apply]; ring
            · simp only [ej, Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single',
                Finset.mem_univ, ↓reduceIte]; omega
      · intro hd γ hγ₀ hγ₁ φ hφ_meas hφ_int θ hθ_meas Mθ hθ_bd a b₀ ha_cont hb_cont
          f₁ A B hf₁ hA hB x v
        have hG_sm : IsPhaseSmooth d (∑ r, α' r + ∑ r, β₀ r + 2 : ℕ)
            (guoGammaPhaseShiftOp d γ φ θ a b₀ f₁ A B) :=
          (isPhaseSmooth_guoGammaPhaseShiftOp hd hγ₀ hγ₁ hφ_meas hφ_int hθ_meas hθ_bd
            ha_cont hb_cont (n + 3) hf₁ (hA.of_le (by omega)) (hB.of_le (by omega))).of_le
            (by exact_mod_cast (by omega : ∑ r, α' r + ∑ r, β₀ r + 2 ≤ n + 3))
        have hA_sm : IsPhaseSmooth d (∑ r, α' r + ∑ r, β₀ r + 2 : ℕ) A :=
          hA.1.of_le (by exact_mod_cast
            (by omega : ∑ r, α' r + ∑ r, β₀ r + 2 ≤ 2 * (n + 1 + 2)))
        have hB_sm : IsPhaseSmooth d (∑ r, α' r + ∑ r, β₀ r + 2 : ℕ) B :=
          hB.1.of_le (by exact_mod_cast
            (by omega : ∑ r, α' r + ∑ r, β₀ r + 2 ≤ 2 * (n + 1 + 2)))
        have hA₀_bdd : HasPhaseBoundedDerivs d 1 (phasePartialDeriv α' β₀ A) :=
          (hA.of_le (by omega)).phasePartialDeriv_bdd α' β₀
        have hB₀_bdd : HasPhaseBoundedDerivs d 1 (phasePartialDeriv α' β₀ B) :=
          (hB.of_le (by omega)).phasePartialDeriv_bdd α' β₀
        have hA1_bdd : HasPhaseBoundedDerivs d 1 A := hA.of_le (by omega)
        have hB1_bdd : HasPhaseBoundedDerivs d 1 B := hB.of_le (by omega)
        have hsm1 : IsPhaseSmooth d 1 (guoGammaPhaseShiftOp d γ φ θ a b₀ f₁
            (phasePartialDeriv α' β₀ A) B) :=
          isPhaseSmooth_guoGammaPhaseShiftOp hd hγ₀ hγ₁ hφ_meas hφ_int hθ_meas hθ_bd
            ha_cont hb_cont 1 hf₁ ((hA.of_le (by omega)).phasePartialDeriv_bdd α' β₀)
            (hB.of_le (by omega))
        have hsm2 : IsPhaseSmooth d 1 (guoGammaPhaseShiftOp d γ φ θ a b₀ f₁
            A (phasePartialDeriv α' β₀ B)) :=
          isPhaseSmooth_guoGammaPhaseShiftOp hd hγ₀ hγ₁ hφ_meas hφ_int hθ_meas hθ_bd
            ha_cont hb_cont 1 hf₁ (hA.of_le (by omega))
            ((hB.of_le (by omega)).phasePartialDeriv_bdd α' β₀)
        have hsmL : ∀ t ∈ L₀, IsPhaseSmooth d 1 (guoGammaPhaseShiftOp d γ φ θ a b₀
            (velOnlyMultiDeriv t.1 f₁) (phasePartialDeriv t.2.1.1 t.2.1.2 A)
            (phasePartialDeriv t.2.2.1 t.2.2.2 B)) := fun t ht ↦ by
          rcases hL₀_prop t ht with ⟨_, _, hq3, hq4⟩
          exact isPhaseSmooth_guoGammaPhaseShiftOp hd hγ₀ hγ₁ hφ_meas hφ_int hθ_meas hθ_bd
            ha_cont hb_cont 1 (hf₁.velOnlyMultiDeriv t.1)
            ((hA.of_le (by omega)).phasePartialDeriv_bdd t.2.1.1 t.2.1.2)
            ((hB.of_le (by omega)).phasePartialDeriv_bdd t.2.2.1 t.2.2.2)
        have hfun : phasePartialDeriv α' β₀ (guoGammaPhaseShiftOp d γ φ θ a b₀ f₁ A B) =
            (guoGammaPhaseShiftOp d γ φ θ a b₀ f₁ (phasePartialDeriv α' β₀ A) B +
              guoGammaPhaseShiftOp d γ φ θ a b₀ f₁ A (phasePartialDeriv α' β₀ B)) +
              fun y w ↦ (L₀.map fun t ↦ guoGammaPhaseShiftOp d γ φ θ a b₀
                (velOnlyMultiDeriv t.1 f₁) (phasePartialDeriv t.2.1.1 t.2.1.2 A)
                (phasePartialDeriv t.2.2.1 t.2.2.2 B) y w).sum := by
          ext y w
          exact hL₀_eq hd hγ₀ hγ₁ hφ_meas hφ_int hθ_meas hθ_bd ha_cont hb_cont hf₁
            (hA.of_le (by omega)) (hB.of_le (by omega)) y w
        have hf1_eq : velOnlyDeriv j₀ f₁ = velOnlyMultiDeriv ej f₁ := by
          have hv := velOnlyMultiDeriv_velOnlyDeriv (0 : Fin d → ℕ) j₀ hf₁.1
          simpa [velOnlyMultiDeriv_zero] using hv
        rw [hβ_eq, phasePartialDeriv_add_single_right α' β₀ j₀ hG_sm, hfun,
          velDeriv_add (hsm1.add hsm2) (isPhaseSmooth_list_sum L₀ _ hsmL) j₀,
          velDeriv_add hsm1 hsm2 j₀, velDeriv_list_sum j₀ L₀ _ hsmL]
        dsimp only [Pi.add_apply]
        rw [velDeriv_guoGammaPhaseShiftOp hd hγ₀ hγ₁ hφ_meas hφ_int hθ_meas hθ_bd
          ha_cont hb_cont hf₁ hA₀_bdd hB1_bdd j₀,
          velDeriv_guoGammaPhaseShiftOp hd hγ₀ hγ₁ hφ_meas hφ_int hθ_meas hθ_bd
          ha_cont hb_cont hf₁ hA1_bdd hB₀_bdd j₀]
        rw [← phasePartialDeriv_add_single_right α' β₀ j₀ hA_sm,
          ← phasePartialDeriv_add_single_right α' β₀ j₀ hB_sm,
          ← phasePartialDeriv_single_right j₀ A,
          ← phasePartialDeriv_single_right j₀ B, hf1_eq]
        have hL0_eval : (L₀.map fun t ↦ velDeriv j₀ (guoGammaPhaseShiftOp d γ φ θ a b₀
            (velOnlyMultiDeriv t.1 f₁) (phasePartialDeriv t.2.1.1 t.2.1.2 A)
            (phasePartialDeriv t.2.2.1 t.2.2.2 B)) x v).sum =
            ((L₀.flatMap step).map fun t ↦ guoGammaPhaseShiftOp d γ φ θ a b₀
              (velOnlyMultiDeriv t.1 f₁) (phasePartialDeriv t.2.1.1 t.2.1.2 A)
              (phasePartialDeriv t.2.2.1 t.2.2.2 B) x v).sum := by
          clear hL₀_eq hG_sm hsm1 hsm2 hsmL hfun hf1_eq
          induction L₀ with
          | nil => simp
          | cons q L' ih' =>
            rcases hL₀_prop q (by simp) with ⟨_, _, hq3, hq4⟩
            have hAq_bdd : HasPhaseBoundedDerivs d 1 (phasePartialDeriv q.2.1.1 q.2.1.2 A) :=
              (hA.of_le (by omega)).phasePartialDeriv_bdd q.2.1.1 q.2.1.2
            have hBq_bdd : HasPhaseBoundedDerivs d 1 (phasePartialDeriv q.2.2.1 q.2.2.2 B) :=
              (hB.of_le (by omega)).phasePartialDeriv_bdd q.2.2.1 q.2.2.2
            have hAq_sm : IsPhaseSmooth d (∑ r, q.2.1.1 r + ∑ r, q.2.1.2 r + 2 : ℕ) A :=
              hA.1.of_le (by exact_mod_cast (by omega :
                ∑ r, q.2.1.1 r + ∑ r, q.2.1.2 r + 2 ≤ 2 * (n + 1 + 2)))
            have hBq_sm : IsPhaseSmooth d (∑ r, q.2.2.1 r + ∑ r, q.2.2.2 r + 2 : ℕ) B :=
              hB.1.of_le (by exact_mod_cast (by omega :
                ∑ r, q.2.2.1 r + ∑ r, q.2.2.2 r + 2 ≤ 2 * (n + 1 + 2)))
            have hf1q : velOnlyDeriv j₀ (velOnlyMultiDeriv q.1 f₁) =
                velOnlyMultiDeriv (q.1 + ej) f₁ :=
              velOnlyDeriv_velOnlyMultiDeriv q.1 j₀ (hf₁.1.of_le (by simp))
            simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append,
              List.sum_append]
            rw [velDeriv_guoGammaPhaseShiftOp hd hγ₀ hγ₁ hφ_meas hφ_int hθ_meas hθ_bd
              ha_cont hb_cont (hf₁.velOnlyMultiDeriv q.1) hAq_bdd hBq_bdd j₀,
              hf1q, ← phasePartialDeriv_add_single_right q.2.1.1 q.2.1.2 j₀ hAq_sm,
              ← phasePartialDeriv_add_single_right q.2.2.1 q.2.2.2 j₀ hBq_sm,
              ih' (fun r hr ↦ hL₀_prop r (by simp [hr]))]
            simp only [step, ej, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
              add_zero, add_assoc]
        rw [hL0_eval]
        simp only [L, ej, List.map_cons, List.sum_cons, velOnlyMultiDeriv_zero,
          phasePartialDeriv_zero_zero]
        ring

end PhaseShiftSmoothLeibniz

/-! ### Section 2: `guoGammaRawWith` and `guoGammaWith` Smoothness and Leibniz Expansion -/

section GammaWithPhaseShift

/-- Canonical loss shift displacement $a_{\mathrm{loss}}(w, \omega) = 0$. -/
def lossShiftA (d : ℕ) (_w _uω : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) := 0

/-- Canonical loss shift displacement $b_{\mathrm{loss}}(w, \omega) = w$. -/
def lossShiftB (d : ℕ) (w _uω : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) := w

@[simp]
lemma lossShiftA_def (d : ℕ) (w uω : EuclideanSpace ℝ (Fin d)) :
    lossShiftA d w uω = 0 := rfl

@[simp]
lemma lossShiftB_def (d : ℕ) (w uω : EuclideanSpace ℝ (Fin d)) :
    lossShiftB d w uω = w := rfl

lemma continuous_lossShiftA (d : ℕ) :
    Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      lossShiftA d p.1 p.2) :=
  continuous_const

lemma continuous_lossShiftB (d : ℕ) :
    Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      lossShiftB d p.1 p.2) :=
  continuous_fst

lemma guoGammaRawWith_eq_phaseShift {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {θ : EuclideanSpace ℝ (Fin d) → ℝ} (hθ_meas : Measurable θ)
    {Mθ : ℝ} (hθ_bd : ∀ w, |θ w| ≤ Mθ)
    {g h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : HasPhaseBoundedDerivs d 0 g) (hh : HasPhaseBoundedDerivs d 0 h)
    (x : UnitAddTorus (Fin d)) (v : EuclideanSpace ℝ (Fin d)) :
    guoGammaRawWith d γ b θ (g x) (h x) v =
      guoGammaPhaseShiftOp d γ (symCutoffProfile b) θ (gainShiftA d) (gainShiftB d)
        (fun w ↦ Real.sqrt (standardMaxwellian d w)) g h x v -
      guoGammaPhaseShiftOp d γ (symCutoffProfile b) θ (lossShiftA d) (lossShiftB d)
        (fun w ↦ Real.sqrt (standardMaxwellian d w)) g h x v := by
  have hφ_meas := measurable_symCutoffProfile b
  have hφ_int := symCutoffProfile_integrableOn hb
  have hf1 := hasQMDecay_sqrt_standardMaxwellian d
  have hi_gain := integrable_guoGammaPhaseShiftOp_integrand hd hγ₀ hγ₁ hφ_meas hφ_int
    hθ_meas hθ_bd (continuous_gainShiftA d) (continuous_gainShiftB d) hf1 hg hh x v
  have hi_loss := integrable_guoGammaPhaseShiftOp_integrand hd hγ₀ hγ₁ hφ_meas hφ_int
    hθ_meas hθ_bd (continuous_lossShiftA d) (continuous_lossShiftB d) hf1 hg hh x v
  let Ggain : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦
    gradCutoffKernel γ (symCutoffProfile b) (v - q.1) q.2 * θ (v - q.1) *
      Real.sqrt (standardMaxwellian d q.1) *
      (g x (elasticPostVel v q.1 q.2) * h x (elasticPostVelStar v q.1 q.2))
  let Gloss : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦
    gradCutoffKernel γ (symCutoffProfile b) (v - q.1) q.2 * θ (v - q.1) *
      Real.sqrt (standardMaxwellian d q.1) * (g x v * h x q.1)
  have hGgain_eq : (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      Ggain (v - p.1, p.2)) = fun p ↦
        ‖p.1‖ ^ γ * symCutoffProfile b (inner ℝ p.1 p.2 / ‖p.1‖) * θ p.1 *
          (Real.sqrt (standardMaxwellian d (v - p.1)) *
            g x (v - gainShiftA d p.1 p.2) * h x (v - gainShiftB d p.1 p.2)) := by
    ext p
    have hsub : v - (v - p.1) = p.1 := sub_sub_cancel v p.1
    have hp1 : elasticPostVel v (v - p.1) p.2 = v - gainShiftA d p.1 p.2 := by
      simp [elasticPostVel_apply, hsub, gainShiftA_def]
    have hp2 : elasticPostVelStar v (v - p.1) p.2 = v - gainShiftB d p.1 p.2 := by
      simp only [elasticPostVelStar_apply, hsub, gainShiftB_def]; abel
    dsimp only [Ggain]; rw [gradCutoffKernel_apply, hsub, hp1, hp2]; ring
  have hGloss_eq : (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      Gloss (v - p.1, p.2)) = fun p ↦
        ‖p.1‖ ^ γ * symCutoffProfile b (inner ℝ p.1 p.2 / ‖p.1‖) * θ p.1 *
          (Real.sqrt (standardMaxwellian d (v - p.1)) *
            g x (v - lossShiftA d p.1 p.2) * h x (v - lossShiftB d p.1 p.2)) := by
    ext p
    have hsub : v - (v - p.1) = p.1 := sub_sub_cancel v p.1
    dsimp only [Gloss]
    rw [gradCutoffKernel_apply, hsub, lossShiftA_def, lossShiftB_def, sub_zero]
    ring
  rw [← hGgain_eq] at hi_gain
  rw [← hGloss_eq] at hi_loss
  have hi_gain' : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      Ggain (v - p.1, p.2)) (volume.prod (sphereSurfaceMeasure d)) := hi_gain
  have hi_loss' : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      Gloss (v - p.1, p.2)) (volume.prod (sphereSurfaceMeasure d)) := hi_loss
  have hT : MeasurePreserving (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (v - q.1, q.2))
      (volume.prod (sphereSurfaceMeasure d)) (volume.prod (sphereSurfaceMeasure d)) :=
    (Measure.measurePreserving_sub_left volume v).prod (MeasurePreserving.id _)
  have hG_comp : Ggain = (fun q ↦ Ggain (v - q.1, q.2)) ∘ (fun q ↦ (v - q.1, q.2)) :=
    funext fun q ↦ by simp
  have hL_comp : Gloss = (fun q ↦ Gloss (v - q.1, q.2)) ∘ (fun q ↦ (v - q.1, q.2)) :=
    funext fun q ↦ by simp
  have hG_int : Integrable Ggain (volume.prod (sphereSurfaceMeasure d)) := by
    rw [hG_comp]; exact hT.integrable_comp_of_integrable hi_gain'
  have hL_int : Integrable Gloss (volume.prod (sphereSurfaceMeasure d)) := by
    rw [hL_comp]; exact hT.integrable_comp_of_integrable hi_loss'
  have hsub_int : Integrable (fun q ↦ Ggain q - Gloss q)
      (volume.prod (sphereSurfaceMeasure d)) := hG_int.sub hL_int
  have hraw_integrand_eq : (fun q ↦ Ggain q - Gloss q) = fun q ↦
      gradCutoffKernel γ (symCutoffProfile b) (v - q.1) q.2 * θ (v - q.1) *
        Real.sqrt (standardMaxwellian d q.1) *
        (g x (elasticPostVel v q.1 q.2) * h x (elasticPostVelStar v q.1 q.2) -
          g x v * h x q.1) :=
    funext fun q ↦ by dsimp only [Ggain, Gloss]; ring
  have hsub_int' : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      gradCutoffKernel γ (symCutoffProfile b) (v - q.1) q.2 * θ (v - q.1) *
        Real.sqrt (standardMaxwellian d q.1) *
        (g x (elasticPostVel v q.1 q.2) * h x (elasticPostVelStar v q.1 q.2) -
          g x v * h x q.1)) (volume.prod (sphereSurfaceMeasure d)) :=
    hsub_int.congr (.of_forall fun q ↦ congrFun hraw_integrand_eq q)
  have hraw_eq : guoGammaRawWith d γ b θ (g x) (h x) v =
      ∫ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), (Ggain q - Gloss q)
        ∂(volume.prod (sphereSurfaceMeasure d)) := by
    rw [guoGammaRawWith_def, ← integral_prod _ hsub_int', ← hraw_integrand_eq]
  have hG_int_eq : (∫ q, Ggain q ∂(volume.prod (sphereSurfaceMeasure d))) =
      guoGammaPhaseShiftOp d γ (symCutoffProfile b) θ (gainShiftA d) (gainShiftB d)
        (fun w ↦ Real.sqrt (standardMaxwellian d w)) g h x v := by
    rw [guoGammaPhaseShiftOp_def, ← hGgain_eq]
    have hmp := hT.map_eq
    have h1 : (∫ p, Ggain (v - p.1, p.2) ∂(volume.prod (sphereSurfaceMeasure d))) =
        ∫ q, Ggain q ∂Measure.map (fun q : EuclideanSpace ℝ (Fin d) ×
          EuclideanSpace ℝ (Fin d) ↦ (v - q.1, q.2)) (volume.prod (sphereSurfaceMeasure d)) :=
      (integral_map hT.measurable.aemeasurable
        (by rw [hmp]; exact hG_int.aestronglyMeasurable)).symm
    rw [hmp] at h1
    exact h1.symm
  have hL_int_eq : (∫ q, Gloss q ∂(volume.prod (sphereSurfaceMeasure d))) =
      guoGammaPhaseShiftOp d γ (symCutoffProfile b) θ (lossShiftA d) (lossShiftB d)
        (fun w ↦ Real.sqrt (standardMaxwellian d w)) g h x v := by
    rw [guoGammaPhaseShiftOp_def, ← hGloss_eq]
    have hmp := hT.map_eq
    have h1 : (∫ p, Gloss (v - p.1, p.2) ∂(volume.prod (sphereSurfaceMeasure d))) =
        ∫ q, Gloss q ∂Measure.map (fun q : EuclideanSpace ℝ (Fin d) ×
          EuclideanSpace ℝ (Fin d) ↦ (v - q.1, q.2)) (volume.prod (sphereSurfaceMeasure d)) :=
      (integral_map hT.measurable.aemeasurable
        (by rw [hmp]; exact hL_int.aestronglyMeasurable)).symm
    rw [hmp] at h1
    exact h1.symm
  rw [hraw_eq, integral_sub hG_int hL_int, hG_int_eq, hL_int_eq]

lemma isPhaseSmooth_guoGammaRawWith {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {θ : EuclideanSpace ℝ (Fin d) → ℝ} (hθ_meas : Measurable θ)
    {Mθ : ℝ} (hθ_bd : ∀ w, |θ w| ≤ Mθ)
    (k : ℕ)
    {g h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : HasPhaseBoundedDerivs d (2 * k) g) (hh : HasPhaseBoundedDerivs d (2 * k) h) :
    IsPhaseSmooth d k (fun x v ↦ guoGammaRawWith d γ b θ (g x) (h x) v) := by
  have heq : (fun x v ↦ guoGammaRawWith d γ b θ (g x) (h x) v) =
      guoGammaPhaseShiftOp d γ (symCutoffProfile b) θ (gainShiftA d) (gainShiftB d)
        (fun w ↦ Real.sqrt (standardMaxwellian d w)) g h -
      guoGammaPhaseShiftOp d γ (symCutoffProfile b) θ (lossShiftA d) (lossShiftB d)
        (fun w ↦ Real.sqrt (standardMaxwellian d w)) g h := by
    ext x v
    exact guoGammaRawWith_eq_phaseShift hd hγ₀ hγ₁ hb hθ_meas hθ_bd
      (hg.of_le (Nat.zero_le _)) (hh.of_le (Nat.zero_le _)) x v
  rw [heq]
  have hsm1 := isPhaseSmooth_guoGammaPhaseShiftOp hd hγ₀ hγ₁ (measurable_symCutoffProfile b)
    (symCutoffProfile_integrableOn hb) hθ_meas hθ_bd
    (continuous_gainShiftA d) (continuous_gainShiftB d)
    k (hasQMDecay_sqrt_standardMaxwellian d) hg hh
  have hsm2 := isPhaseSmooth_guoGammaPhaseShiftOp hd hγ₀ hγ₁ (measurable_symCutoffProfile b)
    (symCutoffProfile_integrableOn hb) hθ_meas hθ_bd
    (continuous_lossShiftA d) (continuous_lossShiftB d)
    k (hasQMDecay_sqrt_standardMaxwellian d) hg hh
  exact hsm1.sub hsm2

lemma isPhaseSmooth_guoGammaWith {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {θ : EuclideanSpace ℝ (Fin d) → ℝ} (hθ_meas : Measurable θ)
    {Mθ : ℝ} (hθ_bd : ∀ w, |θ w| ≤ Mθ)
    (k : ℕ)
    {g h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : HasPhaseBoundedDerivs d (2 * k) g) (hh : HasPhaseBoundedDerivs d (2 * k) h) :
    IsPhaseSmooth d k (fun x v ↦ guoGammaWith d γ b θ (g x) (h x) v) := by
  have heq : (fun x v ↦ guoGammaWith d γ b θ (g x) (h x) v) =
      fun x v ↦ (1 / 2 : ℝ) * ((fun y w ↦ guoGammaRawWith d γ b θ (g y) (h y) w) +
        (fun y w ↦ guoGammaRawWith d γ b θ (h y) (g y) w)) x v := by
    ext x v; simp [guoGammaWith_def]; ring
  rw [heq]
  exact ((isPhaseSmooth_guoGammaRawWith hd hγ₀ hγ₁ hb hθ_meas hθ_bd k hg hh).add
    (isPhaseSmooth_guoGammaRawWith hd hγ₀ hγ₁ hb hθ_meas hθ_bd k hh hg)).const_mul _

lemma exists_phasePartialDeriv_guoGammaRawWith {d : ℕ} (α β : Fin d → ℕ)
    (hm : 1 ≤ ∑ i, α i + ∑ i, β i) :
    ∃ L : List ((Fin d → ℕ) ×
        ((Fin d → ℕ) × (Fin d → ℕ)) × ((Fin d → ℕ) × (Fin d → ℕ))),
      (∀ t ∈ L,
        t.2.1.1 + t.2.2.1 = α ∧
        t.1 + t.2.1.2 + t.2.2.2 = β ∧
        ∑ i, t.2.1.1 i + ∑ i, t.2.1.2 i < ∑ i, α i + ∑ i, β i ∧
        ∑ i, t.2.2.1 i + ∑ i, t.2.2.2 i < ∑ i, α i + ∑ i, β i) ∧
      (2 ≤ d →
        ∀ {γ : ℝ}, 0 ≤ γ → γ ≤ 1 →
        ∀ {b : ℝ → ℝ}, IsGradCutoffProfile d b →
        ∀ {θ : EuclideanSpace ℝ (Fin d) → ℝ}, Measurable θ →
        ∀ {Mθ : ℝ}, (∀ w, |θ w| ≤ Mθ) →
        ∀ {g h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ},
          HasPhaseBoundedDerivs d (2 * (∑ i, α i + ∑ i, β i + 1)) g →
          HasPhaseBoundedDerivs d (2 * (∑ i, α i + ∑ i, β i + 1)) h →
          ∀ x v,
            phasePartialDeriv α β (fun y w ↦ guoGammaRawWith d γ b θ (g y) (h y) w) x v =
              guoGammaRawWith d γ b θ (phasePartialDeriv α β g x) (h x) v +
              guoGammaRawWith d γ b θ (g x) (phasePartialDeriv α β h x) v +
              (L.map fun t ↦
                guoGammaPhaseShiftOp d γ (symCutoffProfile b) θ (gainShiftA d) (gainShiftB d)
                  (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
                  (phasePartialDeriv t.2.1.1 t.2.1.2 g)
                  (phasePartialDeriv t.2.2.1 t.2.2.2 h) x v -
                guoGammaPhaseShiftOp d γ (symCutoffProfile b) θ (lossShiftA d) (lossShiftB d)
                  (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
                  (phasePartialDeriv t.2.1.1 t.2.1.2 g)
                  (phasePartialDeriv t.2.2.1 t.2.2.2 h) x v).sum) := by
  obtain ⟨L, hL_prop, hL_eq⟩ := exists_phasePartialDeriv_guoGammaPhaseShiftOp α β hm
  refine ⟨L, hL_prop,
    fun hd {γ} hγ₀ hγ₁ {b} hb {θ} hθ_meas {Mθ} hθ_bd {g h} hg hh x v ↦ ?_⟩
  have heq : (fun y w ↦ guoGammaRawWith d γ b θ (g y) (h y) w) =
      guoGammaPhaseShiftOp d γ (symCutoffProfile b) θ (gainShiftA d) (gainShiftB d)
        (fun w ↦ Real.sqrt (standardMaxwellian d w)) g h -
      guoGammaPhaseShiftOp d γ (symCutoffProfile b) θ (lossShiftA d) (lossShiftB d)
        (fun w ↦ Real.sqrt (standardMaxwellian d w)) g h := by
    ext y w
    exact guoGammaRawWith_eq_phaseShift hd hγ₀ hγ₁ hb hθ_meas hθ_bd
      (hg.of_le (Nat.zero_le _)) (hh.of_le (Nat.zero_le _)) y w
  have hsm_gain : IsPhaseSmooth d (∑ i, α i + ∑ i, β i)
      (guoGammaPhaseShiftOp d γ (symCutoffProfile b) θ (gainShiftA d) (gainShiftB d)
        (fun w ↦ Real.sqrt (standardMaxwellian d w)) g h) :=
    isPhaseSmooth_guoGammaPhaseShiftOp hd hγ₀ hγ₁ (measurable_symCutoffProfile b)
      (symCutoffProfile_integrableOn hb) hθ_meas hθ_bd
      (continuous_gainShiftA d) (continuous_gainShiftB d) (∑ i, α i + ∑ i, β i)
      (hasQMDecay_sqrt_standardMaxwellian d)
      (hg.of_le (by omega)) (hh.of_le (by omega))
  have hsm_loss : IsPhaseSmooth d (∑ i, α i + ∑ i, β i)
      (guoGammaPhaseShiftOp d γ (symCutoffProfile b) θ (lossShiftA d) (lossShiftB d)
        (fun w ↦ Real.sqrt (standardMaxwellian d w)) g h) :=
    isPhaseSmooth_guoGammaPhaseShiftOp hd hγ₀ hγ₁ (measurable_symCutoffProfile b)
      (symCutoffProfile_integrableOn hb) hθ_meas hθ_bd
      (continuous_lossShiftA d) (continuous_lossShiftB d) (∑ i, α i + ∑ i, β i)
      (hasQMDecay_sqrt_standardMaxwellian d)
      (hg.of_le (by omega)) (hh.of_le (by omega))
  have hraw1 : guoGammaRawWith d γ b θ (phasePartialDeriv α β g x) (h x) v =
      guoGammaPhaseShiftOp d γ (symCutoffProfile b) θ (gainShiftA d) (gainShiftB d)
        (fun w ↦ Real.sqrt (standardMaxwellian d w)) (phasePartialDeriv α β g) h x v -
      guoGammaPhaseShiftOp d γ (symCutoffProfile b) θ (lossShiftA d) (lossShiftB d)
        (fun w ↦ Real.sqrt (standardMaxwellian d w)) (phasePartialDeriv α β g) h x v :=
    guoGammaRawWith_eq_phaseShift hd hγ₀ hγ₁ hb hθ_meas hθ_bd
      ((hg.of_le (by omega)).phasePartialDeriv_bdd α β) (hh.of_le (Nat.zero_le _)) x v
  have hraw2 : guoGammaRawWith d γ b θ (g x) (phasePartialDeriv α β h x) v =
      guoGammaPhaseShiftOp d γ (symCutoffProfile b) θ (gainShiftA d) (gainShiftB d)
        (fun w ↦ Real.sqrt (standardMaxwellian d w)) g (phasePartialDeriv α β h) x v -
      guoGammaPhaseShiftOp d γ (symCutoffProfile b) θ (lossShiftA d) (lossShiftB d)
        (fun w ↦ Real.sqrt (standardMaxwellian d w)) g (phasePartialDeriv α β h) x v :=
    guoGammaRawWith_eq_phaseShift hd hγ₀ hγ₁ hb hθ_meas hθ_bd
      (hg.of_le (Nat.zero_le _)) ((hh.of_le (by omega)).phasePartialDeriv_bdd α β) x v
  rw [heq, phasePartialDeriv_sub α β hsm_gain hsm_loss]
  dsimp only [Pi.sub_apply]
  rw [hL_eq hd hγ₀ hγ₁ (measurable_symCutoffProfile b) (symCutoffProfile_integrableOn hb)
    hθ_meas hθ_bd (continuous_gainShiftA d) (continuous_gainShiftB d)
    (hasQMDecay_sqrt_standardMaxwellian d) hg hh x v,
    hL_eq hd hγ₀ hγ₁ (measurable_symCutoffProfile b) (symCutoffProfile_integrableOn hb)
    hθ_meas hθ_bd (continuous_lossShiftA d) (continuous_lossShiftB d)
    (hasQMDecay_sqrt_standardMaxwellian d) hg hh x v,
    hraw1, hraw2]
  have hsum_sub : ∀ {ι : Type} (L' : List ι) (f₁ f₂ : ι → ℝ),
      (L'.map f₁).sum - (L'.map f₂).sum = (L'.map fun t ↦ f₁ t - f₂ t).sum := by
    intro ι L' f₁ f₂
    induction L' with
    | nil => simp
    | cons q L'' ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [add_sub_add_comm, ih]
  have hLsub := hsum_sub L
    (fun t ↦ guoGammaPhaseShiftOp d γ (symCutoffProfile b) θ (gainShiftA d) (gainShiftB d)
      (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
      (phasePartialDeriv t.2.1.1 t.2.1.2 g) (phasePartialDeriv t.2.2.1 t.2.2.2 h) x v)
    (fun t ↦ guoGammaPhaseShiftOp d γ (symCutoffProfile b) θ (lossShiftA d) (lossShiftB d)
      (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
      (phasePartialDeriv t.2.1.1 t.2.1.2 g) (phasePartialDeriv t.2.2.1 t.2.2.2 h) x v)
  rw [add_sub_add_comm, add_sub_add_comm, hLsub]

lemma exists_phasePartialDeriv_guoGammaWith {d : ℕ} (α β : Fin d → ℕ)
    (hm : 1 ≤ ∑ i, α i + ∑ i, β i) :
    ∃ L : List ((Fin d → ℕ) ×
        ((Fin d → ℕ) × (Fin d → ℕ)) × ((Fin d → ℕ) × (Fin d → ℕ))),
      (∀ t ∈ L,
        t.2.1.1 + t.2.2.1 = α ∧
        t.1 + t.2.1.2 + t.2.2.2 = β ∧
        ∑ i, t.2.1.1 i + ∑ i, t.2.1.2 i < ∑ i, α i + ∑ i, β i ∧
        ∑ i, t.2.2.1 i + ∑ i, t.2.2.2 i < ∑ i, α i + ∑ i, β i) ∧
      (2 ≤ d →
        ∀ {γ : ℝ}, 0 ≤ γ → γ ≤ 1 →
        ∀ {b : ℝ → ℝ}, IsGradCutoffProfile d b →
        ∀ {θ : EuclideanSpace ℝ (Fin d) → ℝ}, Measurable θ →
        ∀ {Mθ : ℝ}, (∀ w, |θ w| ≤ Mθ) →
        ∀ {g h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ},
          HasPhaseBoundedDerivs d (2 * (∑ i, α i + ∑ i, β i + 1)) g →
          HasPhaseBoundedDerivs d (2 * (∑ i, α i + ∑ i, β i + 1)) h →
          ∀ x v,
            phasePartialDeriv α β (fun y w ↦ guoGammaWith d γ b θ (g y) (h y) w) x v =
              guoGammaWith d γ b θ (phasePartialDeriv α β g x) (h x) v +
              guoGammaWith d γ b θ (g x) (phasePartialDeriv α β h x) v +
              (1 / 2 : ℝ) * ((L.map fun t ↦
                guoGammaPhaseShiftOp d γ (symCutoffProfile b) θ (gainShiftA d) (gainShiftB d)
                  (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
                  (phasePartialDeriv t.2.1.1 t.2.1.2 g)
                  (phasePartialDeriv t.2.2.1 t.2.2.2 h) x v -
                guoGammaPhaseShiftOp d γ (symCutoffProfile b) θ (lossShiftA d) (lossShiftB d)
                  (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
                  (phasePartialDeriv t.2.1.1 t.2.1.2 g)
                  (phasePartialDeriv t.2.2.1 t.2.2.2 h) x v).sum +
              (L.map fun t ↦
                guoGammaPhaseShiftOp d γ (symCutoffProfile b) θ (gainShiftA d) (gainShiftB d)
                  (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
                  (phasePartialDeriv t.2.1.1 t.2.1.2 h)
                  (phasePartialDeriv t.2.2.1 t.2.2.2 g) x v -
                guoGammaPhaseShiftOp d γ (symCutoffProfile b) θ (lossShiftA d) (lossShiftB d)
                  (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
                  (phasePartialDeriv t.2.1.1 t.2.1.2 h)
                  (phasePartialDeriv t.2.2.1 t.2.2.2 g) x v).sum)) := by
  obtain ⟨L, hL_prop, hL_eq⟩ := exists_phasePartialDeriv_guoGammaRawWith α β hm
  refine ⟨L, hL_prop,
    fun hd {γ} hγ₀ hγ₁ {b} hb {θ} hθ_meas {Mθ} hθ_bd {g h} hg hh x v ↦ ?_⟩
  have heq : (fun y w ↦ guoGammaWith d γ b θ (g y) (h y) w) =
      (1 / 2 : ℝ) • ((fun y w ↦ guoGammaRawWith d γ b θ (g y) (h y) w) +
        (fun y w ↦ guoGammaRawWith d γ b θ (h y) (g y) w)) := by
    ext y w; simp [guoGammaWith_def]; ring
  have hsm1 := isPhaseSmooth_guoGammaRawWith hd hγ₀ hγ₁ hb hθ_meas hθ_bd
    (∑ i, α i + ∑ i, β i) (hg.of_le (by omega)) (hh.of_le (by omega))
  have hsm2 := isPhaseSmooth_guoGammaRawWith hd hγ₀ hγ₁ hb hθ_meas hθ_bd
    (∑ i, α i + ∑ i, β i) (hh.of_le (by omega)) (hg.of_le (by omega))
  rw [heq, phasePartialDeriv_const_mul (1 / 2 : ℝ) α β _,
    phasePartialDeriv_add α β hsm1 hsm2]
  dsimp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  rw [hL_eq hd hγ₀ hγ₁ hb hθ_meas hθ_bd hg hh x v,
    hL_eq hd hγ₀ hγ₁ hb hθ_meas hθ_bd hh hg x v,
    guoGammaWith_def, guoGammaWith_def]
  ring

end GammaWithPhaseShift

/-! ### Section 3: Weighted $L^2_\nu$ and Unweighted $L^2_v$ Velocity Bilinear Estimates -/

section VelocityBilinearEst

lemma rpow_add_le_rpow_add {γ a b : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ γ ≤ a ^ γ + b ^ γ := by
  by_cases hγz : γ = 0
  · subst hγz; simp
  have hγ_pos : 0 < γ := lt_of_le_of_ne hγ₀ (Ne.symm hγz)
  by_cases hab : a + b = 0
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    subst ha0; subst hb0
    rw [add_zero, Real.zero_rpow hγ_pos.ne']
    linarith
  have hab_pos : 0 < a + b := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm hab)
  have hpiece : ∀ x : ℝ, 0 ≤ x → x ≤ a + b → x / (a + b) ≤ x ^ γ / (a + b) ^ γ :=
    fun x hx hle ↦ by
    by_cases hxz : x = 0
    · subst hxz; simp [Real.zero_rpow hγ_pos.ne']
    have hx_pos : 0 < x := lt_of_le_of_ne hx (Ne.symm hxz)
    have hdiv_le : x / (a + b) ≤ 1 := (div_le_one hab_pos).mpr hle
    have hdiv_pos : 0 < x / (a + b) := div_pos hx_pos hab_pos
    calc x / (a + b) = (x / (a + b)) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (x / (a + b)) ^ γ := Real.rpow_le_rpow_of_exponent_ge hdiv_pos hdiv_le hγ₁
      _ = x ^ γ / (a + b) ^ γ := Real.div_rpow hx hab_pos.le γ
  have h1 := hpiece a ha (by linarith)
  have h2 := hpiece b hb (by linarith)
  have hsum : 1 ≤ (a ^ γ + b ^ γ) / (a + b) ^ γ := by
    calc (1 : ℝ) = a / (a + b) + b / (a + b) := by field_simp [hab_pos.ne']
      _ ≤ a ^ γ / (a + b) ^ γ + b ^ γ / (a + b) ^ γ := add_le_add h1 h2
      _ = (a ^ γ + b ^ γ) / (a + b) ^ γ := by ring
  exact (one_le_div (Real.rpow_pos_of_pos hab_pos γ)).mp hsum

lemma norm_sub_rpow_le {d : ℕ} {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (u w : EuclideanSpace ℝ (Fin d)) :
    ‖u - w‖ ^ γ ≤ ‖u‖ ^ γ + ‖w‖ ^ γ := by
  have htri : ‖u - w‖ ≤ ‖u‖ + ‖w‖ := norm_sub_le u w
  have hr := Real.rpow_le_rpow (norm_nonneg _) htri hγ₀
  exact hr.trans (rpow_add_le_rpow_add hγ₀ hγ₁ (norm_nonneg u) (norm_nonneg w))

lemma guoNuMem.integral_one_add_norm_rpow_mul_sq_le {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) :
    ∃ ν₀ : ℝ, 0 < ν₀ ∧
      ∀ {A : EuclideanSpace ℝ (Fin d) → ℝ}, guoNuMem d γ b A →
      Integrable (fun v ↦ (1 + ‖v‖) ^ γ * (A v) ^ 2) volume ∧
      (∫ v, (1 + ‖v‖) ^ γ * (A v) ^ 2) ≤ ν₀⁻¹ * guoNuNormSq d γ b A ∧
      Integrable (fun v ↦ ‖v‖ ^ γ * (A v) ^ 2) volume ∧
      (∫ v, ‖v‖ ^ γ * (A v) ^ 2) ≤ ν₀⁻¹ * guoNuNormSq d γ b A ∧
      Integrable (fun v ↦ (A v) ^ 2) volume ∧
      (∫ v, (A v) ^ 2) ≤ ν₀⁻¹ * guoNuNormSq d γ b A := by
  obtain ⟨ν₀, _, hν₀, _, hbd⟩ := exists_guoCollisionFreq_bounds hd hγ₀ hγ₁ hb
  refine ⟨ν₀, hν₀, fun {A} hA ↦ ?_⟩
  have hpt1 : ∀ v, (1 + ‖v‖) ^ γ * (A v) ^ 2 ≤
      ν₀⁻¹ * (guoCollisionFreq d γ b v * (A v) ^ 2) := fun v ↦ by
    have h1 := (hbd v).1
    calc (1 + ‖v‖) ^ γ * (A v) ^ 2
        = ν₀⁻¹ * (ν₀ * (1 + ‖v‖) ^ γ * (A v) ^ 2) := by
          field_simp [hν₀.ne']
      _ ≤ ν₀⁻¹ * (guoCollisionFreq d γ b v * (A v) ^ 2) := by
          gcongr
  have hint1 : Integrable (fun v ↦ (1 + ‖v‖) ^ γ * (A v) ^ 2) volume := by
    refine (hA.2.const_mul ν₀⁻¹).mono' ?_ (.of_forall fun v ↦ ?_)
    · exact ((continuous_const.add continuous_norm).measurable.pow_const
        γ).aestronglyMeasurable.mul (hA.1.pow 2)
    · rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) γ) (sq_nonneg _))]
      exact hpt1 v
  have hint1_le : (∫ v, (1 + ‖v‖) ^ γ * (A v) ^ 2) ≤
      ν₀⁻¹ * guoNuNormSq d γ b A := by
    rw [guoNuNormSq_def, ← integral_const_mul]
    exact integral_mono hint1 (hA.2.const_mul ν₀⁻¹) hpt1
  have hpt2 : ∀ v, ‖v‖ ^ γ * (A v) ^ 2 ≤ (1 + ‖v‖) ^ γ * (A v) ^ 2 := fun v ↦ by
    gcongr; linarith [norm_nonneg v]
  have hint2 : Integrable (fun v ↦ ‖v‖ ^ γ * (A v) ^ 2) volume := by
    refine hint1.mono' ?_ (.of_forall fun v ↦ ?_)
    · exact ((continuous_norm.measurable.pow_const γ).aestronglyMeasurable).mul (hA.1.pow 2)
    · rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg v) γ) (sq_nonneg _))]
      exact hpt2 v
  have hint2_le : (∫ v, ‖v‖ ^ γ * (A v) ^ 2) ≤ ν₀⁻¹ * guoNuNormSq d γ b A :=
    (integral_mono hint2 hint1 hpt2).trans hint1_le
  have hint3 := hA.mem_l2 hd hγ₀ hγ₁ hb
  have hpt3 : ∀ v, (A v) ^ 2 ≤ (1 + ‖v‖) ^ γ * (A v) ^ 2 := fun v ↦ by
    have h1 : (1 : ℝ) ≤ (1 + ‖v‖) ^ γ :=
      Real.one_le_rpow (by linarith [norm_nonneg v]) hγ₀
    simpa only [one_mul] using mul_le_mul_of_nonneg_right h1 (sq_nonneg (A v))
  have hint3_le : (∫ v, (A v) ^ 2) ≤ ν₀⁻¹ * guoNuNormSq d γ b A :=
    (integral_mono hint3 hint1 hpt3).trans hint1_le
  exact ⟨hint1, hint1_le, hint2, hint2_le, hint3, hint3_le⟩

lemma integral_triple_symCutoff_mul {d : ℕ} (hd : 2 ≤ d)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {g₁ g₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg₁_m : Measurable g₁) (hg₂_m : Measurable g₂)
    (hg₁_nn : ∀ v, 0 ≤ g₁ v) (hg₂_nn : ∀ v, 0 ≤ g₂ v)
    (hg₁ : Integrable g₁ volume) (hg₂ : Integrable g₂ volume) :
    Integrable
      (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
          EuclideanSpace ℝ (Fin d) ↦
        symCutoffProfile b (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖) *
          g₁ q.1.1 * g₂ q.1.2)
      ((volume.prod volume).prod (sphereSurfaceMeasure d)) ∧
    (∫ q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d),
      symCutoffProfile b (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖) *
        g₁ q.1.1 * g₂ q.1.2
      ∂((volume.prod volume).prod (sphereSurfaceMeasure d))) =
      gradCutoffConst d b * (∫ v, g₁ v) * (∫ vStar, g₂ vStar) := by
  let F : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦
    symCutoffProfile b (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖) *
      g₁ q.1.1 * g₂ q.1.2
  have hF_meas : Measurable F := by
    have hm1 : Measurable (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d) ↦
        symCutoffProfile b (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖)) :=
      (measurable_symCutoffProfile b).comp (continuous_inner.measurable.comp
        ((continuous_fst.comp continuous_fst |>.sub
          (continuous_snd.comp continuous_fst)).measurable.prodMk measurable_snd) |>.div
        (continuous_norm.comp (continuous_fst.comp continuous_fst |>.sub
          (continuous_snd.comp continuous_fst))).measurable)
    exact (hm1.mul (hg₁_m.comp (measurable_fst.comp measurable_fst))).mul
      (hg₂_m.comp (measurable_snd.comp measurable_fst))
  have hF_nn : ∀ q, 0 ≤ F q := fun q ↦
    mul_nonneg (mul_nonneg (symCutoffProfile_nonneg b _) (hg₁_nn _)) (hg₂_nn _)
  have hF_assoc : AEStronglyMeasurable
      (fun r : EuclideanSpace ℝ (Fin d) ×
          (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        F ((r.1, r.2.1), r.2.2))
      (volume.prod (volume.prod (sphereSurfaceMeasure d))) :=
    (hF_meas.comp ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
      (measurable_snd.comp measurable_snd))).aestronglyMeasurable
  have h_inner_p : ∀ v : EuclideanSpace ℝ (Fin d),
      Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        symCutoffProfile b (inner ℝ (v - p.1) p.2 / ‖v - p.1‖) * g₂ p.1)
        (volume.prod (sphereSurfaceMeasure d)) ∧
      (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        symCutoffProfile b (inner ℝ (v - p.1) p.2 / ‖v - p.1‖) * g₂ p.1
        ∂(volume.prod (sphereSurfaceMeasure d))) =
        gradCutoffConst d b * ∫ vStar, g₂ vStar := fun v ↦ by
    let P : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦
      symCutoffProfile b (inner ℝ (v - p.1) p.2 / ‖v - p.1‖) * g₂ p.1
    have hP_meas : AEStronglyMeasurable P (volume.prod (sphereSurfaceMeasure d)) := by
      have hm1 : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          symCutoffProfile b (inner ℝ (v - p.1) p.2 / ‖v - p.1‖)) :=
        (measurable_symCutoffProfile b).comp (continuous_inner.measurable.comp
          ((continuous_const.sub continuous_fst).measurable.prodMk measurable_snd) |>.div
          (continuous_norm.comp (continuous_const.sub continuous_fst)).measurable)
      exact (hm1.mul (hg₂_m.comp measurable_fst)).aestronglyMeasurable
    have h_ae : ∀ᵐ vStar ∂volume,
        Integrable (fun uω ↦ P (vStar, uω)) (sphereSurfaceMeasure d) ∧
        (∫ uω, ‖P (vStar, uω)‖ ∂sphereSurfaceMeasure d) =
          gradCutoffConst d b * g₂ vStar ∧
        (∫ uω, P (vStar, uω) ∂sphereSurfaceMeasure d) = gradCutoffConst d b * g₂ vStar := by
      filter_upwards [ae_ne_volume hd v] with vStar hv
      have hne : v - vStar ≠ 0 := sub_ne_zero.mpr (Ne.symm hv)
      obtain ⟨hs_int, hs_eq⟩ :=
        boltzmannAngularIntegral_gradCutoffKernel_sym hd hb (γ := 0) hne
      have hfun : (fun uω ↦ P (vStar, uω)) =
          fun uω ↦ gradCutoffKernel (0 : ℝ) (symCutoffProfile b)
            (v - vStar) uω * g₂ vStar := by
        ext uω; simp [P, gradCutoffKernel_apply]
      have hint_uω : Integrable (fun uω ↦ P (vStar, uω)) (sphereSurfaceMeasure d) := by
        rw [hfun]; exact hs_int.mul_const (g₂ vStar)
      have heq_uω : (∫ uω, P (vStar, uω) ∂sphereSurfaceMeasure d) =
          gradCutoffConst d b * g₂ vStar := by
        rw [hfun, integral_mul_const]
        have hbol : (∫ uω, gradCutoffKernel (0 : ℝ) (symCutoffProfile b) (v - vStar) uω
            ∂sphereSurfaceMeasure d) =
            boltzmannAngularIntegral (gradCutoffKernel (0 : ℝ) (symCutoffProfile b))
              (v - vStar) := rfl
        rw [hbol, hs_eq, Real.rpow_zero, one_mul, mul_comm]
      have hnorm_uω : (∫ uω, ‖P (vStar, uω)‖ ∂sphereSurfaceMeasure d) =
          gradCutoffConst d b * g₂ vStar := by
        rw [← heq_uω]
        refine integral_congr_ae (.of_forall fun uω ↦ Real.norm_of_nonneg ?_)
        exact mul_nonneg (symCutoffProfile_nonneg b _) (hg₂_nn vStar)
      exact ⟨hint_uω, hnorm_uω, heq_uω⟩
    have h_outer : Integrable
        (fun vStar ↦ ∫ uω, ‖P (vStar, uω)‖ ∂sphereSurfaceMeasure d) volume :=
      (hg₂.const_mul (gradCutoffConst d b)).congr (h_ae.mono fun _ h ↦ h.2.1.symm)
    have hP_int : Integrable P (volume.prod (sphereSurfaceMeasure d)) :=
      (integrable_prod_iff hP_meas).mpr ⟨h_ae.mono fun _ h ↦ h.1, h_outer⟩
    refine ⟨hP_int, ?_⟩
    rw [integral_prod _ hP_int, integral_congr_ae (h_ae.mono fun _ h ↦ h.2.2),
      integral_const_mul]
  have h_v : ∀ v : EuclideanSpace ℝ (Fin d),
      Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        F ((v, p.1), p.2)) (volume.prod (sphereSurfaceMeasure d)) ∧
      (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        F ((v, p.1), p.2) ∂(volume.prod (sphereSurfaceMeasure d))) =
        g₁ v * (gradCutoffConst d b * ∫ vStar, g₂ vStar) := fun v ↦ by
    obtain ⟨hP_int, hP_eq⟩ := h_inner_p v
    have hF_eq : (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        F ((v, p.1), p.2)) =
        fun p ↦ g₁ v *
          (symCutoffProfile b (inner ℝ (v - p.1) p.2 / ‖v - p.1‖) * g₂ p.1) := by
      ext p; dsimp only [F]; ring
    rw [hF_eq]
    exact ⟨hP_int.const_mul _, by rw [integral_const_mul, hP_eq]⟩
  have h_outer_v : Integrable (fun v ↦
      ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        ‖F ((v, p.1), p.2)‖ ∂(volume.prod (sphereSurfaceMeasure d))) volume := by
    have heq : (fun v ↦ ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          ‖F ((v, p.1), p.2)‖ ∂(volume.prod (sphereSurfaceMeasure d))) =
        fun v ↦ g₁ v * (gradCutoffConst d b * ∫ vStar, g₂ vStar) := by
      ext v
      have hn : (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          ‖F ((v, p.1), p.2)‖) = fun p ↦ F ((v, p.1), p.2) :=
        funext fun p ↦ Real.norm_of_nonneg (hF_nn _)
      rw [hn, (h_v v).2]
    rw [heq]
    exact hg₁.mul_const _
  have hF_assoc_int : Integrable
      (fun r : EuclideanSpace ℝ (Fin d) ×
          (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        F ((r.1, r.2.1), r.2.2))
      (volume.prod (volume.prod (sphereSurfaceMeasure d))) :=
    (integrable_prod_iff hF_assoc).mpr ⟨.of_forall fun v ↦ (h_v v).1, h_outer_v⟩
  have hF_int : Integrable F ((volume.prod volume).prod (sphereSurfaceMeasure d)) :=
    ((measurePreserving_tripleAssoc d).symm.integrable_comp_emb
      MeasurableEquiv.prodAssoc.symm.measurableEmbedding (g := F)).mp hF_assoc_int
  refine ⟨hF_int, ?_⟩
  have hassoc := (measurePreserving_tripleAssoc d).symm.integral_comp
    MeasurableEquiv.prodAssoc.symm.measurableEmbedding F
  rw [← hassoc]
  change (∫ r : EuclideanSpace ℝ (Fin d) ×
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)),
      F ((r.1, r.2.1), r.2.2) ∂(volume.prod (volume.prod (sphereSurfaceMeasure d)))) = _
  rw [integral_prod _ hF_assoc_int]
  simp_rw [(h_v _).2]
  rw [integral_mul_const]
  ring

lemma integral_triple_symCutoff_elastic_mul {d : ℕ} (hd : 2 ≤ d)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {g₁ g₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg₁_m : Measurable g₁) (hg₂_m : Measurable g₂)
    (hg₁_nn : ∀ v, 0 ≤ g₁ v) (hg₂_nn : ∀ v, 0 ≤ g₂ v)
    (hg₁ : Integrable g₁ volume) (hg₂ : Integrable g₂ volume) :
    Integrable
      (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
          EuclideanSpace ℝ (Fin d) ↦
        symCutoffProfile b (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖) *
          g₁ (elasticPostVel q.1.1 q.1.2 q.2) * g₂ (elasticPostVelStar q.1.1 q.1.2 q.2))
      ((volume.prod volume).prod (sphereSurfaceMeasure d)) ∧
    (∫ q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d),
      symCutoffProfile b (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖) *
        g₁ (elasticPostVel q.1.1 q.1.2 q.2) * g₂ (elasticPostVelStar q.1.1 q.1.2 q.2)
      ∂((volume.prod volume).prod (sphereSurfaceMeasure d))) =
      gradCutoffConst d b * (∫ v, g₁ v) * (∫ vStar, g₂ vStar) := by
  let F_base : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦
    symCutoffProfile b (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖) *
      g₁ q.1.1 * g₂ q.1.2
  let F_post : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦
    symCutoffProfile b (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖) *
      g₁ (elasticPostVel q.1.1 q.1.2 q.2) * g₂ (elasticPostVelStar q.1.1 q.1.2 q.2)
  obtain ⟨hFb_int, hFb_eq⟩ :=
    integral_triple_symCutoff_mul hd hb hg₁_m hg₂_m hg₁_nn hg₂_nn hg₁ hg₂
  have hae_w : ∀ᵐ q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin d) ∂((volume.prod volume).prod (sphereSurfaceMeasure d)),
      ‖q.2‖ = 1 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_norm_eq_one_sphereSurfaceMeasure (d := d))
  have hae_eq : F_post =ᵐ[(volume.prod volume).prod (sphereSurfaceMeasure d)]
      fun q ↦ F_base (elasticTripleMap d q) := by
    filter_upwards [hae_w] with q hq
    simp only [F_post, F_base, elasticTripleMap_def, norm_elasticPostVel_sub_eq _ _ hq,
      inner_elasticPostVel_sub_eq_neg _ _ hq, neg_div, symCutoffProfile_neg]
  have hT := measurePreserving_elasticTripleMap d
  have hFp_int : Integrable F_post ((volume.prod volume).prod (sphereSurfaceMeasure d)) :=
    (hT.integrable_comp_of_integrable hFb_int).congr hae_eq.symm
  refine ⟨hFp_int, ?_⟩
  have hmp := hT.map_eq
  have hint_comp : (∫ q, F_base (elasticTripleMap d q)
      ∂((volume.prod volume).prod (sphereSurfaceMeasure d))) =
      ∫ q, F_base q ∂((volume.prod volume).prod (sphereSurfaceMeasure d)) := by
    calc (∫ q, F_base (elasticTripleMap d q)
          ∂((volume.prod volume).prod (sphereSurfaceMeasure d)))
        = ∫ y, F_base y ∂Measure.map (elasticTripleMap d)
            ((volume.prod volume).prod (sphereSurfaceMeasure d)) :=
          (integral_map hT.measurable.aemeasurable
            (by rw [hmp]; exact hFb_int.aestronglyMeasurable)).symm
      _ = ∫ q, F_base q ∂((volume.prod volume).prod (sphereSurfaceMeasure d)) := by rw [hmp]
  rw [integral_congr_ae hae_eq, hint_comp, hFb_eq]

end VelocityBilinearEst

end MeasureTheory
