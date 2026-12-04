module

public import PaperLib.Analysis.NonlinearParabolicRegularity.NeumannDuality
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval

/-!
# Parabolic Homogeneous Neumann Maximal `L^p` Regularity

Completes the pure-proof under standard Lean axioms of the Ladyženskaja–Solonnikov–Ural'ceva
parabolic homogeneous
Neumann maximal `L^p` regularity theorem (`lsu_parabolicNeumann_lp_regularity_proof`) by combining
the exact strong `L^p` parabolic solver (`exists_strongNeumannLpSolution_of_data`) with a duality
identification theorem against the backward strong `L^q` solver
(`exists_backward_strongNeumannLpSolution`).
-/

public section
noncomputable section

open MeasureTheory Set Filter Topology TopologicalSpace PaperLib.PDE
open scoped ENNReal ContDiff InnerProductSpace

namespace TauCeti.PDE

private abbrev Euc (N : ℕ) := EuclideanSpace ℝ (Fin N)

section WeakToStrongDuality

private lemma w1p_value_sub {N : ℕ} {Ω : Opens (Euc N)} {r : ℝ≥0∞} [Fact (1 ≤ r)]
    (a b : TauCeti.W1p volume Ω r) :
    TauCeti.W1p.value (a - b) = TauCeti.W1p.value a - TauCeti.W1p.value b := by
  rw [← TauCeti.W1p.valueL_apply, map_sub, TauCeti.W1p.valueL_apply, TauCeti.W1p.valueL_apply]

private lemma w1p_gradient_sub {N : ℕ} {Ω : Opens (Euc N)} {r : ℝ≥0∞} [Fact (1 ≤ r)]
    (a b : TauCeti.W1p volume Ω r) :
    TauCeti.W1p.gradient (a - b) = TauCeti.W1p.gradient a - TauCeti.W1p.gradient b := by
  rw [← TauCeti.W1p.gradientL_apply, map_sub, TauCeti.W1p.gradientL_apply,
    TauCeti.W1p.gradientL_apply]

private lemma ae_sub_compLpL_lp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {r : ℝ≥0∞} [Fact (1 ≤ r)]
    {E₁ E₂ F : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L₁ : E₁ →L[ℝ] F) (L₂ : E₂ →L[ℝ] F) (u₁ : Lp E₁ r μ) (u₂ : Lp E₂ r μ) :
    ∀ᵐ t ∂μ, (L₁.compLpL r μ u₁ - L₂.compLpL r μ u₂) t = L₁ (u₁ t) - L₂ (u₂ t) := by
  filter_upwards [Lp.coeFn_sub (L₁.compLpL r μ u₁) (L₂.compLpL r μ u₂),
    L₁.coeFn_compLpL u₁, L₂.coeFn_compLpL u₂] with t hsub h1 h2
  rw [hsub, Pi.sub_apply, h1, h2]

private lemma ae_sub_compLpL_ofExponentLE {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {r s₁ s₂ : ℝ≥0∞} [Fact (1 ≤ r)] [Fact (1 ≤ s₁)] [Fact (1 ≤ s₂)]
    (hr₁ : r ≤ s₁) (hr₂ : r ≤ s₂)
    {E₁ E₂ F : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L₁ : E₁ →L[ℝ] F) (L₂ : E₂ →L[ℝ] F) (u₁ : Lp E₁ s₁ μ) (u₂ : Lp E₂ s₂ μ) :
    ∀ᵐ t ∂μ,
      (L₁.compLpL r μ (lpOfExponentLEL μ E₁ hr₁ u₁) -
        L₂.compLpL r μ (lpOfExponentLEL μ E₂ hr₂ u₂)) t =
      L₁ (u₁ t) - L₂ (u₂ t) := by
  filter_upwards [ae_sub_compLpL_lp L₁ L₂ (lpOfExponentLEL μ E₁ hr₁ u₁)
      (lpOfExponentLEL μ E₂ hr₂ u₂),
    coeFn_lpOfExponentLEL μ E₁ hr₁ u₁, coeFn_lpOfExponentLEL μ E₂ hr₂ u₂] with t hsub h1 h2
  rw [hsub, h1, h2]

private lemma sign_memLp_of_memLp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {r q : ℝ≥0∞} {d : α → ℝ} (hd_mem : MemLp d r μ) :
    MemLp (fun z => if 0 ≤ d z then (1 : ℝ) else -1) q μ := by
  let g_fun : α → ℝ := fun z => if 0 ≤ d z then (1 : ℝ) else -1
  let s_pos : Set α := hd_mem.aestronglyMeasurable.mk d ⁻¹' Set.Ici (0 : ℝ)
  have hs_pos : MeasurableSet s_pos :=
    measurableSet_Ici.preimage hd_mem.aestronglyMeasurable.measurable_mk
  have hg_meas : AEStronglyMeasurable g_fun μ :=
    ((((measurable_const (a := (1 : ℝ))).indicator hs_pos).const_mul (2 : ℝ)).sub
      (measurable_const (a := (1 : ℝ)))).aestronglyMeasurable.congr
      (hd_mem.aestronglyMeasurable.ae_eq_mk.symm.mono fun z hz => by
        dsimp only [g_fun]
        change 2 * s_pos.indicator (fun _ => (1 : ℝ)) z - 1 = if 0 ≤ d z then 1 else -1
        by_cases h0 : 0 ≤ d z
        · have hmem : z ∈ s_pos := by
            simp only [s_pos, Set.mem_preimage, Set.mem_Ici, hz]; exact h0
          simp only [Set.indicator_of_mem hmem, h0, ↓reduceIte]; ring
        · have hmem : z ∉ s_pos := by
            simp only [s_pos, Set.mem_preimage, Set.mem_Ici, hz]; exact h0
          simp only [Set.indicator_of_notMem hmem, h0, ↓reduceIte]; ring)
  exact MemLp.of_bound hg_meas 1 (.of_forall fun z => by split_ifs <;> norm_num)

private lemma ae_gradient_w1p_sub_ofExponentLE {N : ℕ} {Ω : Opens (Euc N)}
    [IsFiniteMeasure (volume.restrict Ω.1)]
    {p r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)] (hr2 : r ≤ 2) (hrp : r ≤ p)
    {w : TauCeti.W1p volume Ω r} {a : TauCeti.W1p volume Ω 2} {b : TauCeti.Wkp volume Ω p 2}
    (hw : w = TauCeti.W1p.ofExponentLE hr2 a -
      TauCeti.W1p.ofExponentLE hrp (TauCeti.Wkp.firstOrder 1 b)) :
    (TauCeti.W1p.gradient w : _ → Euc N) =ᵐ[volume.restrict Ω.1] fun x =>
      TauCeti.W1p.gradient a x - TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 b) x := by
  rw [hw, w1p_gradient_sub]
  filter_upwards [Lp.coeFn_sub
      (TauCeti.W1p.gradient (TauCeti.W1p.ofExponentLE hr2 a))
      (TauCeti.W1p.gradient (TauCeti.W1p.ofExponentLE hrp (TauCeti.Wkp.firstOrder 1 b)))] with
    x hsub
  rw [hsub, Pi.sub_apply, TauCeti.W1p.coeFn_gradient_ofExponentLE,
    TauCeti.W1p.coeFn_gradient_ofExponentLE]

private lemma ae_value_w1p_sub_ofExponentLE {N : ℕ} {Ω : Opens (Euc N)}
    [IsFiniteMeasure (volume.restrict Ω.1)]
    {p r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)] (hr2 : r ≤ 2) (hrp : r ≤ p)
    {w : TauCeti.W1p volume Ω r} {a : TauCeti.W1p volume Ω 2} {b : TauCeti.Wkp volume Ω p 2}
    (hw : w = TauCeti.W1p.ofExponentLE hr2 a -
      TauCeti.W1p.ofExponentLE hrp (TauCeti.Wkp.firstOrder 1 b)) :
    (TauCeti.W1p.value w : _ → ℝ) =ᵐ[volume.restrict Ω.1] fun x =>
      (TauCeti.W1p.value a : _ → ℝ) x - (TauCeti.Wkp.value 2 b : _ → ℝ) x := by
  rw [hw, w1p_value_sub]
  have hv_fo : (TauCeti.W1p.value (TauCeti.Wkp.firstOrder 1 b) : _ → ℝ) =
      (TauCeti.Wkp.value 2 b : _ → ℝ) :=
    congrArg (fun v : Lp ℝ p (volume.restrict Ω.1) => (v : _ → ℝ))
      (TauCeti.Wkp.value_firstOrder 1 b)
  filter_upwards [Lp.coeFn_sub
      (TauCeti.W1p.value (TauCeti.W1p.ofExponentLE hr2 a))
      (TauCeti.W1p.value (TauCeti.W1p.ofExponentLE hrp (TauCeti.Wkp.firstOrder 1 b)))] with
    x hsub
  rw [hsub, Pi.sub_apply, TauCeti.W1p.coeFn_value_ofExponentLE,
    TauCeti.W1p.coeFn_value_ofExponentLE, hv_fo]

private lemma integral_grad_inner_w1p_sub {N : ℕ} {Ω : Opens (Euc N)}
    (hΩ : IsSmoothBoundedDomain Ω.1) [IsFiniteMeasure (volume.restrict Ω.1)]
    {p r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)] (hr2 : r ≤ 2) (hrp : r ≤ p)
    {w : TauCeti.W1p volume Ω r} {a : TauCeti.W1p volume Ω 2} {b : TauCeti.Wkp volume Ω p 2}
    {g : Lp (Euc N) r (volume.restrict Ω.1)}
    (hg : g = TauCeti.W1p.gradient w)
    (hw : w = TauCeti.W1p.ofExponentLE hr2 a -
      TauCeti.W1p.ofExponentLE hrp (TauCeti.Wkp.firstOrder 1 b))
    {ψ : Euc N → ℝ} (hψ : ContDiff ℝ 1 ψ) :
    ∫ x in Ω.1, ⟪(g : _ → Euc N) x, gradient ψ x⟫_ℝ =
      (∫ x in Ω.1, ⟪TauCeti.W1p.gradient a x, gradient ψ x⟫_ℝ) -
        (∫ x in Ω.1, ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 b) x, gradient ψ x⟫_ℝ) := by
  let μΩ := volume.restrict Ω.1
  have hgrad_pt : (g : _ → Euc N) =ᵐ[μΩ] fun x =>
      TauCeti.W1p.gradient a x - TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 b) x := by
    rw [hg]; exact ae_gradient_w1p_sub_ofExponentLE hr2 hrp hw
  have hint_a : Integrable (fun x => ⟪TauCeti.W1p.gradient a x, gradient ψ x⟫_ℝ) μΩ :=
    integrable_grad_inner_lp hΩ.isBounded hψ (TauCeti.W1p.gradient a)
  have hint_b : Integrable (fun x =>
      ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 b) x, gradient ψ x⟫_ℝ) μΩ :=
    integrable_grad_inner_lp hΩ.isBounded hψ (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 b))
  rw [← integral_sub hint_a hint_b]
  exact integral_congr_ae (hgrad_pt.mono fun x hx => by
    dsimp only at hx ⊢; rw [hx, inner_sub_left])

private lemma weak_diff_grad_sub {N : ℕ}
    {Ω : Opens (Euc N)} (hΩ : IsSmoothBoundedDomain Ω.1)
    [IsFiniteMeasure (volume.restrict Ω.1)]
    {T : ℝ} {p r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)]
    (hr2 : r ≤ 2) (hrp : r ≤ p)
    (uH1 : Lp (TauCeti.W1p volume Ω 2) 2 (volume.restrict (Ioo (0 : ℝ) T)))
    (U_sp : Lp (TauCeti.Wkp volume Ω p 2) p (volume.restrict (Ioo (0 : ℝ) T)))
    (W_diff : Lp (TauCeti.W1p volume Ω r) r (volume.restrict (Ioo (0 : ℝ) T)))
    (g_diff : Lp (Lp (Euc N) r (volume.restrict Ω.1)) r (volume.restrict (Ioo (0 : ℝ) T)))
    (hW_diff_ae : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      W_diff t =
        TauCeti.W1p.ofExponentLE hr2 (uH1 t) -
        TauCeti.W1p.ofExponentLE hrp (TauCeti.Wkp.firstOrder 1 (U_sp t)))
    (hg_diff_ae : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      g_diff t = TauCeti.W1p.gradient (W_diff t))
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    (ψ : Euc N → ℝ) (hψ : ContDiff ℝ 1 ψ) :
    ∫ t in Ioo 0 T, φ t * (∫ x in Ω.1, ⟪(g_diff t : _ → Euc N) x, gradient ψ x⟫_ℝ) =
    (∫ t in Ioo 0 T, φ t * ∫ x in Ω.1, ⟪TauCeti.W1p.gradient (uH1 t) x, gradient ψ x⟫_ℝ) -
      (∫ t in Ioo 0 T, φ t * ∫ x in Ω.1,
        ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 (U_sp t)) x, gradient ψ x⟫_ℝ) := by
  refine (lsu_exists_w1pGradPair₁ hΩ.isBounded 2 hψ).elim fun G2 hG2 => ?_
  refine (exists_wkp2GradPairingCLM hΩ.isBounded p hψ).elim fun Gp hGp => ?_
  have hi1 : IntegrableOn (fun t => φ t * G2 (uH1 t)) (Ioo 0 T) volume :=
    integrableOn_mul_cont_Ioo G2 uH1 hφ.continuous
  have hi2 : IntegrableOn (fun t => φ t * Gp (U_sp t)) (Ioo 0 T) volume :=
    integrableOn_mul_cont_Ioo Gp U_sp hφ.continuous
  have hG2_eq : ∫ t in Ioo 0 T, φ t *
        ∫ x in Ω.1, ⟪TauCeti.W1p.gradient (uH1 t) x, gradient ψ x⟫_ℝ =
      ∫ t in Ioo 0 T, φ t * G2 (uH1 t) :=
    integral_congr_ae (.of_forall fun t => congrArg (φ t * ·) (hG2 (uH1 t)).symm)
  have hGp_eq : ∫ t in Ioo 0 T, φ t *
        ∫ x in Ω.1, ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 (U_sp t)) x,
          gradient ψ x⟫_ℝ =
      ∫ t in Ioo 0 T, φ t * Gp (U_sp t) :=
    integral_congr_ae (.of_forall fun t => congrArg (φ t * ·) (hGp (U_sp t)).symm)
  rw [hG2_eq, hGp_eq, ← integral_sub hi1 hi2]
  refine integral_congr_ae ?_
  filter_upwards [hg_diff_ae, hW_diff_ae] with t hgt hWt
  change φ t * ∫ x in Ω.1, ⟪(g_diff t : _ → Euc N) x, gradient ψ x⟫_ℝ =
    φ t * G2 (uH1 t) - φ t * Gp (U_sp t)
  rw [hG2 (uH1 t), hGp (U_sp t), ← mul_sub]
  exact congrArg (φ t * ·) (integral_grad_inner_w1p_sub hΩ hr2 hrp hgt hWt hψ)

private lemma weak_diff_test_of_same_data {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    [IsFiniteMeasure (volume.restrict Ω.1)]
    {T κ : ℝ} {p r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)]
    (hr2 : r ≤ 2) (hrp : r ≤ p)
    {u₀ : TauCeti.Wkp volume Ω p 2}
    {f : Lp ℝ p (parabolicCylinderMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) T)}
    {u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    {uH1 : Lp (TauCeti.W1p volume Ω 2) 2 (volume.restrict (Ioo (0 : ℝ) T))}
    {U_sp : Lp (TauCeti.Wkp volume Ω p 2) p (volume.restrict (Ioo (0 : ℝ) T))}
    {U_tm : BochnerW1p T p
      (Lp ℝ p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))}
    {u_cyl v_dt : Lp ℝ p
      (parabolicCylinderMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) T)}
    (hweak : IsWeakNeumannHeatSolution Ω T κ (TauCeti.Wkp.value 2 u₀) f u uH1)
    (hstrong : IsStrongNeumannLpSolution Ω T κ p u₀ f ⟨U_sp, U_tm, u_cyl, v_dt⟩)
    (hd_mem : MemLp (fun z => u z - (u_cyl : _ → ℝ) z) r (parabolicCylinderMeasure Ω.1 T))
    (d_cur : Lp (Lp ℝ r (volume.restrict Ω.1)) r (volume.restrict (Ioo (0 : ℝ) T)))
    (W_diff : Lp (TauCeti.W1p volume Ω r) r (volume.restrict (Ioo (0 : ℝ) T)))
    (g_diff : Lp (Lp (Euc N) r (volume.restrict Ω.1)) r (volume.restrict (Ioo (0 : ℝ) T)))
    (hW_diff_ae : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      W_diff t =
        TauCeti.W1p.ofExponentLE hr2 (uH1 t) -
        TauCeti.W1p.ofExponentLE hrp (TauCeti.Wkp.firstOrder 1 (U_sp t)))
    (hd_cur_slice : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      (d_cur t : _ → ℝ) =ᵐ[volume.restrict Ω.1] fun x => u (x, t) - (u_cyl : _ → ℝ) (x, t))
    (hg_diff_ae : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      g_diff t = TauCeti.W1p.gradient (W_diff t))
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hφT : φ T = 0)
    (ψ : Euc N → ℝ) (hψ : ContDiff ℝ 1 ψ) :
    -κ * (∫ t in Ioo 0 T, deriv φ t * ∫ x in Ω.1, (d_cur t : _ → ℝ) x * ψ x) +
      (∫ t in Ioo 0 T, φ t * ∫ x in Ω.1, ⟪(g_diff t : _ → Euc N) x, gradient ψ x⟫_ℝ) = 0 := by
  have := isFiniteMeasure_parabolicCylinderMeasure hΩ.isBounded T
  let μQ := parabolicCylinderMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) T
  have hw := isWeakNeumannHeatSolution_pairing_of_isBounded hΩ.isBounded hweak hφ hφT hψ
  have hs := strongNeumannLpSolution_weak_identity hΩ.isBounded hstrong hφ hφT hψ
  have hval_sub :
      ∫ t in Ioo 0 T, deriv φ t * (∫ x in Ω.1, (d_cur t : _ → ℝ) x * ψ x) =
      (∫ z, u z * ψ z.1 * deriv φ z.2 ∂μQ) -
        (∫ z, (u_cyl : _ → ℝ) z * ψ z.1 * deriv φ z.2 ∂μQ) := by
    have h1 := integral_parabolicCylinderMeasure_mul hΩ.isBounded
      (hd_mem.integrable Fact.out) hψ.continuous (hφ.continuous_deriv le_rfl)
    have h2 : ∫ z, (u z - (u_cyl : _ → ℝ) z) * ψ z.1 * deriv φ z.2 ∂μQ =
        (∫ z, u z * ψ z.1 * deriv φ z.2 ∂μQ) -
          (∫ z, (u_cyl : _ → ℝ) z * ψ z.1 * deriv φ z.2 ∂μQ) := by
      have hi1 := lsu_int_parabCyl_test_mul₁ hΩ.isBounded
        (hweak.2.2.1.integrable one_le_two) hψ.continuous (hφ.continuous_deriv le_rfl)
      have hi2 := lsu_int_parabCyl_test_mul₁ hΩ.isBounded
        ((Lp.memLp u_cyl).integrable Fact.out) hψ.continuous (hφ.continuous_deriv le_rfl)
      rw [← integral_sub hi1 hi2]
      exact integral_congr_ae (.of_forall fun z => by ring)
    rw [← h2, h1]
    refine integral_congr_ae (hd_cur_slice.mono fun t ht => congrArg (deriv φ t * ·) ?_)
    exact integral_congr_ae (ht.mono fun x hx => by dsimp only at hx ⊢; rw [hx])
  have hgrad_sub := weak_diff_grad_sub hΩ hr2 hrp uH1 U_sp W_diff g_diff hW_diff_ae hg_diff_ae
    hφ ψ hψ
  have hlin (a b c d e f0 : ℝ) (h1 : -κ * a - c + d = f0) (h2 : -κ * b - c + e = f0) :
      -κ * (a - b) + (d - e) = 0 := by linarith
  rw [hval_sub, hgrad_sub]
  exact hlin _ _ _ _ _ _ hw hs

private lemma ibp_backward_kernel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {T κ : ℝ} (hT : 0 < T) {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (W_tm : BochnerW1p T q E) (w_cont : ℝ → E)
    (hw_cont : ContinuousOn w_cont (Icc 0 T)) (hw_T : w_cont T = 0)
    (hw_ae : ∀ᵐ s ∂volume.restrict (Ioo (0 : ℝ) T), bochnerW1pValue W_tm s = w_cont s)
    (L_lap : Lp E q (volume.restrict (Ioo (0 : ℝ) T)))
    (Lt : E →L[ℝ] ℝ) {ψt : ℝ → ℝ} (hψt_sm : ContDiff ℝ 1 ψt) (hψt_0 : ψt 0 = 0) :
    ∫ s in Ioo 0 T,
        (κ * (deriv ψt s * Lt (bochnerW1pValue W_tm s)) - ψt s * Lt (L_lap s)) =
      ∫ s in Ioo 0 T, ψt s * Lt ((-κ) • bochnerW1pDeriv W_tm s - L_lap s) := by
  have hibp := ((hasWeakLineDerivOn_bochnerW1p W_tm).clm_comp Lt).integral_deriv_smul_eq_sub
    (Lt.integrable_comp ((Lp.memLp (bochnerW1pDeriv W_tm)).integrable Fact.out))
    (Lt.continuous.comp_continuousOn hw_cont)
    (hw_ae.mono fun s hs => congrArg Lt hs) hT.le hψt_sm
  simp only [Function.comp_apply, smul_eq_mul, hψt_0, zero_mul, hw_T, map_zero, mul_zero,
    sub_self, zero_sub] at hibp
  rw [intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo] at hibp
  have hterm1 : ∫ s in Ioo 0 T, κ * (deriv ψt s * Lt (bochnerW1pValue W_tm s)) =
      ∫ s in Ioo 0 T, ψt s * Lt ((-κ) • bochnerW1pDeriv W_tm s) := by
    have hrew : ∫ s in Ioo 0 T, deriv ψt s * Lt (bochnerW1pValue W_tm s) =
        ∫ s in Ioo 0 T, deriv ψt s * Lt (w_cont s) :=
      integral_congr_ae (hw_ae.mono fun s hs => congrArg (deriv ψt s * Lt ·) hs)
    rw [integral_const_mul, hrew, hibp, mul_neg, ← integral_const_mul, ← integral_neg]
    exact integral_congr_ae (.of_forall fun s => by dsimp only; rw [map_smul, smul_eq_mul]; ring)
  have hi1 : IntegrableOn (fun s => κ * (deriv ψt s * Lt (bochnerW1pValue W_tm s)))
      (Ioo 0 T) volume :=
    ((integrableOn_mul_cont_Ioo Lt (bochnerW1pValue W_tm)
      (hψt_sm.continuous_deriv le_rfl)).const_mul κ)
  have hi2 : IntegrableOn (fun s => ψt s * Lt (L_lap s)) (Ioo 0 T) volume :=
    integrableOn_mul_cont_Ioo Lt L_lap hψt_sm.continuous
  have hi1' : IntegrableOn (fun s => ψt s * Lt ((-κ) • bochnerW1pDeriv W_tm s))
      (Ioo 0 T) volume :=
    ((integrableOn_mul_cont_Ioo Lt (bochnerW1pDeriv W_tm) hψt_sm.continuous).const_mul
      (-κ)).congr (.of_forall fun s => by dsimp only; rw [map_smul, smul_eq_mul]; ring)
  rw [integral_sub hi1 hi2, hterm1, ← integral_sub hi1' hi2]
  exact integral_congr_ae (.of_forall fun s => by dsimp only; rw [← mul_sub, ← map_sub])

private def mollKer (ε t s : ℝ) : ℝ := ε⁻¹ * shiftedMollifier ((s - t) / ε)

private def mollKerDeriv (ε t s : ℝ) : ℝ := deriv (fun σ => mollKer ε t σ) s

private lemma hasDerivAt_mollKer {ε : ℝ} (t s : ℝ) :
    HasDerivAt (fun σ => mollKer ε t σ)
      (ε⁻¹ * (deriv shiftedMollifier ((s - t) / ε) * ε⁻¹)) s := by
  have h1 : HasDerivAt (fun σ => (σ - t) / ε) ε⁻¹ s := by
    have h0 : HasDerivAt (fun σ : ℝ => (σ - t) / ε) ((1 - 0) / ε) s :=
      ((hasDerivAt_id s).sub (hasDerivAt_const s t)).div_const ε
    simpa only [sub_zero, one_div] using h0
  exact ((contDiff_shiftedMollifier.differentiable (by simp)
    ((s - t) / ε)).hasDerivAt.comp s h1).const_mul ε⁻¹

private lemma mollKer_props {ε : ℝ} (hε : 0 < ε) :
    Continuous (fun p : ℝ × ℝ => mollKer ε p.1 p.2) ∧
    Continuous (fun p : ℝ × ℝ => mollKerDeriv ε p.1 p.2) ∧
    (∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ t s, ‖mollKer ε t s‖ ≤ M₀) ∧
    (∃ M₁ : ℝ, 0 ≤ M₁ ∧ ∀ t s, ‖mollKerDeriv ε t s‖ ≤ M₁) := by
  refine shiftedMollifier_bounded.elim fun M₀ hM₀p => ?_
  refine deriv_shiftedMollifier_bounded.elim fun M₁ hM₁p => ?_
  have hK_cont : Continuous (fun p : ℝ × ℝ => mollKer ε p.1 p.2) :=
    continuous_const.mul (contDiff_shiftedMollifier.continuous.comp
      ((continuous_snd.sub continuous_fst).div_const ε))
  have hKs_cont : Continuous (fun p : ℝ × ℝ => mollKerDeriv ε p.1 p.2) := by
    have heq : (fun p : ℝ × ℝ => mollKerDeriv ε p.1 p.2) =
        fun p => ε⁻¹ * (deriv shiftedMollifier ((p.2 - p.1) / ε) * ε⁻¹) := by
      ext ⟨t, s⟩; exact (hasDerivAt_mollKer t s).deriv
    rw [heq]
    exact continuous_const.mul ((((contDiff_shiftedMollifier.of_le (by simp)).continuous_deriv
      le_rfl).comp ((continuous_snd.sub continuous_fst).div_const ε)).mul continuous_const)
  refine ⟨hK_cont, hKs_cont, ⟨ε⁻¹ * M₀, mul_nonneg (inv_nonneg.2 hε.le) hM₀p.1, fun t s => ?_⟩,
    ⟨ε⁻¹ * (ε⁻¹ * M₁), mul_nonneg (inv_nonneg.2 hε.le) (mul_nonneg (inv_nonneg.2 hε.le) hM₁p.1),
      fun t s => ?_⟩⟩
  · dsimp only [mollKer]
    rw [norm_mul, Real.norm_of_nonneg (inv_nonneg.2 hε.le)]
    exact mul_le_mul_of_nonneg_left (hM₀p.2 _) (inv_nonneg.2 hε.le)
  · dsimp only [mollKerDeriv]
    rw [(hasDerivAt_mollKer t s).deriv, norm_mul, norm_mul,
      Real.norm_of_nonneg (inv_nonneg.2 hε.le)]
    calc ε⁻¹ * (‖deriv shiftedMollifier ((s - t) / ε)‖ * ε⁻¹)
        = ε⁻¹ * (ε⁻¹ * ‖deriv shiftedMollifier ((s - t) / ε)‖) := by ring
      _ ≤ ε⁻¹ * (ε⁻¹ * M₁) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hM₁p.2 _) (inv_nonneg.2 hε.le))
            (inv_nonneg.2 hε.le)

private lemma integrable_kernel_pairing {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {T : ℝ} {r q : ℝ≥0∞} [Fact (1 ≤ r)] [Fact (1 ≤ q)]
    (B : E₁ →L[ℝ] E₂ →L[ℝ] ℝ)
    (u : Lp E₁ r (volume.restrict (Ioo (0 : ℝ) T)))
    (v : Lp E₂ q (volume.restrict (Ioo (0 : ℝ) T)))
    {K : ℝ × ℝ → ℝ} (hK_cont : Continuous K) {M : ℝ} (hM0 : 0 ≤ M) (hK_bd : ∀ p, ‖K p‖ ≤ M) :
    Integrable (fun p : ℝ × ℝ => K p * B (u p.1) (v p.2))
      ((volume.restrict (Ioo (0 : ℝ) T)).prod (volume.restrict (Ioo (0 : ℝ) T))) := by
  have := isFiniteMeasure_Ioo_zero T
  let νT := volume.restrict (Ioo (0 : ℝ) T)
  have hprod_n : Integrable (fun p : ℝ × ℝ => (M * ‖B‖) * (‖u p.1‖ * ‖v p.2‖)) (νT.prod νT) :=
    (((Lp.memLp u).integrable Fact.out).norm.mul_prod
      ((Lp.memLp v).integrable Fact.out).norm).const_mul (M * ‖B‖)
  have h1 : AEStronglyMeasurable (fun p : ℝ × ℝ => B (u p.1)) (νT.prod νT) :=
    (B.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u)).comp_fst
  have h2 : AEStronglyMeasurable (fun p : ℝ × ℝ => v p.2) (νT.prod νT) :=
    (Lp.aestronglyMeasurable v).comp_snd
  have h12 : AEStronglyMeasurable (fun p : ℝ × ℝ => B (u p.1) (v p.2)) (νT.prod νT) :=
    isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable (h1.prodMk h2)
  refine hprod_n.mono' (hK_cont.aestronglyMeasurable.mul h12) (.of_forall fun p => ?_)
  rw [norm_mul]
  have hB : ‖B (u p.1) (v p.2)‖ ≤ ‖B‖ * ‖u p.1‖ * ‖v p.2‖ :=
    ((B (u p.1)).le_opNorm (v p.2)).trans
      (mul_le_mul_of_nonneg_right (B.le_opNorm (u p.1)) (norm_nonneg _))
  calc ‖K p‖ * ‖B (u p.1) (v p.2)‖
      ≤ M * (‖B‖ * ‖u p.1‖ * ‖v p.2‖) :=
        mul_le_mul (hK_bd p) hB (norm_nonneg _) hM0
    _ = (M * ‖B‖) * (‖u p.1‖ * ‖v p.2‖) := by ring

private lemma pair_backward_slice {N : ℕ} (hN : 1 ≤ N)
    {Ω : Opens (Euc N)} (hΩ : IsSmoothBoundedDomain Ω.1)
    {T κ : ℝ} {r q : ℝ≥0∞} [Fact (1 ≤ r)] [Fact (1 ≤ q)]
    (hrt : r < ⊤) (hqt : q < ⊤) [ENNReal.HolderConjugate r q]
    (d_cur : Lp (Lp ℝ r (volume.restrict Ω.1)) r (volume.restrict (Ioo (0 : ℝ) T)))
    (W_diff : Lp (TauCeti.W1p volume Ω r) r (volume.restrict (Ioo (0 : ℝ) T)))
    (g_diff : Lp (Lp (Euc N) r (volume.restrict Ω.1)) r (volume.restrict (Ioo (0 : ℝ) T)))
    (W_sp : Lp (TauCeti.Wkp volume Ω q 2) q (volume.restrict (Ioo (0 : ℝ) T)))
    (W_tm : BochnerW1p T q (Lp ℝ q (volume.restrict Ω.1)))
    (hW_val : ∀ᵐ s ∂volume.restrict (Ioo (0 : ℝ) T),
      TauCeti.Wkp.value 2 (W_sp s) = bochnerW1pValue W_tm s)
    (hW_nc : ∀ᵐ s ∂volume.restrict (Ioo (0 : ℝ) T), IsNeumannCompatibleW2p Ω q (W_sp s))
    (hW_val_ae : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T), TauCeti.W1p.value (W_diff t) = d_cur t)
    (hg_diff_ae : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      g_diff t = TauCeti.W1p.gradient (W_diff t))
    (hdiff_test : ∀ (φ : ℝ → ℝ), ContDiff ℝ 1 φ → φ T = 0 →
      ∀ (ψ : Euc N → ℝ), ContDiff ℝ 1 ψ →
        -κ * (∫ t in Ioo 0 T, deriv φ t * ∫ x in Ω.1, (d_cur t : _ → ℝ) x * ψ x) +
          (∫ t in Ioo 0 T, φ t * ∫ x in Ω.1, ⟪(g_diff t : _ → Euc N) x, gradient ψ x⟫_ℝ) = 0) :
    ∀ᵐ s ∂volume.restrict (Ioo (0 : ℝ) T), ∀ (φ : ℝ → ℝ), ContDiff ℝ 1 φ → φ T = 0 →
      -κ * (∫ t in Ioo 0 T,
          deriv φ t *
            holderInnerBL (volume.restrict Ω.1) ℝ r q (d_cur t) (bochnerW1pValue W_tm s)) -
        (∫ t in Ioo 0 T,
          φ t *
            holderInnerBL (volume.restrict Ω.1) ℝ r q (d_cur t) (wkpWeakLaplacian (W_sp s))) =
        0 := by
  filter_upwards [hW_val, hW_nc] with s hval_s hnc_s φ hφ hφT
  have h1 := weak_diff_pair_w1q hN hΩ hqt d_cur g_diff hφ (hdiff_test φ hφ hφT)
    (TauCeti.Wkp.firstOrder 1 (W_sp s))
  have hval_eq : TauCeti.W1p.value (TauCeti.Wkp.firstOrder 1 (W_sp s)) =
      bochnerW1pValue W_tm s := (TauCeti.Wkp.value_firstOrder 1 (W_sp s)).trans hval_s
  rw [hval_eq] at h1
  have hgrad_eq : ∫ t in Ioo 0 T, φ t *
        holderInnerBL (volume.restrict Ω.1) (Euc N) r q (g_diff t)
          (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 (W_sp s))) =
      -∫ t in Ioo 0 T, φ t *
        holderInnerBL (volume.restrict Ω.1) ℝ r q (d_cur t) (wkpWeakLaplacian (W_sp s)) := by
    rw [← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [hg_diff_ae, hW_val_ae] with t hgt hWt
    rw [hgt, holderInnerBL_apply, isNeumannCompatibleW2p_pair_w1r hN hΩ hrt hnc_s (W_diff t),
      hWt, mul_neg]
    congr 2; rw [holderInnerBL_apply]
    exact integral_congr_ae (.of_forall fun x => by
      dsimp only; rw [RCLike.inner_apply, conj_trivial, mul_comm])
  rw [hgrad_eq] at h1; linarith

private lemma shiftedMollifier_zero_of_diff_test {N : ℕ} (hN : 1 ≤ N)
    {Ω : Opens (Euc N)} (hΩ : IsSmoothBoundedDomain Ω.1)
    {T κ : ℝ} (hT : 0 < T) {r q : ℝ≥0∞} [Fact (1 ≤ r)] [Fact (1 ≤ q)]
    (hrt : r < ⊤) (hqt : q < ⊤) [ENNReal.HolderConjugate r q]
    (d_cur : Lp (Lp ℝ r (volume.restrict Ω.1)) r (volume.restrict (Ioo (0 : ℝ) T)))
    (W_diff : Lp (TauCeti.W1p volume Ω r) r (volume.restrict (Ioo (0 : ℝ) T)))
    (g_diff : Lp (Lp (Euc N) r (volume.restrict Ω.1)) r (volume.restrict (Ioo (0 : ℝ) T)))
    (g_lp : Lp ℝ q (parabolicCylinderMeasure Ω.1 T))
    (W_sp : Lp (TauCeti.Wkp volume Ω q 2) q (volume.restrict (Ioo (0 : ℝ) T)))
    (W_tm : BochnerW1p T q (Lp ℝ q (volume.restrict Ω.1)))
    (w_cont : ℝ → Lp ℝ q (volume.restrict Ω.1))
    (hw_cont : ContinuousOn w_cont (Icc 0 T))
    (hw_T : w_cont T = 0)
    (hw_ae : ∀ᵐ s ∂volume.restrict (Ioo (0 : ℝ) T), bochnerW1pValue W_tm s = w_cont s)
    (hW_val : ∀ᵐ s ∂volume.restrict (Ioo (0 : ℝ) T),
      TauCeti.Wkp.value 2 (W_sp s) = bochnerW1pValue W_tm s)
    (hW_nc : ∀ᵐ s ∂volume.restrict (Ioo (0 : ℝ) T), IsNeumannCompatibleW2p Ω q (W_sp s))
    (hW_pde : ∀ᵐ s ∂volume.restrict (Ioo (0 : ℝ) T),
      (((-κ) • bochnerW1pDeriv W_tm s - wkpWeakLaplacian (W_sp s) :
        Lp ℝ q (volume.restrict Ω.1)) : _ → ℝ) =ᵐ[volume.restrict Ω.1]
        fun x => (g_lp : _ → ℝ) (x, s))
    (hW_val_ae : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T), TauCeti.W1p.value (W_diff t) = d_cur t)
    (hg_diff_ae : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      g_diff t = TauCeti.W1p.gradient (W_diff t))
    (hdiff_test : ∀ (φ : ℝ → ℝ), ContDiff ℝ 1 φ → φ T = 0 →
      ∀ (ψ : Euc N → ℝ), ContDiff ℝ 1 ψ →
        -κ * (∫ t in Ioo 0 T, deriv φ t * ∫ x in Ω.1, (d_cur t : _ → ℝ) x * ψ x) +
          (∫ t in Ioo 0 T, φ t * ∫ x in Ω.1, ⟪(g_diff t : _ → Euc N) x, gradient ψ x⟫_ℝ) = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∫ t in Ioo 0 T, ∫ s in Ioo 0 T,
      (ε⁻¹ * shiftedMollifier ((s - t) / ε)) *
        (∫ x in Ω.1, (d_cur t : _ → ℝ) x * (g_lp : _ → ℝ) (x, s)) = 0 := by
  have := isFiniteMeasure_Ioo_zero T
  let νT := volume.restrict (Ioo (0 : ℝ) T)
  let μΩ := volume.restrict Ω.1
  let Bv := holderInnerBL μΩ ℝ r q
  have hpair_s := pair_backward_slice hN hΩ hrt hqt d_cur W_diff g_diff W_sp W_tm
    hW_val hW_nc hW_val_ae hg_diff_ae hdiff_test
  obtain ⟨hK_cont, hKs_cont, ⟨M₀, hM₀0, hK_bd⟩, ⟨M₁, hM₁0, hKs_bd⟩⟩ := mollKer_props hε
  let L_lap : Lp (Lp ℝ q μΩ) q νT := (wkpWeakLaplacianL Ω q).compLpL q νT W_sp
  have hL_lap_ae : ∀ᵐ s ∂νT, L_lap s = wkpWeakLaplacian (W_sp s) := by
    filter_upwards [(wkpWeakLaplacianL Ω q).coeFn_compLpL W_sp] with s hs
    rw [hs, wkpWeakLaplacianL_apply]
  have hF1_int : Integrable
      (fun p : ℝ × ℝ =>
        κ * (mollKerDeriv ε p.1 p.2 * Bv (d_cur p.1) (bochnerW1pValue W_tm p.2)))
      (νT.prod νT) :=
    (integrable_kernel_pairing Bv d_cur (bochnerW1pValue W_tm) hKs_cont hM₁0
      (fun p => hKs_bd p.1 p.2)).const_mul κ
  have hF2_int : Integrable
      (fun p : ℝ × ℝ => mollKer ε p.1 p.2 * Bv (d_cur p.1) (L_lap p.2)) (νT.prod νT) :=
    integrable_kernel_pairing Bv d_cur L_lap hK_cont hM₀0 (fun p => hK_bd p.1 p.2)
  have hs_zero : ∀ᵐ s ∂νT,
      (∫ t in Ioo 0 T,
        (κ * (mollKerDeriv ε t s * Bv (d_cur t) (bochnerW1pValue W_tm s)) -
          mollKer ε t s * Bv (d_cur t) (L_lap s))) = 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hpair_s, hL_lap_ae] with s hs hps hlap
    let φs : ℝ → ℝ := fun t => mollKer ε t s
    have hφs_sm : ContDiff ℝ 1 φs :=
      contDiff_const.mul ((contDiff_shiftedMollifier.of_le (by simp)).comp
        ((contDiff_const.sub contDiff_id).div_const ε))
    have hφs_T : φs T = 0 := by
      dsimp only [φs, mollKer]
      have hle : (s - T) / ε ≤ 1 :=
        (div_nonpos_of_nonpos_of_nonneg (sub_neg.2 hs.2).le hε.le).trans zero_le_one
      rw [shiftedMollifier_eq_zero_of_notMem (fun h => not_lt.2 hle h.1), mul_zero]
    have h0 := hps φs hφs_sm hφs_T
    have h1 : -κ * (∫ t in Ioo 0 T, deriv φs t * Bv (d_cur t) (bochnerW1pValue W_tm s)) =
        ∫ t in Ioo 0 T, κ * (mollKerDeriv ε t s * Bv (d_cur t) (bochnerW1pValue W_tm s)) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun t => ?_)
      dsimp only [φs, mollKerDeriv, mollKer]
      rw [deriv_kernel_t_eq_neg_s t s]; ring
    have hi1 : IntegrableOn
        (fun t => κ * (mollKerDeriv ε t s * Bv (d_cur t) (bochnerW1pValue W_tm s)))
        (Ioo 0 T) volume :=
      ((integrableOn_mul_cont_Ioo (Bv.flip (bochnerW1pValue W_tm s)) d_cur
        (hKs_cont.comp (continuous_id.prodMk continuous_const))).const_mul κ)
    have hi2 : IntegrableOn (fun t => mollKer ε t s * Bv (d_cur t) (L_lap s))
        (Ioo 0 T) volume :=
      integrableOn_mul_cont_Ioo (Bv.flip (L_lap s)) d_cur
        (hK_cont.comp (continuous_id.prodMk continuous_const))
    have h2 : ∫ t in Ioo 0 T, mollKer ε t s * Bv (d_cur t) (L_lap s) =
        ∫ t in Ioo 0 T, φs t * Bv (d_cur t) (wkpWeakLaplacian (W_sp s)) :=
      integral_congr_ae (.of_forall fun t => congrArg (mollKer ε t s * Bv (d_cur t) ·) hlap)
    exact (integral_sub hi1 hi2).trans ((congrArg₂ Sub.sub h1.symm h2).trans h0)
  have hF_int : Integrable (fun p : ℝ × ℝ =>
      κ * (mollKerDeriv ε p.1 p.2 * Bv (d_cur p.1) (bochnerW1pValue W_tm p.2)) -
        mollKer ε p.1 p.2 * Bv (d_cur p.1) (L_lap p.2)) (νT.prod νT) :=
    hF1_int.sub hF2_int
  have hswap : ∫ t in Ioo 0 T, ∫ s in Ioo 0 T,
      (κ * (mollKerDeriv ε t s * Bv (d_cur t) (bochnerW1pValue W_tm s)) -
        mollKer ε t s * Bv (d_cur t) (L_lap s)) = 0 := by
    rw [← integral_prod _ hF_int, integral_prod_symm _ hF_int]
    exact integral_eq_zero_of_ae hs_zero
  have hibp_t : ∀ t ∈ Ioo (0 : ℝ) T,
      ∫ s in Ioo 0 T,
          (κ * (mollKerDeriv ε t s * Bv (d_cur t) (bochnerW1pValue W_tm s)) -
            mollKer ε t s * Bv (d_cur t) (L_lap s)) =
        ∫ s in Ioo 0 T, mollKer ε t s *
          (∫ x in Ω.1, (d_cur t : _ → ℝ) x * (g_lp : _ → ℝ) (x, s)) := by
    intro t ht
    let ψt : ℝ → ℝ := fun s => mollKer ε t s
    have hψt_sm : ContDiff ℝ 1 ψt :=
      contDiff_const.mul ((contDiff_shiftedMollifier.of_le (by simp)).comp
        ((contDiff_id.sub contDiff_const).div_const ε))
    have hψt_0 : ψt 0 = 0 := by
      dsimp only [ψt, mollKer]
      have hle : (0 - t) / ε ≤ 1 :=
        (div_nonpos_of_nonpos_of_nonneg (by linarith [ht.1]) hε.le).trans zero_le_one
      rw [shiftedMollifier_eq_zero_of_notMem (fun h => not_lt.2 hle h.1), mul_zero]
    refine (ibp_backward_kernel hT W_tm w_cont hw_cont hw_T hw_ae L_lap (Bv (d_cur t))
      hψt_sm hψt_0).trans ?_
    refine integral_congr_ae ?_
    filter_upwards [hL_lap_ae, hW_pde] with s hlap hpde
    dsimp only [ψt]
    rw [hlap]
    congr 1
    dsimp only [Bv]
    rw [holderInnerBL_apply]
    exact integral_congr_ae (hpde.mono fun x hx => by
      dsimp only at hx ⊢; rw [hx, RCLike.inner_apply, conj_trivial, mul_comm])
  exact (setIntegral_congr_fun measurableSet_Ioo fun t ht => (hibp_t t ht).symm).trans hswap

private lemma ae_curry_toLp_slice {N : ℕ} {Ω : Opens (Euc N)} {T : ℝ}
    {r : ℝ≥0∞} [Fact (1 ≤ r)] (hrt : r < ⊤)
    {d : Euc N × ℝ → ℝ} (hd_mem : MemLp d r (parabolicCylinderMeasure Ω.1 T)) :
    ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      (curryCylOpenL Ω T r (hd_mem.toLp d) t : _ → ℝ) =ᵐ[volume.restrict Ω.1]
        fun x => d (x, t) := by
  have h1 := coeFn_curryCylOpenL hrt.ne (hd_mem.toLp d)
  have hprod : (hd_mem.toLp d : _ → ℝ) =ᵐ[(volume.restrict Ω.1).prod (volume.restrict (Ioo 0 T))]
      d := by
    simpa only [parabolicCylinderMeasure_def] using hd_mem.coeFn_toLp
  have h2 := Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae
    hprod)
  filter_upwards [h1, h2] with t ht1 ht2
  exact ht1.trans ht2

private lemma exists_diff_trajectories_of_same_data {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    [IsFiniteMeasure (volume.restrict Ω.1)]
    {T κ : ℝ} {p r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)]
    (hr2 : r ≤ 2) (hrp : r ≤ p) (hrt : r < ⊤)
    {u₀ : TauCeti.Wkp volume Ω p 2}
    {f : Lp ℝ p (parabolicCylinderMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) T)}
    {u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    {uH1 : Lp (TauCeti.W1p volume Ω 2) 2 (volume.restrict (Ioo (0 : ℝ) T))}
    {U_sp : Lp (TauCeti.Wkp volume Ω p 2) p (volume.restrict (Ioo (0 : ℝ) T))}
    {U_tm : BochnerW1p T p
      (Lp ℝ p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))}
    {u_cyl v_dt : Lp ℝ p
      (parabolicCylinderMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) T)}
    (hweak : IsWeakNeumannHeatSolution Ω T κ (TauCeti.Wkp.value 2 u₀) f u uH1)
    (hstrong : IsStrongNeumannLpSolution Ω T κ p u₀ f ⟨U_sp, U_tm, u_cyl, v_dt⟩) :
    ∃ (_ : MemLp (fun z => u z - (u_cyl : _ → ℝ) z) r (parabolicCylinderMeasure Ω.1 T))
      (d_cur : Lp (Lp ℝ r (volume.restrict Ω.1)) r (volume.restrict (Ioo (0 : ℝ) T)))
      (W_diff : Lp (TauCeti.W1p volume Ω r) r (volume.restrict (Ioo (0 : ℝ) T)))
      (g_diff : Lp (Lp (Euc N) r (volume.restrict Ω.1)) r (volume.restrict (Ioo (0 : ℝ) T))),
      (∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
        W_diff t = TauCeti.W1p.ofExponentLE hr2 (uH1 t) -
          TauCeti.W1p.ofExponentLE hrp (TauCeti.Wkp.firstOrder 1 (U_sp t))) ∧
      (∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
        (d_cur t : _ → ℝ) =ᵐ[volume.restrict Ω.1] fun x => u (x, t) - (u_cyl : _ → ℝ) (x, t)) ∧
      (∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T), TauCeti.W1p.value (W_diff t) = d_cur t) ∧
      (∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T), g_diff t = TauCeti.W1p.gradient (W_diff t)) := by
  have := isFiniteMeasure_parabolicCylinderMeasure hΩ.isBounded T
  have := isFiniteMeasure_Ioo_zero T
  let νT := volume.restrict (Ioo (0 : ℝ) T)
  have hd_mem : MemLp (fun z => u z - (u_cyl : _ → ℝ) z) r (parabolicCylinderMeasure Ω.1 T) :=
    (hweak.2.2.1.mono_exponent hr2).sub ((Lp.memLp u_cyl).mono_exponent hrp)
  let d_cur : Lp (Lp ℝ r (volume.restrict Ω.1)) r νT := curryCylOpenL Ω T r (hd_mem.toLp _)
  let L_w2 : TauCeti.W1p volume Ω 2 →L[ℝ] TauCeti.W1p volume Ω r :=
    w1pOfExponentLEL hΩ.isBounded hr2
  let L_wp : TauCeti.Wkp volume Ω p 2 →L[ℝ] TauCeti.W1p volume Ω r :=
    (w1pOfExponentLEL hΩ.isBounded hrp).comp (TauCeti.Wkp.firstOrderL 1)
  let W_diff : Lp (TauCeti.W1p volume Ω r) r νT :=
    L_w2.compLpL r νT (lpOfExponentLEL νT (TauCeti.W1p volume Ω 2) hr2 uH1) -
    L_wp.compLpL r νT (lpOfExponentLEL νT (TauCeti.Wkp volume Ω p 2) hrp U_sp)
  have hW_diff_ae : ∀ᵐ t ∂νT,
      W_diff t = TauCeti.W1p.ofExponentLE hr2 (uH1 t) -
        TauCeti.W1p.ofExponentLE hrp (TauCeti.Wkp.firstOrder 1 (U_sp t)) :=
    (ae_sub_compLpL_ofExponentLE hr2 hrp L_w2 L_wp uH1 U_sp).mono fun t ht =>
      ht.trans (congrArg₂ Sub.sub
        (w1pOfExponentLEL_apply hΩ.isBounded hr2 (uH1 t))
        ((congrArg (w1pOfExponentLEL hΩ.isBounded hrp)
          (TauCeti.Wkp.firstOrderL_apply 1 (U_sp t))).trans
          (w1pOfExponentLEL_apply hΩ.isBounded hrp (TauCeti.Wkp.firstOrder 1 (U_sp t)))))
  have hd_cur_slice := ae_curry_toLp_slice hrt hd_mem
  have hW_val_ae : ∀ᵐ t ∂νT, TauCeti.W1p.value (W_diff t) = d_cur t := by
    filter_upwards [hW_diff_ae, hd_cur_slice, hweak.2.2.2.1, hstrong.1] with t hW hdc hu1 hu2
    refine Lp.ext ?_
    filter_upwards [ae_value_w1p_sub_ofExponentLE hr2 hrp hW, hdc, hu1, hu2] with
      x hval hdx hx1 hx2
    rw [hval, hx1, hx2, hdx]
  let L_grad : TauCeti.W1p volume Ω r →L[ℝ] Lp (Euc N) r (volume.restrict Ω.1) :=
    TauCeti.W1p.gradientL
  exact ⟨hd_mem, d_cur, W_diff, L_grad.compLpL r νT W_diff,
    hW_diff_ae, hd_cur_slice, hW_val_ae,
    (L_grad.coeFn_compLpL W_diff).mono fun t ht =>
      ht.trans (TauCeti.W1p.gradientL_apply (W_diff t))⟩

private lemma weak_eq_strong_of_exponents {N : ℕ} (hN : 1 ≤ N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {T κ : ℝ} (hT : 0 < T) (hκ : 0 < κ) {p r q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ r)] [Fact (1 ≤ q)]
    (hr2 : r ≤ 2) (hrp : r ≤ p) (hrt : r < ⊤) (hq1 : 1 < q) (hqt : q < ⊤)
    [ENNReal.HolderConjugate r q]
    {u₀ : TauCeti.Wkp volume Ω p 2}
    {f : Lp ℝ p (parabolicCylinderMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) T)}
    {u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    {uH1 : Lp (TauCeti.W1p volume Ω 2) 2 (volume.restrict (Ioo (0 : ℝ) T))}
    {U_sp : Lp (TauCeti.Wkp volume Ω p 2) p (volume.restrict (Ioo (0 : ℝ) T))}
    {U_tm : BochnerW1p T p
      (Lp ℝ p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))}
    {u_cyl v_dt : Lp ℝ p
      (parabolicCylinderMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) T)}
    (hweak : IsWeakNeumannHeatSolution Ω T κ (TauCeti.Wkp.value 2 u₀) f u uH1)
    (hstrong : IsStrongNeumannLpSolution Ω T κ p u₀ f ⟨U_sp, U_tm, u_cyl, v_dt⟩) :
    ((u_cyl : _ → ℝ) =ᵐ[parabolicCylinderMeasure ↑Ω T] u) := by
  have := isFiniteMeasure_parabolicCylinderMeasure hΩ.isBounded T
  have := isFiniteMeasure_restrict_of_isBounded hΩ.isBounded
  refine (exists_diff_trajectories_of_same_data hΩ hr2 hrp hrt hweak hstrong).elim
    fun hd_mem h1 => h1.elim fun d_cur h2 => h2.elim fun W_diff h3 => h3.elim fun g_diff h4 => ?_
  have hg_mem : MemLp (fun z => if 0 ≤ u z - (u_cyl : _ → ℝ) z then (1 : ℝ) else -1) q
      (parabolicCylinderMeasure Ω.1 T) :=
    sign_memLp_of_memLp hd_mem
  let g_lp : Lp ℝ q (parabolicCylinderMeasure Ω.1 T) := hg_mem.toLp _
  refine (exists_backward_strongNeumannLpSolution hN hΩ hT hκ hq1 hqt g_lp).elim
    fun W_sp hW1 => hW1.elim fun W_tm hW2 => hW2.elim fun w_cont hW3 => ?_
  have hzero_eps : ∀ ε : ℝ, 0 < ε →
      ∫ t in Ioo 0 T, ∫ s in Ioo 0 T,
        (ε⁻¹ * shiftedMollifier ((s - t) / ε)) *
          (∫ x in Ω.1, (d_cur t : _ → ℝ) x * (g_lp : _ → ℝ) (x, s)) = 0 := fun ε hε =>
    shiftedMollifier_zero_of_diff_test hN hΩ hT hrt hqt d_cur W_diff g_diff g_lp W_sp W_tm w_cont
      hW3.1 hW3.2.1 hW3.2.2.1 hW3.2.2.2.1 hW3.2.2.2.2.1 hW3.2.2.2.2.2 h4.2.2.1 h4.2.2.2
      (fun φ hφ hφT ψ hψ => weak_diff_test_of_same_data hΩ hr2 hrp hweak hstrong hd_mem d_cur
        W_diff g_diff h4.1 h4.2.1 h4.2.2.2 hφ hφT ψ hψ) hε
  have hd_zero := ae_zero_of_shiftedMollifier_zero hΩ.isBounded hq1 hqt hd_mem d_cur h4.2.1
    g_lp hg_mem.coeFn_toLp hzero_eps
  exact hd_zero.mono fun z hz => (sub_eq_zero.1 hz).symm

private lemma weak_eq_strong_of_same_data {N : ℕ} (hN : 1 ≤ N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {T κ : ℝ} (hT : 0 < T) (hκ : 0 < κ) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p)
    {u₀ : TauCeti.Wkp volume Ω p 2}
    {f : Lp ℝ p (parabolicCylinderMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) T)}
    {u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    {uH1 : Lp (TauCeti.W1p volume Ω 2) 2 (volume.restrict (Ioo (0 : ℝ) T))}
    {U_sp : Lp (TauCeti.Wkp volume Ω p 2) p (volume.restrict (Ioo (0 : ℝ) T))}
    {U_tm : BochnerW1p T p
      (Lp ℝ p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))}
    {u_cyl v_dt : Lp ℝ p
      (parabolicCylinderMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) T)}
    (hweak : IsWeakNeumannHeatSolution Ω T κ (TauCeti.Wkp.value 2 u₀) f u uH1)
    (hstrong : IsStrongNeumannLpSolution Ω T κ p u₀ f ⟨U_sp, U_tm, u_cyl, v_dt⟩) :
    ((u_cyl : _ → ℝ) =ᵐ[parabolicCylinderMeasure ↑Ω T] u) := by
  let r : ℝ≥0∞ := min 2 p
  have hr1 : 1 < r := lt_min (by norm_num) hp1
  have hr2 : r ≤ 2 := min_le_left 2 p
  have hrp : r ≤ p := min_le_right 2 p
  have hrt : r < ⊤ := hr2.trans_lt (by simp)
  have : Fact (1 ≤ r) := ⟨hr1.le⟩
  have hr_toReal : 1 < r.toReal := by
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_strict_mono hrt.ne hr1
  let q_real : ℝ := r.toReal.conjExponent
  have hq_real : r.toReal.HolderConjugate q_real := Real.HolderConjugate.conjExponent hr_toReal
  have hq_real_one_lt : 1 < q_real := (Real.holderConjugate_iff.1 hq_real.symm).1
  let q : ℝ≥0∞ := ENNReal.ofReal q_real
  have hq1 : 1 < q := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hq_real_one_lt)).2 hq_real_one_lt
  have hqt : q < ⊤ := ENNReal.ofReal_lt_top
  have : Fact (1 ≤ q) := ⟨hq1.le⟩
  have : ENNReal.HolderConjugate r q := by
    simpa only [ENNReal.ofReal_toReal hrt.ne] using hq_real.ennrealOfReal
  exact weak_eq_strong_of_exponents hN hΩ hT hκ hr2 hrp hrt hq1 hqt hweak hstrong

/-- Pure-proof under standard Lean axioms of Ladyženskaja–Solonnikov–Ural'ceva parabolic
homogeneous Neumann maximal
`L^p` regularity on smooth bounded domains. -/
theorem lsu_parabolicNeumann_lp_regularity_proof {N : ℕ} (hN : 1 ≤ N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {T κ : ℝ} (hT : 0 < T) (hκ : 0 < κ) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hpt : p < ⊤) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (u₀ : TauCeti.Wkp volume Ω p 2)
        (f : Lp ℝ p (parabolicCylinderMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) T))
        (u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ)
        (uH1 : Lp (TauCeti.W1p volume Ω 2) 2 (volume.restrict (Ioo (0 : ℝ) T))),
        IsNeumannCompatibleW2p Ω p u₀ →
        IsWeakNeumannHeatSolution Ω T κ (TauCeti.Wkp.value 2 u₀) f u uH1 →
        ∃ (U_sp : Lp (TauCeti.Wkp volume Ω p 2) p (volume.restrict (Ioo (0 : ℝ) T)))
          (U_tm : BochnerW1p T p
            (Lp ℝ p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))))
          (u_cyl v_dt : Lp ℝ p
            (parabolicCylinderMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) T)),
          IsStrongNeumannLpSolution Ω T κ p u₀ f ⟨U_sp, U_tm, u_cyl, v_dt⟩ ∧
          ((u_cyl : _ → ℝ) =ᵐ[parabolicCylinderMeasure ↑Ω T] u) ∧
          ‖U_sp‖ + ‖U_tm‖ + ‖v_dt‖ ≤ C * (‖u₀‖ + ‖f‖) := by
  refine (exists_strongNeumannLpSolution_of_data hN hΩ hT hκ hp1 hpt).elim fun C hC => ?_
  refine ⟨C, hC.1, fun u₀ f u uH1 hu₀ hweak => ?_⟩
  refine (hC.2 u₀ f hu₀).elim fun U_sp h1 => h1.elim fun U_tm h2 =>
    h2.elim fun u_cyl h3 => h3.elim fun v_dt h4 => ?_
  exact ⟨U_sp, U_tm, u_cyl, v_dt, h4.1,
    weak_eq_strong_of_same_data hN hΩ hT hκ hp1 hweak h4.1, h4.2⟩

end WeakToStrongDuality

end TauCeti.PDE
end
end
