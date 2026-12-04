module

public import PaperLib.Analysis.VeryWeakSolution.OdeNet.Basic

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.Gronwall.Interior

/-!
# Very Weak Solutions: Smooth Characteristic Flow Nets

Layer 3 theory for `C([0, T], C^∞)`-moderateness of forward and backward nonautonomous ODE
characteristic flows `ODE.nonautFlow (F ε) 0 T` and compact-support and Euclidean
coordinate-derivative specializations.

## Main declarations

* Explicit derivative bounds: `VeryWeakSolution.flowDerivBound`,
  `VeryWeakSolution.isModerateNet_flowDerivBound`,
  `VeryWeakSolution.norm_iteratedFDeriv_nonautFlow_le_flowDerivBound`.
* Flow `C([0, T], C^∞)`-moderateness: `VeryWeakSolution.isModerateTimeSmoothNet_nonautFlow`,
  `VeryWeakSolution.isModerateTimeSmoothNet_nonautFlow_of_spaceTimeSmooth`,
  `VeryWeakSolution.isModerateTimeSmoothNet_nonautFlow_backward`,
  `VeryWeakSolution.isModerateTimeSmoothNet_nonautFlow_of_tsupport_subset`,
  `VeryWeakSolution.isModerateTimeSmoothNet_nonautFlow_backward_of_tsupport_subset`,
  `VeryWeakSolution.isModerateTimeSmoothNet_nonautFlow_of_coordinateDeriv`.
-/

@[expose] public section

noncomputable section

open Filter Function intervalIntegral MeasureTheory Metric Real Set TauCeti Topology
open scoped ContDiff NNReal Nat

namespace VeryWeakSolution

universe u

/-! ### 4. Smooth Characteristic Flow Moderateness -/

section FlowDerivBound

/-- Explicit recursive prefactor for the `k`-th spatial derivative Grönwall bound of
`ODE.nonautFlow` on an interval of length `L` with field derivative bound `M`. -/
def flowDerivBound (k : ℕ) (M L : ℝ) : ℝ :=
  match k with
  | 0 => 0
  | 1 => 1
  | m + 2 =>
    let A := flowDerivBound (m + 1) M L
    max A ((∑ i ∈ Finset.Icc 1 (m + 1),
      ((m + 1).choose i : ℝ) * (Nat.factorial i : ℝ)) * M * A ^ (m + 2) * L)

theorem one_le_flowDerivBound {k : ℕ} (hk : 1 ≤ k) {M L : ℝ} :
    1 ≤ flowDerivBound k M L := by
  induction k with
  | zero => exact absurd hk (by omega)
  | succ m ih =>
    rcases m with _ | m
    · simp [flowDerivBound]
    · simp only [flowDerivBound]
      exact (ih (by omega)).trans (le_max_left _ _)

theorem flowDerivBound_mono {j k : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k) {M L : ℝ} :
    flowDerivBound j M L ≤ flowDerivBound k M L := by
  induction k with
  | zero => exact absurd (hj.trans hjk) (by omega)
  | succ m ih =>
    rcases eq_or_lt_of_le hjk with rfl | hlt
    · exact le_rfl
    · have hm : j ≤ m := Nat.lt_succ_iff.mp hlt
      have hstep : flowDerivBound m M L ≤ flowDerivBound (m + 1) M L := by
        rcases m with _ | m
        · exact absurd (hj.trans hm) (by omega)
        · simp only [flowDerivBound]; exact le_max_left _ _
      exact (ih hm).trans hstep

private lemma isModerateNet_pow {v : ℝ → ℝ} (hv : IsModerateNet v) (k : ℕ) :
    IsModerateNet (fun ε ↦ v ε ^ k) := by
  induction k with
  | zero => simpa using isModerateNet_const (1 : ℝ)
  | succ k ih =>
    have hmul := ih.mul hv
    refine hmul.mono_norm fun ε _ ↦ ?_
    simp [pow_succ]

private lemma isModerateNet_max {u v : ℝ → ℝ} (hu : IsModerateNet u) (hv : IsModerateNet v)
    (hu0 : ∀ ε ∈ Ioc (0 : ℝ) 1, 0 ≤ u ε) (hv0 : ∀ ε ∈ Ioc (0 : ℝ) 1, 0 ≤ v ε) :
    IsModerateNet (fun ε ↦ max (u ε) (v ε)) := by
  refine (hu.add hv).mono_norm fun ε hε ↦ ?_
  rw [Real.norm_of_nonneg (le_max_iff.mpr (Or.inl (hu0 ε hε))), Pi.add_apply,
    Real.norm_of_nonneg (add_nonneg (hu0 ε hε) (hv0 ε hε))]
  exact max_le (le_add_of_nonneg_right (hv0 ε hε)) (le_add_of_nonneg_left (hu0 ε hε))

/-- For any moderate net `M ≥ 0` and `L ≥ 0`, `ε ↦ flowDerivBound k (M ε) L` is moderate. -/
theorem isModerateNet_flowDerivBound (k : ℕ) {M : ℝ → ℝ} (hM : IsModerateNet M)
    (hM0 : ∀ ε ∈ Ioc (0 : ℝ) 1, 0 ≤ M ε) {L : ℝ} (hL : 0 ≤ L) :
    IsModerateNet (fun ε ↦ flowDerivBound k (M ε) L) := by
  induction k with
  | zero => simpa [flowDerivBound] using isModerateNet_zero (F := ℝ)
  | succ m ih =>
    rcases m with _ | m
    · simpa [flowDerivBound] using isModerateNet_const (1 : ℝ)
    · have hA0 : ∀ ε ∈ Ioc (0 : ℝ) 1, 0 ≤ flowDerivBound (m + 1) (M ε) L := fun _ _ ↦
        zero_le_one.trans (one_le_flowDerivBound (by omega))
      set c_m : ℝ := (∑ i ∈ Finset.Icc 1 (m + 1),
        ((m + 1).choose i : ℝ) * (Nat.factorial i : ℝ)) * L
      have hterm : IsModerateNet (fun ε ↦ (∑ i ∈ Finset.Icc 1 (m + 1),
          ((m + 1).choose i : ℝ) * (Nat.factorial i : ℝ)) * M ε *
            (flowDerivBound (m + 1) (M ε) L) ^ (m + 2) * L) := by
        have h1 := ((hM.mul (isModerateNet_pow ih (m + 2))).smul c_m)
        refine h1.mono_norm fun ε _ ↦ ?_
        have hre : (∑ i ∈ Finset.Icc 1 (m + 1),
            ((m + 1).choose i : ℝ) * (Nat.factorial i : ℝ)) * M ε *
              (flowDerivBound (m + 1) (M ε) L) ^ (m + 2) * L =
            c_m * (M ε * (flowDerivBound (m + 1) (M ε) L) ^ (m + 2)) := by
          simp only [c_m]; ring
        simp [Pi.smul_apply, Pi.mul_apply, smul_eq_mul, hre]
      have hterm0 : ∀ ε ∈ Ioc (0 : ℝ) 1, 0 ≤ (∑ i ∈ Finset.Icc 1 (m + 1),
          ((m + 1).choose i : ℝ) * (Nat.factorial i : ℝ)) * M ε *
            (flowDerivBound (m + 1) (M ε) L) ^ (m + 2) * L := fun ε hε ↦
        mul_nonneg (mul_nonneg (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)
          (hM0 ε hε)) (pow_nonneg (hA0 ε hε) _)) hL
      simpa only [flowDerivBound] using isModerateNet_max ih hterm hA0 hterm0

end FlowDerivBound

section FlowBoundProof

private lemma norm_iteratedFDeriv_clm_apply_sub_leading' {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {m : ℕ} {A : E → E →L[ℝ] E} {b : E → E}
    (hA : ContDiff ℝ m A) (hb : ContDiff ℝ m b) (x : E) :
    ‖iteratedFDeriv ℝ m (fun y ↦ A y (b y)) x -
        (A x).compContinuousMultilinearMap (iteratedFDeriv ℝ m b x)‖ ≤
      ∑ i ∈ Finset.Icc 1 m, (m.choose i : ℝ) * ‖iteratedFDeriv ℝ i A x‖ *
        ‖iteratedFDeriv ℝ (m - i) b x‖ := by
  have hsplit : (fun y ↦ A y (b y)) = (fun y ↦ A x (b y)) + (fun y ↦ (A y - A x) (b y)) := by
    ext y; simp
  have hadd : iteratedFDeriv ℝ m (fun y ↦ A y (b y)) x =
      (A x).compContinuousMultilinearMap (iteratedFDeriv ℝ m b x) +
        iteratedFDeriv ℝ m (fun y ↦ (A y - A x) (b y)) x := by
    have h1 : ContDiff ℝ m (fun y ↦ A x (b y)) := (A x).contDiff.comp hb
    have h2 : ContDiff ℝ m (fun y ↦ (A y - A x) (b y)) := (hA.sub contDiff_const).clm_apply hb
    rw [hsplit, iteratedFDeriv_add h1 h2, Pi.add_apply]
    exact congrArg (· + _) ((A x).iteratedFDeriv_comp_left hb.contDiffAt le_rfl)
  rw [hadd, add_sub_cancel_left]
  refine (norm_iteratedFDeriv_clm_apply (hA.sub contDiff_const) hb x le_rfl).trans ?_
  rw [Finset.range_eq_Ico, ← Finset.insert_Ico_add_one_left_eq_Ico (Nat.succ_pos m),
    Finset.sum_insert (by simp), show Finset.Ico (0 + 1) m.succ = Finset.Icc 1 m by ext; simp]
  simp only [norm_iteratedFDeriv_zero, sub_self, norm_zero, mul_zero, zero_mul, zero_add]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hconst : iteratedFDeriv ℝ i (fun _ : E ↦ A x) x = 0 := by
    rw [iteratedFDeriv_const_of_ne (Nat.one_le_iff_ne_zero.mp (Finset.mem_Icc.mp hi).1) (A x),
      Pi.zero_apply]
  have hs := congrFun (iteratedFDeriv_sub
    (hA.of_le (by exact_mod_cast (Finset.mem_Icc.mp hi).2)) (contDiff_const (c := A x))) x
  simp only [Pi.sub_apply, hconst, sub_zero] at hs
  rw [show iteratedFDeriv ℝ i (fun y ↦ A y - A x) x = iteratedFDeriv ℝ i A x from hs]

private lemma norm_iteratedFDeriv_comp_rhs_le' {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {m : ℕ} {G Φ : E → E} {K M D : ℝ} (hM : 0 ≤ M) (hD : 0 < D)
    (hG : ContDiff ℝ ((m : ℕ∞) + 1) G) (hΦ : ContDiff ℝ ((m : ℕ∞) + 1) Φ)
    (x : E) (hG_deriv : ‖fderiv ℝ G (Φ x)‖ ≤ K)
    (hG_bound : ∀ j, 1 ≤ j → j ≤ m + 1 → ‖iteratedFDeriv ℝ j G (Φ x)‖ ≤ M)
    (hD_bound : ∀ q, 1 ≤ q → q ≤ m → ‖iteratedFDeriv ℝ q Φ x‖ ≤ D ^ q)
    (v : Fin (m + 1) → E) :
    ‖iteratedFDeriv ℝ (m + 1) (fun y ↦ G (Φ y)) x v‖ ≤
      K * ‖iteratedFDeriv ℝ (m + 1) Φ x v‖ +
        (∑ i ∈ Finset.Icc 1 m, (m.choose i : ℝ) * (Nat.factorial i : ℝ)) * M * D ^ (m + 1) *
          ∏ i : Fin (m + 1), ‖v i‖ := by
  set S_m : ℝ := ∑ i ∈ Finset.Icc 1 m, (m.choose i : ℝ) * (Nat.factorial i : ℝ)
  let A : E → E →L[ℝ] E := fun y ↦ fderiv ℝ G (Φ y)
  let b : E → E := fun y ↦ fderiv ℝ Φ y (v (Fin.last m))
  have hA : ContDiff ℝ m A := (hG.fderiv_right (m := m) (by simp)).comp (hΦ.of_le (by simp))
  have hb : ContDiff ℝ m b := (hΦ.fderiv_right (m := m) (by simp)).clm_apply contDiff_const
  have hfderiv_comp : (fun y ↦ fderiv ℝ (fun z ↦ G (Φ z)) y) =
      fun y ↦ (A y).comp (fderiv ℝ Φ y) := by
    ext y w
    exact congrArg (fun L : E →L[ℝ] E ↦ L w)
      (fderiv_comp y (hG.differentiable (by simp) _) (hΦ.differentiable (by simp) y))
  have hrhs : iteratedFDeriv ℝ (m + 1) (fun y ↦ G (Φ y)) x v =
      iteratedFDeriv ℝ m (fun y ↦ A y (b y)) x (Fin.init v) := by
    rw [iteratedFDeriv_succ_apply_right, hfderiv_comp]
    exact (congrArg (fun M ↦ M (Fin.init v))
      ((ContinuousLinearMap.apply ℝ E (v (Fin.last m))).iteratedFDeriv_comp_left
        (f := fun y ↦ (A y).comp (fderiv ℝ Φ y)) (i := m) (x := x)
        (hA.clm_comp (hΦ.fderiv_right (m := m) (by simp))).contDiffAt (by simp))).symm
  have hψ : iteratedFDeriv ℝ (m + 1) Φ x v = iteratedFDeriv ℝ m b x (Fin.init v) := by
    rw [iteratedFDeriv_succ_apply_right]
    exact (congrArg (fun M ↦ M (Fin.init v))
      ((ContinuousLinearMap.apply ℝ E (v (Fin.last m))).iteratedFDeriv_comp_left
        (f := fun y ↦ fderiv ℝ Φ y) (i := m) (x := x)
        (hΦ.fderiv_right (m := m) (by simp)).contDiffAt (by simp))).symm
  have hsum : ∑ i ∈ Finset.Icc 1 m, (m.choose i : ℝ) * ‖iteratedFDeriv ℝ i A x‖ *
      ‖iteratedFDeriv ℝ (m - i) b x‖ ≤ S_m * M * D ^ (m + 1) * ‖v (Fin.last m)‖ := by
    simp only [S_m, Finset.sum_mul]; refine Finset.sum_le_sum fun i hi ↦ ?_
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have him : i ≤ m := (Finset.mem_Icc.mp hi).2
    have hAi : ‖iteratedFDeriv ℝ i A x‖ ≤ (Nat.factorial i : ℝ) * M * D ^ i :=
      norm_iteratedFDeriv_comp_le (hG.fderiv_right (m := m) (by simp)) (hΦ.of_le (by simp))
        (by exact_mod_cast him) x
        (fun q hq ↦ by rw [norm_iteratedFDeriv_fderiv]
                       exact hG_bound (q + 1) (Nat.succ_le_succ (Nat.zero_le _))
                         (Nat.succ_le_succ (hq.trans him)))
        (fun q hq1 hqi ↦ hD_bound q hq1 (hqi.trans him))
    have hbi : ‖iteratedFDeriv ℝ (m - i) b x‖ ≤ D ^ (m - i + 1) * ‖v (Fin.last m)‖ := by
      have hclm := (ContinuousLinearMap.apply ℝ E (v (Fin.last m))).norm_iteratedFDeriv_comp_left
        (f := fun y ↦ fderiv ℝ Φ y) (x := x) (n := m - i)
        (hΦ.fderiv_right (m := m) (by simp)).contDiffAt (by exact_mod_cast Nat.sub_le m i)
      rw [norm_iteratedFDeriv_fderiv] at hclm
      exact (hclm.trans (mul_le_mul (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
        fun L ↦ (L.le_opNorm _).trans_eq (mul_comm _ _))
        (hD_bound (m - i + 1) (by omega) (by omega))
        (norm_nonneg _) (norm_nonneg _))).trans_eq (mul_comm _ _)
    calc _ ≤ (m.choose i : ℝ) * ((Nat.factorial i : ℝ) * M * D ^ i) *
              (D ^ (m - i + 1) * ‖v (Fin.last m)‖) := by gcongr
      _ = (m.choose i : ℝ) * (Nat.factorial i : ℝ) * M * (D ^ i * D ^ (m - i + 1)) *
            ‖v (Fin.last m)‖ := by ring
      _ = (m.choose i : ℝ) * (Nat.factorial i : ℝ) * M * D ^ (m + 1) * ‖v (Fin.last m)‖ := by
            rw [← pow_add, show i + (m - i + 1) = m + 1 by omega]
  have htri : ‖iteratedFDeriv ℝ (m + 1) (fun y ↦ G (Φ y)) x v‖ ≤
      ‖A x (iteratedFDeriv ℝ (m + 1) Φ x v)‖ +
      ‖(iteratedFDeriv ℝ m (fun y ↦ A y (b y)) x -
        (A x).compContinuousMultilinearMap (iteratedFDeriv ℝ m b x)) (Fin.init v)‖ := by
    rw [hrhs, hψ]; simpa only [sub_apply, ContinuousLinearMap.compContinuousMultilinearMap_coe,
      Function.comp_apply, add_sub_cancel] using
      norm_add_le (A x (iteratedFDeriv ℝ m b x (Fin.init v)))
        (iteratedFDeriv ℝ m (fun y ↦ A y (b y)) x (Fin.init v) -
          A x (iteratedFDeriv ℝ m b x (Fin.init v)))
  refine htri.trans (add_le_add (((A x).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right hG_deriv (norm_nonneg _)))
    ((ContinuousMultilinearMap.le_opNorm _ _).trans ?_))
  calc _ ≤ (S_m * M * D ^ (m + 1) * ‖v (Fin.last m)‖) * ∏ i : Fin m, ‖Fin.init v i‖ :=
        mul_le_mul_of_nonneg_right
          ((norm_iteratedFDeriv_clm_apply_sub_leading' hA hb x).trans hsum)
          (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
    _ = S_m * M * D ^ (m + 1) * ((∏ i : Fin m, ‖v i.castSucc‖) * ‖v (Fin.last m)‖) := by
        simp only [Fin.init_def]; ring
    _ = S_m * M * D ^ (m + 1) * ∏ i : Fin (m + 1), ‖v i‖ := by
        rw [← Fin.prod_univ_castSucc (fun i : Fin (m + 1) ↦ ‖v i‖)]

private lemma norm_iteratedFDeriv_nonautFlow_step_at {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {F : ℝ → E → E} {a b K M t₀ A : ℝ}
    (hK : 0 ≤ K) (hM : 0 ≤ M) (hA1 : 1 ≤ A) (ht₀ : t₀ ∈ Icc a b) {m : ℕ} (hm1 : 1 ≤ m)
    (hF_smooth : ∀ τ ∈ Icc a b, ContDiff ℝ ∞ (F τ))
    (hF_iter : ∀ j : ℕ,
      ContinuousOn (fun p : ℝ × E ↦ iteratedFDeriv ℝ j (F p.1) p.2) (Icc a b ×ˢ univ))
    (hF_deriv_le : ∀ τ ∈ Icc a b, ∀ y, ‖fderiv ℝ (F τ) y‖ ≤ K)
    (x : E)
    (hF_bound_at : ∀ j, 1 ≤ j → j ≤ m + 1 → ∀ τ ∈ Icc a b,
      ‖iteratedFDeriv ℝ j (F τ) (ODE.nonautFlow F a b t₀ x τ)‖ ≤ M)
    (hA : ∀ j, 1 ≤ j → j ≤ m → ∀ t ∈ Icc a b,
      ‖iteratedFDeriv ℝ j (fun y : E ↦ ODE.nonautFlow F a b t₀ y t) x‖ ≤
        A * Real.exp ((j : ℝ) ^ 2 * K * |t - t₀|))
    {t : ℝ} (ht : t ∈ Icc a b) :
    ‖iteratedFDeriv ℝ (m + 1) (fun y : E ↦ ODE.nonautFlow F a b t₀ y t) x‖ ≤
      (∑ i ∈ Finset.Icc 1 m, (m.choose i : ℝ) * (Nat.factorial i : ℝ)) * M * A ^ (m + 1) *
        (b - a) * Real.exp (((m + 1 : ℕ) : ℝ) ^ 2 * K * |t - t₀|) := by
  have hF_lip : ∀ τ ∈ Icc a b, ∀ y z, ‖F τ y - F τ z‖ ≤ K * ‖y - z‖ := fun τ hτ y z ↦
    convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun w _ ↦ (hF_smooth τ hτ).differentiable (by simp) w)
      (fun w _ ↦ hF_deriv_le τ hτ w) (mem_univ z) (mem_univ y)
  set S_m : ℝ := ∑ i ∈ Finset.Icc 1 m, (m.choose i : ℝ) * (Nat.factorial i : ℝ)
  have hS_nn : 0 ≤ S_m := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hA_nn : 0 ≤ A := by linarith
  have hba_nn : 0 ≤ b - a := sub_nonneg.mpr (ht₀.1.trans ht₀.2)
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v ↦ ?_
  have hψ_cont : ContinuousOn
      (fun s ↦ iteratedFDeriv ℝ (m + 1) (fun y ↦ ODE.nonautFlow F a b t₀ y s) x v) (Icc a b) :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (m + 1) ↦ E) E v).continuous.comp_continuousOn
      ((continuousOn_iteratedFDeriv_nonautFlow ht₀ hF_smooth hF_iter hF_lip (m + 1)).comp
        (continuousOn_id.prodMk continuousOn_const) fun s hs ↦ ⟨hs, mem_univ _⟩)
  have hψ_init :
      iteratedFDeriv ℝ (m + 1) (fun y ↦ ODE.nonautFlow F a b t₀ y t₀) x v = 0 :=
    iteratedFDeriv_nonautFlow_init ht₀ hF_smooth hF_iter hF_lip (by omega) x v
  set D_t : ℝ := A * Real.exp ((m : ℝ) * K * |t - t₀|)
  have hD_pos : 0 < D_t := by positivity
  set ε_t : ℝ := S_m * M * D_t ^ (m + 1) * ∏ i : Fin (m + 1), ‖v i‖
  have hsub : Icc (min t₀ t) (max t₀ t) ⊆ Icc a b := fun r hr ↦
    ⟨(le_min ht₀.1 ht.1).trans hr.1, hr.2.trans (max_le ht₀.2 ht.2)⟩
  have hbound : ∀ r ∈ Ioo (min t₀ t) (max t₀ t),
      ‖iteratedFDeriv ℝ (m + 1) (fun y ↦ F r (ODE.nonautFlow F a b t₀ y r)) x v‖ ≤
        K * ‖iteratedFDeriv ℝ (m + 1) (fun y ↦ ODE.nonautFlow F a b t₀ y r) x v‖ + ε_t := by
    intro r hr
    have hr_mem : r ∈ Icc a b := hsub (Ioo_subset_Icc_self hr)
    have hr_dist : |r - t₀| ≤ |t - t₀| := by
      rcases le_total t₀ t with hle | hle
      · rw [min_eq_left hle, max_eq_right hle] at hr
        rw [abs_le]
        constructor <;> linarith [hr.1, hr.2, le_abs_self (t - t₀), neg_le_abs (t - t₀)]
      · rw [min_eq_right hle, max_eq_left hle] at hr
        rw [abs_le]
        constructor <;> linarith [hr.1, hr.2, le_abs_self (t - t₀), neg_le_abs (t - t₀)]
    refine norm_iteratedFDeriv_comp_rhs_le' hM hD_pos ((hF_smooth r hr_mem).of_le (by simp))
      ((ODE.contDiff_infty_nonautFlow ht₀ hr_mem hF_smooth hF_iter hF_deriv_le).of_le (by simp))
      x (hF_deriv_le r hr_mem _) (fun j hj1 hj2 ↦ hF_bound_at j hj1 hj2 r hr_mem)
      (fun q hq1 hqm ↦ ?_) v
    refine (hA q hq1 hqm r hr_mem).trans ?_
    rw [mul_pow, ← Real.exp_nat_mul]
    have hqm' : (q : ℝ) ≤ (m : ℝ) := by exact_mod_cast hqm
    exact mul_le_mul (by simpa only [pow_one] using pow_le_pow_right₀ hA1 hq1)
      (Real.exp_le_exp.mpr (calc (q : ℝ) ^ 2 * K * |r - t₀|
        _ ≤ (q : ℝ) ^ 2 * K * |t - t₀| := by gcongr
        _ = (q : ℝ) * ((q : ℝ) * K * |t - t₀|) := by ring
        _ ≤ (q : ℝ) * ((m : ℝ) * K * |t - t₀|) := by gcongr)) (Real.exp_pos _).le (by positivity)
  have hgr := TauCeti.norm_le_gronwallBound_of_norm_deriv_le
    (f := fun r ↦ iteratedFDeriv ℝ (m + 1) (fun y ↦ ODE.nonautFlow F a b t₀ y r) x v)
    (f' := fun r ↦ iteratedFDeriv ℝ (m + 1) (fun y ↦ F r (ODE.nonautFlow F a b t₀ y r)) x v)
    (a := min t₀ t) (b := max t₀ t) (t₀ := t₀) (δ := 0) (K := K) (ε := ε_t)
    ⟨min_le_left _ _, le_max_left _ _⟩ (hψ_cont.mono hsub)
    (fun r hr ↦ hasDerivAt_iteratedFDeriv_nonautFlow ht₀
      ⟨lt_of_le_of_lt (le_min ht₀.1 ht.1) hr.1, lt_of_lt_of_le hr.2 (max_le ht₀.2 ht.2)⟩
      hF_smooth hF_iter hF_lip (by omega) x v)
    (by simp [hψ_init]) hbound t ⟨min_le_right _ _, le_max_right _ _⟩
  have habs_le : |t - t₀| ≤ b - a := by
    rw [abs_le]; constructor <;> linarith [ht.1, ht.2, ht₀.1, ht₀.2]
  have hexp_comb : D_t ^ (m + 1) * Real.exp (K * |t - t₀|) ≤
      A ^ (m + 1) * Real.exp (((m + 1 : ℕ) : ℝ) ^ 2 * K * |t - t₀|) := by
    rw [mul_pow, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have hpoly : ((m + 1 : ℕ) : ℝ) * (m : ℝ) + 1 ≤ ((m + 1 : ℕ) : ℝ) ^ 2 := by push_cast; nlinarith
    have hKabs : 0 ≤ K * |t - t₀| := mul_nonneg hK (abs_nonneg _)
    nlinarith
  calc ‖iteratedFDeriv ℝ (m + 1) (fun y ↦ ODE.nonautFlow F a b t₀ y t) x v‖
    _ ≤ ε_t * |t - t₀| * Real.exp (K * |t - t₀|) :=
        hgr.trans (TauCeti.gronwallBound_zero_le_mul_exp hK (by positivity))
    _ = S_m * M * |t - t₀| * (D_t ^ (m + 1) * Real.exp (K * |t - t₀|)) *
          ∏ i : Fin (m + 1), ‖v i‖ := by simp only [ε_t]; ring
    _ ≤ S_m * M * (b - a) * (A ^ (m + 1) * Real.exp (((m + 1 : ℕ) : ℝ) ^ 2 * K * |t - t₀|)) *
          ∏ i : Fin (m + 1), ‖v i‖ := by gcongr
    _ = _ := by ring

private lemma norm_iteratedFDeriv_nonautFlow_le_flowDerivBound_at {E : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {F : ℝ → E → E} {a b K M t₀ : ℝ}
    (hK : 0 ≤ K) (hM : 0 ≤ M) (ht₀ : t₀ ∈ Icc a b) {k : ℕ} (hk : 1 ≤ k)
    (hF_smooth : ∀ τ ∈ Icc a b, ContDiff ℝ ∞ (F τ))
    (hF_iter : ∀ j : ℕ,
      ContinuousOn (fun p : ℝ × E ↦ iteratedFDeriv ℝ j (F p.1) p.2) (Icc a b ×ˢ univ))
    (hF_deriv_le : ∀ τ ∈ Icc a b, ∀ y, ‖fderiv ℝ (F τ) y‖ ≤ K) (x : E)
    (hF_bound_at : ∀ j, 1 ≤ j → j ≤ k → ∀ τ ∈ Icc a b,
      ‖iteratedFDeriv ℝ j (F τ) (ODE.nonautFlow F a b t₀ x τ)‖ ≤ M) :
    ∀ j, 1 ≤ j → j ≤ k → ∀ t ∈ Icc a b,
      ‖iteratedFDeriv ℝ j (fun y : E ↦ ODE.nonautFlow F a b t₀ y t) x‖ ≤
        flowDerivBound k M (b - a) * Real.exp ((j : ℝ) ^ 2 * K * |t - t₀|) := by
  have hF_lip : ∀ τ ∈ Icc a b, ∀ y z, ‖F τ y - F τ z‖ ≤ K * ‖y - z‖ := fun τ hτ y z ↦
    convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun w _ ↦ (hF_smooth τ hτ).differentiable (by simp) w)
      (fun w _ ↦ hF_deriv_le τ hτ w) (mem_univ z) (mem_univ y)
  have hF_cont : ContinuousOn (uncurry F) (Icc a b ×ˢ univ) := by
    have hfun : uncurry F = (continuousMultilinearCurryFin0 ℝ E E) ∘
        (fun p : ℝ × E ↦ iteratedFDeriv ℝ 0 (F p.1) p.2) := by
      ext p; simp [uncurry, continuousMultilinearCurryFin0_apply]
    rw [hfun]; exact (continuousMultilinearCurryFin0 ℝ E E).continuous.comp_continuousOn (hF_iter 0)
  suffices hstrong : ∀ m : ℕ, 1 ≤ m → m ≤ k → ∀ j, 1 ≤ j → j ≤ m → ∀ t ∈ Icc a b,
      ‖iteratedFDeriv ℝ j (fun y : E ↦ ODE.nonautFlow F a b t₀ y t) x‖ ≤
        flowDerivBound m M (b - a) * Real.exp ((j : ℝ) ^ 2 * K * |t - t₀|) from
    hstrong k hk le_rfl
  intro m hm hmk
  induction m with
  | zero => exact absurd hm (by omega)
  | succ m ih =>
    rcases m with _ | m
    · intro j hj1 hj2 t ht
      obtain rfl : j = 1 := le_antisymm hj2 hj1
      simpa only [flowDerivBound, norm_iteratedFDeriv_one, Nat.cast_one, one_pow, one_mul] using
        ODE.norm_fderiv_nonautFlow_le ht₀ ht hF_cont hF_lip x
    · have ih' := ih (by omega) (Nat.le_of_succ_le hmk)
      have hA1 : 1 ≤ flowDerivBound (m + 1) M (b - a) := one_le_flowDerivBound (by omega)
      intro j hj1 hj2 t ht
      by_cases hjm : j ≤ m + 1
      · refine (ih' j hj1 hjm t ht).trans ?_
        exact mul_le_mul_of_nonneg_right
          (by simp only [flowDerivBound]; exact le_max_left _ _) (Real.exp_pos _).le
      · obtain rfl : j = m + 2 := by omega
        refine (norm_iteratedFDeriv_nonautFlow_step_at hK hM hA1 ht₀ (by omega) hF_smooth hF_iter
          hF_deriv_le x (fun r hr1 hr2 ↦ hF_bound_at r hr1 (hr2.trans hmk)) ih' ht).trans ?_
        exact mul_le_mul_of_nonneg_right
          (by simp only [flowDerivBound]; exact le_max_right _ _) (Real.exp_pos _).le

/-- Explicit higher-order spatial derivative bound for `ODE.nonautFlow` in terms of
`flowDerivBound k M (b - a)`. -/
theorem norm_iteratedFDeriv_nonautFlow_le_flowDerivBound {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {F : ℝ → E → E} {a b K M t₀ : ℝ}
    (hK : 0 ≤ K) (hM : 0 ≤ M) (ht₀ : t₀ ∈ Icc a b) {k : ℕ} (hk : 1 ≤ k)
    (hF_smooth : ∀ τ ∈ Icc a b, ContDiff ℝ ∞ (F τ))
    (hF_iter : ∀ j : ℕ,
      ContinuousOn (fun p : ℝ × E ↦ iteratedFDeriv ℝ j (F p.1) p.2) (Icc a b ×ˢ univ))
    (hF_deriv_le : ∀ τ ∈ Icc a b, ∀ y, ‖fderiv ℝ (F τ) y‖ ≤ K)
    (hF_bound : ∀ j, 1 ≤ j → j ≤ k → ∀ τ ∈ Icc a b, ∀ y, ‖iteratedFDeriv ℝ j (F τ) y‖ ≤ M)
    {t : ℝ} (ht : t ∈ Icc a b) (x : E) :
    ‖iteratedFDeriv ℝ k (fun y : E ↦ ODE.nonautFlow F a b t₀ y t) x‖ ≤
      flowDerivBound k M (b - a) * Real.exp ((k : ℝ) ^ 2 * K * |t - t₀|) :=
  norm_iteratedFDeriv_nonautFlow_le_flowDerivBound_at hK hM ht₀ hk hF_smooth hF_iter hF_deriv_le x
    (fun j hj1 hjk τ hτ ↦ hF_bound j hj1 hjk τ hτ _) k hk le_rfl t ht

end FlowBoundProof

section BackwardJointContinuity

private lemma continuousOn_iteratedFDeriv_comp_uniform_bound {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : ℝ → E → E} {a b : ℝ} (hab : a ≤ b)
    (hF_iter : ∀ j : ℕ,
      ContinuousOn (fun p : ℝ × E ↦ iteratedFDeriv ℝ j (F p.1) p.2) (Icc a b ×ˢ univ))
    (γ₀ : Icc a b → E) (hγ₀ : Continuous γ₀) (k : ℕ) :
    ∃ δ > 0, ∃ M : ℝ, 0 ≤ M ∧ ∀ j ≤ k, ∀ r : Icc a b, ∀ y : E,
      dist y (γ₀ r) < δ → ‖iteratedFDeriv ℝ j (F r) y‖ ≤ M := by
  classical
  have hcov : ∀ τ : Icc a b, ∃ δ > 0, ∃ δγ > 0, ∃ C ≥ 0,
      (∀ j ≤ k, ∀ p : ℝ × E, p.1 ∈ Icc a b → dist p.1 (τ : ℝ) < δ → dist p.2 (γ₀ τ) < δ →
        ‖iteratedFDeriv ℝ j (F p.1) p.2‖ ≤ C) ∧
      (∀ r : Icc a b, dist (r : ℝ) (τ : ℝ) < δγ → dist (γ₀ r) (γ₀ τ) < δ / 2) := by
    intro τ
    have hc : ∀ j ≤ k, ∃ δ > 0, ∀ p : ℝ × E, p.1 ∈ Icc a b →
        dist p ((τ : ℝ), γ₀ τ) < δ →
          ‖iteratedFDeriv ℝ j (F p.1) p.2‖ ≤ ‖iteratedFDeriv ℝ j (F τ) (γ₀ τ)‖ + 1 := by
      intro j _
      obtain ⟨δ, hδ, hbd⟩ := Metric.continuousWithinAt_iff.mp
        ((hF_iter j) ((τ : ℝ), γ₀ τ) ⟨τ.2, mem_univ _⟩) 1 one_pos
      refine ⟨δ, hδ, fun p hp hdist ↦ ?_⟩
      have hlt := hbd ⟨hp, mem_univ _⟩ hdist
      rw [dist_eq_norm] at hlt
      linarith [norm_sub_norm_le (iteratedFDeriv ℝ j (F p.1) p.2) (iteratedFDeriv ℝ j (F τ) (γ₀ τ))]
    choose δj hδj hj using fun j : Fin (k + 1) ↦ hc j.1 (Nat.lt_succ_iff.mp j.2)
    let δ := Finset.univ.inf' Finset.univ_nonempty (fun j : Fin (k + 1) ↦ δj j)
    have hδpos : 0 < δ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ hδj j
    let C := Finset.univ.sup' Finset.univ_nonempty
      (fun j : Fin (k + 1) ↦ ‖iteratedFDeriv ℝ j.1 (F τ) (γ₀ τ)‖ + 1)
    obtain ⟨δγ, hδγ, hγbd⟩ := Metric.continuousAt_iff.mp
      (hγ₀.continuousAt (x := τ)) (δ / 2) (half_pos hδpos)
    refine ⟨δ, hδpos, δγ, hδγ, C,
      le_trans (by positivity) (Finset.le_sup' (f := fun j : Fin (k + 1) ↦
        ‖iteratedFDeriv ℝ j.1 (F τ) (γ₀ τ)‖ + 1) (Finset.mem_univ ⟨0, Nat.zero_lt_succ k⟩)),
      ⟨fun j hjk p hp hr hy ↦ ?_, fun r hr ↦ hγbd (by simpa [Subtype.dist_eq] using hr)⟩⟩
    have hδle : δ ≤ δj ⟨j, Nat.lt_succ_of_le hjk⟩ :=
      Finset.inf'_le (f := fun j : Fin (k + 1) ↦ δj j) (Finset.mem_univ ⟨j, Nat.lt_succ_of_le hjk⟩)
    have hCle : ‖iteratedFDeriv ℝ j (F τ) (γ₀ τ)‖ + 1 ≤ C :=
      Finset.le_sup' (f := fun j : Fin (k + 1) ↦ ‖iteratedFDeriv ℝ j.1 (F τ) (γ₀ τ)‖ + 1)
        (Finset.mem_univ ⟨j, Nat.lt_succ_of_le hjk⟩)
    exact (hj ⟨j, Nat.lt_succ_of_le hjk⟩ p hp ((max_lt hr hy).trans_le hδle)).trans hCle
  choose δτ hδτ δγ hδγ Cτ hCτ0 hτ hγ_cont using hcov
  have hopen : Icc a b ⊆ ⋃ τ : Icc a b, ball (τ : ℝ) (min (δτ τ / 2) (δγ τ)) := fun r hr ↦
    mem_iUnion.mpr ⟨⟨r, hr⟩, Metric.mem_ball_self (lt_min (half_pos (hδτ ⟨r, hr⟩)) (hδγ ⟨r, hr⟩))⟩
  obtain ⟨s, hs⟩ := isCompact_Icc.elim_finite_subcover
    (fun τ : Icc a b ↦ ball (τ : ℝ) (min (δτ τ / 2) (δγ τ))) (fun _ ↦ isOpen_ball) hopen
  have hs_ne : s.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have ha := hs (left_mem_Icc.mpr hab)
    simp [h] at ha
  let δ := s.inf' hs_ne (fun τ ↦ δτ τ / 2)
  let M := s.sup' hs_ne Cτ
  refine ⟨δ, (Finset.lt_inf'_iff hs_ne).mpr fun τ _ ↦ half_pos (hδτ τ),
    M, (hCτ0 _).trans (Finset.le_sup' Cτ hs_ne.choose_spec), fun j hjk r y hy ↦ ?_⟩
  obtain ⟨τ, hτs, hτball⟩ := mem_iUnion₂.mp (hs r.2)
  have hδle : δ ≤ δτ τ / 2 := Finset.inf'_le (fun τ ↦ δτ τ / 2) hτs
  have hr_ball : dist (r : ℝ) (τ : ℝ) < min (δτ τ / 2) (δγ τ) := Metric.mem_ball.mp hτball
  have hr_dist : dist (r : ℝ) (τ : ℝ) < δτ τ :=
    (hr_ball.trans_le (min_le_left _ _)).trans (half_lt_self (hδτ τ))
  have hγ_dist : dist (γ₀ r) (γ₀ τ) < δτ τ / 2 :=
    hγ_cont τ r (hr_ball.trans_le (min_le_right _ _))
  have hy_dist : dist y (γ₀ τ) < δτ τ := by
    calc dist y (γ₀ τ) ≤ dist y (γ₀ r) + dist (γ₀ r) (γ₀ τ) := dist_triangle _ _ _
      _ < δ + δτ τ / 2 := add_lt_add hy hγ_dist
      _ ≤ δτ τ / 2 + δτ τ / 2 := by gcongr
      _ = δτ τ := add_halves _
  exact (hτ τ j hjk ((r : ℝ), y) r.2 hr_dist hy_dist).trans (Finset.le_sup' Cτ hτs)

private lemma norm_iteratedFDeriv_comp_sub_self_le {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Gu : Type u} [NormedAddCommGroup Gu] [NormedSpace ℝ Gu]
      {u : E → Gu} {h : E → E} {x : E} {M_u D η : ℝ},
      0 ≤ M_u → 1 ≤ D → 0 ≤ η → ContDiff ℝ ∞ u → ContDiff ℝ ∞ h →
      (∀ j ≤ k, ‖iteratedFDeriv ℝ j u (h x)‖ ≤ M_u) →
      (∀ q, 1 ≤ q → q ≤ k → ‖iteratedFDeriv ℝ q h x‖ ≤ D ^ q) →
      (∀ q, 1 ≤ q → q ≤ k → ‖iteratedFDeriv ℝ q (h - id) x‖ ≤ η) →
      ‖iteratedFDeriv ℝ k (u ∘ h) x - iteratedFDeriv ℝ k u (h x)‖ ≤ C * M_u * D ^ k * η := by
  induction k with
  | zero =>
    refine ⟨0, le_rfl, fun {Gu} _ _ {u h x M_u D η} _ _ _ _ _ _ _ _ ↦ ?_⟩
    rw [zero_mul, zero_mul, zero_mul, norm_le_zero_iff]
    ext v; simp [iteratedFDeriv_zero_apply]
  | succ m ih =>
    obtain ⟨C_m, hCm0, hCm⟩ := ih
    set R_m : ℝ := ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * (Nat.factorial i : ℝ)
    refine ⟨C_m + R_m, add_nonneg hCm0 (Finset.sum_nonneg fun _ _ ↦ by positivity), ?_⟩
    intro Gu _ _ u h x M_u D η hMu hD1 hη hu hh hu_bd hD_bd hη_bd
    have hu' : ContDiff ℝ ∞ (fderiv ℝ u) := hu.fderiv_right (m := (∞ : WithTop ℕ∞)) (by simp)
    have hh' : ContDiff ℝ ∞ (fderiv ℝ h) := hh.fderiv_right (m := (∞ : WithTop ℕ∞)) (by simp)
    have heq_curry : ‖iteratedFDeriv ℝ (m + 1) (u ∘ h) x - iteratedFDeriv ℝ (m + 1) u (h x)‖ =
        ‖iteratedFDeriv ℝ m (fderiv ℝ (u ∘ h)) x - iteratedFDeriv ℝ m (fderiv ℝ u) (h x)‖ := by
      rw [← (continuousMultilinearCurryRightEquiv' ℝ m E Gu).norm_map, LinearIsometryEquiv.map_sub]
      simp only [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply,
        LinearIsometryEquiv.apply_symm_apply]
    have hfderiv_split : fderiv ℝ (u ∘ h) =
        (fun y ↦ fderiv ℝ u (h y)) +
        (fun y ↦ (ContinuousLinearMap.compL ℝ E E Gu)
          (fderiv ℝ u (h y)) (fderiv ℝ h y - ContinuousLinearMap.id ℝ E)) := by
      ext y v
      simp [fderiv_comp y (hu.differentiable (by simp) _) (hh.differentiable (by simp) y)]
    have h1_cd : ContDiff ℝ ∞ (fun y ↦ fderiv ℝ u (h y)) := hu'.comp hh
    have h2_cd : ContDiff ℝ ∞ (fun y ↦ fderiv ℝ h y - ContinuousLinearMap.id ℝ E) :=
      hh'.sub contDiff_const
    have hadd : iteratedFDeriv ℝ m (fderiv ℝ (u ∘ h)) x =
        iteratedFDeriv ℝ m (fun y ↦ fderiv ℝ u (h y)) x +
        iteratedFDeriv ℝ m (fun y ↦ (ContinuousLinearMap.compL ℝ E E Gu)
          (fderiv ℝ u (h y)) (fderiv ℝ h y - ContinuousLinearMap.id ℝ E)) x := by
      have hclm : ContDiff ℝ ∞ (fun y ↦ (ContinuousLinearMap.compL ℝ E E Gu)
          (fderiv ℝ u (h y)) (fderiv ℝ h y - ContinuousLinearMap.id ℝ E)) :=
        h1_cd.clm_comp h2_cd
      rw [hfderiv_split, iteratedFDeriv_add (h1_cd.of_le (by simp)) (hclm.of_le (by simp)),
        Pi.add_apply]
    have hterm1 : ‖iteratedFDeriv ℝ m (fun y ↦ fderiv ℝ u (h y)) x -
        iteratedFDeriv ℝ m (fderiv ℝ u) (h x)‖ ≤ C_m * M_u * D ^ m * η :=
      hCm hMu hD1 hη hu' hh
        (fun j hj ↦ by rw [norm_iteratedFDeriv_fderiv]; exact hu_bd (j + 1) (by omega))
        (fun q hq1 hqm ↦ hD_bd q hq1 (hqm.trans (Nat.le_succ m)))
        (fun q hq1 hqm ↦ hη_bd q hq1 (hqm.trans (Nat.le_succ m)))
    have hterm2 : ‖iteratedFDeriv ℝ m (fun y ↦ (ContinuousLinearMap.compL ℝ E E Gu)
        (fderiv ℝ u (h y)) (fderiv ℝ h y - ContinuousLinearMap.id ℝ E)) x‖ ≤
        R_m * M_u * D ^ (m + 1) * η := by
      have hbil := (ContinuousLinearMap.compL ℝ E E Gu).norm_iteratedFDeriv_le_of_bilinear_of_le_one
        (n := m) (h1_cd.of_le (by simp)) (h2_cd.of_le (by simp)) x le_rfl
        (ContinuousLinearMap.norm_compL_le ℝ E E Gu)
      refine hbil.trans ?_
      have hsum : ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) *
          ‖iteratedFDeriv ℝ i (fun y ↦ fderiv ℝ u (h y)) x‖ *
          ‖iteratedFDeriv ℝ (m - i) (fun y ↦ fderiv ℝ h y - ContinuousLinearMap.id ℝ E) x‖ ≤
          ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * (Nat.factorial i * M_u * D ^ i) * η := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hAi : ‖iteratedFDeriv ℝ i (fun y ↦ fderiv ℝ u (h y)) x‖ ≤
            (Nat.factorial i : ℝ) * M_u * D ^ i :=
          norm_iteratedFDeriv_comp_le hu' hh (by simp) x
            (fun q hq ↦ by rw [norm_iteratedFDeriv_fderiv]; exact hu_bd (q + 1) (by omega))
            (fun q hq1 hqi ↦ hD_bd q hq1 (hqi.trans (him.trans (Nat.le_succ m))))
        have hBi : ‖iteratedFDeriv ℝ (m - i)
            (fun y ↦ fderiv ℝ h y - ContinuousLinearMap.id ℝ E) x‖ ≤ η := by
          have hid : (fun y ↦ fderiv ℝ h y - ContinuousLinearMap.id ℝ E) = fderiv ℝ (h - id) := by
            ext y v; simp [fderiv_sub (hh.differentiable (by simp) y) differentiableAt_id]
          rw [hid, norm_iteratedFDeriv_fderiv]
          exact hη_bd (m - i + 1) (by omega) (by omega)
        gcongr
      refine hsum.trans ?_
      have hD_pow : ∀ i ∈ Finset.range (m + 1), D ^ i ≤ D ^ (m + 1) := fun i hi ↦
        pow_le_pow_right₀ hD1 (by have := Finset.mem_range.mp hi; omega)
      calc ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * (Nat.factorial i * M_u * D ^ i) * η
          ≤ ∑ i ∈ Finset.range (m + 1),
              (m.choose i : ℝ) * (Nat.factorial i * M_u * D ^ (m + 1)) * η := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hD_pow i hi) (by positivity)) (by positivity)) hη
        _ = R_m * M_u * D ^ (m + 1) * η := by
            simp only [R_m, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hD_m : D ^ m ≤ D ^ (m + 1) := pow_le_pow_right₀ hD1 (Nat.le_succ m)
    rw [heq_curry, hadd, add_sub_right_comm, add_comm (iteratedFDeriv ℝ m _ x - _)]
    calc ‖iteratedFDeriv ℝ m (fun y ↦ (ContinuousLinearMap.compL ℝ E E Gu)
            (fderiv ℝ u (h y)) (fderiv ℝ h y - ContinuousLinearMap.id ℝ E)) x +
            (iteratedFDeriv ℝ m (fun y ↦ fderiv ℝ u (h y)) x -
              iteratedFDeriv ℝ m (fderiv ℝ u) (h x))‖
        ≤ ‖iteratedFDeriv ℝ m (fun y ↦ (ContinuousLinearMap.compL ℝ E E Gu)
              (fderiv ℝ u (h y)) (fderiv ℝ h y - ContinuousLinearMap.id ℝ E)) x‖ +
            ‖iteratedFDeriv ℝ m (fun y ↦ fderiv ℝ u (h y)) x -
              iteratedFDeriv ℝ m (fderiv ℝ u) (h x)‖ := norm_add_le _ _
      _ ≤ R_m * M_u * D ^ (m + 1) * η + C_m * M_u * D ^ m * η := add_le_add hterm2 hterm1
      _ ≤ R_m * M_u * D ^ (m + 1) * η + C_m * M_u * D ^ (m + 1) * η := by gcongr
      _ = (C_m + R_m) * M_u * D ^ (m + 1) * η := by ring

/-- Joint continuity of the backward characteristic flow derivatives
`(t, x) ↦ iteratedFDeriv ℝ k (fun y ↦ ODE.nonautFlow F a b t y t₁) x` on `[a, b] × E`. -/
theorem continuousOn_iteratedFDeriv_nonautFlow_backward {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {F : ℝ → E → E} {a b K t₁ : ℝ}
    (ht₁ : t₁ ∈ Icc a b)
    (hF_smooth : ∀ τ ∈ Icc a b, ContDiff ℝ ∞ (F τ))
    (hF_iter : ∀ j : ℕ,
      ContinuousOn (fun p : ℝ × E ↦ iteratedFDeriv ℝ j (F p.1) p.2) (Icc a b ×ˢ univ))
    (hF_lip : ∀ τ ∈ Icc a b, ∀ x y, ‖F τ x - F τ y‖ ≤ K * ‖x - y‖) (k : ℕ) :
    ContinuousOn
      (fun p : ℝ × E ↦ iteratedFDeriv ℝ k (fun y : E ↦ ODE.nonautFlow F a b p.1 y t₁) p.2)
      (Icc a b ×ˢ univ) := by
  have hF_cont : ContinuousOn (uncurry F) (Icc a b ×ˢ univ) := by
    have hfun : uncurry F = (continuousMultilinearCurryFin0 ℝ E E) ∘
        (fun p : ℝ × E ↦ iteratedFDeriv ℝ 0 (F p.1) p.2) := by
      ext p; simp [uncurry, continuousMultilinearCurryFin0_apply]
    rw [hfun]; exact (continuousMultilinearCurryFin0 ℝ E E).continuous.comp_continuousOn (hF_iter 0)
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_continuousAt]
  rintro ⟨⟨t₀, x₀⟩, ht₀, _⟩
  have hab : a ≤ b := ht₀.1.trans ht₀.2
  have hK' : 0 ≤ max K 0 := le_max_right K 0
  have hF_lip' : ∀ τ ∈ Icc a b, ∀ x y, ‖F τ x - F τ y‖ ≤ max K 0 * ‖x - y‖ := fun τ hτ x y ↦
    (hF_lip τ hτ x y).trans (mul_le_mul_of_nonneg_right (le_max_left K 0) (norm_nonneg _))
  have hF_deriv : ∀ τ ∈ Icc a b, ∀ y, ‖fderiv ℝ (F τ) y‖ ≤ max K 0 := fun τ hτ y ↦
    (norm_fderiv_le_of_lipschitz ℝ (x₀ := y) (LipschitzWith.of_dist_le_mul (f := F τ) fun u v ↦ by
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hK']
      exact hF_lip' τ hτ u v)).trans_eq (Real.coe_toNNReal _ hK')
  let γ₀ : Icc a b → E := fun r ↦ ODE.nonautFlow F a b t₀ x₀ r
  have hγ₀ : Continuous γ₀ :=
    (ODE.continuousOn_nonautFlow ht₀ hF_cont hF_lip x₀).comp_continuous continuous_subtype_val
      fun r ↦ r.2
  obtain ⟨δ_nbhd, hδ_nbhd, M_loc, hM_loc0, hM_loc⟩ :=
    continuousOn_iteratedFDeriv_comp_uniform_bound hab hF_iter γ₀ hγ₀ k
  obtain ⟨M_F0, hM_F0⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hF_cont.comp (continuousOn_id.prodMk (continuousOn_const (c := (0 : E))))
      fun r hr ↦ ⟨hr, mem_univ _⟩)
  have hM_F0' : ∀ τ ∈ Icc a b, ‖F τ 0‖ ≤ max M_F0 0 := fun τ hτ ↦
    (by simpa using hM_F0 τ hτ : ‖F τ 0‖ ≤ M_F0).trans (le_max_left M_F0 0)
  let K_lip := max K 0
  let C_exp := Real.exp (K_lip * (b - a))
  have hC_exp : 0 < C_exp := Real.exp_pos _
  let R_x := (‖x₀‖ + 1 + max M_F0 0 * (b - a)) * C_exp
  let C_vel := max M_F0 0 + K_lip * R_x
  have hC_vel0 : 0 ≤ C_vel := by positivity
  have hvel : ∀ t ∈ Icc a b, ∀ x : E, dist x x₀ < 1 → ∀ s ∈ Icc a b,
      ‖F s (ODE.nonautFlow F a b t x s)‖ ≤ C_vel := by
    intro t ht x hx s hs
    have hnorm := norm_nonautFlow_le hK' (le_max_right M_F0 0) ht hs hF_cont hF_lip' hM_F0' x
    have hx_norm : ‖x‖ ≤ ‖x₀‖ + 1 := by
      rw [dist_eq_norm] at hx; linarith [norm_sub_norm_le x x₀]
    have habs : |s - t| ≤ b - a := by rw [abs_le]; constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
    have hexp : Real.exp (K_lip * |s - t|) ≤ C_exp :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left habs hK')
    have hflow_le : ‖ODE.nonautFlow F a b t x s‖ ≤ R_x := by
      refine hnorm.trans ?_
      have hba : 0 ≤ b - a := sub_nonneg.mpr hab
      calc (‖x‖ + max M_F0 0 * |s - t|) * Real.exp (K_lip * |s - t|)
          ≤ (‖x₀‖ + 1 + max M_F0 0 * (b - a)) * C_exp := by gcongr
        _ = R_x := rfl
    calc ‖F s (ODE.nonautFlow F a b t x s)‖
        = ‖(F s (ODE.nonautFlow F a b t x s) - F s 0) + F s 0‖ := by simp
      _ ≤ ‖F s (ODE.nonautFlow F a b t x s) - F s 0‖ + ‖F s 0‖ := norm_add_le _ _
      _ ≤ K_lip * ‖ODE.nonautFlow F a b t x s‖ + max M_F0 0 :=
          add_le_add (by simpa using hF_lip' s hs (ODE.nonautFlow F a b t x s) 0) (hM_F0' s hs)
      _ ≤ K_lip * R_x + max M_F0 0 := by gcongr
      _ = C_vel := by ring
  have hht_close : ∀ t ∈ Icc a b, ∀ x : E, dist x x₀ < 1 →
      dist (ODE.nonautFlow F a b t x t₀) x₀ ≤ dist x x₀ + |t - t₀| * C_vel := by
    intro t ht x hx
    have hdiff : ODE.nonautFlow F a b t x t₀ - x =
        ∫ s in t..t₀, F s (ODE.nonautFlow F a b t x s) := by
      rw [ODE.nonautFlow_eq_integral ht hF_cont hF_lip x ht₀, add_sub_cancel_left]
    have hint : ‖ODE.nonautFlow F a b t x t₀ - x‖ ≤ |t - t₀| * C_vel := by
      rw [hdiff]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := C_vel)
        fun s hs ↦ ?_).trans_eq (by rw [abs_sub_comm, mul_comm])
      exact hvel t ht x hx s (uIcc_subset_Icc ht ht₀ (uIoc_subset_uIcc hs))
    calc dist (ODE.nonautFlow F a b t x t₀) x₀
        ≤ dist (ODE.nonautFlow F a b t x t₀) x + dist x x₀ := dist_triangle _ _ _
      _ ≤ |t - t₀| * C_vel + dist x x₀ := by rw [dist_eq_norm]; gcongr
      _ = dist x x₀ + |t - t₀| * C_vel := by ring
  let u : E → E := fun y ↦ ODE.nonautFlow F a b t₀ y t₁
  have hu_cd : ContDiff ℝ ∞ u :=
    ODE.contDiff_infty_nonautFlow ht₀ ht₁ hF_smooth hF_iter hF_deriv
  rw [Metric.continuousAt_iff']; intro ε hε
  obtain ⟨δ_u, hδ_u, hδ_u_bd⟩ := Metric.continuousAt_iff.mp
    ((hu_cd.continuous_iteratedFDeriv (m := k) (by simp)).continuousAt (x := x₀))
    (ε / 2) (half_pos hε)
  let M_u : ℝ := (Finset.univ.sup' Finset.univ_nonempty
    (fun j : Fin (k + 1) ↦ ‖iteratedFDeriv ℝ j.1 u x₀‖)) + 1
  have hM_u0 : 0 ≤ M_u := add_nonneg
    ((norm_nonneg _).trans (Finset.le_sup' (f := fun j : Fin (k + 1) ↦ ‖iteratedFDeriv ℝ j.1 u x₀‖)
      (Finset.mem_univ (⟨0, Nat.zero_lt_succ k⟩ : Fin (k + 1))))) zero_le_one
  have hu_nbhd : ∀ j ≤ k, ∃ δ > 0, ∀ y, dist y x₀ < δ → ‖iteratedFDeriv ℝ j u y‖ ≤ M_u := by
    intro j hj
    obtain ⟨δ, hδ, hbd⟩ := Metric.continuousAt_iff.mp
      ((hu_cd.continuous_iteratedFDeriv (m := j) (by simp)).continuousAt (x := x₀)) 1 one_pos
    refine ⟨δ, hδ, fun y hy ↦ ?_⟩
    have hlt := hbd hy
    rw [dist_eq_norm] at hlt
    have hle : ‖iteratedFDeriv ℝ j u x₀‖ + 1 ≤ M_u :=
      add_le_add (Finset.le_sup' (f := fun j : Fin (k + 1) ↦ ‖iteratedFDeriv ℝ j.1 u x₀‖)
        (Finset.mem_univ (⟨j, Nat.lt_succ_of_le hj⟩ : Fin (k + 1)))) le_rfl
    linarith [norm_sub_norm_le (iteratedFDeriv ℝ j u y) (iteratedFDeriv ℝ j u x₀)]
  choose δ_uj hδ_uj h_uj using fun j : Fin (k + 1) ↦ hu_nbhd j.1 (Nat.lt_succ_iff.mp j.2)
  let δ_uM := min δ_u (Finset.univ.inf' Finset.univ_nonempty δ_uj)
  have hδ_uM : 0 < δ_uM :=
    lt_min hδ_u ((Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ hδ_uj j)
  let D : ℝ := max 1 (flowDerivBound (max k 1) M_loc (b - a) *
    Real.exp (((max k 1 : ℕ) : ℝ) ^ 2 * K_lip * (b - a)))
  have hD1 : 1 ≤ D := le_max_left _ _
  let C_comp : ℝ := (Nat.factorial k : ℝ) * M_loc * D ^ k +
    (∑ j ∈ Finset.range (k + 1), (Nat.factorial j : ℝ) * M_loc * D ^ j)
  obtain ⟨C_diff, hC_diff0, hC_diff⟩ := norm_iteratedFDeriv_comp_sub_self_le (E := E) k
  let C_tot : ℝ := C_diff * M_u * D ^ k * (max C_comp 1)
  let δ_req : ℝ := min 1 (min (δ_nbhd / (4 * C_exp * (C_vel + 1))) (δ_uM / (2 * (C_vel + 1))))
  let δ_t_eps : ℝ := ε / (2 * (C_tot + 1))
  let δ := min δ_req δ_t_eps
  rw [Metric.eventually_nhds_iff]
  refine ⟨δ, lt_min (lt_min one_pos (lt_min (by positivity) (by positivity))) (by positivity), ?_⟩
  rintro ⟨⟨t, x⟩, ht, _⟩ hdist
  have ht_dist : |t - t₀| < δ := by
    simpa [Subtype.dist_eq, Prod.dist_eq, Real.dist_eq] using hdist.trans_le' (le_max_left _ _)
  have hx_dist : dist x x₀ < δ := by
    simpa [Subtype.dist_eq, Prod.dist_eq] using hdist.trans_le' (le_max_right _ _)
  have hx_1 : dist x x₀ < 1 := hx_dist.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hht_x0 : dist (ODE.nonautFlow F a b t x t₀) x₀ < δ_uM := by
    refine (hht_close t ht x hx_1).trans_lt ?_
    have h1 : dist x x₀ < δ_uM / (2 * (C_vel + 1)) :=
      hx_dist.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have h2 : |t - t₀| < δ_uM / (2 * (C_vel + 1)) :=
      ht_dist.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hcv1 : 0 < C_vel + 1 := by positivity
    calc dist x x₀ + |t - t₀| * C_vel
        ≤ dist x x₀ + |t - t₀| * (C_vel + 1) := by gcongr; linarith
      _ < δ_uM / (2 * (C_vel + 1)) + δ_uM / (2 * (C_vel + 1)) * (C_vel + 1) := by gcongr
      _ ≤ δ_uM / 2 + δ_uM / 2 := by
          have hle1 : δ_uM / (2 * (C_vel + 1)) ≤ δ_uM / 2 :=
            div_le_div_of_nonneg_left hδ_uM.le two_pos (by linarith)
          have heq2 : δ_uM / (2 * (C_vel + 1)) * (C_vel + 1) = δ_uM / 2 := by
            field_simp [hcv1.ne']
          linarith
      _ = δ_uM := add_halves _
  have h_nbhd : ∀ r : Icc a b, dist (ODE.nonautFlow F a b t x r) (γ₀ r) < δ_nbhd := by
    intro r
    have hdist_r := ODE.dist_nonautFlow_self_le ht₀ r.2 hF_cont hF_lip'
      (ODE.nonautFlow F a b t x t₀) x₀
    rw [ODE.nonautFlow_comp ht ht₀ r.2 hF_cont hF_lip x] at hdist_r
    have hexp_le : Real.exp (K_lip * |r - t₀|) ≤ C_exp := Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left
        (by rw [abs_le]; constructor <;> linarith [r.2.1, r.2.2, ht₀.1, ht₀.2]) hK')
    have h1 : dist (ODE.nonautFlow F a b t x t₀) x₀ < δ_nbhd / (2 * C_exp) := by
      refine (hht_close t ht x hx_1).trans_lt ?_
      have hx2 : dist x x₀ < δ_nbhd / (4 * C_exp * (C_vel + 1)) :=
        hx_dist.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      have ht2 : |t - t₀| < δ_nbhd / (4 * C_exp * (C_vel + 1)) :=
        ht_dist.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      have hcv1 : 0 < C_vel + 1 := by positivity
      have hle1 : δ_nbhd / (4 * C_exp * (C_vel + 1)) ≤ δ_nbhd / (4 * C_exp) :=
        div_le_div_of_nonneg_left hδ_nbhd.le (by positivity)
          (le_mul_of_one_le_right (by positivity) (by linarith))
      have heq2 : δ_nbhd / (4 * C_exp * (C_vel + 1)) * (C_vel + 1) = δ_nbhd / (4 * C_exp) := by
        field_simp [hC_exp.ne', hcv1.ne']
      calc dist x x₀ + |t - t₀| * C_vel
          ≤ dist x x₀ + |t - t₀| * (C_vel + 1) := by gcongr; linarith
        _ < δ_nbhd / (4 * C_exp * (C_vel + 1)) +
              δ_nbhd / (4 * C_exp * (C_vel + 1)) * (C_vel + 1) := by gcongr
        _ ≤ δ_nbhd / (4 * C_exp) + δ_nbhd / (4 * C_exp) := by linarith
        _ = δ_nbhd / (2 * C_exp) := by ring
    exact (hdist_r.trans (mul_le_mul_of_nonneg_left hexp_le dist_nonneg)).trans_lt
      (by
        calc dist (ODE.nonautFlow F a b t x t₀) x₀ * C_exp
            < (δ_nbhd / (2 * C_exp)) * C_exp := mul_lt_mul_of_pos_right h1 hC_exp
          _ = δ_nbhd / 2 := by field_simp [hC_exp.ne']
          _ < δ_nbhd := half_lt_self hδ_nbhd)
  let h_t : E → E := fun y ↦ ODE.nonautFlow F a b t y t₀
  have hh_cd : ContDiff ℝ ∞ h_t := ODE.contDiff_infty_nonautFlow ht ht₀ hF_smooth hF_iter hF_deriv
  have hflow_D : ∀ i, 1 ≤ i → i ≤ k → ∀ r ∈ Icc a b,
      ‖iteratedFDeriv ℝ i (fun y : E ↦ ODE.nonautFlow F a b t y r) x‖ ≤ D ^ i := by
    intro i hi1 hik r hr
    have hbd := norm_iteratedFDeriv_nonautFlow_le_flowDerivBound_at hK' hM_loc0 ht
      (by omega : 1 ≤ max k 1) hF_smooth hF_iter hF_deriv x
      (fun j hj1 _ τ hτ ↦ hM_loc j (by omega) ⟨τ, hτ⟩ _ (h_nbhd ⟨τ, hτ⟩))
      i hi1 (hik.trans (le_max_left k 1)) r hr
    have habs : |r - t| ≤ b - a := by
      rw [abs_le]; constructor <;> linarith [hr.1, hr.2, ht.1, ht.2]
    have hpow : D ≤ D ^ i := by simpa only [pow_one] using pow_le_pow_right₀ hD1 hi1
    refine hbd.trans (le_trans ?_ hpow)
    refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
      (zero_le_one.trans (one_le_flowDerivBound (by omega)))) (le_max_right _ _)
    have hile : (i : ℝ) ≤ (max k 1 : ℕ) := by exact_mod_cast (hik.trans (le_max_left k 1))
    have h_step : (i : ℝ) ^ 2 * K_lip * |r - t| ≤ ((max k 1 : ℕ) : ℝ) ^ 2 * K_lip * (b - a) := by
      gcongr
    exact h_step
  have hD_bd : ∀ q, 1 ≤ q → q ≤ k → ‖iteratedFDeriv ℝ q h_t x‖ ≤ D ^ q :=
    fun q hq1 hqk ↦ hflow_D q hq1 hqk t₀ ht₀
  have hη_bd : ∀ q, 1 ≤ q → q ≤ k →
      ‖iteratedFDeriv ℝ q (h_t - id) x‖ ≤ |t - t₀| * max C_comp 1 := by
    intro q hq1 hqk
    refine ContinuousMultilinearMap.opNorm_le_bound
      (mul_nonneg (abs_nonneg _) (by positivity)) fun v ↦ ?_
    have hint_eq : iteratedFDeriv ℝ q (h_t - id) x v =
        ∫ r in t..t₀, iteratedFDeriv ℝ q (fun y ↦ F r (ODE.nonautFlow F a b t y r)) x v := by
      have hid : iteratedFDeriv ℝ q (id : E → E) x v = if q = 1 then v ⟨0, hq1⟩ else 0 := by
        rcases eq_or_lt_of_le hq1 with rfl | hq2
        · simp [iteratedFDeriv_one_apply]
        · obtain ⟨m, hm⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
          subst hm
          rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply]
          have hfid : fderiv ℝ (id : E → E) = fun _ ↦ ContinuousLinearMap.id ℝ E := by
            ext z w; simp
          rw [hfid, iteratedFDeriv_const_of_ne (by omega : m ≠ 0), Pi.zero_apply, map_zero,
            zero_apply]
          simp [show m ≠ 0 by omega]
      rw [iteratedFDeriv_sub (hh_cd.of_le (by simp)) (contDiff_id (n := q)),
        Pi.sub_apply, sub_apply, hid]
      exact iteratedFDeriv_nonautFlow_eq_integral ht ht₀ hF_smooth hF_iter hF_lip hq1 x v
    rw [hint_eq]
    have hbd_int : ∀ r ∈ uIoc t t₀,
        ‖iteratedFDeriv ℝ q (fun y ↦ F r (ODE.nonautFlow F a b t y r)) x v‖ ≤
          max C_comp 1 * ∏ i : Fin q, ‖v i‖ := fun r hr ↦ by
      have hr_mem : r ∈ Icc a b := uIcc_subset_Icc ht ht₀ (uIoc_subset_uIcc hr)
      have hcomp_le := norm_iteratedFDeriv_comp_le (hF_smooth r hr_mem)
        (ODE.contDiff_infty_nonautFlow ht hr_mem hF_smooth hF_iter hF_deriv) (by simp) x
        (C := M_loc) (D := D)
        (fun j hj ↦ hM_loc j (hj.trans hqk) ⟨r, hr_mem⟩ _ (h_nbhd ⟨r, hr_mem⟩))
        (fun i hi1 hiq ↦ hflow_D i hi1 (hiq.trans hqk) r hr_mem)
      have hle_tot : (q.factorial : ℝ) * M_loc * D ^ q ≤ C_comp := by
        have hmem : q ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hqk)
        have hsingle := Finset.single_le_sum (f := fun j ↦ (j.factorial : ℝ) * M_loc * D ^ j)
          (fun _ _ ↦ by positivity) hmem
        exact hsingle.trans (le_add_of_nonneg_left (by positivity))
      exact ((ContinuousMultilinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hcomp_le.trans (hle_tot.trans (le_max_left _ _)))
          (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)))
    exact (intervalIntegral.norm_integral_le_of_norm_le_const hbd_int).trans_eq
      (by rw [abs_sub_comm]; ring)
  have hu_bd : ∀ j ≤ k, ‖iteratedFDeriv ℝ j u (h_t x)‖ ≤ M_u := fun j hj ↦
    h_uj ⟨j, Nat.lt_succ_of_le hj⟩ (h_t x)
      (hht_x0.trans_le ((min_le_right _ _).trans (Finset.inf'_le δ_uj (Finset.mem_univ _))))
  have hdiff1 : ‖iteratedFDeriv ℝ k (fun y ↦ ODE.nonautFlow F a b t y t₁) x -
      iteratedFDeriv ℝ k u (h_t x)‖ < ε / 2 := by
    have hcomp_eq : (fun y ↦ ODE.nonautFlow F a b t y t₁) = u ∘ h_t := by
      ext y; exact (ODE.nonautFlow_comp ht ht₀ ht₁ hF_cont hF_lip y).symm
    rw [hcomp_eq]
    refine (hC_diff hM_u0 hD1 (mul_nonneg (abs_nonneg _) (by positivity)) hu_cd hh_cd hu_bd hD_bd
      hη_bd).trans_lt ?_
    have hlt : |t - t₀| * (C_tot + 1) < ε / 2 := by
      calc |t - t₀| * (C_tot + 1) < δ * (C_tot + 1) := by gcongr
        _ ≤ δ_t_eps * (C_tot + 1) := by gcongr; exact min_le_right _ _
        _ = ε / 2 := by dsimp only [δ_t_eps]; field_simp [(by positivity : C_tot + 1 ≠ 0)]
    calc C_diff * M_u * D ^ k * (|t - t₀| * max C_comp 1)
        = |t - t₀| * C_tot := by simp only [C_tot]; ring
      _ ≤ |t - t₀| * (C_tot + 1) := by gcongr; linarith
      _ < ε / 2 := hlt
  have hdiff2 : dist (iteratedFDeriv ℝ k u (h_t x)) (iteratedFDeriv ℝ k u x₀) < ε / 2 :=
    hδ_u_bd (hht_x0.trans_le (min_le_left _ _))
  have hdiff1' : dist (iteratedFDeriv ℝ k (fun y ↦ ODE.nonautFlow F a b t y t₁) x)
      (iteratedFDeriv ℝ k u (h_t x)) < ε / 2 := by
    rw [dist_eq_norm]; exact hdiff1
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add hdiff1' hdiff2).trans_eq (add_halves ε))

end BackwardJointContinuity

/-! ### 4c. Flow `C([0, T], C^∞)`-Moderateness and Compact-Support Specializations -/

section SmoothFlowModerateness

private lemma continuousOn_uncurry_of_iter0 {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {T : ℝ} {g : ℝ → E → F}
    (h0 : ContinuousOn (fun p : ℝ × E ↦ iteratedFDeriv ℝ 0 (g p.1) p.2) (Icc 0 T ×ˢ univ)) :
    ContinuousOn (uncurry g) (Icc 0 T ×ˢ univ) := by
  have hfun : uncurry g = (continuousMultilinearCurryFin0 ℝ E F) ∘
      (fun p : ℝ × E ↦ iteratedFDeriv ℝ 0 (g p.1) p.2) := by
    ext p; simp [uncurry, continuousMultilinearCurryFin0_apply]
  rw [hfun]; exact (continuousMultilinearCurryFin0 ℝ E F).continuous.comp_continuousOn h0

private lemma lip_of_fderiv_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T K : ℝ} {g : ℝ → E → E} (hg : ∀ t ∈ Icc 0 T, ContDiff ℝ ∞ (g t))
    (hjac : ∀ t ∈ Icc 0 T, ∀ y : E, ‖fderiv ℝ (g t) y‖ ≤ K) :
    ∀ t ∈ Icc 0 T, ∀ x y : E, ‖g t x - g t y‖ ≤ K * ‖x - y‖ := fun t ht x y ↦
  convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ (hg t ht).differentiable (by simp) z) (fun z _ ↦ hjac t ht z)
    (mem_univ y) (mem_univ x)

private lemma nonautFlow_compact_bounds {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {T : ℝ} (hT : 0 ≤ T) {F : ℝ → ℝ → E → E}
    (hF_smooth : IsModerateTimeSmoothNet T F)
    {c_jac : ℝ} (hc_jac : 0 < c_jac)
    (hF_jac : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T, ∀ y : E,
      ‖fderiv ℝ (F ε t) y‖ ≤ c_jac * (1 + |Real.log ε|))
    (hF_global : ∀ k : ℕ, 1 ≤ k → ∃ M : ℝ → ℝ, IsModerateNet M ∧
      (∀ ε ∈ Ioc (0 : ℝ) 1, 0 ≤ M ε) ∧
      ∀ j, 1 ≤ j → j ≤ k → ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T, ∀ y : E,
        ‖iteratedFDeriv ℝ j (F ε t) y‖ ≤ M ε)
    {a_fn b_fn : ℝ → ℝ} (ha : ∀ t ∈ Icc 0 T, a_fn t ∈ Icc 0 T)
    (hb : ∀ t ∈ Icc 0 T, b_fn t ∈ Icc 0 T) :
    ∀ K : Set E, IsCompact K → ∀ k : ℕ, ∃ N : ℕ, ∃ c > 0, ∀ ε ∈ Ioc (0 : ℝ) 1,
      ∀ t ∈ Icc 0 T, ∀ x ∈ K,
        ‖iteratedFDeriv ℝ k (fun y ↦ ODE.nonautFlow (F ε) 0 T (a_fn t) y (b_fn t)) x‖ ≤
          c * ε ^ (-(N : ℤ)) := by
  intro K hK k
  rcases k with _ | m
  · obtain ⟨R_K, hR_K⟩ := hK.isBounded.exists_norm_le
    obtain ⟨N₀, c₀, hc₀, hF0⟩ := hF_smooth.2 {0} isCompact_singleton 0
    have hM_mod : IsModerateNet (fun ε ↦ (max R_K 0 + c₀ * ε ^ (-(N₀ : ℤ)) * T) *
        Real.exp ((c_jac * T) * (1 + |Real.log ε|))) := by
      have hM₀ : IsModerateNet (fun ε ↦ c₀ * ε ^ (-(N₀ : ℤ)) * T) := by
        refine ⟨N₀, (c₀ + 1) * (T + 1), by positivity, fun ε hε ↦ ?_⟩
        rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hc₀.le (zpow_nonneg hε.1.le _)) hT)]
        have hle : c₀ * T ≤ (c₀ + 1) * (T + 1) := by nlinarith
        calc c₀ * ε ^ (-(N₀ : ℤ)) * T = (c₀ * T) * ε ^ (-(N₀ : ℤ)) := by ring
          _ ≤ (c₀ + 1) * (T + 1) * ε ^ (-(N₀ : ℤ)) :=
              mul_le_mul_of_nonneg_right hle (zpow_nonneg hε.1.le _)
      exact ((isModerateNet_const (max R_K 0)).add hM₀).mul
        (isModerateNet_exp_mul_one_add_abs_log (c_jac * T))
    obtain ⟨N, c, hc, hbd⟩ := hM_mod
    refine ⟨N, c, hc, fun ε hε t ht x hx ↦ ?_⟩
    have hKε : 0 ≤ c_jac * (1 + |Real.log ε|) :=
      mul_nonneg hc_jac.le (add_nonneg zero_le_one (abs_nonneg _))
    have hM₀ε : 0 ≤ c₀ * ε ^ (-(N₀ : ℤ)) := mul_nonneg hc₀.le (zpow_nonneg hε.1.le _)
    have hcont := continuousOn_uncurry_of_iter0 ((hF_smooth.1 ε hε).2 0)
    have hlip := lip_of_fderiv_le ((hF_smooth.1 ε hε).1) (hF_jac ε hε)
    have hzero : ∀ τ ∈ Icc 0 T, ‖F ε τ 0‖ ≤ c₀ * ε ^ (-(N₀ : ℤ)) := fun τ hτ ↦ by
      simpa only [norm_iteratedFDeriv_zero] using hF0 ε hε τ hτ 0 (mem_singleton 0)
    have hnorm := norm_nonautFlow_le hKε hM₀ε (ha t ht) (hb t ht) hcont hlip hzero x
    have habs : |b_fn t - a_fn t| ≤ T := by
      rw [abs_le]; constructor <;> linarith [(ha t ht).1, (ha t ht).2, (hb t ht).1, (hb t ht).2]
    have hx_le : ‖x‖ ≤ max R_K 0 := (hR_K x hx).trans (le_max_left _ _)
    have hexp : Real.exp (c_jac * (1 + |Real.log ε|) * |b_fn t - a_fn t|) ≤
        Real.exp ((c_jac * T) * (1 + |Real.log ε|)) :=
      Real.exp_le_exp.mpr (by
        rw [show (c_jac * T) * (1 + |Real.log ε|) = c_jac * (1 + |Real.log ε|) * T by ring]
        exact mul_le_mul_of_nonneg_left habs hKε)
    have hstep : (‖x‖ + c₀ * ε ^ (-(N₀ : ℤ)) * |b_fn t - a_fn t|) *
        Real.exp (c_jac * (1 + |Real.log ε|) * |b_fn t - a_fn t|) ≤
        (max R_K 0 + c₀ * ε ^ (-(N₀ : ℤ)) * T) * Real.exp ((c_jac * T) * (1 + |Real.log ε|)) :=
      mul_le_mul (add_le_add hx_le (mul_le_mul_of_nonneg_left habs hM₀ε)) hexp
        (Real.exp_pos _).le (add_nonneg (le_max_right _ _) (mul_nonneg hM₀ε hT))
    have hbdε := hbd ε hε
    rw [Real.norm_of_nonneg (mul_nonneg (add_nonneg (le_max_right _ _) (mul_nonneg hM₀ε hT))
      (Real.exp_pos _).le)] at hbdε
    rw [norm_iteratedFDeriv_zero]
    exact hnorm.trans (hstep.trans hbdε)
  · obtain ⟨M, hM_mod, hM0, hM_bd⟩ := hF_global (m + 1) (Nat.succ_pos m)
    have hprod_mod : IsModerateNet (fun ε ↦ flowDerivBound (m + 1) (M ε) T *
        Real.exp (((m + 1 : ℕ) : ℝ) ^ 2 * (c_jac * T) * (1 + |Real.log ε|))) :=
      (isModerateNet_flowDerivBound (m + 1) hM_mod hM0 hT).mul
        (isModerateNet_exp_mul_one_add_abs_log (((m + 1 : ℕ) : ℝ) ^ 2 * (c_jac * T)))
    obtain ⟨N, c, hc, hbd⟩ := hprod_mod
    refine ⟨N, c, hc, fun ε hε t ht x _ ↦ ?_⟩
    have hKε : 0 ≤ c_jac * (1 + |Real.log ε|) :=
      mul_nonneg hc_jac.le (add_nonneg zero_le_one (abs_nonneg _))
    have hnorm := norm_iteratedFDeriv_nonautFlow_le_flowDerivBound hKε (hM0 ε hε) (ha t ht)
      (Nat.succ_pos m) ((hF_smooth.1 ε hε).1) ((hF_smooth.1 ε hε).2) (hF_jac ε hε)
      (fun j hj1 hjm τ hτ y ↦ hM_bd j hj1 hjm ε hε τ hτ y) (hb t ht) x
    have habs : |b_fn t - a_fn t| ≤ T := by
      rw [abs_le]; constructor <;> linarith [(ha t ht).1, (ha t ht).2, (hb t ht).1, (hb t ht).2]
    have hpow_nn : 0 ≤ ((m + 1 : ℕ) : ℝ) ^ 2 := by positivity
    have hexp : Real.exp (((m + 1 : ℕ) : ℝ) ^ 2 * (c_jac * (1 + |Real.log ε|)) *
        |b_fn t - a_fn t|) ≤
        Real.exp (((m + 1 : ℕ) : ℝ) ^ 2 * (c_jac * T) * (1 + |Real.log ε|)) :=
      Real.exp_le_exp.mpr (by
        rw [show ((m + 1 : ℕ) : ℝ) ^ 2 * (c_jac * T) * (1 + |Real.log ε|) =
          ((m + 1 : ℕ) : ℝ) ^ 2 * (c_jac * (1 + |Real.log ε|)) * T by ring]
        exact mul_le_mul_of_nonneg_left habs (mul_nonneg hpow_nn hKε))
    have hA_nn : 0 ≤ flowDerivBound (m + 1) (M ε) T :=
      zero_le_one.trans (one_le_flowDerivBound (Nat.succ_pos m))
    have hbdε := hbd ε hε
    rw [Real.norm_of_nonneg (mul_nonneg hA_nn (Real.exp_pos _).le)] at hbdε
    rw [sub_zero] at hnorm
    exact hnorm.trans ((mul_le_mul_of_nonneg_left hexp hA_nn).trans hbdε)

/-- **Characteristic flow `C([0, T], C^∞)`-moderateness**: if `F` is `C([0, T], C^∞)`-moderate,
its spatial Jacobian satisfies a shifted-logarithmic `L^∞` bound, and its higher spatial
derivatives are bounded globally in `x` by moderate nets, then the forward characteristic flow
`(ε, t, x) ↦ ODE.nonautFlow (F ε) 0 T t₀ x t` is `C([0, T], C^∞)`-moderate. -/
theorem isModerateTimeSmoothNet_nonautFlow {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {T t₀ : ℝ} (hT : 0 ≤ T) (ht₀ : t₀ ∈ Icc 0 T) {F : ℝ → ℝ → E → E}
    (hF_smooth : IsModerateTimeSmoothNet T F)
    {c_jac : ℝ} (hc_jac : 0 < c_jac)
    (hF_jac : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T, ∀ y : E,
      ‖fderiv ℝ (F ε t) y‖ ≤ c_jac * (1 + |Real.log ε|))
    (hF_global : ∀ k : ℕ, 1 ≤ k → ∃ M : ℝ → ℝ, IsModerateNet M ∧
      (∀ ε ∈ Ioc (0 : ℝ) 1, 0 ≤ M ε) ∧
      ∀ j, 1 ≤ j → j ≤ k → ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T, ∀ y : E,
        ‖iteratedFDeriv ℝ j (F ε t) y‖ ≤ M ε) :
    IsModerateTimeSmoothNet T (fun ε t x ↦ ODE.nonautFlow (F ε) 0 T t₀ x t) :=
  ⟨fun ε hε ↦ ⟨fun _ ht ↦ ODE.contDiff_infty_nonautFlow ht₀ ht ((hF_smooth.1 ε hε).1)
      ((hF_smooth.1 ε hε).2) (hF_jac ε hε), fun k ↦ continuousOn_iteratedFDeriv_nonautFlow ht₀
      ((hF_smooth.1 ε hε).1) ((hF_smooth.1 ε hε).2)
      (lip_of_fderiv_le ((hF_smooth.1 ε hε).1) (hF_jac ε hε)) k⟩,
    nonautFlow_compact_bounds hT hF_smooth hc_jac hF_jac hF_global (fun _ _ ↦ ht₀) fun _ ht ↦ ht⟩

/-- **Space-time smooth characteristic flow moderateness**: specialization of
`isModerateTimeSmoothNet_nonautFlow` for `IsModerateSpaceTimeSmoothNet T F`. -/
theorem isModerateTimeSmoothNet_nonautFlow_of_spaceTimeSmooth {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {T t₀ : ℝ} (hT : 0 ≤ T) (ht₀ : t₀ ∈ Icc 0 T)
    {F : ℝ → ℝ → E → E} (hF_smooth : IsModerateSpaceTimeSmoothNet T F)
    {c_jac : ℝ} (hc_jac : 0 < c_jac)
    (hF_jac : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T, ∀ y : E,
      ‖fderiv ℝ (F ε t) y‖ ≤ c_jac * (1 + |Real.log ε|))
    (hF_global : ∀ k : ℕ, 1 ≤ k → ∃ M : ℝ → ℝ, IsModerateNet M ∧
      (∀ ε ∈ Ioc (0 : ℝ) 1, 0 ≤ M ε) ∧
      ∀ j, 1 ≤ j → j ≤ k → ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T, ∀ y : E,
        ‖iteratedFDeriv ℝ j (F ε t) y‖ ≤ M ε) :
    IsModerateTimeSmoothNet T (fun ε t x ↦ ODE.nonautFlow (F ε) 0 T t₀ x t) :=
  isModerateTimeSmoothNet_nonautFlow hT ht₀ hF_smooth.isModerateTimeSmoothNet hc_jac hF_jac
    hF_global

/-- **Backward characteristic flow `C([0, T], C^∞)`-moderateness**: under the hypotheses of
`isModerateTimeSmoothNet_nonautFlow`, the backward characteristic map
`(ε, t, x) ↦ ODE.nonautFlow (F ε) 0 T t x t₁` is `C([0, T], C^∞)`-moderate for any
`t₁ ∈ [0, T]`. -/
theorem isModerateTimeSmoothNet_nonautFlow_backward {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {T t₁ : ℝ} (hT : 0 ≤ T) (ht₁ : t₁ ∈ Icc 0 T)
    {F : ℝ → ℝ → E → E} (hF_smooth : IsModerateTimeSmoothNet T F)
    {c_jac : ℝ} (hc_jac : 0 < c_jac)
    (hF_jac : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T, ∀ y : E,
      ‖fderiv ℝ (F ε t) y‖ ≤ c_jac * (1 + |Real.log ε|))
    (hF_global : ∀ k : ℕ, 1 ≤ k → ∃ M : ℝ → ℝ, IsModerateNet M ∧
      (∀ ε ∈ Ioc (0 : ℝ) 1, 0 ≤ M ε) ∧
      ∀ j, 1 ≤ j → j ≤ k → ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T, ∀ y : E,
        ‖iteratedFDeriv ℝ j (F ε t) y‖ ≤ M ε) :
    IsModerateTimeSmoothNet T (fun ε t x ↦ ODE.nonautFlow (F ε) 0 T t x t₁) :=
  ⟨fun ε hε ↦ ⟨fun _ ht ↦ ODE.contDiff_infty_nonautFlow ht ht₁ ((hF_smooth.1 ε hε).1)
      ((hF_smooth.1 ε hε).2) (hF_jac ε hε),
    fun k ↦ continuousOn_iteratedFDeriv_nonautFlow_backward ht₁ ((hF_smooth.1 ε hε).1)
      ((hF_smooth.1 ε hε).2) (lip_of_fderiv_le ((hF_smooth.1 ε hε).1) (hF_jac ε hε)) k⟩,
    nonautFlow_compact_bounds hT hF_smooth hc_jac hF_jac hF_global (fun _ ht ↦ ht) fun _ _ ↦ ht₁⟩

private lemma global_bounds_of_tsupport_subset {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} {K₀ : Set E} (hK₀ : IsCompact K₀) {F : ℝ → ℝ → E → E}
    (hF_smooth : IsModerateTimeSmoothNet T F)
    (hsupp : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T, tsupport (F ε t) ⊆ K₀)
    {c_jac : ℝ} (hc_jac : 0 < c_jac)
    (hF_jac : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T, ∀ y ∈ K₀,
      ‖fderiv ℝ (F ε t) y‖ ≤ c_jac * (1 + |Real.log ε|)) :
    (∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T, ∀ y : E,
      ‖fderiv ℝ (F ε t) y‖ ≤ c_jac * (1 + |Real.log ε|)) ∧
    (∀ k : ℕ, 1 ≤ k → ∃ M : ℝ → ℝ, IsModerateNet M ∧ (∀ ε ∈ Ioc (0 : ℝ) 1, 0 ≤ M ε) ∧
      ∀ j, 1 ≤ j → j ≤ k → ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T, ∀ y : E,
        ‖iteratedFDeriv ℝ j (F ε t) y‖ ≤ M ε) := by
  classical
  refine ⟨fun ε hε t ht y ↦ ?_, fun k _ ↦ ?_⟩
  · by_cases hy : y ∈ K₀
    · exact hF_jac ε hε t ht y hy
    · have h0 : iteratedFDeriv ℝ 1 (F ε t) y = 0 :=
        notMem_support.mp fun h ↦ hy (hsupp ε hε t ht (support_iteratedFDeriv_subset 1 h))
      rw [← norm_iteratedFDeriv_one, h0, norm_zero]
      exact mul_nonneg hc_jac.le (add_nonneg zero_le_one (abs_nonneg _))
  · choose Nj cj hcj hbdj using fun j : Fin (k + 1) ↦ hF_smooth.2 K₀ hK₀ j.1
    let M : ℝ → ℝ := fun ε ↦ ∑ j : Fin (k + 1), cj j * ε ^ (-(Nj j : ℤ))
    have hM_mod : IsModerateNet M := (IsModerateNet.sum Finset.univ
        (v := fun j ε ↦ cj j * ε ^ (-(Nj j : ℤ))) fun j _ ↦
        ⟨Nj j, cj j, hcj j, fun ε hε ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (hcj j).le (zpow_nonneg hε.1.le _))]⟩).mono_norm
        fun ε _ ↦ by simp [M]
    refine ⟨M, hM_mod, fun ε hε ↦ Finset.sum_nonneg fun j _ ↦
        mul_nonneg (hcj j).le (zpow_nonneg hε.1.le _), fun j _ hjk ε hε t ht y ↦ ?_⟩
    by_cases hy : y ∈ K₀
    · exact (hbdj ⟨j, Nat.lt_succ_of_le hjk⟩ ε hε t ht y hy).trans
        (Finset.single_le_sum (f := fun i : Fin (k + 1) ↦ cj i * ε ^ (-(Nj i : ℤ)))
          (fun i _ ↦ mul_nonneg (hcj i).le (zpow_nonneg hε.1.le _))
          (Finset.mem_univ (⟨j, Nat.lt_succ_of_le hjk⟩ : Fin (k + 1))))
    · have h0 : iteratedFDeriv ℝ j (F ε t) y = 0 :=
        notMem_support.mp fun h ↦ hy (hsupp ε hε t ht (support_iteratedFDeriv_subset j h))
      rw [h0, norm_zero]
      exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hcj i).le (zpow_nonneg hε.1.le _)

/-- **Compactly supported forward characteristic flow moderateness**: when `F ε t` is supported
in a fixed compact set `K₀` for all `ε ∈ (0, 1]` and `t ∈ [0, T]`, `IsModerateTimeSmoothNet T F`
and a shifted-logarithmic Jacobian bound on `K₀` suffice for `C([0, T], C^∞)`-moderateness of the
forward characteristic flow. -/
theorem isModerateTimeSmoothNet_nonautFlow_of_tsupport_subset {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {T t₀ : ℝ} (hT : 0 ≤ T) (ht₀ : t₀ ∈ Icc 0 T)
    {K₀ : Set E} (hK₀ : IsCompact K₀) {F : ℝ → ℝ → E → E}
    (hF_smooth : IsModerateTimeSmoothNet T F)
    (hsupp : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T, tsupport (F ε t) ⊆ K₀)
    {c_jac : ℝ} (hc_jac : 0 < c_jac)
    (hF_jac : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T, ∀ y ∈ K₀,
      ‖fderiv ℝ (F ε t) y‖ ≤ c_jac * (1 + |Real.log ε|)) :
    IsModerateTimeSmoothNet T (fun ε t x ↦ ODE.nonautFlow (F ε) 0 T t₀ x t) :=
  let ⟨hjac, hglob⟩ := global_bounds_of_tsupport_subset hK₀ hF_smooth hsupp hc_jac hF_jac
  isModerateTimeSmoothNet_nonautFlow hT ht₀ hF_smooth hc_jac hjac hglob

/-- **Compactly supported backward characteristic flow moderateness**: compact-support
specialization of `isModerateTimeSmoothNet_nonautFlow_backward`. -/
theorem isModerateTimeSmoothNet_nonautFlow_backward_of_tsupport_subset {E : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {T t₁ : ℝ} (hT : 0 ≤ T)
    (ht₁ : t₁ ∈ Icc 0 T) {K₀ : Set E} (hK₀ : IsCompact K₀) {F : ℝ → ℝ → E → E}
    (hF_smooth : IsModerateTimeSmoothNet T F)
    (hsupp : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T, tsupport (F ε t) ⊆ K₀)
    {c_jac : ℝ} (hc_jac : 0 < c_jac)
    (hF_jac : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T, ∀ y ∈ K₀,
      ‖fderiv ℝ (F ε t) y‖ ≤ c_jac * (1 + |Real.log ε|)) :
    IsModerateTimeSmoothNet T (fun ε t x ↦ ODE.nonautFlow (F ε) 0 T t x t₁) :=
  let ⟨hjac, hglob⟩ := global_bounds_of_tsupport_subset hK₀ hF_smooth hsupp hc_jac hF_jac
  isModerateTimeSmoothNet_nonautFlow_backward hT ht₁ hF_smooth hc_jac hjac hglob

/-- **Euclidean `ℝⁿ` coordinate-derivative flow moderateness**: if `F` is
`C([0, T], C^∞)`-moderate on `ℝⁿ`, its first coordinate partial derivatives `∂_k F_j` are
shifted-logarithmically `L^∞`-moderate on `[0, T] × ℝⁿ`, and higher derivatives are globally
bounded by moderate nets, then the characteristic flow is `C([0, T], C^∞)`-moderate. -/
theorem isModerateTimeSmoothNet_nonautFlow_of_coordinateDeriv {n : ℕ} {T t₀ : ℝ} (hT : 0 ≤ T)
    (ht₀ : t₀ ∈ Icc 0 T) {F : ℝ → ℝ → CoordinateSpace n → CoordinateSpace n}
    (hF_smooth : IsModerateTimeSmoothNet T F)
    (hcoord : ∀ k j : Fin n,
      IsLogModerateOneAddTimeLInftyNet T
        (fun ε t x ↦ coordinateDeriv [k] (fun y ↦ F ε t y j) x))
    (hF_global : ∀ k : ℕ, 1 ≤ k → ∃ M : ℝ → ℝ, IsModerateNet M ∧
      (∀ ε ∈ Ioc (0 : ℝ) 1, 0 ≤ M ε) ∧
      ∀ j, 1 ≤ j → j ≤ k → ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T, ∀ y : CoordinateSpace n,
        ‖iteratedFDeriv ℝ j (F ε t) y‖ ≤ M ε) :
    IsModerateTimeSmoothNet T (fun ε t x ↦ ODE.nonautFlow (F ε) 0 T t₀ x t) := by
  obtain ⟨c_jac, hc_jac, hjac⟩ := isLogModerateOneAddTimeLInftyNet_fderiv_of_coordinateDeriv
    (fun ε hε t ht ↦ ((hF_smooth.1 ε hε).1 t ht).of_le (by simp)) hcoord
  exact isModerateTimeSmoothNet_nonautFlow hT ht₀ hF_smooth hc_jac hjac hF_global

end SmoothFlowModerateness

end VeryWeakSolution
