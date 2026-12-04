module

public import PaperLib.Probability.JumpDirichletHeatKernel.BoundaryUpper
public import PaperLib.Probability.JumpDirichletHeatKernel.ChainLower
public import PaperLib.Probability.JumpDirichletHeatKernel.SpectralEigenvalue

/-!
# Large-Time Intrinsic Ultracontractive Spectral Bounds on Bounded Connected $C^{1,\eta}$ Open Sets

Pure-proof under standard Lean axioms of Clause 4 of
`ProbabilityTheory.SatisfiesKimKimBoundaryBounds` for every
Euclidean pure-jump Hunt heat-kernel system `ProbabilityTheory.IsJumpHuntHeatKernel` in dimension
$d \ge 1$.

## Main results

* `exists_connected_short_chain`: on any connected $C^{1,\eta}$ open set $D \subseteq B(x_0, R)$,
  every $u, v \in D$ are linked by a bounded-length interior-ball chain with step size $\le 1/2$.
* `exists_c1Holder_fixedTime_twoSided`: uniform two-sided rank-one boundary-weighted bounds
  $A^{-1} w(x) w(y) \le p_D(t, x, y) \le A w(x) w(y)$ for all $t \in [T / 3, T]$.
* `exists_survival_contraction`: uniform exponential survival decay
  $\mathbb{P}_x(\tau_D > (n + 1) t_0) \le (1 - \delta)^{n + 1}$ via an exterior ball in $D^c$.
* `exists_c1Holder_largeTime_spectral`: Clause 4 of `SatisfiesKimKimBoundaryBounds`, proving
  $0 < \lambda_1^D(p_D)$ and `SatisfiesLargeTimeSpectralBounds` with uniform constant $c \ge 1$.
-/

@[expose] public section

open scoped ENNReal NNReal RealInnerProductSpace Topology
open MeasureTheory Set Filter PaperLib.ProbabilityTheory

namespace ProbabilityTheory

/-! ### 1. Elementary Radial, Boundary-Factor, Exterior-Ball, and Survival Helpers -/

section SpectralAux

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
  EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

private lemma dirichletBoundaryFactor_le_two_mul_of_third_le (hα : 0 < α)
    (D : Set (EuclideanSpace ℝ (Fin d))) {T t : ℝ} (hT : 0 < T) (ht : T / 3 ≤ t)
    (x : EuclideanSpace ℝ (Fin d)) :
    dirichletBoundaryFactor α D t x ≤ 2 * dirichletBoundaryFactor α D T x := by
  have h1 : dirichletBoundaryFactor α D t x ≤ dirichletBoundaryFactor α D (T / 3) x :=
    dirichletBoundaryFactor_anti_time hα D (by linarith) ht x
  have h2 : dirichletBoundaryFactor α D (T / 3) x ≤ dirichletBoundaryFactor α D (T / 4) x :=
    dirichletBoundaryFactor_anti_time hα D (by linarith) (by linarith) x
  have h3 : dirichletBoundaryFactor α D (T / 4) x ≤
      (2 : ℝ) ^ (1 / 2 : ℝ) * dirichletBoundaryFactor α D (T / 2) x := by
    rw [show T / 4 = (T / 2) / 2 by ring]
    exact dirichletBoundaryFactor_half_le hα D (half_pos hT) x
  have h4 : dirichletBoundaryFactor α D (T / 2) x ≤
      (2 : ℝ) ^ (1 / 2 : ℝ) * dirichletBoundaryFactor α D T x :=
    dirichletBoundaryFactor_half_le hα D hT x
  have hsq : (2 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
    rw [← Real.rpow_add two_pos]; norm_num
  calc dirichletBoundaryFactor α D t x
      ≤ (2 : ℝ) ^ (1 / 2 : ℝ) * dirichletBoundaryFactor α D (T / 2) x := (h1.trans h2).trans h3
    _ ≤ (2 : ℝ) ^ (1 / 2 : ℝ) * ((2 : ℝ) ^ (1 / 2 : ℝ) * dirichletBoundaryFactor α D T x) :=
        mul_le_mul_of_nonneg_left h4 (Real.rpow_nonneg zero_le_two _)
    _ = ((2 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (1 / 2 : ℝ)) * dirichletBoundaryFactor α D T x := by
        ring
    _ = 2 * dirichletBoundaryFactor α D T x := by rw [hsq]

private lemma exists_exterior_ball_of_subset_ball (hd : 1 ≤ d) {R : ℝ} (hR : 0 < R)
    (x₀ : EuclideanSpace ℝ (Fin d)) {D : Set (EuclideanSpace ℝ (Fin d))}
    (hsub : D ⊆ Metric.ball x₀ R) :
    ∃ q : EuclideanSpace ℝ (Fin d), Metric.ball q (1 / 2) ⊆ Dᶜ ∧
      ∀ x ∈ D, ∀ z ∈ Metric.ball q (1 / 2), ‖x - z‖ < 2 * R + 2 := by
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  refine ⟨x₀ + (R + 1) • e₀, ?_, ?_⟩
  · intro z hz hzD
    have hz_ball : ‖z - x₀‖ < R := by simpa only [Metric.mem_ball, dist_eq_norm] using hsub hzD
    have hz_q : ‖z - (x₀ + (R + 1) • e₀)‖ < 1 / 2 := by
      simpa only [Metric.mem_ball, dist_eq_norm] using hz
    have hq_norm : ‖(x₀ + (R + 1) • e₀) - x₀‖ = R + 1 := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by linarith), he₀, mul_one]
    have htri := norm_sub_le_norm_sub_add_norm_sub (x₀ + (R + 1) • e₀) z x₀
    rw [norm_sub_rev (x₀ + (R + 1) • e₀) z] at htri
    linarith
  · intro x hx z hz
    have hx_ball : ‖x - x₀‖ < R := by simpa only [Metric.mem_ball, dist_eq_norm] using hsub hx
    have hz_q : ‖z - (x₀ + (R + 1) • e₀)‖ < 1 / 2 := by
      simpa only [Metric.mem_ball, dist_eq_norm] using hz
    have hq_norm : ‖x₀ - (x₀ + (R + 1) • e₀)‖ = R + 1 := by
      rw [norm_sub_rev, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by linarith), he₀,
        mul_one]
    have htri1 := norm_sub_le_norm_sub_add_norm_sub x x₀ (x₀ + (R + 1) • e₀)
    have htri2 := norm_sub_le_norm_sub_add_norm_sub x (x₀ + (R + 1) • e₀) z
    rw [norm_sub_rev (x₀ + (R + 1) • e₀) z] at htri2
    linarith

private lemma survivalProb_add_le_mul {D : Set (EuclideanSpace ℝ (Fin d))}
    (hp : IsSymmetricSubMarkovDensity D (pD D) volume)
    {s t M : ℝ} (hs : 0 < s) (ht : 0 < t) (hM : 0 ≤ M)
    (hbound : ∀ z, survivalProb (pD D) D t z volume ≤ M)
    (x : EuclideanSpace ℝ (Fin d)) :
    survivalProb (pD D) D (s + t) x volume ≤ M * survivalProb (pD D) D s x volume := by
  have hmeas_prod : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal (pD D s x q.1 * pD D t q.1 q.2)) :=
    ENNReal.measurable_ofReal.comp <|
      (hp.measurable.comp ((measurable_const (a := s)).prodMk
        ((measurable_const (a := x)).prodMk measurable_fst))).mul
      (hp.measurable.comp ((measurable_const (a := t)).prodMk
        (measurable_fst.prodMk measurable_snd)))
  have h1 : ENNReal.ofReal (survivalProb (pD D) D (s + t) x volume) =
      ∫⁻ y in D, ∫⁻ z in D, ENNReal.ofReal (pD D s x z * pD D t z y) ∂volume ∂volume := by
    rw [survivalProb_apply, ofReal_integral_eq_lintegral_ofReal (hp.integrableOn (add_pos hs ht) x)
      (ae_of_all _ fun y ↦ hp.nonneg (add_pos hs ht) x y)]
    refine lintegral_congr fun y ↦ ?_
    rw [hp.chapmanKolmogorov hs ht x y,
      ofReal_integral_eq_lintegral_ofReal (hp.integrableOn_mul hs ht x y)
        (ae_of_all _ fun z ↦ mul_nonneg (hp.nonneg hs x z) (hp.nonneg ht z y))]
  have h2 : ENNReal.ofReal (survivalProb (pD D) D (s + t) x volume) ≤
      ENNReal.ofReal (M * survivalProb (pD D) D s x volume) := by
    calc ENNReal.ofReal (survivalProb (pD D) D (s + t) x volume)
        = ∫⁻ y in D, ∫⁻ z in D, ENNReal.ofReal (pD D s x z * pD D t z y) ∂volume ∂volume := h1
      _ = ∫⁻ z in D, ∫⁻ y in D, ENNReal.ofReal (pD D s x z * pD D t z y) ∂volume ∂volume :=
          (lintegral_lintegral_swap hmeas_prod.aemeasurable).symm
      _ = ∫⁻ z in D, ENNReal.ofReal (pD D s x z) *
            (∫⁻ y in D, ENNReal.ofReal (pD D t z y) ∂volume) ∂volume := by
          refine lintegral_congr fun z ↦ ?_
          simp_rw [ENNReal.ofReal_mul (hp.nonneg hs x z)]
          exact lintegral_const_mul _ (ENNReal.measurable_ofReal.comp
            (hp.measurable.comp ((measurable_const (a := t)).prodMk
              ((measurable_const (a := z)).prodMk measurable_id))))
      _ = ∫⁻ z in D, ENNReal.ofReal (pD D s x z) *
            ENNReal.ofReal (survivalProb (pD D) D t z volume) ∂volume := by
          refine lintegral_congr fun z ↦ ?_
          rw [survivalProb_apply, ofReal_integral_eq_lintegral_ofReal (hp.integrableOn ht z)
            (ae_of_all _ fun y ↦ hp.nonneg ht z y)]
      _ ≤ ∫⁻ z in D, ENNReal.ofReal (pD D s x z) * ENNReal.ofReal M ∂volume :=
          lintegral_mono fun z ↦ mul_le_mul_right (ENNReal.ofReal_le_ofReal (hbound z)) _
      _ = (∫⁻ z in D, ENNReal.ofReal (pD D s x z) ∂volume) * ENNReal.ofReal M :=
          lintegral_mul_const _ (ENNReal.measurable_ofReal.comp
            (hp.measurable.comp ((measurable_const (a := s)).prodMk
              ((measurable_const (a := x)).prodMk measurable_id))))
      _ = ENNReal.ofReal (survivalProb (pD D) D s x volume) * ENNReal.ofReal M := by
          rw [survivalProb_apply, ofReal_integral_eq_lintegral_ofReal (hp.integrableOn hs x)
            (ae_of_all _ fun z ↦ hp.nonneg hs x z)]
      _ = ENNReal.ofReal (M * survivalProb (pD D) D s x volume) := by
          rw [mul_comm, ← ENNReal.ofReal_mul hM]
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hM (hp.survivalProb_nonneg hs x))).mp h2

private lemma diag_pos_of_open (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) (hDc : Dᶜ.Nonempty)
    {t : ℝ} (ht : 0 < t) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D) :
    0 < pD D t x x := by
  have hbd_pos : 0 < boundaryDist D x := (boundaryDist_pos_iff hD hDc).mpr hx
  set r : ℝ := min (1 / 2) (boundaryDist D x / 2)
  have hr_pos : 0 < r := lt_min (by norm_num) (half_pos hbd_pos)
  have hr_le1 : r ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hball : Metric.ball x r ⊆ D :=
    ball_subset_of_le_boundaryDist ((min_le_right _ _).trans (by linarith))
  set c_ratio : ℝ := t / r ^ α
  obtain ⟨c_step, hc_step_pos, hstep⟩ := exists_open_interior_lower_scaled hsys c_ratio
  have ht_le : t ≤ c_ratio * r ^ α := by
    dsimp only [c_ratio]; rw [div_mul_cancel₀ t (Real.rpow_pos_of_pos hr_pos α).ne']
  have hlo := hstep hD hr_pos hr_le1 ⟨ht, ht_le⟩ hball hball (by norm_num : (0 : ℝ) < 1 / 2)
    (by rw [sub_self, norm_zero]; norm_num)
  have hr_le_half : r ≤ 1 / 2 := min_le_left _ _
  have hprof : stableLikeRadialProfile β d α ψ (1 / 2 + r / 2) =
      (1 / 2 + r / 2) ^ (-(d : ℝ) - α) :=
    stableLikeRadialProfile_eq_rpow_of_mem_Ioc d α hsys.admissible.hasTemperingProfile
      ⟨by linarith, by linarith⟩
  rw [hprof] at hlo
  have hmin_pos : 0 < min (t ^ (-(d : ℝ) / α)) (t * (1 / 2 + r / 2) ^ (-(d : ℝ) - α)) :=
    lt_min (Real.rpow_pos_of_pos ht _) (mul_pos ht (Real.rpow_pos_of_pos (by linarith) _))
  exact (mul_pos hc_step_pos hmin_pos).trans_le hlo

end SpectralAux

/-! ### 2. Bounded-Length Interior-Ball Chain on Connected $C^{1,\eta}$ Open Sets -/

section ConnectedShortChain

/-- On a connected $C^{1,\eta}$ open set $D \subseteq B(x_0, R)$ with $D^c \ne \emptyset$, any
two points $u, v \in D$ can be linked by an $m$-step chain $z_0 = u, \dots, z_m = v$ with
$1 \le m \le 2 \lceil (4 R + 1)^d \rceil + 2$, step lengths $\|z_{i+1} - z_i\| \le 1 / 2$, and
inscribed interior balls $B(z_i, \mathrm{corkscrewConst}(\Lambda_0)\,h_{\mathrm{push}}) \subseteq D$
at every intermediate vertex $0 < i < m$, where $h_{\mathrm{push}} = \min(r_0 / 2, 1 / 16)$. -/
theorem exists_connected_short_chain {d : ℕ} {η r₀ Λ₀ R : ℝ}
    (hr₀ : 0 < r₀) (hΛ₀ : 0 < Λ₀) (hR : 0 < R)
    {x₀ : EuclideanSpace ℝ (Fin d)} {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD : IsC1HolderOpenSet η r₀ Λ₀ D) (hD_conn : IsConnected D)
    (hD_sub : D ⊆ Metric.ball x₀ R) (hDc : Dᶜ.Nonempty)
    {u v : EuclideanSpace ℝ (Fin d)} (hu : u ∈ D) (hv : v ∈ D) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ 2 * Nat.ceil ((4 * R + 1) ^ d) + 2 ∧
      ∃ z : Fin (m + 1) → EuclideanSpace ℝ (Fin d),
        z 0 = u ∧ z ⟨m, Nat.lt_succ_self m⟩ = v ∧
        (∀ i : Fin (m + 1), 0 < i.val → i.val < m →
          Metric.ball (z i) (corkscrewConst Λ₀ * min (r₀ / 2) (1 / 16)) ⊆ D) ∧
        ∀ i : Fin m, ‖z i.succ - z i.castSucc‖ ≤ 1 / 2 := by
  set h_push : ℝ := min (r₀ / 2) (1 / 16)
  have hh_pos : 0 < h_push := lt_min (half_pos hr₀) (by norm_num)
  have hh_le_r0 : h_push ≤ r₀ / 2 := min_le_left _ _
  have hh_le_cap : h_push ≤ 1 / 16 := min_le_right _ _
  set r_int : ℝ := corkscrewConst Λ₀ * h_push
  have hr_int_pos : 0 < r_int := mul_pos (corkscrewConst_pos hΛ₀) hh_pos
  let Reach : ℕ → EuclideanSpace ℝ (Fin d) → Prop := fun m w ↦
    1 ≤ m ∧ ∃ z : Fin (m + 1) → EuclideanSpace ℝ (Fin d),
      z 0 = u ∧ z ⟨m, Nat.lt_succ_self m⟩ = w ∧
      (∀ i : Fin (m + 1), 0 < i.val → i.val < m → Metric.ball (z i) r_int ⊆ D) ∧
      ∀ i : Fin m, ‖z i.succ - z i.castSucc‖ ≤ 1 / 2
  have happend : ∀ {m : ℕ} {a b : EuclideanSpace ℝ (Fin d)},
      Reach m a → Metric.ball a r_int ⊆ D → ‖b - a‖ ≤ 1 / 2 → Reach (m + 1) b := by
    intro m a b ⟨hm1, z, hz0, hzm, hballs, hstep⟩ ha_ball hab
    refine ⟨by omega, fun i ↦ if hi : i.val ≤ m then z ⟨i.val, Nat.lt_succ_of_le hi⟩ else b,
      ?_, ?_, ?_, ?_⟩
    · simp [hz0]
    · have hnot : ¬ (m + 1 ≤ m) := by omega
      simp [hnot]
    · intro i hi0 him
      have hi_le : i.val ≤ m := by omega
      simp only [hi_le, ↓reduceDIte]
      rcases lt_or_eq_of_le hi_le with hlt | heq
      · exact hballs ⟨i.val, Nat.lt_succ_of_le hi_le⟩ hi0 hlt
      · have hidx : (⟨i.val, Nat.lt_succ_of_le hi_le⟩ : Fin (m + 1)) = ⟨m, Nat.lt_succ_self m⟩ :=
          Fin.ext heq
        rw [hidx, hzm]; exact ha_ball
    · intro i
      have hi_le : i.val ≤ m := Nat.le_of_lt_succ i.isLt
      by_cases hlt : i.val < m
      · have hsucc_le : i.val + 1 ≤ m := hlt
        simp only [Fin.val_succ, Fin.val_castSucc, hi_le, hsucc_le, ↓reduceDIte]
        exact hstep ⟨i.val, hlt⟩
      · have heq : i.val = m := by omega
        have hnot : ¬ (i.val + 1 ≤ m) := by omega
        simp only [Fin.val_succ, Fin.val_castSucc, hi_le, hnot, ↓reduceDIte]
        have hidx : (⟨i.val, Nat.lt_succ_of_le hi_le⟩ : Fin (m + 1)) = ⟨m, Nat.lt_succ_self m⟩ :=
          Fin.ext heq
        rw [hidx, hzm]; exact hab
  have hpush : ∀ w : EuclideanSpace ℝ (Fin d),
      ∃ z : EuclideanSpace ℝ (Fin d),
        (w ∈ D → z ∈ D ∧ Metric.ball z r_int ⊆ D ∧ ‖z - w‖ ≤ (3 / 2 : ℝ) * h_push) := by
    intro w
    by_cases hw : w ∈ D
    · obtain ⟨z, hzD, hzball, hzw⟩ := exists_inward_ball_near hD hDc hh_pos hh_le_r0 hw
      exact ⟨z, fun _ ↦ ⟨hzD, hzball, hzw⟩⟩
    · exact ⟨0, fun h ↦ (hw h).elim⟩
  choose z_of hz_of using hpush
  have hz_close : ∀ {w₁ w₂ : EuclideanSpace ℝ (Fin d)},
      w₁ ∈ D → w₂ ∈ D → ‖w₁ - w₂‖ < 1 / 8 → ‖z_of w₁ - z_of w₂‖ ≤ 1 / 2 := by
    intro w₁ w₂ hw₁ hw₂ hdist
    have h1 := (hz_of w₁ hw₁).2.2
    have h2 := (hz_of w₂ hw₂).2.2
    have htri1 := norm_sub_le_norm_sub_add_norm_sub (z_of w₁) w₁ w₂
    have htri2 := norm_sub_le_norm_sub_add_norm_sub (z_of w₁) w₂ (z_of w₂)
    rw [norm_sub_rev w₂ (z_of w₂)] at htri2
    linarith
  let S : Set (EuclideanSpace ℝ (Fin d)) := {w ∈ D | ∃ m, Reach m (z_of w)}
  have hu_mem_S : u ∈ S := by
    refine ⟨hu, 1, le_rfl, fun i ↦ if i.val = 0 then u else z_of u, by simp, by simp,
      fun i hi0 hi1 ↦ by omega, fun i ↦ ?_⟩
    have hi0 : i.val = 0 := by omega
    simp only [Fin.val_succ, Fin.val_castSucc, hi0, zero_add, one_ne_zero, ↓reduceIte]
    exact (hz_of u hu).2.2.trans (by linarith)
  have hS_open : IsOpen S := by
    rw [Metric.isOpen_iff]
    intro w ⟨hwD, m, hrm⟩
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hD.isOpen w hwD
    refine ⟨min δ (1 / 8), lt_min hδ_pos (by norm_num), fun w' hw' ↦ ?_⟩
    have hw'D : w' ∈ D := hδ_sub (Metric.ball_subset_ball (min_le_left _ _) hw')
    have hdist : ‖w' - w‖ < 1 / 8 := by
      have hw'_ball := Metric.ball_subset_ball (min_le_right _ _) hw'
      simpa only [Metric.mem_ball, dist_eq_norm] using hw'_ball
    exact ⟨hw'D, m + 1, happend hrm (hz_of w hwD).2.1 (hz_close hw'D hwD hdist)⟩
  have hDS_open : IsOpen (D \ S) := by
    rw [Metric.isOpen_iff]
    intro w ⟨hwD, hw_not⟩
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hD.isOpen w hwD
    refine ⟨min δ (1 / 8), lt_min hδ_pos (by norm_num), fun w' hw' ↦ ?_⟩
    have hw'D : w' ∈ D := hδ_sub (Metric.ball_subset_ball (min_le_left _ _) hw')
    refine ⟨hw'D, fun ⟨_, m, hrm⟩ ↦ hw_not ⟨hwD, m + 1, ?_⟩⟩
    have hdist : ‖w - w'‖ < 1 / 8 := by
      rw [norm_sub_rev]
      have hw'_ball := Metric.ball_subset_ball (min_le_right _ _) hw'
      simpa only [Metric.mem_ball, dist_eq_norm] using hw'_ball
    exact happend hrm (hz_of w' hw'D).2.1 (hz_close hwD hw'D hdist)
  have hv_mem_S : v ∈ S := by
    by_contra hv_not
    have hcov : D ⊆ S ∪ (D \ S) := fun w hw ↦ by
      by_cases h : w ∈ S
      · exact Or.inl h
      · exact Or.inr ⟨hw, h⟩
    obtain ⟨w, _, hwS, _, hw_not⟩ :=
      hD_conn.isPreconnected S (D \ S) hS_open hDS_open hcov ⟨u, hu, hu_mem_S⟩ ⟨v, hv, hv, hv_not⟩
    exact hw_not hwS
  have hexists : ∃ m : ℕ, Reach m v := by
    obtain ⟨_, m, hrm⟩ := hv_mem_S
    have hdist : ‖v - z_of v‖ ≤ 1 / 2 := by
      rw [norm_sub_rev]; exact (hz_of v hv).2.2.trans (by linarith)
    exact ⟨m + 1, happend hrm (hz_of v hv).2.1 hdist⟩
  classical
  set m : ℕ := Nat.find hexists
  obtain ⟨hm1, z, hz0, hzm, hballs, hstep⟩ := Nat.find_spec hexists
  have hsep : ∀ i j : Fin (m + 1), i.val + 2 ≤ j.val → 1 / 2 < ‖z j - z i‖ := by
    intro i j hij
    have hi_lt : i.val < m + 1 := i.isLt
    have hj_lt : j.val < m + 1 := j.isLt
    by_contra hle; push Not at hle
    set m' : ℕ := m - (j.val - i.val) + 1
    have hm'_lt : m' < m := by omega
    have hm'_ge1 : 1 ≤ m' := by omega
    have hreach' : Reach m' v := by
      refine ⟨hm'_ge1, fun k ↦ if hk : k.val ≤ i.val then z ⟨k.val, by omega⟩
          else z ⟨k.val + (j.val - i.val) - 1, by have := k.isLt; omega⟩, ?_, ?_, ?_, ?_⟩
      · simp [hz0]
      · have hnot : ¬ (m' ≤ i.val) := by omega
        simp only [hnot, ↓reduceDIte]
        have hidx : (⟨m' + (j.val - i.val) - 1, by omega⟩ : Fin (m + 1)) =
            ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by dsimp only; omega)
        rw [hidx, hzm]
      · intro k hk0 hkm'
        by_cases hk : k.val ≤ i.val
        · simp only [hk, ↓reduceDIte]
          exact hballs ⟨k.val, by omega⟩ hk0 (by dsimp only; omega)
        · simp only [hk, ↓reduceDIte]
          exact hballs ⟨k.val + (j.val - i.val) - 1, by omega⟩
            (by dsimp only; omega) (by dsimp only; omega)
      · intro k
        have hk_lt : k.val < m' := k.isLt
        by_cases hlt : k.val < i.val
        · have hk_le : k.val ≤ i.val := hlt.le
          have hk1_le : k.val + 1 ≤ i.val := hlt
          simp only [Fin.val_succ, Fin.val_castSucc, hk_le, hk1_le, ↓reduceDIte]
          exact hstep ⟨k.val, by omega⟩
        · by_cases heq : k.val = i.val
          · have hk_le : k.val ≤ i.val := heq.le
            have hk1_not : ¬ (k.val + 1 ≤ i.val) := by omega
            simp only [Fin.val_succ, Fin.val_castSucc, hk_le, hk1_not, ↓reduceDIte]
            have h1 : (⟨k.val, by omega⟩ : Fin (m + 1)) = i := Fin.ext heq
            have h2 : (⟨k.val + 1 + (j.val - i.val) - 1, by omega⟩ : Fin (m + 1)) = j :=
              Fin.ext (by dsimp only; omega)
            rw [h1, h2]; exact hle
          · have hk_not : ¬ (k.val ≤ i.val) := by omega
            have hk1_not : ¬ (k.val + 1 ≤ i.val) := by omega
            simp only [Fin.val_succ, Fin.val_castSucc, hk_not, hk1_not, ↓reduceDIte]
            have hstep_idx := hstep ⟨k.val + (j.val - i.val) - 1, by omega⟩
            have h1 : (⟨k.val + 1 + (j.val - i.val) - 1, by omega⟩ : Fin (m + 1)) =
                (⟨k.val + (j.val - i.val) - 1, by omega⟩ : Fin m).succ :=
              Fin.ext (by simp only [Fin.val_succ]; omega)
            rw [h1]; exact hstep_idx
    exact Nat.find_min hexists hm'_lt hreach'
  have hz_mem_D : ∀ i : Fin (m + 1), z i ∈ D := by
    intro i
    have hi_lt : i.val < m + 1 := i.isLt
    by_cases h0 : i.val = 0
    · have : i = 0 := Fin.ext h0; rw [this, hz0]; exact hu
    · by_cases hm_eq : i.val = m
      · have : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hm_eq; rw [this, hzm]; exact hv
      · exact hballs i (Nat.pos_of_ne_zero h0) (by omega) (Metric.mem_ball_self hr_int_pos)
  set N : ℕ := m / 2 + 1
  let c : Fin N → EuclideanSpace ℝ (Fin d) := fun k ↦ z ⟨2 * k.val, by have := k.isLt; omega⟩
  have hsub_big : ∀ k : Fin N, Metric.ball (c k) (1 / 4) ⊆ Metric.ball x₀ (R + 1 / 4) := by
    intro k w hw
    have hck : dist (c k) x₀ < R := by simpa only [Metric.mem_ball] using hD_sub (hz_mem_D _)
    have hwc : dist w (c k) < 1 / 4 := Metric.mem_ball.mp hw
    exact Metric.mem_ball.mpr ((dist_triangle w (c k) x₀).trans_lt (by linarith))
  have hdisj : Pairwise fun k₁ k₂ : Fin N ↦
      Disjoint (Metric.ball (c k₁) (1 / 4)) (Metric.ball (c k₂) (1 / 4)) := by
    intro k₁ k₂ hne
    have hk₁ : k₁.val < N := k₁.isLt
    have hk₂ : k₂.val < N := k₂.isLt
    rw [Set.disjoint_left]
    intro w hw₁ hw₂
    have h1 : dist w (c k₁) < 1 / 4 := Metric.mem_ball.mp hw₁
    have h2 : dist w (c k₂) < 1 / 4 := Metric.mem_ball.mp hw₂
    have hdist : dist (c k₁) (c k₂) < 1 / 2 := by
      have htri := dist_triangle (c k₁) w (c k₂)
      rw [dist_comm (c k₁) w] at htri; linarith
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hgt' := hsep ⟨2 * k₁.val, by omega⟩ ⟨2 * k₂.val, by omega⟩ (by dsimp only; omega)
      rw [← dist_eq_norm, dist_comm] at hgt'; linarith
    · have hgt' := hsep ⟨2 * k₂.val, by omega⟩ ⟨2 * k₁.val, by omega⟩ (by dsimp only; omega)
      rw [← dist_eq_norm] at hgt'; linarith
  have hvol_sum : ∑ k ∈ (Finset.univ : Finset (Fin N)), volume (Metric.ball (c k) (1 / 4)) ≤
      volume (Metric.ball x₀ (R + 1 / 4)) := by
    rw [← measure_biUnion_finset (fun k₁ _ k₂ _ hne ↦ hdisj hne)
      (fun _ _ ↦ Metric.isOpen_ball.measurableSet)]
    exact measure_mono (iUnion₂_subset fun k _ ↦ hsub_big k)
  have hvol_real : (N : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 4)) ≤
      volume.real (Metric.ball x₀ (R + 1 / 4)) := by
    have h1 := ENNReal.toReal_mono measure_ball_lt_top.ne hvol_sum
    rw [ENNReal.toReal_sum (fun _ _ ↦ measure_ball_lt_top.ne)] at h1
    have heq : ∀ k : Fin N, volume.real (Metric.ball (c k) (1 / 4)) =
        volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 4)) := fun k ↦ by
      rw [volume_real_ball_eq d (c k) (by norm_num), ← volume_real_ball_eq d 0 (by norm_num)]
    have h2 : ∑ k ∈ (Finset.univ : Finset (Fin N)), volume.real (Metric.ball (c k) (1 / 4)) =
        (N : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 4)) := by
      rw [Finset.sum_congr rfl fun k _ ↦ heq k, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    rw [← h2]
    simpa only [measureReal_def] using h1
  rw [volume_real_ball_eq d 0 (by norm_num), volume_real_ball_eq d x₀ (by linarith)] at hvol_real
  have hN_le : (N : ℝ) ≤ (4 * R + 1) ^ d := by
    have h1 : (N : ℝ) * (1 / 4 : ℝ) ^ d ≤ (R + 1 / 4) ^ d :=
      le_of_mul_le_mul_right (by simpa only [mul_assoc] using hvol_real)
        (volume_real_unitBall_pos d)
    have h4pow : (0 : ℝ) < (4 : ℝ) ^ d := by positivity
    have h2 : (N : ℝ) * ((1 / 4 : ℝ) ^ d * (4 : ℝ) ^ d) ≤ (R + 1 / 4) ^ d * (4 : ℝ) ^ d := by
      have := mul_le_mul_of_nonneg_right h1 h4pow.le
      linarith
    rw [← mul_pow, ← mul_pow, show (1 / 4 : ℝ) * 4 = 1 by norm_num, one_pow, mul_one,
      show (R + 1 / 4) * 4 = 4 * R + 1 by ring] at h2
    exact h2
  have hN_ceil : N ≤ Nat.ceil ((4 * R + 1) ^ d) := Nat.cast_le.mp (hN_le.trans (Nat.le_ceil _))
  exact ⟨m, hm1, by omega, z, hz0, hzm, hballs, hstep⟩

end ConnectedShortChain

/-! ### 3. Uniform Two-Sided Rank-One Bound on $[T / 3, T]$ and Exponential Survival Decay -/

section FixedTimeAndSurvival

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
  EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

private lemma exists_c1Holder_fixedTime_twoSided (hd : 1 ≤ d)
    (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {η r₀ Λ₀ R T : ℝ} (hη_lo : α / 2 < η) (hη_hi : η ≤ 1)
    (hr₀ : 0 < r₀) (hΛ₀ : 0 < Λ₀) (hR : 0 < R) (hT : 0 < T) :
    ∃ A ≥ (1 : ℝ), ∀ (x₀ : EuclideanSpace ℝ (Fin d)) {D : Set (EuclideanSpace ℝ (Fin d))},
      IsC1HolderOpenSet η r₀ Λ₀ D → IsConnected D → D ⊆ Metric.ball x₀ R →
        ∀ t ∈ Icc (T / 3) T, ∀ x ∈ D, ∀ y ∈ D,
          A⁻¹ * dirichletBoundaryFactor α D T x * dirichletBoundaryFactor α D T y ≤ pD D t x y ∧
          pD D t x y ≤ A * dirichletBoundaryFactor α D T x * dirichletBoundaryFactor α D T y := by
  have hα : 0 < α := hsys.admissible.alpha_pos
  obtain ⟨γ_up, _, hup_all⟩ := exists_c1Holder_smallTime_upper hd hsys
  obtain ⟨C₂, hC₂1, c_up, hc_up1, hup⟩ := hup_all hη_lo hη_hi hr₀ hΛ₀ hT
  set M_diag : ℝ := max 1 (max (T ^ (1 + (d : ℝ) / α)) (T ^ ((d : ℝ) / α)))
  have hM_diag1 : 1 ≤ M_diag := le_max_left _ _
  set A_up : ℝ := max 1 (4 * c_up * M_diag * (T / 3) ^ (-(d : ℝ) / α))
  have hA_up1 : 1 ≤ A_up := le_max_left _ _
  -- Lower bound setup
  set h_push : ℝ := min (r₀ / 2) (1 / 16)
  have hh_pos : 0 < h_push := lt_min (half_pos hr₀) (by norm_num)
  have hh_le_cap : h_push ≤ 1 / 16 := min_le_right _ _
  set r_int : ℝ := corkscrewConst Λ₀ * h_push
  have hr_int_pos : 0 < r_int := mul_pos (corkscrewConst_pos hΛ₀) hh_pos
  have hr_int_lt : r_int < h_push / 2 := corkscrew_mul_lt_half hΛ₀ hh_pos
  set r_ball : ℝ := r_int / 2
  have hr_ball_pos : 0 < r_ball := half_pos hr_int_pos
  set V_ball : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r_ball)
  have hV_ball_pos : 0 < V_ball := by
    dsimp only [V_ball]
    rw [volume_real_ball_eq d 0 hr_ball_pos]
    exact mul_pos (pow_pos hr_ball_pos d) (volume_real_unitBall_pos d)
  obtain ⟨K, _, ε, hε_mem, c_mass, hc_mass_pos, hmass⟩ :=
    exists_c1Holder_interior_mass_lower hd hsys hη_lo hη_hi hr₀ hΛ₀ hT
  have hε_pos : 0 < ε := hε_mem.1
  set s : ℝ := min (T / 9) ((r_ball / ε) ^ α)
  have hs_pos : 0 < s :=
    lt_min (by positivity) (Real.rpow_pos_of_pos (div_pos hr_ball_pos hε_pos) α)
  have hs_le_T9 : s ≤ T / 9 := min_le_left _ _
  have hs_mem : s ∈ Ioc 0 T := ⟨hs_pos, hs_le_T9.trans (by linarith)⟩
  have hεs_le_ball : ε * s ^ α⁻¹ ≤ r_ball := by
    have h1 : s ^ α⁻¹ ≤ r_ball / ε := by
      calc s ^ α⁻¹
          ≤ ((r_ball / ε) ^ α) ^ α⁻¹ :=
            Real.rpow_le_rpow hs_pos.le (min_le_right _ _) (inv_nonneg.mpr hα.le)
        _ = r_ball / ε := by
            rw [← Real.rpow_mul (div_pos hr_ball_pos hε_pos).le, mul_inv_cancel₀ hα.ne',
              Real.rpow_one]
    calc ε * s ^ α⁻¹ ≤ ε * (r_ball / ε) := mul_le_mul_of_nonneg_left h1 hε_pos.le
      _ = r_ball := mul_div_cancel₀ r_ball hε_pos.ne'
  set r_end : ℝ := ε * s ^ α⁻¹ / 2
  have hr_end_pos : 0 < r_end := half_pos (mul_pos hε_pos (Real.rpow_pos_of_pos hs_pos _))
  have hr_end_le_ball : r_end ≤ r_ball / 2 := div_le_div_of_nonneg_right hεs_le_ball zero_le_two
  have hr_end_le1 : r_end ≤ 1 := by dsimp only [r_ball] at hr_end_le_ball; linarith
  set M_max : ℕ := 2 * Nat.ceil ((4 * R + 1) ^ d) + 2
  have hM_max_pos : (0 : ℝ) < (M_max : ℝ) := Nat.cast_pos.mpr (by omega)
  set c_ratio : ℝ := T / r_end ^ α
  obtain ⟨c_step, hc_step_pos, hstep_sc⟩ := exists_open_interior_lower_scaled hsys c_ratio
  set τ_min : ℝ := T / (9 * (M_max : ℝ))
  have hτ_min_pos : 0 < τ_min := by positivity
  set M_step : ℝ := c_step * min (T ^ (-(d : ℝ) / α)) τ_min
  have hM_step_pos : 0 < M_step :=
    mul_pos hc_step_pos (lt_min (Real.rpow_pos_of_pos hT _) hτ_min_pos)
  set κ_lo : ℝ := min 1 (M_step * V_ball)
  have hκ_lo_pos : 0 < κ_lo := lt_min zero_lt_one (mul_pos hM_step_pos hV_ball_pos)
  set c_lo_pre : ℝ := c_mass ^ 2 * V_ball⁻¹ * κ_lo ^ M_max
  have hc_lo_pre_pos : 0 < c_lo_pre := by positivity
  set A : ℝ := max A_up c_lo_pre⁻¹
  have hA1 : 1 ≤ A := hA_up1.trans (le_max_left _ _)
  have hA_pos : 0 < A := zero_lt_one.trans_le hA1
  refine ⟨A, hA1, fun x₀ {D} hD hD_conn hD_sub t ht x hxD y hyD ↦ ?_⟩
  obtain ⟨q, hq_sub, _⟩ := exists_exterior_ball_of_subset_ball hd hR x₀ hD_sub
  have hDc : Dᶜ.Nonempty := ⟨q, hq_sub (Metric.mem_ball_self (by norm_num))⟩
  have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) ht.1
  have ht_mem : t ∈ Ioc 0 T := ⟨ht_pos, ht.2⟩
  have hpD := hsys.killedFamily.isSymmetricSubMarkovDensity hD.isOpen
  refine ⟨?_, ?_⟩
  · -- Lower bound via `exists_connected_short_chain` + `chain_kernel_lower` + `twoStep_bridge`
    set t_mid : ℝ := t - 2 * s
    have ht_mid_ge : T / 9 ≤ t_mid := by dsimp only [t_mid]; linarith [ht.1, hs_le_T9]
    have ht_mid_pos : 0 < t_mid := lt_of_lt_of_le (by positivity) ht_mid_ge
    set M_fin : ℝ := V_ball⁻¹ * κ_lo ^ M_max
    have hM_fin_nn : 0 ≤ M_fin := by positivity
    have hmid : ∀ u ∈ {u ∈ D | u ∈ Metric.ball x (K * s ^ α⁻¹) ∧ ε * s ^ α⁻¹ ≤ boundaryDist D u},
        ∀ v ∈ {v ∈ D | v ∈ Metric.ball y (K * s ^ α⁻¹) ∧ ε * s ^ α⁻¹ ≤ boundaryDist D v},
          M_fin ≤ pD D t_mid u v := by
      intro u hu v hv
      obtain ⟨m, hm1, hm_le, z, hz0, hzm, hballs, hstep_z⟩ :=
        exists_connected_short_chain hr₀ hΛ₀ hR hD hD_conn hD_sub hDc hu.1 hv.1
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      set τ : ℝ := t_mid / (m : ℝ)
      have hτ_pos : 0 < τ := div_pos ht_mid_pos hm_pos
      have hτ_ge : τ_min ≤ τ := by
        calc τ_min = (T / 9) / (M_max : ℝ) := by dsimp only [τ_min]; ring
          _ ≤ t_mid / (m : ℝ) :=
              div_le_div₀ (by positivity) ht_mid_ge hm_pos (by exact_mod_cast hm_le)
      have hτ_leT : τ ≤ T := by
        have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
        calc τ ≤ t_mid / 1 := div_le_div_of_nonneg_left ht_mid_pos.le zero_lt_one hm_ge1
          _ = t_mid := div_one _
          _ ≤ T := by dsimp only [t_mid]; linarith [ht.2, hs_pos]
      have hτ_le_ratio : τ ≤ c_ratio * r_end ^ α := by
        dsimp only [c_ratio]
        rwa [div_mul_cancel₀ T (Real.rpow_pos_of_pos hr_end_pos α).ne']
      have hr_arg_pos : 0 < 3 / 4 + r_end / 2 := by positivity
      have hr_arg_le1 : 3 / 4 + r_end / 2 ≤ 1 := by
        dsimp only [r_ball] at hr_end_le_ball; linarith
      have hM_le_sc : M_step ≤ c_step * min (τ ^ (-(d : ℝ) / α))
          (τ * stableLikeRadialProfile β d α ψ (3 / 4 + r_end / 2)) := by
        rw [stableLikeRadialProfile_eq_rpow_of_mem_Ioc d α hsys.admissible.hasTemperingProfile
          ⟨hr_arg_pos, hr_arg_le1⟩]
        refine mul_le_mul_of_nonneg_left (min_le_min ?_ ?_) hc_step_pos.le
        · exact Real.rpow_le_rpow_of_nonpos hτ_pos hτ_leT
            (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg d)) hα.le)
        · have h1_le : (1 : ℝ) ≤ (3 / 4 + r_end / 2) ^ (-(d : ℝ) - α) := by
            have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
            rw [← Real.one_rpow (-(d : ℝ) - α)]
            exact Real.rpow_le_rpow_of_nonpos hr_arg_pos hr_arg_le1 (by linarith)
          exact (mul_one τ_min).symm.le.trans (mul_le_mul hτ_ge h1_le zero_le_one hτ_pos.le)
      have hch := chain_kernel_lower hpD hm1 hr_ball_pos hτ_pos hM_step_pos.le (z := z)
        (fun i hi0 him ↦ (Metric.ball_subset_ball (by dsimp only [r_ball]; linarith)).trans
          (hballs i hi0 him))
        (fun i p₁ hp₁ p₂ hp₂ ↦ ?_)
      · rw [hz0, hzm, mul_div_cancel₀ t_mid hm_pos.ne'] at hch
        have hV_split : V_ball ^ (m - 1) = V_ball⁻¹ * V_ball ^ m := by
          have hpow : V_ball ^ m = V_ball * V_ball ^ (m - 1) := by
            conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
          rw [hpow, ← mul_assoc, inv_mul_cancel₀ hV_ball_pos.ne', one_mul]
        have hprod : M_fin ≤ M_step ^ m * V_ball ^ (m - 1) := by
          rw [hV_split]
          calc M_fin
              = V_ball⁻¹ * κ_lo ^ M_max := rfl
            _ ≤ V_ball⁻¹ * κ_lo ^ m :=
                mul_le_mul_of_nonneg_left
                  (pow_le_pow_of_le_one hκ_lo_pos.le (min_le_left _ _) hm_le)
                  (inv_nonneg.mpr hV_ball_pos.le)
            _ ≤ V_ball⁻¹ * (M_step * V_ball) ^ m :=
                mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ hκ_lo_pos.le (min_le_right _ _) m)
                  (inv_nonneg.mpr hV_ball_pos.le)
            _ = M_step ^ m * (V_ball⁻¹ * V_ball ^ m) := by rw [mul_pow]; ring
        exact hprod.trans hch
      · have hp₁_ball : Metric.ball p₁ r_end ⊆ D := by
          by_cases h0 : i.val = 0
          · simp only [h0, ↓reduceIte] at hp₁; rw [hp₁, hz0]
            exact ball_subset_of_le_boundaryDist ((half_le_self (by positivity)).trans hu.2.2)
          · simp only [h0, ↓reduceIte] at hp₁
            have hsub_int : Metric.ball p₁ r_end ⊆ Metric.ball (z i.castSucc) r_int := by
              intro q' hq'; rw [Metric.mem_ball] at hq' hp₁ ⊢
              have htri := dist_triangle q' p₁ (z i.castSucc)
              dsimp only [r_ball] at hp₁ hr_end_le_ball; linarith
            exact hsub_int.trans (hballs i.castSucc (Nat.pos_of_ne_zero h0) i.isLt)
        have hp₂_ball : Metric.ball p₂ r_end ⊆ D := by
          by_cases hm_eq : i.val + 1 = m
          · simp only [hm_eq, ↓reduceIte] at hp₂; rw [hp₂, hzm]
            exact ball_subset_of_le_boundaryDist ((half_le_self (by positivity)).trans hv.2.2)
          · simp only [hm_eq, ↓reduceIte] at hp₂
            have hsub_int : Metric.ball p₂ r_end ⊆ Metric.ball (z i.succ) r_int := by
              intro q' hq'; rw [Metric.mem_ball] at hq' hp₂ ⊢
              have htri := dist_triangle q' p₂ (z i.succ)
              dsimp only [r_ball] at hp₂ hr_end_le_ball; linarith
            have := i.isLt
            exact hsub_int.trans (hballs i.succ (Nat.succ_pos i.val)
              (by simp only [Fin.val_succ]; omega))
        have hp₁_dist : ‖p₁ - z i.castSucc‖ ≤ r_ball := by
          by_cases h0 : i.val = 0
          · simp only [h0, ↓reduceIte] at hp₁
            rw [hp₁, show i.castSucc = 0 from Fin.ext h0, sub_self, norm_zero]; exact hr_ball_pos.le
          · simp only [h0, ↓reduceIte] at hp₁
            rw [Metric.mem_ball, dist_eq_norm] at hp₁; exact hp₁.le
        have hp₂_dist : ‖p₂ - z i.succ‖ ≤ r_ball := by
          by_cases hm_eq : i.val + 1 = m
          · simp only [hm_eq, ↓reduceIte] at hp₂
            rw [hp₂, show i.succ = ⟨m, Nat.lt_succ_self m⟩ from Fin.ext hm_eq, sub_self, norm_zero]
            exact hr_ball_pos.le
          · simp only [hm_eq, ↓reduceIte] at hp₂
            rw [Metric.mem_ball, dist_eq_norm] at hp₂; exact hp₂.le
        have hp₁₂_le : ‖p₁ - p₂‖ ≤ 3 / 4 := by
          have htri1 := norm_sub_le_norm_sub_add_norm_sub p₁ (z i.castSucc) (z i.succ)
          have htri2 := norm_sub_le_norm_sub_add_norm_sub p₁ (z i.succ) p₂
          have hz_step : ‖z i.castSucc - z i.succ‖ ≤ 1 / 2 := by
            rw [norm_sub_rev]; exact hstep_z i
          rw [norm_sub_rev (z i.succ) p₂] at htri2
          dsimp only [r_ball] at hp₁_dist hp₂_dist; linarith
        exact hM_le_sc.trans
          (hstep_sc hD.isOpen hr_end_pos hr_end_le1 ⟨hτ_pos, hτ_le_ratio⟩ hp₁_ball hp₂_ball
            (by norm_num) hp₁₂_le)
    have hbridge := twoStep_bridge_of_interior_lower hD.isOpen hpD hα hs_pos ht_mid_pos
      hc_mass_pos.le hM_fin_nn (hmass hD hDc s hs_mem x hxD) (hmass hD hDc s hs_mem y hyD) hmid
    have hbf_x : dirichletBoundaryFactor α D T x ≤ dirichletBoundaryFactor α D t x :=
      dirichletBoundaryFactor_anti_time hα D ht_pos ht.2 x
    have hbf_y : dirichletBoundaryFactor α D T y ≤ dirichletBoundaryFactor α D t y :=
      dirichletBoundaryFactor_anti_time hα D ht_pos ht.2 y
    have hAinv_le : A⁻¹ ≤ c_lo_pre := by
      have hle : c_lo_pre⁻¹ ≤ A := le_max_right _ _
      simpa only [inv_inv] using (inv_le_inv₀ hA_pos (inv_pos.mpr hc_lo_pre_pos)).mpr hle
    have hbfT_nn : 0 ≤ dirichletBoundaryFactor α D T x * dirichletBoundaryFactor α D T y :=
      mul_nonneg (dirichletBoundaryFactor_nonneg α D T x) (dirichletBoundaryFactor_nonneg α D T y)
    have hbf_prod : dirichletBoundaryFactor α D T x * dirichletBoundaryFactor α D T y ≤
        dirichletBoundaryFactor α D t x * dirichletBoundaryFactor α D t y :=
      mul_le_mul hbf_x hbf_y (dirichletBoundaryFactor_nonneg α D T y)
        (dirichletBoundaryFactor_nonneg α D t x)
    calc A⁻¹ * dirichletBoundaryFactor α D T x * dirichletBoundaryFactor α D T y
        = A⁻¹ * (dirichletBoundaryFactor α D T x * dirichletBoundaryFactor α D T y) := by ring
      _ ≤ c_lo_pre * (dirichletBoundaryFactor α D t x * dirichletBoundaryFactor α D t y) :=
          mul_le_mul hAinv_le hbf_prod hbfT_nn hc_lo_pre_pos.le
      _ = c_mass ^ 2 * dirichletBoundaryFactor α D t x * dirichletBoundaryFactor α D t y *
            M_fin := by dsimp only [c_lo_pre, M_fin]; ring
      _ ≤ pD D t x y := hbridge
  · -- Upper bound via `exists_c1Holder_smallTime_upper`
    have hup_xy := hup hD hDc t ht_mem x hxD y hyD
    have hprof_le : stableLikeSmallTimeProfile β d α C₂⁻¹ γ_up⁻¹ T t (‖x - y‖ / 6) ≤
        M_diag * (T / 3) ^ (-(d : ℝ) / α) :=
      (stableLikeSmallTimeProfile_le_diag β d hα (inv_nonneg.mpr (zero_le_one.trans hC₂1))
        ht_pos ht.2 (div_nonneg (norm_nonneg _) (by norm_num))).trans
        (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos (by positivity) ht.1
            (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg d)) hα.le))
          (zero_le_one.trans hM_diag1))
    have hbf_x := dirichletBoundaryFactor_le_two_mul_of_third_le hα D hT ht.1 x
    have hbf_y := dirichletBoundaryFactor_le_two_mul_of_third_le hα D hT ht.1 y
    have hbf_prod : dirichletBoundaryFactor α D t x * dirichletBoundaryFactor α D t y ≤
        4 * (dirichletBoundaryFactor α D T x * dirichletBoundaryFactor α D T y) := by
      have h1 := mul_le_mul hbf_x hbf_y (dirichletBoundaryFactor_nonneg α D t y)
        (mul_nonneg zero_le_two (dirichletBoundaryFactor_nonneg α D T x))
      linarith
    have hA_ge : 4 * c_up * M_diag * (T / 3) ^ (-(d : ℝ) / α) ≤ A :=
      (le_max_right _ _).trans (le_max_left _ _)
    calc pD D t x y
        ≤ c_up * dirichletBoundaryFactor α D t x * dirichletBoundaryFactor α D t y *
            stableLikeSmallTimeProfile β d α C₂⁻¹ γ_up⁻¹ T t (‖x - y‖ / 6) := hup_xy
      _ ≤ c_up * (dirichletBoundaryFactor α D t x * dirichletBoundaryFactor α D t y) *
            (M_diag * (T / 3) ^ (-(d : ℝ) / α)) := by
          rw [mul_assoc c_up]
          exact mul_le_mul_of_nonneg_left hprof_le
            (mul_nonneg (zero_le_one.trans hc_up1)
              (mul_nonneg (dirichletBoundaryFactor_nonneg α D t x)
                (dirichletBoundaryFactor_nonneg α D t y)))
      _ ≤ c_up * (4 * (dirichletBoundaryFactor α D T x * dirichletBoundaryFactor α D T y)) *
            (M_diag * (T / 3) ^ (-(d : ℝ) / α)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hbf_prod (zero_le_one.trans hc_up1))
            (mul_nonneg (zero_le_one.trans hM_diag1) (Real.rpow_nonneg (by positivity) _))
      _ = (4 * c_up * M_diag * (T / 3) ^ (-(d : ℝ) / α)) *
            (dirichletBoundaryFactor α D T x * dirichletBoundaryFactor α D T y) := by ring
      _ ≤ A * (dirichletBoundaryFactor α D T x * dirichletBoundaryFactor α D T y) :=
          mul_le_mul_of_nonneg_right hA_ge
            (mul_nonneg (dirichletBoundaryFactor_nonneg α D T x)
              (dirichletBoundaryFactor_nonneg α D T y))
      _ = A * dirichletBoundaryFactor α D T x * dirichletBoundaryFactor α D T y := by ring

private lemma exists_survival_contraction (hd : 1 ≤ d)
    (hsys : IsJumpHuntHeatKernel β α ψ κ p pD) {R t₀ : ℝ} (hR : 0 < R) (ht₀ : 0 < t₀) :
    ∃ δ ∈ Ioo (0 : ℝ) 1, ∀ (x₀ : EuclideanSpace ℝ (Fin d)) {D : Set (EuclideanSpace ℝ (Fin d))},
      IsOpen D → D ⊆ Metric.ball x₀ R →
        ∀ (n : ℕ) (x : EuclideanSpace ℝ (Fin d)),
          survivalProb (pD D) D (((n + 1 : ℕ) : ℝ) * t₀) x volume ≤ (1 - δ) ^ (n + 1) := by
  have hα : 0 < α := hsys.admissible.alpha_pos
  set m_ext : ℕ := Nat.ceil (4 * (2 * R + 2)) + 1
  have hm_ge1 : 1 ≤ m_ext := Nat.le_add_left 1 _
  have hm_pos : (0 : ℝ) < (m_ext : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_ge : 4 * (2 * R + 2) ≤ (m_ext : ℝ) := by
    have h1 : 4 * (2 * R + 2) ≤ (Nat.ceil (4 * (2 * R + 2)) : ℝ) := Nat.le_ceil _
    dsimp only [m_ext]; push_cast; linarith
  set τ_ext : ℝ := t₀ / (m_ext : ℝ)
  have hτ_pos : 0 < τ_ext := div_pos ht₀ hm_pos
  set r_ext : ℝ := 1 / 2
  set c_ratio : ℝ := τ_ext / r_ext ^ α
  obtain ⟨c_step, hc_step_pos, hstep_sc⟩ := exists_open_interior_lower_scaled hsys c_ratio
  set M_ext : ℝ := c_step * min (τ_ext ^ (-(d : ℝ) / α)) (τ_ext * (3 / 4 : ℝ) ^ (-(d : ℝ) - α))
  have hM_pos : 0 < M_ext :=
    mul_pos hc_step_pos (lt_min (Real.rpow_pos_of_pos hτ_pos _)
      (mul_pos hτ_pos (Real.rpow_pos_of_pos (by norm_num) _)))
  set V_8 : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 8))
  have hV_8_pos : 0 < V_8 := by
    dsimp only [V_8]
    rw [volume_real_ball_eq d 0 (by norm_num)]
    exact mul_pos (pow_pos (by norm_num) d) (volume_real_unitBall_pos d)
  set V_2 : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))
  have hV_2_pos : 0 < V_2 := by
    dsimp only [V_2]
    rw [volume_real_ball_eq d 0 (by norm_num)]
    exact mul_pos (pow_pos (by norm_num) d) (volume_real_unitBall_pos d)
  set c_ext : ℝ := M_ext ^ m_ext * V_8 ^ (m_ext - 1)
  have hc_ext_pos : 0 < c_ext := mul_pos (pow_pos hM_pos _) (pow_pos hV_8_pos _)
  set δ : ℝ := min (1 / 2) (c_ext * V_2)
  have hδ_mem : δ ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_min (by norm_num) (mul_pos hc_ext_pos hV_2_pos), (min_le_left _ _).trans_lt (by norm_num)⟩
  refine ⟨δ, hδ_mem, fun x₀ {D} hD_open hD_sub ↦ ?_⟩
  have hpD := hsys.killedFamily.isSymmetricSubMarkovDensity hD_open
  have hp_amb := hsys.killedFamily.isSymmetricSubMarkovDensity_ambient
  obtain ⟨q, hq_sub, hq_dist⟩ := exists_exterior_ball_of_subset_ball hd hR x₀ hD_sub
  have hstep_one : ∀ x : EuclideanSpace ℝ (Fin d), survivalProb (pD D) D t₀ x volume ≤ 1 - δ := by
    intro x
    by_cases hxD : x ∈ D
    · have hker_ext : ∀ z ∈ Metric.ball q (1 / 2), c_ext ≤ p t₀ x z := by
        intro z hz
        let w : Fin (m_ext + 1) → EuclideanSpace ℝ (Fin d) :=
          fun i ↦ x + ((i.val : ℝ) / (m_ext : ℝ)) • (z - x)
        have hw0 : w 0 = x := by simp [w]
        have hwm : w ⟨m_ext, Nat.lt_succ_self m_ext⟩ = z := by
          dsimp only [w]; rw [div_self hm_pos.ne', one_smul, add_sub_cancel]
        have hch := chain_kernel_lower (pD := pD)
          (hsys.killedFamily.isSymmetricSubMarkovDensity isOpen_univ) hm_ge1
          (by norm_num : (0 : ℝ) < 1 / 8) hτ_pos hM_pos.le (z := w)
          (fun _ _ _ ↦ subset_univ _)
          (fun i p₁ hp₁ p₂ hp₂ ↦ ?_)
        · rw [hw0, hwm, mul_div_cancel₀ t₀ hm_pos.ne', hsys.killedFamily.pD_univ] at hch
          exact hch
        · have hp₁_d : ‖p₁ - w i.castSucc‖ ≤ 1 / 8 := by
            by_cases h0 : i.val = 0
            · simp only [h0, ↓reduceIte] at hp₁
              rw [hp₁, show i.castSucc = 0 from Fin.ext h0, sub_self, norm_zero]; norm_num
            · simp only [h0, ↓reduceIte] at hp₁
              rw [Metric.mem_ball, dist_eq_norm] at hp₁; exact hp₁.le
          have hp₂_d : ‖p₂ - w i.succ‖ ≤ 1 / 8 := by
            by_cases hm1 : i.val + 1 = m_ext
            · simp only [hm1, ↓reduceIte] at hp₂
              rw [hp₂, show i.succ = ⟨m_ext, Nat.lt_succ_self m_ext⟩ from Fin.ext hm1, sub_self,
                norm_zero]; norm_num
            · simp only [hm1, ↓reduceIte] at hp₂
              rw [Metric.mem_ball, dist_eq_norm] at hp₂; exact hp₂.le
          have hw_step : ‖w i.castSucc - w i.succ‖ ≤ 1 / 4 := by
            have hdiff : w i.succ - w i.castSucc = ((1 : ℝ) / (m_ext : ℝ)) • (z - x) := by
              dsimp only [w]
              rw [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one, add_div, add_smul]
              abel
            rw [norm_sub_rev, hdiff, norm_smul, Real.norm_of_nonneg (by positivity),
              norm_sub_rev z x]
            have hzx := hq_dist x hxD z hz
            calc (1 / (m_ext : ℝ)) * ‖x - z‖
                ≤ (1 / (4 * (2 * R + 2))) * (2 * R + 2) :=
                  mul_le_mul (one_div_le_one_div_of_le (by positivity) hm_ge) hzx.le
                    (norm_nonneg _) (by positivity)
              _ = 1 / 4 := by field_simp [show (2 * R + 2 : ℝ) ≠ 0 by linarith]
          have hp₁₂ : ‖p₁ - p₂‖ ≤ 1 / 2 := by
            have htri1 := norm_sub_le_norm_sub_add_norm_sub p₁ (w i.castSucc) (w i.succ)
            have htri2 := norm_sub_le_norm_sub_add_norm_sub p₁ (w i.succ) p₂
            rw [norm_sub_rev (w i.succ) p₂] at htri2; linarith
          have hτ_rat : τ_ext ≤ c_ratio * r_ext ^ α := by
            dsimp only [c_ratio]
            rw [div_mul_cancel₀ τ_ext (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < r_ext) α).ne']
          have hsc := hstep_sc isOpen_univ (by norm_num : (0 : ℝ) < r_ext)
            (by norm_num : r_ext ≤ 1) ⟨hτ_pos, hτ_rat⟩ (subset_univ _) (subset_univ _)
            (by norm_num : (0 : ℝ) < 1 / 2) hp₁₂
          rw [show (1 / 2 : ℝ) + r_ext / 2 = 3 / 4 by dsimp only [r_ext]; norm_num,
            stableLikeRadialProfile_eq_rpow_of_mem_Ioc d α hsys.admissible.hasTemperingProfile
              ⟨by norm_num, by norm_num⟩] at hsc
          exact hsc
      have hsurv_le_amb : survivalProb (pD D) D t₀ x volume ≤ ∫ y in D, p t₀ x y :=
        setIntegral_mono_on (hpD.integrableOn ht₀ x) ((hp_amb.integrableOn ht₀ x).mono_set
          (subset_univ _)) hD_open.measurableSet fun y _ ↦
            hsys.killedFamily.le_ambient hD_open ht₀ x y
      have hball_int : c_ext * V_2 ≤ ∫ y in Metric.ball q (1 / 2), p t₀ x y := by
        have h1 : ∫ _y in Metric.ball q (1 / 2), c_ext ≤ ∫ y in Metric.ball q (1 / 2), p t₀ x y :=
          setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne)
            ((hp_amb.integrableOn ht₀ x).mono_set (subset_univ _))
            Metric.isOpen_ball.measurableSet hker_ext
        have hvol_eq : volume.real (Metric.ball q (1 / 2)) = V_2 := by
          dsimp only [V_2]
          rw [volume_real_ball_eq d q (by norm_num), ← volume_real_ball_eq d 0 (by norm_num)]
        rw [setIntegral_const, smul_eq_mul, hvol_eq, mul_comm] at h1
        exact h1
      have hdisj : Disjoint D (Metric.ball q (1 / 2)) :=
        Set.disjoint_right.mpr fun z hz ↦ hq_sub hz
      have hunion : (∫ y in D, p t₀ x y) + (∫ y in Metric.ball q (1 / 2), p t₀ x y) ≤ 1 := by
        rw [← setIntegral_union hdisj Metric.isOpen_ball.measurableSet
          ((hp_amb.integrableOn ht₀ x).mono_set (subset_univ _))
          ((hp_amb.integrableOn ht₀ x).mono_set (subset_univ _))]
        calc ∫ y in D ∪ Metric.ball q (1 / 2), p t₀ x y
            ≤ ∫ y in Set.univ, p t₀ x y :=
              setIntegral_mono_set (hp_amb.integrableOn ht₀ x)
                (ae_of_all _ fun y ↦ hp_amb.nonneg ht₀ x y) (subset_univ _).eventuallySubset
          _ = survivalProb p Set.univ t₀ x volume := rfl
          _ = 1 := hsys.killedFamily.conservative ht₀ x
      have hδ_le : δ ≤ c_ext * V_2 := min_le_right _ _
      linarith
    · have hzero : survivalProb (pD D) D t₀ x volume = 0 := by
        rw [survivalProb_apply]
        exact setIntegral_eq_zero_of_forall_eq_zero fun y _ ↦
          hpD.eq_zero_of_notMem ht₀ (Or.inl hxD)
      rw [hzero]; linarith [hδ_mem.2]
  intro n
  induction n with
  | zero =>
    intro x
    simpa only [zero_add, Nat.cast_one, one_mul, pow_one] using hstep_one x
  | succ n ih =>
    intro x
    have hsplit : (((n + 1 + 1 : ℕ) : ℝ) * t₀) = ((n + 1 : ℕ) : ℝ) * t₀ + t₀ := by
      push_cast; ring
    have hs_pos : 0 < ((n + 1 : ℕ) : ℝ) * t₀ := mul_pos (Nat.cast_pos.mpr (by omega)) ht₀
    rw [hsplit]
    calc survivalProb (pD D) D (((n + 1 : ℕ) : ℝ) * t₀ + t₀) x volume
        ≤ (1 - δ) * survivalProb (pD D) D (((n + 1 : ℕ) : ℝ) * t₀) x volume :=
          survivalProb_add_le_mul hpD hs_pos ht₀ (by linarith [hδ_mem.2]) hstep_one x
      _ ≤ (1 - δ) * (1 - δ) ^ (n + 1) :=
          mul_le_mul_of_nonneg_left (ih x) (by linarith [hδ_mem.2])
      _ = (1 - δ) ^ (n + 1 + 1) := by rw [← pow_succ']

end FixedTimeAndSurvival

/-! ### 4. Elementary Two-Sided Fekete Sandwich and Large-Time Spectral Bounds -/

section FeketeAndSpectral

private lemma fekete_twoSided_exp_bounds {T A B δ t₀ : ℝ}
    (hT : 0 < T) (hA : 1 ≤ A) (hB : 0 < B) (hδ : δ ∈ Ioo (0 : ℝ) 1)
    (ht₀ : 0 < t₀) (h3t₀ : 3 * t₀ = T)
    {J : ℝ → ℝ}
    (hJ_pos : ∀ s ≥ T, 0 < J s)
    (hJ_le : ∀ s ≥ T, J s ≤ B)
    (hJ_mul : ∀ s₁ ≥ T, ∀ s₂ ≥ T,
      (A ^ 8)⁻¹ * J s₁ * J s₂ ≤ J (s₁ + s₂) ∧ J (s₁ + s₂) ≤ A ^ 8 * J s₁ * J s₂)
    (hJ_decay : ∀ n : ℕ, 2 ≤ n → J (((n + 1 : ℕ) : ℝ) * t₀) ≤ B * (1 - δ) ^ n) :
    ∃ eig > 0, ∀ s ≥ T,
      (A ^ 8)⁻¹ * Real.exp (-eig * s) ≤ J s ∧ J s ≤ A ^ 8 * Real.exp (-eig * s) := by
  have hA_pos : 0 < A := zero_lt_one.trans_le hA
  set C_log : ℝ := Real.log (A ^ 8)
  have hC_nn : 0 ≤ C_log := Real.log_nonneg (one_le_pow₀ hA)
  let g : ℝ → ℝ := fun s ↦ -Real.log (J s) - C_log
  let h : ℝ → ℝ := fun s ↦ -Real.log (J s) + C_log
  have hgh : ∀ s, g s ≤ h s := fun s ↦ by dsimp only [g, h]; linarith
  have hg_super : ∀ s₁ ≥ T, ∀ s₂ ≥ T, g s₁ + g s₂ ≤ g (s₁ + s₂) := by
    intro s₁ hs₁ s₂ hs₂
    have h1 := Real.log_le_log (hJ_pos (s₁ + s₂) (by linarith)) (hJ_mul s₁ hs₁ s₂ hs₂).2
    rw [Real.log_mul (mul_pos (pow_pos hA_pos 8) (hJ_pos s₁ hs₁)).ne' (hJ_pos s₂ hs₂).ne',
      Real.log_mul (pow_pos hA_pos 8).ne' (hJ_pos s₁ hs₁).ne'] at h1
    dsimp only [g, C_log]; linarith
  have hh_sub : ∀ s₁ ≥ T, ∀ s₂ ≥ T, h (s₁ + s₂) ≤ h s₁ + h s₂ := by
    intro s₁ hs₁ s₂ hs₂
    have h1 := Real.log_le_log
      (mul_pos (mul_pos (inv_pos.mpr (pow_pos hA_pos 8)) (hJ_pos s₁ hs₁)) (hJ_pos s₂ hs₂))
      (hJ_mul s₁ hs₁ s₂ hs₂).1
    rw [Real.log_mul (mul_pos (inv_pos.mpr (pow_pos hA_pos 8)) (hJ_pos s₁ hs₁)).ne'
        (hJ_pos s₂ hs₂).ne',
      Real.log_mul (inv_pos.mpr (pow_pos hA_pos 8)).ne' (hJ_pos s₁ hs₁).ne',
      Real.log_inv] at h1
    dsimp only [h, C_log]; linarith
  have hg_nat : ∀ (k : ℕ) {s : ℝ}, 1 ≤ k → T ≤ s → (k : ℝ) * g s ≤ g ((k : ℝ) * s) := by
    intro k s hk hs
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0; simp
      · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
        have hks : T ≤ (k : ℝ) * s := hs.trans (le_mul_of_one_le_left (hT.le.trans hs)
          (by exact_mod_cast hk1))
        calc (((k + 1 : ℕ) : ℝ)) * g s
            = (k : ℝ) * g s + g s := by push_cast; ring
          _ ≤ g ((k : ℝ) * s) + g s := add_le_add (ih hk1) le_rfl
          _ ≤ g ((k : ℝ) * s + s) := hg_super _ hks s hs
          _ = g (((k + 1 : ℕ) : ℝ) * s) := by push_cast; ring_nf
  have hh_nat : ∀ (n : ℕ) {u : ℝ}, 1 ≤ n → T ≤ u → h ((n : ℝ) * u) ≤ (n : ℝ) * h u := by
    intro n u hn hu
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases hn0 : n = 0
      · subst hn0; simp
      · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
        have hnu : T ≤ (n : ℝ) * u := hu.trans (le_mul_of_one_le_left (hT.le.trans hu)
          (by exact_mod_cast hn1))
        calc h (((n + 1 : ℕ) : ℝ) * u)
            = h ((n : ℝ) * u + u) := by push_cast; ring_nf
          _ ≤ h ((n : ℝ) * u) + h u := hh_sub _ hnu u hu
          _ ≤ (n : ℝ) * h u + h u := add_le_add (ih hn1) le_rfl
          _ = (((n + 1 : ℕ) : ℝ)) * h u := by push_cast; ring
  set G_min : ℝ := -Real.log B - C_log
  have hg_ge_Gmin : ∀ r ≥ T, G_min ≤ g r := fun r hr ↦ by
    have h1 := Real.log_le_log (hJ_pos r hr) (hJ_le r hr)
    dsimp only [g, G_min]; linarith
  have hcross : ∀ s ≥ T, ∀ u ≥ T, g s / s ≤ h u / u := by
    intro s hs u hu
    have hs_pos : 0 < s := hT.trans_le hs
    have hu_pos : 0 < u := hT.trans_le hu
    let k : ℕ → ℕ := fun n ↦ Nat.floor (((n : ℝ) * u - T) / s)
    have hk_tendsto : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 (u / s)) := by
      have hlo : Tendsto (fun n : ℕ ↦ u / s - (T / s + 1) / (n : ℝ)) atTop (𝓝 (u / s)) := by
        simpa only [sub_zero] using (tendsto_const_nhds (x := u / s)).sub
          (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      have hhi : Tendsto (fun n : ℕ ↦ u / s - (T / s) / (n : ℝ)) atTop (𝓝 (u / s)) := by
        simpa only [sub_zero] using (tendsto_const_nhds (x := u / s)).sub
          (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
      · filter_upwards [eventually_ge_atTop (Nat.ceil ((T + s) / u) + 1)] with n hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        have hfl_lt := Nat.lt_floor_add_one (((n : ℝ) * u - T) / s)
        have h1 : (n : ℝ) * (u / s) - (T / s + 1) ≤ (k n : ℝ) := by
          have : ((n : ℝ) * u - T) / s = (n : ℝ) * (u / s) - T / s := by ring
          dsimp only [k]; linarith
        have h2 := div_le_div_of_nonneg_right h1 hn_pos.le
        rw [sub_div, mul_div_cancel_left₀ _ hn_pos.ne'] at h2
        exact h2
      · filter_upwards [eventually_ge_atTop (Nat.ceil ((T + s) / u) + 1)] with n hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        have hnu_ge : T + s ≤ (n : ℝ) * u := by
          have h1 : (T + s) / u ≤ (n : ℝ) :=
            (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil ((T + s) / u) ≤ n))
          exact (div_le_iff₀ hu_pos).mp h1
        have hfl_le : (k n : ℝ) ≤ ((n : ℝ) * u - T) / s :=
          Nat.floor_le (div_nonneg (by linarith) hs_pos.le)
        have h1 : (k n : ℝ) ≤ (n : ℝ) * (u / s) - T / s := by
          have : ((n : ℝ) * u - T) / s = (n : ℝ) * (u / s) - T / s := by ring
          linarith
        have h2 := div_le_div_of_nonneg_right h1 hn_pos.le
        rw [sub_div, mul_div_cancel_left₀ _ hn_pos.ne'] at h2
        exact h2
    have hlim : Tendsto (fun n : ℕ ↦ ((k n : ℝ) / (n : ℝ)) * g s + G_min / (n : ℝ)) atTop
        (𝓝 ((u / s) * g s)) := by
      simpa only [add_zero] using
        (hk_tendsto.mul_const (g s)).add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    have hev : ∀ᶠ n : ℕ in atTop, ((k n : ℝ) / (n : ℝ)) * g s + G_min / (n : ℝ) ≤ h u := by
      filter_upwards [eventually_ge_atTop (Nat.ceil ((T + s) / u) + 1)] with n hn
      have hn1 : 1 ≤ n := by omega
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hnu_ge : T + s ≤ (n : ℝ) * u := by
        have h1 : (T + s) / u ≤ (n : ℝ) :=
          (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil ((T + s) / u) ≤ n))
        exact (div_le_iff₀ hu_pos).mp h1
      have hdiv_ge1 : 1 ≤ ((n : ℝ) * u - T) / s := (one_le_div hs_pos).mpr (by linarith)
      have hk1 : 1 ≤ k n := Nat.one_le_iff_ne_zero.mpr (Nat.floor_pos.mpr hdiv_ge1).ne'
      have hks_ge : T ≤ (k n : ℝ) * s := hs.trans (le_mul_of_one_le_left hs_pos.le
        (by exact_mod_cast hk1))
      have hks_le : (k n : ℝ) * s ≤ (n : ℝ) * u - T := by
        exact (le_div_iff₀ hs_pos).mp (Nat.floor_le (by linarith))
      set r : ℝ := (n : ℝ) * u - (k n : ℝ) * s
      have hr_ge : T ≤ r := by dsimp only [r]; linarith
      have hstep : (k n : ℝ) * g s + G_min ≤ (n : ℝ) * h u := by
        calc (k n : ℝ) * g s + G_min
            ≤ g ((k n : ℝ) * s) + g r := add_le_add (hg_nat (k n) hk1 hs) (hg_ge_Gmin r hr_ge)
          _ ≤ g ((k n : ℝ) * s + r) := hg_super _ hks_ge r hr_ge
          _ = g ((n : ℝ) * u) := by dsimp only [r]; ring_nf
          _ ≤ h ((n : ℝ) * u) := hgh _
          _ ≤ (n : ℝ) * h u := hh_nat n hn1 hu
      have hdiv := div_le_div_of_nonneg_right hstep hn_pos.le
      rw [add_div, mul_div_right_comm, mul_div_cancel_left₀ _ hn_pos.ne'] at hdiv
      exact hdiv
    have hus : (u / s) * g s ≤ h u := le_of_tendsto hlim hev
    calc g s / s = (u / s) * g s / u := by field_simp [hu_pos.ne', hs_pos.ne']
      _ ≤ h u / u := div_le_div_of_nonneg_right hus hu_pos.le
  let S_rat : Set ℝ := (fun s ↦ g s / s) '' Ici T
  have hS_ne : S_rat.Nonempty := ⟨g T / T, T, le_rfl, rfl⟩
  have hS_bdd : BddAbove S_rat := ⟨h T / T, fun _ ⟨s, hs, hr⟩ ↦ hr ▸ hcross s hs T le_rfl⟩
  set eig : ℝ := sSup S_rat
  have hbounds : ∀ s ≥ T,
      (A ^ 8)⁻¹ * Real.exp (-eig * s) ≤ J s ∧ J s ≤ A ^ 8 * Real.exp (-eig * s) := by
    intro s hs
    have hs_pos : 0 < s := hT.trans_le hs
    have hlo_div : g s / s ≤ eig := le_csSup hS_bdd ⟨s, hs, rfl⟩
    have hhi_div : eig ≤ h s / s := csSup_le hS_ne fun _ ⟨s', hs', hr⟩ ↦ hr ▸ hcross s' hs' s hs
    have hlo_s : g s ≤ eig * s := (div_le_iff₀ hs_pos).mp hlo_div
    have hhi_s : eig * s ≤ h s := (le_div_iff₀ hs_pos).mp hhi_div
    constructor
    · have hlog : -C_log + (-eig * s) ≤ Real.log (J s) := by dsimp only [h] at hhi_s; linarith
      have hexp := Real.exp_le_exp.mpr hlog
      rw [Real.exp_add, Real.exp_neg, Real.exp_log (pow_pos hA_pos 8),
        Real.exp_log (hJ_pos s hs)] at hexp
      exact hexp
    · have hlog : Real.log (J s) ≤ C_log + (-eig * s) := by dsimp only [g] at hlo_s; linarith
      have hexp := Real.exp_le_exp.mpr hlog
      rw [Real.exp_add, Real.exp_log (pow_pos hA_pos 8), Real.exp_log (hJ_pos s hs)] at hexp
      exact hexp
  have heig_pos : 0 < eig := by
    have h1δ_pos : 0 < 1 - δ := by linarith [hδ.2]
    have h1δ_lt1 : 1 - δ < 1 := by linarith [hδ.1]
    have hlog_neg : Real.log (1 - δ) < 0 := Real.log_neg h1δ_pos h1δ_lt1
    have hlim_rhs : Tendsto
        (fun n : ℕ ↦ (Real.log (A ^ 8 * B) + (n : ℝ) * Real.log (1 - δ)) /
          (((n + 1 : ℕ) : ℝ) * t₀))
        atTop (𝓝 (Real.log (1 - δ) / t₀)) := by
      have h1 : Tendsto (fun n : ℕ ↦ Real.log (A ^ 8 * B) / (((n + 1 : ℕ) : ℝ) * t₀))
          atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).atTop_mul_const ht₀)
      have hratio : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
        have hrew : ∀ n : ℕ, (n : ℝ) / ((n + 1 : ℕ) : ℝ) = 1 - 1 / ((n : ℝ) + 1) := fun n ↦ by
          have hne : (n : ℝ) + 1 ≠ 0 := by positivity
          push_cast; field_simp [hne]; ring
        simp_rw [hrew]
        simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub
          (tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      have h2 : Tendsto (fun n : ℕ ↦
          ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) * (Real.log (1 - δ) / t₀)) atTop
          (𝓝 (Real.log (1 - δ) / t₀)) := by
        simpa only [one_mul] using hratio.mul_const (Real.log (1 - δ) / t₀)
      have hsum : Tendsto (fun n : ℕ ↦
          Real.log (A ^ 8 * B) / (((n + 1 : ℕ) : ℝ) * t₀) +
            ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) * (Real.log (1 - δ) / t₀))
          atTop (𝓝 (Real.log (1 - δ) / t₀)) := by
        simpa only [zero_add] using h1.add h2
      refine hsum.congr fun n ↦ ?_
      have hne1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      field_simp [hne1, ht₀.ne']
    have hev : ∀ᶠ n : ℕ in atTop,
        -eig ≤ (Real.log (A ^ 8 * B) + (n : ℝ) * Real.log (1 - δ)) /
          (((n + 1 : ℕ) : ℝ) * t₀) := by
      filter_upwards [eventually_ge_atTop 2] with n hn
      set tn : ℝ := ((n + 1 : ℕ) : ℝ) * t₀
      have htn_geT : T ≤ tn := by
        have h3 : (3 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ n + 1)
        dsimp only [tn]; rw [← h3t₀]
        exact mul_le_mul_of_nonneg_right h3 ht₀.le
      have htn_pos : 0 < tn := hT.trans_le htn_geT
      have hcomb : (A ^ 8)⁻¹ * Real.exp (-eig * tn) ≤ B * (1 - δ) ^ n :=
        (hbounds tn htn_geT).1.trans (hJ_decay n hn)
      have hmul : Real.exp (-eig * tn) ≤ (A ^ 8 * B) * (1 - δ) ^ n := by
        have h1 := mul_le_mul_of_nonneg_left hcomb (pow_pos hA_pos 8).le
        rw [← mul_assoc, mul_inv_cancel₀ (pow_pos hA_pos 8).ne', one_mul] at h1
        linarith
      have hlog := Real.log_le_log (Real.exp_pos _) hmul
      rw [Real.log_exp, Real.log_mul (mul_pos (pow_pos hA_pos 8) hB).ne' (pow_pos h1δ_pos n).ne',
        Real.log_pow] at hlog
      have hdiv := div_le_div_of_nonneg_right hlog htn_pos.le
      rwa [mul_div_cancel_right₀ _ htn_pos.ne'] at hdiv
    have hle : -eig ≤ Real.log (1 - δ) / t₀ := ge_of_tendsto hlim_rhs hev
    have hneg : Real.log (1 - δ) / t₀ < 0 := div_neg_of_neg_of_pos hlog_neg ht₀
    linarith
  exact ⟨eig, heig_pos, hbounds⟩

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
  EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

private lemma exists_spectral_bounds_of_fixedTime_twoSided (hd : 1 ≤ d)
    (hα : 0 < α) {T R A δ : ℝ} (hT : 0 < T) (hA : 1 ≤ A) (hδ : δ ∈ Ioo (0 : ℝ) 1)
    {x₀ : EuclideanSpace ℝ (Fin d)} {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD_open : IsOpen D) (hD_ne : D.Nonempty) (hD_sub : D ⊆ Metric.ball x₀ R)
    (hDc : Dᶜ.Nonempty)
    (hpD : IsSymmetricSubMarkovDensity D (pD D) volume)
    (htwo : ∀ t ∈ Icc (T / 3) T, ∀ x ∈ D, ∀ y ∈ D,
      A⁻¹ * dirichletBoundaryFactor α D T x * dirichletBoundaryFactor α D T y ≤ pD D t x y ∧
      pD D t x y ≤ A * dirichletBoundaryFactor α D T x * dirichletBoundaryFactor α D T y)
    (hdiag_pos : ∀ t > 0, ∀ x ∈ D, 0 < pD D t x x)
    (hsurv_exp : ∀ (n : ℕ) (x : EuclideanSpace ℝ (Fin d)),
      survivalProb (pD D) D (((n + 1 : ℕ) : ℝ) * (T / 3)) x volume ≤ (1 - δ) ^ (n + 1)) :
    0 < principalDirichletEigenvalue (pD D) D volume ∧
      SatisfiesLargeTimeSpectralBounds (pD D) D α
        (principalDirichletEigenvalue (pD D) D volume) T (A ^ 15) := by
  have hA_pos : 0 < A := zero_lt_one.trans_le hA
  set t₀ : ℝ := T / 3
  have ht₀_pos : 0 < t₀ := by positivity
  have ht₀_mem : t₀ ∈ Icc (T / 3) T := ⟨le_rfl, by dsimp only [t₀]; linarith⟩
  have h2t₀_mem : 2 * t₀ ∈ Icc (T / 3) T :=
    ⟨by dsimp only [t₀]; linarith, by dsimp only [t₀]; linarith⟩
  let w : EuclideanSpace ℝ (Fin d) → ℝ := dirichletBoundaryFactor α D T
  have hw_nn : ∀ x, 0 ≤ w x := fun x ↦ dirichletBoundaryFactor_nonneg α D T x
  have hw_le1 : ∀ x, w x ≤ 1 := fun x ↦ dirichletBoundaryFactor_le_one hα.le D T x
  have hw_meas : Measurable w := measurable_dirichletBoundaryFactor α D T
  have hD_fin : volume D ≠ ⊤ := (measure_mono hD_sub).trans_lt measure_ball_lt_top |>.ne
  have hD_vol_pos : 0 < volume.real D := by
    obtain ⟨x₁, hx₁⟩ := hD_ne
    obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.mp hD_open x₁ hx₁
    have hpos : 0 < volume.real (Metric.ball x₁ r₁) := by
      rw [volume_real_ball_eq d x₁ hr₁]
      exact mul_pos (pow_pos hr₁ d) (volume_real_unitBall_pos d)
    exact hpos.trans_le (measureReal_mono hball₁ hD_fin)
  have hw2_int : IntegrableOn (fun x ↦ w x ^ 2) D volume := by
    refine (integrableOn_const (C := (1 : ℝ)) hD_fin).mono'
      (hw_meas.pow_const 2).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg (w x))]
    have hww := mul_le_mul (hw_le1 x) (hw_le1 x) (hw_nn x) zero_le_one
    linarith [sq (w x)]
  set I : ℝ := ∫ x in D, w x ^ 2
  -- Show `A⁻¹ ^ 3 ≤ I ≤ A ^ 3` from `2 * t₀ ∈ [T/3, T]`!
  obtain ⟨x₁, hx₁⟩ := hD_ne
  have hwx₁_pos : 0 < w x₁ := dirichletBoundaryFactor_pos α hD_open hDc hT hx₁
  have h2t₀_sand : A⁻¹ ^ 2 * w x₁ ^ 2 * I ≤ pD D (2 * t₀) x₁ x₁ ∧
      pD D (2 * t₀) x₁ x₁ ≤ A ^ 2 * w x₁ ^ 2 * I := by
    have hck : pD D (2 * t₀) x₁ x₁ = ∫ z in D, pD D t₀ x₁ z * pD D t₀ z x₁ := by
      simpa only [two_mul] using hpD.chapmanKolmogorov ht₀_pos ht₀_pos x₁ x₁
    rw [hck]
    constructor
    · have h1 : ∫ z in D, (A⁻¹ ^ 2 * w x₁ ^ 2) * w z ^ 2 ≤
          ∫ z in D, pD D t₀ x₁ z * pD D t₀ z x₁ :=
        setIntegral_mono_on (hw2_int.const_mul _) (hpD.integrableOn_mul ht₀_pos ht₀_pos x₁ x₁)
          hD_open.measurableSet fun z hz ↦ by
            have hxz := (htwo t₀ ht₀_mem x₁ hx₁ z hz).1
            have hzx := (htwo t₀ ht₀_mem z hz x₁ hx₁).1
            have hprod := mul_le_mul hxz hzx
              (mul_nonneg (mul_nonneg (inv_nonneg.mpr hA_pos.le) (hw_nn z)) (hw_nn x₁))
              (hpD.nonneg ht₀_pos x₁ z)
            linarith [show (A⁻¹ * w x₁ * w z) * (A⁻¹ * w z * w x₁) =
              (A⁻¹ ^ 2 * w x₁ ^ 2) * w z ^ 2 by ring]
      rwa [integral_const_mul] at h1
    · have h1 : ∫ z in D, pD D t₀ x₁ z * pD D t₀ z x₁ ≤
          ∫ z in D, (A ^ 2 * w x₁ ^ 2) * w z ^ 2 :=
        setIntegral_mono_on (hpD.integrableOn_mul ht₀_pos ht₀_pos x₁ x₁) (hw2_int.const_mul _)
          hD_open.measurableSet fun z hz ↦ by
            have hxz := (htwo t₀ ht₀_mem x₁ hx₁ z hz).2
            have hzx := (htwo t₀ ht₀_mem z hz x₁ hx₁).2
            have hprod := mul_le_mul hxz hzx (hpD.nonneg ht₀_pos z x₁)
              (mul_nonneg (mul_nonneg hA_pos.le (hw_nn x₁)) (hw_nn z))
            linarith [show (A * w x₁ * w z) * (A * w z * w x₁) =
              (A ^ 2 * w x₁ ^ 2) * w z ^ 2 by ring]
      rwa [integral_const_mul] at h1
  have hI_lo : (A ^ 3)⁻¹ ≤ I := by
    have h1 : A⁻¹ * w x₁ ^ 2 ≤ A ^ 2 * w x₁ ^ 2 * I := by
      have hlo := (htwo (2 * t₀) h2t₀_mem x₁ hx₁ x₁ hx₁).1
      linarith [h2t₀_sand.2, show A⁻¹ * w x₁ * w x₁ = A⁻¹ * w x₁ ^ 2 by ring]
    have h2 : A⁻¹ ≤ A ^ 2 * I := le_of_mul_le_mul_right
      (by linarith [show A ^ 2 * I * w x₁ ^ 2 = A ^ 2 * w x₁ ^ 2 * I by ring])
      (sq_pos_of_pos hwx₁_pos)
    calc (A ^ 3)⁻¹ = (A ^ 2)⁻¹ * A⁻¹ := by field_simp [hA_pos.ne']
      _ ≤ (A ^ 2)⁻¹ * (A ^ 2 * I) := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr (sq_nonneg A))
      _ = I := by rw [← mul_assoc, inv_mul_cancel₀ (pow_pos hA_pos 2).ne', one_mul]
  have hI_hi : I ≤ A ^ 3 := by
    have h1 : A⁻¹ ^ 2 * w x₁ ^ 2 * I ≤ A * w x₁ ^ 2 := by
      have hhi := (htwo (2 * t₀) h2t₀_mem x₁ hx₁ x₁ hx₁).2
      linarith [h2t₀_sand.1, show A * w x₁ * w x₁ = A * w x₁ ^ 2 by ring]
    have h2 : A⁻¹ ^ 2 * I ≤ A := le_of_mul_le_mul_right
      (by linarith [show A⁻¹ ^ 2 * I * w x₁ ^ 2 = A⁻¹ ^ 2 * w x₁ ^ 2 * I by ring])
      (sq_pos_of_pos hwx₁_pos)
    calc I = A ^ 2 * (A⁻¹ ^ 2 * I) := by field_simp [hA_pos.ne']
      _ ≤ A ^ 2 * A := mul_le_mul_of_nonneg_left h2 (sq_nonneg A)
      _ = A ^ 3 := by ring
  have hI_pos : 0 < I := (inv_pos.mpr (pow_pos hA_pos 3)).trans_le hI_lo
  -- Integrability and pointwise upper bound for `x ↦ pD D t x x` on `D` for `t > t₀`
  have hdiag_le : ∀ {t : ℝ}, t₀ < t → ∀ x ∈ D,
      pD D t x x ≤ A * survivalProb (pD D) D (t - t₀) x volume := by
    intro t ht x hxD
    have hts : 0 < t - t₀ := by linarith
    have hck : pD D t x x = ∫ z in D, pD D (t - t₀) x z * pD D t₀ z x := by
      simpa only [sub_add_cancel] using hpD.chapmanKolmogorov hts ht₀_pos x x
    rw [hck, survivalProb_apply]
    have h1 : ∫ z in D, pD D (t - t₀) x z * pD D t₀ z x ≤
        ∫ z in D, A * pD D (t - t₀) x z :=
      setIntegral_mono_on (hpD.integrableOn_mul hts ht₀_pos x x)
        ((hpD.integrableOn hts x).const_mul A) hD_open.measurableSet fun z hz ↦ by
          have hz_bd : pD D t₀ z x ≤ A := by
            have h2 := (htwo t₀ ht₀_mem z hz x hxD).2
            have hww : w z * w x ≤ 1 :=
              (mul_le_mul (hw_le1 z) (hw_le1 x) (hw_nn x) zero_le_one).trans_eq (mul_one 1)
            have h3 : A * (w z * w x) ≤ A * 1 := mul_le_mul_of_nonneg_left hww hA_pos.le
            linarith
          rw [mul_comm A]
          exact mul_le_mul_of_nonneg_left hz_bd (hpD.nonneg hts x z)
    rwa [integral_const_mul] at h1
  have hdiag_int : ∀ t ≥ T, IntegrableOn (fun x ↦ pD D t x x) D volume := by
    intro t ht
    have ht_gt : t₀ < t := by dsimp only [t₀]; linarith
    have hmeas : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ pD D t x x) :=
      hpD.measurable.comp ((measurable_const (a := t)).prodMk
        (measurable_id.prodMk measurable_id))
    refine (integrableOn_const (C := A) hD_fin).mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hD_open.measurableSet] with x hxD
    rw [Real.norm_of_nonneg (hpD.nonneg (ht₀_pos.trans ht_gt) x x)]
    exact (hdiag_le ht_gt x hxD).trans
      ((mul_le_mul_of_nonneg_left (hpD.survivalProb_le_one (by linarith) x) hA_pos.le).trans_eq
        (mul_one A))
  let J : ℝ → ℝ := fun t ↦ ∫ x in D, pD D t x x
  -- Rank-one factorization for every `t ≥ T`
  have hrank1 : ∀ t ≥ T, 0 < J t ∧ ∀ x ∈ D, ∀ y ∈ D,
      (A ^ 4)⁻¹ * I⁻¹ * J t * w x * w y ≤ pD D t x y ∧
      pD D t x y ≤ A ^ 4 * I⁻¹ * J t * w x * w y := by
    intro t ht
    set s : ℝ := t - 2 * t₀
    have hs_pos : 0 < s := by dsimp only [s, t₀]; linarith
    have hts_pos : 0 < t₀ + s := add_pos ht₀_pos hs_pos
    let K_left : EuclideanSpace ℝ (Fin d) → ℝ := fun v ↦ ∫ u in D, w u * pD D s u v
    have hKl_int : ∀ v, IntegrableOn (fun u ↦ w u * pD D s u v) D volume := fun v ↦ by
      have hmeas : Measurable (fun u ↦ w u * pD D s u v) :=
        hw_meas.mul (hpD.measurable.comp ((measurable_const (a := s)).prodMk
          (measurable_id.prodMk (measurable_const (a := v)))))
      refine ((hpD.integrableOn hs_pos v).congr (ae_of_all _ fun u ↦ hpD.symm hs_pos v u)).mono'
        hmeas.aestronglyMeasurable (ae_of_all _ fun u ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (hw_nn u) (hpD.nonneg hs_pos u v))]
      exact mul_le_of_le_one_left (hpD.nonneg hs_pos u v) (hw_le1 u)
    have hKl_nn : ∀ v, 0 ≤ K_left v := fun v ↦
      setIntegral_nonneg hD_open.measurableSet fun u _ ↦
        mul_nonneg (hw_nn u) (hpD.nonneg hs_pos u v)
    have hKl_le1 : ∀ v, K_left v ≤ 1 := fun v ↦ by
      have h1 : K_left v ≤ ∫ u in D, pD D s v u :=
        setIntegral_mono_on (hKl_int v) (hpD.integrableOn hs_pos v) hD_open.measurableSet
          fun u _ ↦ by
            rw [hpD.symm hs_pos v u]
            exact mul_le_of_le_one_left (hpD.nonneg hs_pos u v) (hw_le1 u)
      exact h1.trans (hpD.survivalProb_le_one hs_pos v)
    have hKl_meas : Measurable K_left := by
      have hjoint : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          w q.2 * pD D s q.2 q.1) :=
        (hw_meas.comp measurable_snd).mul
          (hpD.measurable.comp ((measurable_const (a := s)).prodMk
            (measurable_snd.prodMk measurable_fst)))
      exact hjoint.stronglyMeasurable.integral_prod_right'.measurable
    have hKw_int : IntegrableOn (fun v ↦ K_left v * w v) D volume := by
      refine (integrableOn_const (C := (1 : ℝ)) hD_fin).mono'
        (hKl_meas.mul hw_meas).aestronglyMeasurable (ae_of_all _ fun v ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (hKl_nn v) (hw_nn v))]
      exact (mul_le_mul (hKl_le1 v) (hw_le1 v) (hw_nn v) zero_le_one).trans_eq (mul_one 1)
    set M : ℝ := ∫ v in D, K_left v * w v
    have hmid_sand : ∀ x ∈ D, ∀ v ∈ D,
        A⁻¹ * w x * K_left v ≤ pD D (t₀ + s) x v ∧ pD D (t₀ + s) x v ≤ A * w x * K_left v := by
      intro x hx v hv
      rw [hpD.chapmanKolmogorov ht₀_pos hs_pos x v]
      constructor
      · have h1 : ∫ u in D, (A⁻¹ * w x) * (w u * pD D s u v) ≤
            ∫ u in D, pD D t₀ x u * pD D s u v :=
          setIntegral_mono_on ((hKl_int v).const_mul _)
            (hpD.integrableOn_mul ht₀_pos hs_pos x v) hD_open.measurableSet fun u hu ↦ by
              have hlo := (htwo t₀ ht₀_mem x hx u hu).1
              have hmul := mul_le_mul_of_nonneg_right hlo (hpD.nonneg hs_pos u v)
              linarith [show (A⁻¹ * w x * w u) * pD D s u v =
                (A⁻¹ * w x) * (w u * pD D s u v) by ring]
        rwa [integral_const_mul] at h1
      · have h1 : ∫ u in D, pD D t₀ x u * pD D s u v ≤
            ∫ u in D, (A * w x) * (w u * pD D s u v) :=
          setIntegral_mono_on (hpD.integrableOn_mul ht₀_pos hs_pos x v)
            ((hKl_int v).const_mul _) hD_open.measurableSet fun u hu ↦ by
              have hhi := (htwo t₀ ht₀_mem x hx u hu).2
              have hmul := mul_le_mul_of_nonneg_right hhi (hpD.nonneg hs_pos u v)
              linarith [show (A * w x * w u) * pD D s u v =
                (A * w x) * (w u * pD D s u v) by ring]
        rwa [integral_const_mul] at h1
    have hfull_sand : ∀ x ∈ D, ∀ y ∈ D,
        A⁻¹ ^ 2 * w x * w y * M ≤ pD D t x y ∧ pD D t x y ≤ A ^ 2 * w x * w y * M := by
      intro x hx y hy
      have hck : pD D t x y = ∫ v in D, pD D (t₀ + s) x v * pD D t₀ v y := by
        simpa only [s, show t₀ + (t - 2 * t₀) + t₀ = t by ring] using
          hpD.chapmanKolmogorov hts_pos ht₀_pos x y
      rw [hck]
      constructor
      · have h1 : ∫ v in D, (A⁻¹ ^ 2 * w x * w y) * (K_left v * w v) ≤
            ∫ v in D, pD D (t₀ + s) x v * pD D t₀ v y :=
          setIntegral_mono_on (hKw_int.const_mul _) (hpD.integrableOn_mul hts_pos ht₀_pos x y)
            hD_open.measurableSet fun v hv ↦ by
              have h1' := (hmid_sand x hx v hv).1
              have h2' := (htwo t₀ ht₀_mem v hv y hy).1
              have hmul := mul_le_mul h1' h2'
                (mul_nonneg (mul_nonneg (inv_nonneg.mpr hA_pos.le) (hw_nn v)) (hw_nn y))
                (hpD.nonneg hts_pos x v)
              linarith [show (A⁻¹ * w x * K_left v) * (A⁻¹ * w v * w y) =
                (A⁻¹ ^ 2 * w x * w y) * (K_left v * w v) by ring]
        rwa [integral_const_mul] at h1
      · have h1 : ∫ v in D, pD D (t₀ + s) x v * pD D t₀ v y ≤
            ∫ v in D, (A ^ 2 * w x * w y) * (K_left v * w v) :=
          setIntegral_mono_on (hpD.integrableOn_mul hts_pos ht₀_pos x y) (hKw_int.const_mul _)
            hD_open.measurableSet fun v hv ↦ by
              have h1' := (hmid_sand x hx v hv).2
              have h2' := (htwo t₀ ht₀_mem v hv y hy).2
              have hmul := mul_le_mul h1' h2' (hpD.nonneg ht₀_pos v y)
                (mul_nonneg (mul_nonneg hA_pos.le (hw_nn x)) (hKl_nn v))
              linarith [show (A * w x * K_left v) * (A * w v * w y) =
                (A ^ 2 * w x * w y) * (K_left v * w v) by ring]
        rwa [integral_const_mul] at h1
    have hM_pos : 0 < M := by
      have hpos := hdiag_pos t (hT.trans_le ht) x₁ hx₁
      have hhi := (hfull_sand x₁ hx₁ x₁ hx₁).2
      have hcoeff : 0 < A ^ 2 * w x₁ * w x₁ :=
        mul_pos (mul_pos (pow_pos hA_pos 2) hwx₁_pos) hwx₁_pos
      exact pos_of_mul_pos_right (hpos.trans_le hhi) hcoeff.le
    have hJ_sand : A⁻¹ ^ 2 * M * I ≤ J t ∧ J t ≤ A ^ 2 * M * I := by
      dsimp only [J]
      constructor
      · have h1 : ∫ x in D, (A⁻¹ ^ 2 * M) * w x ^ 2 ≤ ∫ x in D, pD D t x x :=
          setIntegral_mono_on (hw2_int.const_mul _) (hdiag_int t ht) hD_open.measurableSet
            fun x hx ↦ by
              have hlo := (hfull_sand x hx x hx).1
              linarith [show A⁻¹ ^ 2 * w x * w x * M = (A⁻¹ ^ 2 * M) * w x ^ 2 by ring]
        rwa [integral_const_mul] at h1
      · have h1 : ∫ x in D, pD D t x x ≤ ∫ x in D, (A ^ 2 * M) * w x ^ 2 :=
          setIntegral_mono_on (hdiag_int t ht) (hw2_int.const_mul _) hD_open.measurableSet
            fun x hx ↦ by
              have hhi := (hfull_sand x hx x hx).2
              linarith [show A ^ 2 * w x * w x * M = (A ^ 2 * M) * w x ^ 2 by ring]
        rwa [integral_const_mul] at h1
    have hJ_pos : 0 < J t :=
      (mul_pos (mul_pos (pow_pos (inv_pos.mpr hA_pos) 2) hM_pos) hI_pos).trans_le hJ_sand.1
    refine ⟨hJ_pos, fun x hx y hy ↦ ⟨?_, ?_⟩⟩
    · have hM_ge : (A ^ 2)⁻¹ * I⁻¹ * J t ≤ M := by
        have h1 : A ^ 2 * I * M = A ^ 2 * M * I := by ring
        have h2 := mul_le_mul_of_nonneg_left hJ_sand.2
          (mul_nonneg (inv_nonneg.mpr (pow_pos hA_pos 2).le) (inv_nonneg.mpr hI_pos.le))
        calc (A ^ 2)⁻¹ * I⁻¹ * J t
            ≤ (A ^ 2)⁻¹ * I⁻¹ * (A ^ 2 * M * I) := h2
          _ = M := by field_simp [hA_pos.ne', hI_pos.ne']
      calc (A ^ 4)⁻¹ * I⁻¹ * J t * w x * w y
          = A⁻¹ ^ 2 * w x * w y * ((A ^ 2)⁻¹ * I⁻¹ * J t) := by field_simp [hA_pos.ne']
        _ ≤ A⁻¹ ^ 2 * w x * w y * M :=
            mul_le_mul_of_nonneg_left hM_ge
              (mul_nonneg (mul_nonneg (sq_nonneg A⁻¹) (hw_nn x)) (hw_nn y))
        _ ≤ pD D t x y := (hfull_sand x hx y hy).1
    · have hM_le : M ≤ A ^ 2 * I⁻¹ * J t := by
        have h2 := mul_le_mul_of_nonneg_left hJ_sand.1
          (mul_nonneg (pow_pos hA_pos 2).le (inv_nonneg.mpr hI_pos.le))
        calc M = A ^ 2 * I⁻¹ * (A⁻¹ ^ 2 * M * I) := by field_simp [hA_pos.ne', hI_pos.ne']
          _ ≤ A ^ 2 * I⁻¹ * J t := h2
      calc pD D t x y
          ≤ A ^ 2 * w x * w y * M := (hfull_sand x hx y hy).2
        _ ≤ A ^ 2 * w x * w y * (A ^ 2 * I⁻¹ * J t) :=
            mul_le_mul_of_nonneg_left hM_le
              (mul_nonneg (mul_nonneg (sq_nonneg A) (hw_nn x)) (hw_nn y))
        _ = A ^ 4 * I⁻¹ * J t * w x * w y := by ring
  -- Multiplicativity of `J` on `[T, ∞)`
  have hJ_mul : ∀ s₁ ≥ T, ∀ s₂ ≥ T,
      (A ^ 8)⁻¹ * J s₁ * J s₂ ≤ J (s₁ + s₂) ∧ J (s₁ + s₂) ≤ A ^ 8 * J s₁ * J s₂ := by
    intro s₁ hs₁ s₂ hs₂
    have hs₁_pos : 0 < s₁ := hT.trans_le hs₁
    have hs₂_pos : 0 < s₂ := hT.trans_le hs₂
    have hpt : ∀ x ∈ D,
        (A ^ 8)⁻¹ * I⁻¹ * J s₁ * J s₂ * w x ^ 2 ≤ pD D (s₁ + s₂) x x ∧
        pD D (s₁ + s₂) x x ≤ A ^ 8 * I⁻¹ * J s₁ * J s₂ * w x ^ 2 := by
      intro x hx
      rw [hpD.chapmanKolmogorov hs₁_pos hs₂_pos x x]
      constructor
      · have h1 : ∫ y in D, ((A ^ 8)⁻¹ * I⁻¹ ^ 2 * J s₁ * J s₂ * w x ^ 2) * w y ^ 2 ≤
            ∫ y in D, pD D s₁ x y * pD D s₂ y x :=
          setIntegral_mono_on (hw2_int.const_mul _) (hpD.integrableOn_mul hs₁_pos hs₂_pos x x)
            hD_open.measurableSet fun y hy ↦ by
              have h1' := ((hrank1 s₁ hs₁).2 x hx y hy).1
              have h2' := ((hrank1 s₂ hs₂).2 y hy x hx).1
              have h2_nn : 0 ≤ (A ^ 4)⁻¹ * I⁻¹ * J s₂ * w y * w x := by
                have := (hrank1 s₂ hs₂).1; have := hw_nn y; have := hw_nn x; positivity
              have hmul := mul_le_mul h1' h2' h2_nn (hpD.nonneg hs₁_pos x y)
              have heq : ((A ^ 4)⁻¹ * I⁻¹ * J s₁ * w x * w y) *
                  ((A ^ 4)⁻¹ * I⁻¹ * J s₂ * w y * w x) =
                  ((A ^ 8)⁻¹ * I⁻¹ ^ 2 * J s₁ * J s₂ * w x ^ 2) * w y ^ 2 := by
                field_simp [hA_pos.ne', hI_pos.ne']
              linarith
        rw [integral_const_mul] at h1
        have heq : ((A ^ 8)⁻¹ * I⁻¹ ^ 2 * J s₁ * J s₂ * w x ^ 2) * I =
            (A ^ 8)⁻¹ * I⁻¹ * J s₁ * J s₂ * w x ^ 2 := by field_simp [hI_pos.ne']
        linarith
      · have h1 : ∫ y in D, pD D s₁ x y * pD D s₂ y x ≤
            ∫ y in D, (A ^ 8 * I⁻¹ ^ 2 * J s₁ * J s₂ * w x ^ 2) * w y ^ 2 :=
          setIntegral_mono_on (hpD.integrableOn_mul hs₁_pos hs₂_pos x x) (hw2_int.const_mul _)
            hD_open.measurableSet fun y hy ↦ by
              have h1' := ((hrank1 s₁ hs₁).2 x hx y hy).2
              have h2' := ((hrank1 s₂ hs₂).2 y hy x hx).2
              have h1_nn : 0 ≤ A ^ 4 * I⁻¹ * J s₁ * w x * w y := by
                have := (hrank1 s₁ hs₁).1; have := hw_nn x; have := hw_nn y; positivity
              have hmul := mul_le_mul h1' h2' (hpD.nonneg hs₂_pos y x) h1_nn
              have heq : (A ^ 4 * I⁻¹ * J s₁ * w x * w y) *
                  (A ^ 4 * I⁻¹ * J s₂ * w y * w x) =
                  (A ^ 8 * I⁻¹ ^ 2 * J s₁ * J s₂ * w x ^ 2) * w y ^ 2 := by ring
              linarith
        rw [integral_const_mul] at h1
        have heq : (A ^ 8 * I⁻¹ ^ 2 * J s₁ * J s₂ * w x ^ 2) * I =
            A ^ 8 * I⁻¹ * J s₁ * J s₂ * w x ^ 2 := by field_simp [hI_pos.ne']
        linarith
    have hsum_ge : T ≤ s₁ + s₂ := by linarith
    dsimp only [J]
    constructor
    · have h1 : ∫ x in D, ((A ^ 8)⁻¹ * I⁻¹ * J s₁ * J s₂) * w x ^ 2 ≤
          ∫ x in D, pD D (s₁ + s₂) x x :=
        setIntegral_mono_on (hw2_int.const_mul _) (hdiag_int (s₁ + s₂) hsum_ge)
          hD_open.measurableSet fun x hx ↦ (hpt x hx).1
      rw [integral_const_mul] at h1
      have heq : ((A ^ 8)⁻¹ * I⁻¹ * J s₁ * J s₂) * I = (A ^ 8)⁻¹ * J s₁ * J s₂ := by
        field_simp [hI_pos.ne']
      linarith
    · have h1 : ∫ x in D, pD D (s₁ + s₂) x x ≤
          ∫ x in D, (A ^ 8 * I⁻¹ * J s₁ * J s₂) * w x ^ 2 :=
        setIntegral_mono_on (hdiag_int (s₁ + s₂) hsum_ge) (hw2_int.const_mul _)
          hD_open.measurableSet fun x hx ↦ (hpt x hx).2
      rw [integral_const_mul] at h1
      have heq : (A ^ 8 * I⁻¹ * J s₁ * J s₂) * I = A ^ 8 * J s₁ * J s₂ := by
        field_simp [hI_pos.ne']
      linarith
  set B : ℝ := A * volume.real D
  have hB_pos : 0 < B := mul_pos hA_pos hD_vol_pos
  have hJ_le : ∀ s ≥ T, J s ≤ B := fun s hs ↦ by
    have hgt : t₀ < s := by dsimp only [t₀]; linarith
    have h1 : ∫ x in D, pD D s x x ≤ ∫ _x in D, A :=
      setIntegral_mono_on (hdiag_int s hs) (integrableOn_const hD_fin) hD_open.measurableSet
        fun x hx ↦ (hdiag_le hgt x hx).trans
          ((mul_le_mul_of_nonneg_left (hpD.survivalProb_le_one (by linarith) x) hA_pos.le).trans_eq
            (mul_one A))
    rw [setIntegral_const, smul_eq_mul, mul_comm] at h1
    exact h1
  have hJ_decay : ∀ n : ℕ, 2 ≤ n → J (((n + 1 : ℕ) : ℝ) * t₀) ≤ B * (1 - δ) ^ n := by
    intro n hn
    set tn : ℝ := ((n + 1 : ℕ) : ℝ) * t₀
    have htn_geT : T ≤ tn := by
      have h3 : (3 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ n + 1)
      dsimp only [tn, t₀]; nlinarith
    have htn_gt : t₀ < tn := by dsimp only [t₀]; linarith
    have hsub : tn - t₀ = (n : ℝ) * t₀ := by dsimp only [tn]; push_cast; ring
    have h1 : ∫ x in D, pD D tn x x ≤ ∫ _x in D, A * (1 - δ) ^ n :=
      setIntegral_mono_on (hdiag_int tn htn_geT) (integrableOn_const hD_fin) hD_open.measurableSet
        fun x hx ↦ (hdiag_le htn_gt x hx).trans (mul_le_mul_of_nonneg_left (by
          rw [hsub]
          simpa only [show n - 1 + 1 = n by omega] using hsurv_exp (n - 1) x) hA_pos.le)
    rw [setIntegral_const, smul_eq_mul] at h1
    dsimp only [J, B]; linarith
  obtain ⟨eig, heig_pos, hJ_exp⟩ := fekete_twoSided_exp_bounds hT hA hB_pos hδ ht₀_pos
    (by dsimp only [t₀]; ring) (fun s hs ↦ (hrank1 s hs).1) hJ_le hJ_mul hJ_decay
  have hsp : SatisfiesLargeTimeSpectralBounds (pD D) D α eig T (A ^ 15) := by
    refine ⟨hα, heig_pos, hT, one_le_pow₀ hA, hdiag_int, fun t ht x hx y hy ↦ ⟨?_, ?_⟩⟩
    · have hI_inv_ge : (A ^ 3)⁻¹ ≤ I⁻¹ := (inv_le_inv₀ (pow_pos hA_pos 3) hI_pos).mpr hI_hi
      have hJ_lo := (hJ_exp t ht).1
      have hcoeff : (A ^ 15)⁻¹ * Real.exp (-eig * t) ≤ (A ^ 4)⁻¹ * I⁻¹ * J t := by
        calc (A ^ 15)⁻¹ * Real.exp (-eig * t)
            = (A ^ 4)⁻¹ * (A ^ 3)⁻¹ * ((A ^ 8)⁻¹ * Real.exp (-eig * t)) := by
              field_simp [hA_pos.ne']
          _ ≤ (A ^ 4)⁻¹ * I⁻¹ * J t :=
              mul_le_mul
                (mul_le_mul_of_nonneg_left hI_inv_ge (inv_nonneg.mpr (pow_pos hA_pos 4).le))
                hJ_lo (mul_nonneg (inv_nonneg.mpr (pow_pos hA_pos 8).le) (Real.exp_pos _).le)
                (mul_nonneg (inv_nonneg.mpr (pow_pos hA_pos 4).le) (inv_nonneg.mpr hI_pos.le))
      calc (A ^ 15)⁻¹ * Real.exp (-eig * t) * w x * w y
          ≤ ((A ^ 4)⁻¹ * I⁻¹ * J t) * w x * w y :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoeff (hw_nn x)) (hw_nn y)
        _ ≤ pD D t x y := ((hrank1 t ht).2 x hx y hy).1
    · have hI_inv_le : I⁻¹ ≤ A ^ 3 := by
        have h1 := (inv_le_inv₀ hI_pos (inv_pos.mpr (pow_pos hA_pos 3))).mpr hI_lo
        simpa only [inv_inv] using h1
      have hJ_hi := (hJ_exp t ht).2
      have hcoeff : A ^ 4 * I⁻¹ * J t ≤ A ^ 15 * Real.exp (-eig * t) := by
        calc A ^ 4 * I⁻¹ * J t
            ≤ A ^ 4 * A ^ 3 * (A ^ 8 * Real.exp (-eig * t)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hI_inv_le (pow_pos hA_pos 4).le)
                hJ_hi (hrank1 t ht).1.le (mul_nonneg (pow_pos hA_pos 4).le (pow_pos hA_pos 3).le)
          _ = A ^ 15 * Real.exp (-eig * t) := by ring
      calc pD D t x y
          ≤ (A ^ 4 * I⁻¹ * J t) * w x * w y := ((hrank1 t ht).2 x hx y hy).2
        _ ≤ A ^ 15 * Real.exp (-eig * t) * w x * w y :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoeff (hw_nn x)) (hw_nn y)
  have heig_eq : principalDirichletEigenvalue (pD D) D volume = eig :=
    hsp.principalDirichletEigenvalue_eq hd hD_open (Metric.isBounded_ball.subset hD_sub) ⟨x₁, hx₁⟩
  rw [heig_eq]
  exact ⟨heig_pos, hsp⟩

/-- **Large-Time Intrinsic Ultracontractive Spectral Bounds** (Clause 4 of
`ProbabilityTheory.SatisfiesKimKimBoundaryBounds`): for every uniform $C^{1,\eta}$ connected open
set $D \subseteq B(x_0, R)$ ($d \ge 1$, $\alpha / 2 < \eta \le 1$, $R > 0$, $T > 0$), the principal
Dirichlet eigenvalue $\lambda_1^D(p_D)$ is strictly positive and $p_D$ satisfies
`ProbabilityTheory.SatisfiesLargeTimeSpectralBounds` with a uniform constant $c \ge 1$ independent
of $x_0$ and $D$. -/
theorem exists_c1Holder_largeTime_spectral (hd : 1 ≤ d)
    (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {η r₀ Λ₀ R T : ℝ} (hη_lo : α / 2 < η) (hη_hi : η ≤ 1)
    (hr₀ : 0 < r₀) (hΛ₀ : 0 < Λ₀) (hR : 0 < R) (hT : 0 < T) :
    ∃ c ≥ (1 : ℝ), ∀ (x₀ : EuclideanSpace ℝ (Fin d)) {D : Set (EuclideanSpace ℝ (Fin d))},
      IsC1HolderOpenSet η r₀ Λ₀ D → IsConnected D → D ⊆ Metric.ball x₀ R →
        0 < principalDirichletEigenvalue (pD D) D volume ∧
          SatisfiesLargeTimeSpectralBounds (pD D) D α
            (principalDirichletEigenvalue (pD D) D volume) T c := by
  obtain ⟨A, hA1, htwo⟩ :=
    exists_c1Holder_fixedTime_twoSided hd hsys hη_lo hη_hi hr₀ hΛ₀ hR hT
  obtain ⟨δ, hδ, hsurv⟩ := exists_survival_contraction hd hsys hR (by positivity : 0 < T / 3)
  refine ⟨A ^ 15, one_le_pow₀ hA1, fun x₀ {D} hD hD_conn hD_sub ↦ ?_⟩
  obtain ⟨q, hq_sub, _⟩ := exists_exterior_ball_of_subset_ball hd hR x₀ hD_sub
  have hDc : Dᶜ.Nonempty := ⟨q, hq_sub (Metric.mem_ball_self (by norm_num))⟩
  exact exists_spectral_bounds_of_fixedTime_twoSided hd hsys.admissible.alpha_pos hT hA1 hδ
    hD.isOpen hD_conn.nonempty hD_sub hDc
    (hsys.killedFamily.isSymmetricSubMarkovDensity hD.isOpen)
    (htwo x₀ hD hD_conn hD_sub)
    (fun t ht x hx ↦ diag_pos_of_open hsys hD.isOpen hDc ht hx)
    (hsurv x₀ hD.isOpen hD_sub)

end FeketeAndSpectral

end ProbabilityTheory
