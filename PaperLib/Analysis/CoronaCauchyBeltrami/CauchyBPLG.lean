module

public import PaperLib.Analysis.CoronaCauchyBeltrami.CauchyContinuum
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Big Pieces of Lipschitz Graphs via David's Rising-Sun Lemma

This module proves the Big Pieces of Lipschitz Graphs (BPLG) theorem on connected Ahlfors–David
$1$-regular planar sets $\Gamma \subseteq \mathbb{C}$: every ball $B(x_0, R)$ centered at
$x_0 \in \Gamma$ with $0 < R \le \mathrm{diam}(\Gamma)$ contains a subset of $\Gamma$ of
$\mathcal{H}^1$-measure at least $R / 8$ lying on a rotated $(3200 D)$-Lipschitz graph.

## Main declarations

- `Complex.exists_bigPiece_lipschitzGraph`: big pieces of rotated Lipschitz graphs inside every
  ball centered on a connected $(1, D)$-Ahlfors–David regular planar set.
-/

@[expose] public section

open Set Metric MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace Complex

private lemma norm_exp_ofReal_mul_I_sub_le (θ₁ θ₂ : ℝ) :
    ‖Complex.exp ((θ₁ : ℂ) * Complex.I) - Complex.exp ((θ₂ : ℂ) * Complex.I)‖ ≤ |θ₁ - θ₂| := by
  let f : ℝ → ℂ := fun θ ↦ Complex.exp ((θ : ℂ) * Complex.I)
  have hderiv : ∀ θ : ℝ, HasDerivAt f (Complex.exp ((θ : ℂ) * Complex.I) * Complex.I) θ := by
    intro θ
    have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * Complex.I) Complex.I θ := by
      simpa using (Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x := θ)).mul_const Complex.I
    simpa [f] using h1.cexp
  have hbd : ∀ θ ∈ Set.univ, ‖deriv f θ‖ ≤ 1 := by
    intro θ _
    rw [(hderiv θ).deriv, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_I, mul_one]
  have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (fun θ _ ↦ (hderiv θ).differentiableAt)
    hbd convex_univ (Set.mem_univ θ₂) (Set.mem_univ θ₁)
  simpa [f, Real.norm_eq_abs] using hmv

private lemma sphere_eq_image_circle (x₀ : ℂ) {r : ℝ} (hr : 0 < r) :
    (fun θ : ℝ ↦ x₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) '' Set.Icc 0 (2 * Real.pi) =
      Metric.sphere x₀ r := by
  ext z
  constructor
  · rintro ⟨θ, _, rfl⟩
    rw [Metric.mem_sphere, dist_eq_norm]
    simp [Complex.norm_real, Real.norm_of_nonneg hr.le, Complex.norm_exp_ofReal_mul_I]
  · intro hz
    rw [Metric.mem_sphere, dist_eq_norm] at hz
    set w : ℂ := (z - x₀) / (r : ℂ)
    have hw_norm : ‖w‖ = 1 := by
      rw [norm_div, hz, Complex.norm_real, Real.norm_of_nonneg hr.le, div_self hr.ne']
    set θ₀ : ℝ := Complex.arg w
    set θ : ℝ := if 0 ≤ θ₀ then θ₀ else θ₀ + 2 * Real.pi
    refine ⟨θ, ?_, ?_⟩
    · have hlo := Complex.neg_pi_lt_arg w
      have hhi := Complex.arg_le_pi w
      dsimp [θ, θ₀]
      split_ifs with h <;> constructor <;> linarith
    · have hbase : Complex.exp ((θ₀ : ℂ) * Complex.I) = w := by
        have := Complex.norm_mul_exp_arg_mul_I w
        rwa [hw_norm, Complex.ofReal_one, one_mul] at this
      have hexp : Complex.exp ((θ : ℂ) * Complex.I) = w := by
        dsimp [θ]
        split_ifs
        · exact hbase
        · push_cast
          rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
          exact hbase
      dsimp only
      rw [hexp]
      have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
      dsimp [w]
      field_simp [hrC]
      ring

private lemma hausdorffMeasure_sphere_le (x₀ : ℂ) {r : ℝ} (hr : 0 < r) :
    (μH[1] : Measure ℂ) (Metric.sphere x₀ r) ≤ ENNReal.ofReal (2 * Real.pi * r) := by
  let g : ℝ → ℂ := fun θ ↦ x₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  have hglip : LipschitzWith (Real.toNNReal r) g := by
    refine LipschitzWith.of_dist_le_mul fun θ₁ θ₂ ↦ ?_
    rw [Real.coe_toNNReal r hr.le, dist_eq_norm, Real.dist_eq]
    have hdiff : g θ₁ - g θ₂ = (r : ℂ) * (Complex.exp ((θ₁ : ℂ) * Complex.I) -
        Complex.exp ((θ₂ : ℂ) * Complex.I)) := by
      simp only [g]; ring
    rw [hdiff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
    exact mul_le_mul_of_nonneg_left (norm_exp_ofReal_mul_I_sub_le θ₁ θ₂) hr.le
  rw [← sphere_eq_image_circle x₀ hr]
  calc (μH[1] : Measure ℂ) (g '' Set.Icc 0 (2 * Real.pi))
      ≤ (Real.toNNReal r : ℝ≥0∞) ^ (1 : ℝ) * (μH[1] : Measure ℝ) (Set.Icc 0 (2 * Real.pi)) :=
        hglip.hausdorffMeasure_image_le zero_le_one (Set.Icc 0 (2 * Real.pi))
    _ = ENNReal.ofReal r * ENNReal.ofReal (2 * Real.pi) := by
        rw [ENNReal.rpow_one, hausdorffMeasure_real, Real.volume_Icc, sub_zero]
        rfl
    _ = ENNReal.ofReal (2 * Real.pi * r) := by
        rw [← ENNReal.ofReal_mul hr.le, mul_comm]

private lemma isConnected_inter_closedBall_union_sphere {Γ : Set ℂ} (hconn : IsConnected Γ)
    {x₀ : ℂ} (hx₀ : x₀ ∈ Γ) {r : ℝ} (hr : 0 < r)
    (hout : (Γ ∩ (Metric.closedBall x₀ r)ᶜ).Nonempty) :
    IsConnected ((Γ ∩ Metric.closedBall x₀ r) ∪ Metric.sphere x₀ r) := by
  set K : Set ℂ := (Γ ∩ Metric.closedBall x₀ r) ∪ Metric.sphere x₀ r
  have hS_conn : IsConnected (Metric.sphere x₀ r) := by
    let g : ℝ → ℂ := fun θ ↦ x₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
    have hg_cont : Continuous g :=
      continuous_const.add (continuous_const.mul
        (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)))
    rw [← sphere_eq_image_circle x₀ hr]
    exact (isConnected_Icc (by positivity)).image g hg_cont.continuousOn
  refine ⟨⟨x₀, Or.inl ⟨hx₀, Metric.mem_closedBall_self hr.le⟩⟩, ?_⟩
  intro U V hU hV hK_sub hKU hKV
  by_contra hdisj
  have hdisj' : K ∩ (U ∩ V) = ∅ := Set.not_nonempty_iff_eq_empty.mp hdisj
  have hS_sub : Metric.sphere x₀ r ⊆ U ∪ V := Set.subset_union_right.trans hK_sub
  have hS_disj : Metric.sphere x₀ r ∩ (U ∩ V) = ∅ :=
    Set.eq_empty_of_subset_empty
      ((Set.inter_subset_inter_left _ Set.subset_union_right).trans hdisj'.subset)
  have hS_side : Metric.sphere x₀ r ⊆ U ∨ Metric.sphere x₀ r ⊆ V := by
    by_cases hSU : (Metric.sphere x₀ r ∩ U).Nonempty
    · by_cases hSV : (Metric.sphere x₀ r ∩ V).Nonempty
      · exfalso
        obtain ⟨z, hz⟩ := hS_conn.isPreconnected U V hU hV hS_sub hSU hSV
        rw [hS_disj] at hz
        exact hz
      · left
        intro z hz
        rcases hS_sub hz with hzU | hzV
        · exact hzU
        · exact absurd ⟨z, hz, hzV⟩ hSV
    · right
      intro z hz
      rcases hS_sub hz with hzU | hzV
      · exact absurd ⟨z, hz, hzU⟩ hSU
      · exact hzV
  have hsym_sep : ∀ (A B : Set ℂ), IsOpen A → IsOpen B → K ⊆ A ∪ B →
      K ∩ (A ∩ B) = ∅ → (K ∩ B).Nonempty → Metric.sphere x₀ r ⊆ A → False := by
    intro A B hA hB hKAB hAB_empty hKB hSA
    let A' : Set ℂ := A ∪ (Metric.closedBall x₀ r)ᶜ
    let B' : Set ℂ := B ∩ Metric.ball x₀ r
    have hA'_open : IsOpen A' := hA.union isClosed_closedBall.isOpen_compl
    have hB'_open : IsOpen B' := hB.inter isOpen_ball
    have hΓ_sub : Γ ⊆ A' ∪ B' := by
      intro z hzΓ
      by_cases hcb : z ∈ Metric.closedBall x₀ r
      · rcases hKAB (Or.inl ⟨hzΓ, hcb⟩) with hzA | hzB
        · exact Or.inl (Or.inl hzA)
        · have hnotS : z ∉ Metric.sphere x₀ r := fun hzS ↦ by
            have hmem : z ∈ K ∩ (A ∩ B) := ⟨Or.inr hzS, hSA hzS, hzB⟩
            rw [hAB_empty] at hmem
            exact hmem
          have hball : z ∈ Metric.ball x₀ r := lt_of_le_of_ne (Metric.mem_closedBall.mp hcb)
            (fun heq ↦ hnotS (Metric.mem_sphere.mpr heq))
          exact Or.inr ⟨hzB, hball⟩
      · exact Or.inl (Or.inr hcb)
    have hΓA' : (Γ ∩ A').Nonempty := by
      obtain ⟨y, hyΓ, hy_out⟩ := hout
      exact ⟨y, hyΓ, Or.inr hy_out⟩
    have hΓB' : (Γ ∩ B').Nonempty := by
      obtain ⟨z, hzK, hzB⟩ := hKB
      have hnotS : z ∉ Metric.sphere x₀ r := fun hzS ↦ by
        have hmem : z ∈ K ∩ (A ∩ B) := ⟨Or.inr hzS, hSA hzS, hzB⟩
        rw [hAB_empty] at hmem
        exact hmem
      rcases hzK with ⟨hzΓ, hzcb⟩ | hzS
      · have hball : z ∈ Metric.ball x₀ r := lt_of_le_of_ne (Metric.mem_closedBall.mp hzcb)
          (fun heq ↦ hnotS (Metric.mem_sphere.mpr heq))
        exact ⟨z, hzΓ, hzB, hball⟩
      · exact absurd hzS hnotS
    obtain ⟨z, hzΓ, hzA', hzB, hzball⟩ :=
      hconn.isPreconnected A' B' hA'_open hB'_open hΓ_sub hΓA' hΓB'
    have hzcb : z ∈ Metric.closedBall x₀ r := Metric.ball_subset_closedBall hzball
    rcases hzA' with hzA | hzout
    · have hmem : z ∈ K ∩ (A ∩ B) := ⟨Or.inl ⟨hzΓ, hzcb⟩, hzA, hzB⟩
      rw [hAB_empty] at hmem
      exact hmem
    · exact hzout hzcb
  rcases hS_side with hSU | hSV
  · exact hsym_sep U V hU hV hK_sub hdisj' hKV hSU
  · exact hsym_sep V U hV hU (by rwa [Set.union_comm])
      (by rwa [Set.inter_comm V U]) hKU hSV

private lemma isClosed_range_lipschitzGraph {M : ℝ≥0} {ψ : ℝ → ℝ} (hψ : LipschitzWith M ψ) :
    IsClosed (Set.range (fun t : ℝ ↦ (t : ℂ) + Complex.I * (ψ t : ℂ))) := by
  have heq : Set.range (fun t : ℝ ↦ (t : ℂ) + Complex.I * (ψ t : ℂ)) =
      {z : ℂ | z.im = ψ z.re} := by
    ext z
    constructor
    · rintro ⟨t, rfl⟩; simp
    · intro hz
      refine ⟨z.re, ?_⟩
      dsimp only
      rw [← hz, mul_comm Complex.I]
      exact Complex.re_add_im z
  rw [heq]
  exact isClosed_eq Complex.continuous_im (hψ.continuous.comp Complex.continuous_re)

/-- **Big Pieces of Lipschitz Graphs (BPLG)** on connected Ahlfors–David $1$-regular planar sets:
for every connected $(1, D)$-Ahlfors–David regular set $\Gamma \subseteq \mathbb{C}$, every
$x_0 \in \Gamma$, and every radius $R > 0$ with $\mathrm{ofReal}(R) \le \mathrm{ediam}(\Gamma)$,
there exist a unit complex direction $u$ ($\|u\| = 1$) and a $(3200 D)$-Lipschitz function
$\varphi : \mathbb{R} \to \mathbb{R}$ whose rotated graph
$\Lambda = \{x_0 + u (t + i \varphi(t)) : t \in \mathbb{R}\}$ satisfies
$\sigma_\Gamma(B(x_0, R) \cap \Lambda) \ge R / 8$. -/
theorem exists_bigPiece_lipschitzGraph {D : ℝ} {Γ : Set ℂ}
    (hΓ : IsAhlforsDavidOneRegularSet D Γ) (hconn : IsConnected Γ)
    {x₀ : ℂ} (hx₀ : x₀ ∈ Γ) {R : ℝ} (hR : 0 < R)
    (hR_diam : ENNReal.ofReal R ≤ Metric.ediam Γ) :
    ∃ (u : ℂ) (φ : ℝ → ℝ), ‖u‖ = 1 ∧ LipschitzWith (Real.toNNReal (3200 * D)) φ ∧
      ENNReal.ofReal (R / 8) ≤ curveArcLengthMeasure Γ (Metric.ball x₀ R ∩
        ((fun w : ℂ ↦ x₀ + u * w) ''
          Set.range (fun t : ℝ ↦ (t : ℂ) + Complex.I * (φ t : ℂ)))) := by
  have hΓ' : MeasureTheory.IsADRegularSetWith 1 D Γ := isAhlforsDavidOneRegularSet_iff.mp hΓ
  have hD_ge : 1 ≤ D := hΓ.one_le
  have hD_pos : 0 < D := by linarith
  set r : ℝ := R / 3
  set r₁ : ℝ := R / 4
  have hr_pos : 0 < r := by positivity
  have hr₁_pos : 0 < r₁ := by positivity
  set K : Set ℂ := (Γ ∩ Metric.closedBall x₀ r) ∪ Metric.sphere x₀ r
  have hout : (Γ ∩ (Metric.closedBall x₀ r)ᶜ).Nonempty := by
    by_contra hno
    have hsub : Γ ⊆ Metric.closedBall x₀ r := by
      intro z hz
      by_contra hnot
      exact hno ⟨z, hz, hnot⟩
    have hediam_le : Metric.ediam Γ ≤ ENNReal.ofReal (2 * r) := by
      refine Metric.ediam_le_iff.mpr fun y hy z hz ↦ ?_
      rw [edist_dist]
      refine ENNReal.ofReal_le_ofReal ?_
      calc dist y z ≤ dist y x₀ + dist x₀ z := dist_triangle y x₀ z
        _ = dist y x₀ + dist z x₀ := by rw [dist_comm x₀ z]
        _ ≤ r + r :=
            add_le_add (Metric.mem_closedBall.mp (hsub hy)) (Metric.mem_closedBall.mp (hsub hz))
        _ = 2 * r := by ring
    have hlt : ENNReal.ofReal (2 * r) < ENNReal.ofReal R :=
      (ENNReal.ofReal_lt_ofReal_iff hR).mpr (by dsimp [r]; linarith)
    exact not_lt_of_ge (hR_diam.trans hediam_le) hlt
  have hK_comp : IsCompact K :=
    ((isCompact_closedBall x₀ r).inter_left hΓ'.isClosed).union (isCompact_sphere x₀ r)
  have hK_conn : IsConnected K :=
    isConnected_inter_closedBall_union_sphere hconn hx₀ hr_pos hout
  have hK_meas_le : (μH[1] : Measure ℂ) K ≤ ENNReal.ofReal (46 * D * R) := by
    have h1 : (μH[1] : Measure ℂ) (Γ ∩ Metric.closedBall x₀ r) ≤ ENNReal.ofReal (128 * D * r) := by
      have := curveArcLengthMeasure_closedBall_le hΓ x₀ hr_pos.le
      rwa [curveArcLengthMeasure_def, Measure.restrict_apply measurableSet_closedBall,
        Set.inter_comm] at this
    have h2 : (μH[1] : Measure ℂ) (Metric.sphere x₀ r) ≤ ENNReal.ofReal (8 * D * r) := by
      have hpi : Real.pi < 4 := Real.pi_lt_four
      exact (hausdorffMeasure_sphere_le x₀ hr_pos).trans
        (ENNReal.ofReal_le_ofReal (by nlinarith))
    calc (μH[1] : Measure ℂ) K
        ≤ (μH[1] : Measure ℂ) (Γ ∩ Metric.closedBall x₀ r) +
          (μH[1] : Measure ℂ) (Metric.sphere x₀ r) := measure_union_le _ _
      _ ≤ ENNReal.ofReal (128 * D * r) + ENNReal.ofReal (8 * D * r) := add_le_add h1 h2
      _ = ENNReal.ofReal (128 * D * r + 8 * D * r) :=
          (ENNReal.ofReal_add (by positivity) (by positivity)).symm
      _ ≤ ENNReal.ofReal (46 * D * R) := ENNReal.ofReal_le_ofReal (by dsimp [r]; nlinarith)
  have hK_fin : (μH[1] : Measure ℂ) K < ⊤ := hK_meas_le.trans_lt ENNReal.ofReal_lt_top
  have hK_diam : 0 < Metric.ediam K := by
    have hx_mem : x₀ ∈ K := Or.inl ⟨hx₀, Metric.mem_closedBall_self hr_pos.le⟩
    have hy_mem : x₀ + (r : ℂ) ∈ K := Or.inr (by
      rw [Metric.mem_sphere, dist_eq_norm]
      simp [Real.norm_of_nonneg hr_pos.le])
    have hpos : (0 : ℝ≥0∞) < edist (x₀ + (r : ℂ)) x₀ := by
      rw [edist_dist, dist_eq_norm]
      simp only [add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
        ENNReal.ofReal_pos]
      exact hr_pos
    exact hpos.trans_le (Metric.edist_le_ediam_of_mem hy_mem hx_mem)
  obtain ⟨γ, hγ_lip, hγ0, _, hγ_img⟩ := exists_lipschitz_surj_of_isCompact_isConnected
    hK_comp hK_conn hK_fin hK_diam (Or.inl ⟨hx₀, Metric.mem_closedBall_self hr_pos.le⟩)
  set L : ℝ := 8 * ((μH[1] : Measure ℂ) K).toReal
  have hL_le : L ≤ 368 * D * R := by
    have htoReal : ((μH[1] : Measure ℂ) K).toReal ≤ 46 * D * R := by
      have := hK_meas_le
      rw [← ENNReal.ofReal_toReal hK_fin.ne] at this
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp this
    dsimp [L]; linarith
  set E_exit : Set ℝ := {t ∈ Set.Icc 0 L | r₁ ≤ dist (γ t) x₀}
  have hE_ne : E_exit.Nonempty := by
    have hmemK : x₀ + (r : ℂ) ∈ K := Or.inr (by
      rw [Metric.mem_sphere, dist_eq_norm]
      simp [Real.norm_of_nonneg hr_pos.le])
    rw [← hγ_img] at hmemK
    rcases hmemK with ⟨t, htI, hγt⟩
    refine ⟨t, htI, ?_⟩
    rw [hγt, dist_eq_norm]
    simp only [add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
    dsimp [r, r₁]; linarith
  have hE_closed : IsClosed E_exit :=
    isClosed_Icc.inter (isClosed_le continuous_const (hγ_lip.continuous.dist continuous_const))
  have hE_bdd : BddBelow E_exit := ⟨0, fun _ ht ↦ ht.1.1⟩
  set t₀ : ℝ := sInf E_exit
  have ht₀_mem : t₀ ∈ E_exit := hE_closed.csInf_mem hE_ne hE_bdd
  have ht₀_le : t₀ ≤ L := ht₀_mem.1.2
  have ht₀_pos : 0 < t₀ := by
    rcases eq_or_lt_of_le ht₀_mem.1.1 with h0 | hpos
    · exfalso
      have := ht₀_mem.2
      rw [← h0, hγ0, dist_self] at this
      linarith
    · exact hpos
  have hdist_le_t₀ : ∀ t ∈ Set.Icc 0 t₀, dist (γ t) x₀ ≤ r₁ := by
    intro t ⟨ht0, htt₀⟩
    rcases eq_or_lt_of_le htt₀ with rfl | hlt
    · by_contra hgt
      push Not at hgt
      have hcont : Continuous (fun s ↦ dist (γ s) x₀) :=
        hγ_lip.continuous.dist continuous_const
      obtain ⟨δ, hδ_pos, hδ⟩ :=
        Metric.continuousAt_iff.mp hcont.continuousAt (dist (γ t₀) x₀ - r₁) (by linarith)
      set s := max 0 (t₀ - δ / 2)
      have hs_lt : s < t₀ := max_lt ht₀_pos (by linarith)
      have hs_dist : dist s t₀ < δ := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs_lt)]
        have : t₀ - δ / 2 ≤ s := le_max_right _ _
        linarith
      have hds := hδ hs_dist
      rw [Real.dist_eq] at hds
      have hrs : r₁ ≤ dist (γ s) x₀ := by linarith [(abs_lt.mp hds).1]
      have hsE : s ∈ E_exit := ⟨⟨le_max_left _ _, hs_lt.le.trans ht₀_le⟩, hrs⟩
      exact not_lt_of_ge (csInf_le hE_bdd hsE) hs_lt
    · by_contra hgt
      push Not at hgt
      have htE : t ∈ E_exit := ⟨⟨ht0, hlt.le.trans ht₀_le⟩, hgt.le⟩
      exact not_lt_of_ge (csInf_le hE_bdd htE) hlt
  have hdist_t₀ : dist (γ t₀) x₀ = r₁ :=
    le_antisymm (hdist_le_t₀ t₀ ⟨ht₀_pos.le, le_rfl⟩) ht₀_mem.2
  have hγ_in_Γ : ∀ t ∈ Set.Icc 0 t₀, γ t ∈ Γ ∩ Metric.ball x₀ R := by
    intro t ht
    have hKmem : γ t ∈ K := hγ_img ▸ ⟨t, ⟨ht.1, ht.2.trans ht₀_le⟩, rfl⟩
    have hd : dist (γ t) x₀ ≤ r₁ := hdist_le_t₀ t ht
    have hnotS : γ t ∉ Metric.sphere x₀ r := by
      rw [Metric.mem_sphere]
      dsimp [r, r₁] at hd ⊢
      linarith
    rcases hKmem with ⟨hΓmem, _⟩ | hSmem
    · refine ⟨hΓmem, Metric.mem_ball.mpr ?_⟩
      dsimp [r₁] at hd; linarith
    · exact absurd hSmem hnotS
  set u : ℂ := (γ t₀ - x₀) / (r₁ : ℂ)
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_div, ← dist_eq_norm, hdist_t₀, Complex.norm_real, Real.norm_of_nonneg hr₁_pos.le,
      div_self hr₁_pos.ne']
  let η : ℝ → ℂ := fun t ↦ star u * (γ t - x₀)
  have hη_lip : LipschitzWith 1 η := LipschitzWith.of_dist_le_mul fun s t ↦ by
    simp only [η, dist_eq_norm, ← mul_sub, sub_sub_sub_cancel_right, norm_mul, norm_star,
      hu_norm, one_mul, NNReal.coe_one]
    simpa [dist_eq_norm] using hγ_lip.dist_le_mul s t
  have hη0 : η 0 = 0 := by simp [η, hγ0]
  have hηt₀ : η t₀ = (r₁ : ℂ) := by
    have hγ_eq : γ t₀ - x₀ = (r₁ : ℂ) * u := by
      dsimp [u]
      have hrC : (r₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₁_pos.ne'
      field_simp [hrC]
    have hstar : star u * u = 1 := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu_norm]
      simp
    dsimp only [η]
    calc star u * (γ t₀ - x₀) = star u * ((r₁ : ℂ) * u) := by rw [hγ_eq]
      _ = (r₁ : ℂ) * (star u * u) := by ring
      _ = (r₁ : ℂ) := by rw [hstar, mul_one]
  set α : ℝ := r₁ / (2 * t₀)
  have hα_pos : 0 < α := by positivity
  have hα_inv_le : α⁻¹ ≤ 3200 * D := by
    rw [inv_div, div_le_iff₀ hr₁_pos]
    dsimp [r₁] at hL_le ⊢
    nlinarith
  let h : ℝ → ℝ := fun t ↦ (η t).re - α * t
  have hh_cont : Continuous h :=
    (Complex.continuous_re.comp hη_lip.continuous).sub (continuous_const.mul continuous_id)
  have hh0 : h 0 = 0 := by simp [h, hη0]
  have hht₀ : h t₀ = r₁ / 2 := by
    simp only [h, hηt₀, Complex.ofReal_re, α]
    have ht₀_ne : t₀ ≠ 0 := ht₀_pos.ne'
    field_simp [ht₀_ne]
    ring
  let Hsup : ℝ → ℝ := fun t ↦ sSup (h '' Set.Icc 0 t)
  have hbdd_above : ∀ t ≥ 0, BddAbove (h '' Set.Icc 0 t) := fun t _ ↦
    (isCompact_Icc.image hh_cont).bddAbove
  have hHsup_mono : ∀ {s t : ℝ}, 0 ≤ s → s ≤ t → Hsup s ≤ Hsup t := fun {s t} hs hst ↦
    csSup_le_csSup (hbdd_above t (hs.trans hst))
      ((Set.nonempty_Icc.mpr hs).image h) (Set.image_mono (Set.Icc_subset_Icc_right hst))
  have hh_le_Hsup : ∀ {s t : ℝ}, 0 ≤ s → s ≤ t → h s ≤ Hsup t := fun {s t} hs hst ↦
    le_csSup (hbdd_above t (hs.trans hst)) ⟨s, ⟨hs, hst⟩, rfl⟩
  have hHsup_0 : Hsup 0 = 0 := by simp [Hsup, Set.Icc_self, hh0]
  have hHsup_lip : ∀ {s t : ℝ}, 0 ≤ s → s ≤ t → Hsup t - Hsup s ≤ t - s := by
    intro s t hs hst
    rw [sub_le_iff_le_add]
    refine csSup_le ((Set.nonempty_Icc.mpr (hs.trans hst)).image h) ?_
    rintro _ ⟨v, ⟨hv0, hvt⟩, rfl⟩
    by_cases hvs : v ≤ s
    · linarith [hh_le_Hsup hv0 hvs]
    · have hsv : s ≤ v := le_of_not_ge hvs
      have hre : (η v).re - (η s).re ≤ v - s := by
        have h1 : |(η v - η s).re| ≤ ‖η v - η s‖ := Complex.abs_re_le_norm _
        have h2 : ‖η v - η s‖ ≤ |v - s| := by
          simpa [dist_eq_norm, Real.dist_eq] using hη_lip.dist_le_mul v s
        rw [Complex.sub_re] at h1
        rw [abs_of_nonneg (sub_nonneg.mpr hsv)] at h2
        linarith [(abs_le.mp (h1.trans h2)).2]
      have hhs : h s ≤ Hsup s := hh_le_Hsup hs le_rfl
      have hdiff : h v - h s ≤ v - s := by
        dsimp [h]
        nlinarith [hα_pos, hsv]
      linarith
  have hHsup_cont : ContinuousOn Hsup (Set.Icc 0 t₀) := by
    have hlip_on : LipschitzOnWith 1 Hsup (Set.Icc 0 t₀) := by
      refine LipschitzOnWith.of_dist_le_mul fun s hs t ht ↦ ?_
      rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
      rcases le_total s t with hst | hts
      · rw [abs_sub_comm (Hsup s), abs_of_nonneg (sub_nonneg.mpr (hHsup_mono hs.1 hst)),
          abs_sub_comm s, abs_of_nonneg (sub_nonneg.mpr hst)]
        exact hHsup_lip hs.1 hst
      · rw [abs_of_nonneg (sub_nonneg.mpr (hHsup_mono ht.1 hts)),
          abs_of_nonneg (sub_nonneg.mpr hts)]
        exact hHsup_lip ht.1 hts
    exact hlip_on.continuousOn
  set G : Set ℝ := {t ∈ Set.Icc 0 t₀ | h t = Hsup t}
  have hG_surj : Set.Icc 0 (r₁ / 2) ⊆ Hsup '' G := by
    intro y ⟨hy0, hyr⟩
    set Sy : Set ℝ := {t ∈ Set.Icc 0 t₀ | y ≤ Hsup t}
    have hSy_ne : Sy.Nonempty := ⟨t₀, ⟨ht₀_pos.le, le_rfl⟩, hyr.trans (by
      rw [← hht₀]; exact hh_le_Hsup ht₀_pos.le le_rfl)⟩
    have hSy_bdd : BddBelow Sy := ⟨0, fun _ ht ↦ ht.1.1⟩
    have hSy_closed : IsClosed Sy :=
      hHsup_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    set t_star : ℝ := sInf Sy
    have ht_star_mem : t_star ∈ Sy := hSy_closed.csInf_mem hSy_ne hSy_bdd
    rcases eq_or_lt_of_le ht_star_mem.1.1 with h0 | hpos
    · have hts0 : t_star = 0 := h0.symm
      have hy_eq : y = 0 := le_antisymm (by simpa [hts0, hHsup_0] using ht_star_mem.2) hy0
      exact ⟨0, ⟨⟨le_rfl, ht₀_pos.le⟩, by rw [hh0, hHsup_0]⟩, by rw [hHsup_0, hy_eq]⟩
    · have hH_eq : Hsup t_star = y := by
        refine le_antisymm ?_ ht_star_mem.2
        by_contra hgt
        push Not at hgt
        set s := max 0 (t_star - (Hsup t_star - y) / 2)
        have hs_lt : s < t_star := max_lt hpos (by linarith)
        have hs_not : s ∉ Sy := fun hsS ↦ not_lt_of_ge (csInf_le hSy_bdd hsS) hs_lt
        have hHs_lt : Hsup s < y := by
          by_contra hge
          exact hs_not ⟨⟨le_max_left _ _, hs_lt.le.trans ht_star_mem.1.2⟩, not_lt.mp hge⟩
        have hlip := hHsup_lip (le_max_left 0 _) hs_lt.le
        have : t_star - (Hsup t_star - y) / 2 ≤ s := le_max_right _ _
        linarith
      have hG_mem : t_star ∈ G := by
        refine ⟨ht_star_mem.1, le_antisymm (hh_le_Hsup ht_star_mem.1.1 le_rfl) ?_⟩
        by_contra hlt
        push Not at hlt
        rw [hH_eq] at hlt
        obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hh_cont.continuousAt
          ((y - h t_star) / 2) (by linarith)
        set a := max 0 (t_star - δ / 2)
        have ha_lt : a < t_star := max_lt hpos (by linarith)
        have ha_ge : 0 ≤ a := le_max_left _ _
        have ha_not : a ∉ Sy := fun haS ↦ not_lt_of_ge (csInf_le hSy_bdd haS) ha_lt
        have hHa_lt : Hsup a < y := by
          by_contra hge
          exact ha_not ⟨⟨ha_ge, ha_lt.le.trans ht_star_mem.1.2⟩, not_lt.mp hge⟩
        set M : ℝ := max (Hsup a) ((y + h t_star) / 2)
        have hM_lt : M < y := max_lt hHa_lt (by linarith)
        have hH_le_M : Hsup t_star ≤ M := by
          refine csSup_le ((Set.nonempty_Icc.mpr ht_star_mem.1.1).image h) ?_
          rintro _ ⟨v, ⟨hv0, hvt⟩, rfl⟩
          by_cases hva : v ≤ a
          · exact (hh_le_Hsup hv0 hva).trans (le_max_left _ _)
          · have hv_dist : dist v t_star < δ := by
              rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hvt)]
              have : t_star - δ / 2 ≤ a := le_max_right _ _
              linarith
            have hdv := hδ hv_dist
            rw [Real.dist_eq] at hdv
            have hv_le : h v ≤ (y + h t_star) / 2 := by linarith [(abs_lt.mp hdv).2]
            exact hv_le.trans (le_max_right _ _)
        linarith
      exact ⟨t_star, hG_mem, hH_eq⟩
  have hG_re_mono : ∀ {s t : ℝ}, s ∈ G → t ∈ G → s ≤ t →
      α * (t - s) ≤ (η t).re - (η s).re ∧ Hsup t - Hsup s ≤ (η t).re - (η s).re := by
    intro s t hs ht hst
    have hhs : h s = Hsup s := hs.2
    have hht : h t = Hsup t := ht.2
    have hmono : Hsup s ≤ Hsup t := hHsup_mono hs.1.1 hst
    have hdiff : Hsup t - Hsup s = ((η t).re - (η s).re) - α * (t - s) := by
      rw [← hhs, ← hht]; dsimp [h]; ring
    constructor <;> nlinarith [hα_pos]
  set E : Set ℂ := η '' G
  let φ₀ : ℝ → ℝ := fun x ↦
    @dite _ (∃ t ∈ G, (η t).re = x) (Classical.propDecidable _)
      (fun hx ↦ (η (Classical.choose hx)).im) (fun _ ↦ 0)
  have hφ₀_eq : ∀ t ∈ G, φ₀ (η t).re = (η t).im := by
    intro t ht
    have hex : ∃ s ∈ G, (η s).re = (η t).re := ⟨t, ht, rfl⟩
    dsimp only [φ₀]
    rw [dite_eq_left hex]
    set s := Classical.choose hex
    have hsG : s ∈ G := (Classical.choose_spec hex).1
    have hsre : (η s).re = (η t).re := (Classical.choose_spec hex).2
    have hst_eq : s = t := by
      rcases le_total s t with hst | hts
      · have h1 := (hG_re_mono hsG ht hst).1
        rw [hsre, sub_self] at h1
        nlinarith [hα_pos]
      · have h1 := (hG_re_mono ht hsG hts).1
        rw [hsre, sub_self] at h1
        nlinarith [hα_pos]
    rw [hst_eq]
  have hφ₀_lip : LipschitzOnWith (Real.toNNReal (3200 * D)) φ₀ (Complex.re '' E) := by
    refine LipschitzOnWith.of_dist_le_mul fun x₁ hx₁ x₂ hx₂ ↦ ?_
    rw [Real.coe_toNNReal (3200 * D) (by positivity), Real.dist_eq, Real.dist_eq]
    rcases hx₁ with ⟨_, ⟨s, hsG, rfl⟩, rfl⟩
    rcases hx₂ with ⟨_, ⟨t, htG, rfl⟩, rfl⟩
    rw [hφ₀_eq s hsG, hφ₀_eq t htG]
    have him : |(η s).im - (η t).im| ≤ |s - t| := by
      have h1 : |(η s - η t).im| ≤ ‖η s - η t‖ := Complex.abs_im_le_norm _
      have h2 : ‖η s - η t‖ ≤ |s - t| := by
        simpa [dist_eq_norm, Real.dist_eq] using hη_lip.dist_le_mul s t
      simpa [Complex.sub_im] using h1.trans h2
    have hre : α * |s - t| ≤ |(η s).re - (η t).re| := by
      rcases le_total s t with hst | hts
      · have h1 := (hG_re_mono hsG htG hst).1
        rw [abs_sub_comm s t, abs_of_nonneg (sub_nonneg.mpr hst),
          abs_sub_comm (η s).re, abs_of_nonneg (by nlinarith [hα_pos])]
        exact h1
      · have h1 := (hG_re_mono htG hsG hts).1
        rw [abs_of_nonneg (sub_nonneg.mpr hts), abs_of_nonneg (by nlinarith [hα_pos])]
        exact h1
    have hle_inv : |s - t| ≤ α⁻¹ * |(η s).re - (η t).re| := by
      rw [inv_mul_eq_div, le_div_iff₀ hα_pos]
      linarith
    calc |(η s).im - (η t).im|
        ≤ |s - t| := him
      _ ≤ α⁻¹ * |(η s).re - (η t).re| := hle_inv
      _ ≤ (3200 * D) * |(η s).re - (η t).re| :=
          mul_le_mul_of_nonneg_right hα_inv_le (abs_nonneg _)
  obtain ⟨φ, hφ_lip, hφ_eqOn⟩ := hφ₀_lip.extend_real
  let ψ : ℂ → ℝ := fun z ↦
    @dite _ (∃ t ∈ G, η t = z) (Classical.propDecidable _)
      (fun hz ↦ Hsup (Classical.choose hz)) (fun _ ↦ 0)
  have hψ_eq : ∀ t ∈ G, ψ (η t) = Hsup t := by
    intro t ht
    have hex : ∃ s ∈ G, η s = η t := ⟨t, ht, rfl⟩
    dsimp only [ψ]
    rw [dite_eq_left hex]
    set s := Classical.choose hex
    have hsG : s ∈ G := (Classical.choose_spec hex).1
    have hsη : η s = η t := (Classical.choose_spec hex).2
    have hst_eq : s = t := by
      have hsre : (η s).re = (η t).re := congrArg Complex.re hsη
      rcases le_total s t with hst | hts
      · have h1 := (hG_re_mono hsG ht hst).1
        rw [hsre, sub_self] at h1
        nlinarith [hα_pos]
      · have h1 := (hG_re_mono ht hsG hts).1
        rw [hsre, sub_self] at h1
        nlinarith [hα_pos]
    rw [hst_eq]
  have hψ_lip : LipschitzOnWith 1 ψ E := by
    refine LipschitzOnWith.of_dist_le_mul fun z₁ hz₁ z₂ hz₂ ↦ ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
    rcases hz₁ with ⟨s, hsG, rfl⟩
    rcases hz₂ with ⟨t, htG, rfl⟩
    rw [hψ_eq s hsG, hψ_eq t htG]
    have h1 : |Hsup s - Hsup t| ≤ |(η s).re - (η t).re| := by
      rcases le_total s t with hst | hts
      · have hmono := hHsup_mono hsG.1.1 hst
        have h2 := (hG_re_mono hsG htG hst).2
        rw [abs_sub_comm (Hsup s), abs_of_nonneg (sub_nonneg.mpr hmono),
          abs_sub_comm (η s).re, abs_of_nonneg (by linarith)]
        exact h2
      · have hmono := hHsup_mono htG.1.1 hts
        have h2 := (hG_re_mono htG hsG hts).2
        rw [abs_of_nonneg (sub_nonneg.mpr hmono), abs_of_nonneg (by linarith)]
        exact h2
    exact h1.trans (by simpa [Complex.sub_re] using Complex.abs_re_le_norm (η s - η t))
  have hE_meas : ENNReal.ofReal (R / 8) ≤ (μH[1] : Measure ℂ) E := by
    have hIcc_sub : Set.Icc 0 (r₁ / 2) ⊆ ψ '' E := by
      intro y hy
      rcases hG_surj hy with ⟨t, htG, rfl⟩
      exact ⟨η t, ⟨t, htG, rfl⟩, hψ_eq t htG⟩
    calc ENNReal.ofReal (R / 8)
        = ENNReal.ofReal (r₁ / 2 - 0) := by dsimp [r₁]; ring_nf
      _ = volume (Set.Icc 0 (r₁ / 2)) := Real.volume_Icc.symm
      _ = (μH[1] : Measure ℝ) (Set.Icc 0 (r₁ / 2)) := by rw [hausdorffMeasure_real]
      _ ≤ (μH[1] : Measure ℝ) (ψ '' E) := measure_mono hIcc_sub
      _ ≤ (1 : ℝ≥0∞) ^ (1 : ℝ) * (μH[1] : Measure ℂ) E :=
          hψ_lip.hausdorffMeasure_image_le zero_le_one
      _ = (μH[1] : Measure ℂ) E := by simp
  let rot : ℂ → ℂ := fun w ↦ x₀ + u * w
  have hrot_isom : Isometry rot := Isometry.of_dist_eq fun w₁ w₂ ↦ by
    simp [rot, dist_eq_norm, ← mul_sub, hu_norm]
  have hrot_η : ∀ t : ℝ, rot (η t) = γ t := by
    intro t
    have hustar : u * star u = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu_norm]
      simp
    simp only [rot, η]
    calc x₀ + u * (star u * (γ t - x₀))
        = x₀ + (u * star u) * (γ t - x₀) := by ring
      _ = x₀ + 1 * (γ t - x₀) := by rw [hustar]
      _ = γ t := by ring
  refine ⟨u, φ, hu_norm, hφ_lip, ?_⟩
  have hsub : rot '' E ⊆ Γ ∩ (Metric.ball x₀ R ∩
      (rot '' Set.range (fun t : ℝ ↦ (t : ℂ) + Complex.I * (φ t : ℂ)))) := by
    rintro _ ⟨w, ⟨t, htG, rfl⟩, rfl⟩
    rw [hrot_η t]
    have hγt := hγ_in_Γ t htG.1
    refine ⟨hγt.1, hγt.2, η t, ?_, hrot_η t⟩
    refine ⟨(η t).re, ?_⟩
    have hφt : φ (η t).re = (η t).im := by
      have hmem : (η t).re ∈ Complex.re '' E := ⟨η t, ⟨t, htG, rfl⟩, rfl⟩
      rw [← hφ_eqOn hmem, hφ₀_eq t htG]
    dsimp only
    rw [hφt, mul_comm Complex.I]
    exact Complex.re_add_im (η t)
  have hmeas_img : MeasurableSet
      (rot '' Set.range (fun t : ℝ ↦ (t : ℂ) + Complex.I * (φ t : ℂ))) :=
    hrot_isom.isClosedEmbedding.measurableEmbedding.measurableSet_image.mpr
      (isClosed_range_lipschitzGraph hφ_lip).measurableSet
  rw [curveArcLengthMeasure_def, Measure.restrict_apply (measurableSet_ball.inter hmeas_img),
    Set.inter_comm]
  calc ENNReal.ofReal (R / 8)
      ≤ (μH[1] : Measure ℂ) E := hE_meas
    _ = (μH[1] : Measure ℂ) (rot '' E) :=
        (hrot_isom.hausdorffMeasure_image (Or.inl zero_le_one) E).symm
    _ ≤ (μH[1] : Measure ℂ) (Γ ∩ (Metric.ball x₀ R ∩
          (rot '' Set.range (fun t : ℝ ↦ (t : ℂ) + Complex.I * (φ t : ℂ))))) :=
        measure_mono hsub

end Complex
