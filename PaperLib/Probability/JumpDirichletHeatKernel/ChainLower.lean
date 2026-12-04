module

public import PaperLib.Probability.JumpDirichletHeatKernel.BoundaryLower

/-!
# Geometric Inward Push and Chapman–Kolmogorov Ball Chaining

Reusable geometric and Chapman–Kolmogorov chaining primitives for Dirichlet heat-kernel
lower bounds on $C^{1,\eta}$ open sets, shared by both the quasiconvex far-field lower
bound (`QuasiconvexLower`) and the large-time spectral analysis (`LargeTimeSpectral`).

## Main results

* `corkscrew_mul_lt_half`: strict inequality $\mathrm{corkscrewConst}(\Lambda_0)\,h < h / 2$.
* `exists_inward_ball_near`: pushes any point $w$ of a $C^{1,\eta}$ open set $U$ with
  $U^c \ne \emptyset$ by distance at most $\frac{3}{2} h$ to an interior point $z \in U$
  carrying an inscribed ball $B(z, \mathrm{corkscrewConst}(\Lambda_0)\,h) \subseteq U$.
* `exists_chain_of_quasiconvex`: extracts an $m$-step chain along a $q_1$-quasiconvex path
  with uniform step bound $q_1 \|u - v\| / m$.
* `chain_kernel_lower`: iterates Chapman–Kolmogorov across an $m$-step interior ball chain.
* `twoStep_bridge_of_interior_lower`: lifts a uniform interior lower bound on $A_x \times A_y$
  to a boundary-weighted Dirichlet heat-kernel lower bound.
-/

@[expose] public section

open scoped ENNReal NNReal RealInnerProductSpace Topology
open MeasureTheory Set Filter

namespace ProbabilityTheory


/-! ### 1. Inward Corkscrew Push and Quasiconvex Chain Sampling -/

section InwardPushAndQuasiconvexChain

/-- For any $\Lambda_0 > 0$ and $h > 0$, $\mathrm{corkscrewConst}(\Lambda_0)\,h < h / 2$. -/
theorem corkscrew_mul_lt_half {Λ₀ h : ℝ} (hΛ₀ : 0 < Λ₀) (hh : 0 < h) :
    corkscrewConst Λ₀ * h < h / 2 := by
  have hcork_lt : corkscrewConst Λ₀ < 1 / 2 := by
    rw [corkscrewConst_def, one_div]; exact inv_strictAnti₀ two_pos (by linarith)
  nlinarith

/-- Every point $w$ in a $C^{1,\eta}$ open set $U \subseteq \mathbb{R}^d$ with nonempty complement
lies within distance $\frac{3}{2} h$ of an interior point $z \in U$ whose inscribed ball
$B(z, \mathrm{corkscrewConst}(\Lambda_0)\,h)$ is contained in $U$, for any $0 < h \le r_1 / 2$. -/
theorem exists_inward_ball_near {d : ℕ} {η r₁ Λ₀ h_push : ℝ}
    {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsC1HolderOpenSet η r₁ Λ₀ U) (hUc : Uᶜ.Nonempty)
    (hh_pos : 0 < h_push) (hh_le : h_push ≤ r₁ / 2)
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ U) :
    ∃ z ∈ U, Metric.ball z (corkscrewConst Λ₀ * h_push) ⊆ U ∧
      ‖z - w‖ ≤ (3 / 2 : ℝ) * h_push := by
  have hΛ₀ : 0 < Λ₀ := hU.lambda_pos
  set r_int : ℝ := corkscrewConst Λ₀ * h_push
  have hr_int_pos : 0 < r_int := mul_pos (corkscrewConst_pos hΛ₀) hh_pos
  have hr_int_lt : r_int < h_push / 2 := corkscrew_mul_lt_half hΛ₀ hh_pos
  by_cases hfar : r_int ≤ boundaryDist U w
  · refine ⟨w, hw, ball_subset_of_le_boundaryDist hfar, ?_⟩
    rw [sub_self, norm_zero]; positivity
  · push Not at hfar
    obtain ⟨Q, hQ_compl, hQ_dist⟩ := hU.isOpen.isClosed_compl.exists_infDist_eq_dist hUc w
    have hwQ_eq : boundaryDist U w = dist w Q := by rw [boundaryDist_def, hQ_dist]
    have hwQ_pos : 0 < dist w Q := by
      rw [← hwQ_eq]; exact (boundaryDist_pos_iff hU.isOpen hUc).mpr hw
    have hwQ_lt : ‖w - Q‖ < r_int := by rwa [← dist_eq_norm, ← hwQ_eq]
    have hQ_front : Q ∈ frontier U := by
      refine ⟨?_, by rw [hU.isOpen.interior_eq]; exact hQ_compl⟩
      rw [mem_closure_iff_seq_limit]
      refine ⟨fun n : ℕ ↦ Q + ((n : ℝ) + 2)⁻¹ • (w - Q), fun n ↦ ?_, ?_⟩
      · by_contra hp_not
        have hinv_pos : (0 : ℝ) < ((n : ℝ) + 2)⁻¹ := inv_pos.mpr (by positivity)
        have hinv_lt1 : ((n : ℝ) + 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
        have hsub_eq : w - (Q + ((n : ℝ) + 2)⁻¹ • (w - Q)) =
            (1 - ((n : ℝ) + 2)⁻¹) • (w - Q) := by module
        have hdist_lt : dist w (Q + ((n : ℝ) + 2)⁻¹ • (w - Q)) < dist w Q := by
          rw [dist_eq_norm, hsub_eq, norm_smul, Real.norm_of_nonneg (by linarith), ← dist_eq_norm]
          nlinarith
        have hinf_le : Metric.infDist w Uᶜ ≤ dist w (Q + ((n : ℝ) + 2)⁻¹ • (w - Q)) :=
          Metric.infDist_le_dist_of_mem hp_not
        linarith [hQ_dist]
      · have htend : Tendsto (fun n : ℕ ↦ Q + ((n : ℝ) + 2)⁻¹ • (w - Q)) atTop
            (𝓝 (Q + (0 : ℝ) • (w - Q))) :=
          tendsto_const_nhds.add
            ((tendsto_inv_atTop_zero.comp
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).smul tendsto_const_nhds)
        simpa only [zero_smul, add_zero] using htend
    obtain ⟨n, φ, hn, hφ0, hdiff, _, hinv, hbd, _, hchart⟩ := hU.2.2.2.2.2 Q hQ_front
    have hlip : ∀ v : EuclideanSpace ℝ (Fin d), |φ v| ≤ Λ₀ * ‖v‖ := fun v ↦ by
      simpa only [hφ0, sub_zero, Real.norm_eq_abs] using
        convex_univ.norm_image_sub_le_of_norm_fderiv_le
          (fun u _ ↦ hdiff u) (fun u _ ↦ hbd u) (mem_univ 0) (mem_univ v)
    have hprod : (1 + Λ₀) * r_int = h_push / 2 := by
      have hne : (1 + Λ₀) ≠ 0 := by linarith
      dsimp only [r_int]; rw [corkscrewConst_def]; field_simp
    set z : EuclideanSpace ℝ (Fin d) := Q + h_push • n
    have hball_sub : Metric.ball z r_int ⊆ U := by
      intro p hp
      set v : EuclideanSpace ℝ (Fin d) := p - z
      have hv_lt : ‖v‖ < r_int := by simpa only [Metric.mem_ball, dist_eq_norm] using hp
      have hpQ_eq : p - Q = v + h_push • n := by dsimp only [v, z]; abel
      have hhn : ‖h_push • n‖ = h_push := by
        rw [norm_smul, Real.norm_of_nonneg hh_pos.le, hn, mul_one]
      have hp_ball : p ∈ Metric.ball Q r₁ := by
        rw [Metric.mem_ball, dist_eq_norm, hpQ_eq]
        have htri := norm_add_le v (h_push • n)
        linarith
      rw [hchart p hp_ball, hpQ_eq, hinv v h_push, inner_add_left, inner_smul_left,
        real_inner_self_eq_norm_sq, hn, one_pow, mul_one, RCLike.conj_to_real]
      have hφ_le : φ v ≤ Λ₀ * ‖v‖ := (le_abs_self _).trans (hlip v)
      have hcs : -‖v‖ ≤ ⟪v, n⟫ := by
        have habs : |⟪v, n⟫| ≤ ‖v‖ := by
          simpa only [hn, mul_one] using abs_real_inner_le_norm v n
        linarith [(abs_le.mp habs).1]
      have hstrict : (1 + Λ₀) * ‖v‖ < h_push / 2 :=
        (mul_lt_mul_of_pos_left hv_lt (by linarith)).trans_eq hprod
      linarith
    have hz_mem : z ∈ U := hball_sub (Metric.mem_ball_self hr_int_pos)
    have hzw_le : ‖z - w‖ ≤ (3 / 2 : ℝ) * h_push := by
      have hsplit : z - w = h_push • n - (w - Q) := by dsimp only [z]; abel
      have hhn : ‖h_push • n‖ = h_push := by
        rw [norm_smul, Real.norm_of_nonneg hh_pos.le, hn, mul_one]
      rw [hsplit]
      have htri := norm_sub_le (h_push • n) (w - Q)
      linarith
    exact ⟨z, hz_mem, hball_sub, hzw_le⟩

/-- Equispaced variation sampling along a $q_1$-quasiconvex path in a real normed space: for any
$u, v \in U$ and $m \ge 1$, there is an $m$-step chain $w_0 = u, w_1, \dots, w_m = v$ in $U$ with
$\|w_{i+1} - w_i\| \le q_1 \|u - v\| / m$ for every step $i$. -/
theorem exists_chain_of_quasiconvex {E : Type*} [NormedAddCommGroup E]
    {q₁ : ℝ} {U : Set E} (hqc : IsMetricQuasiconvex q₁ U)
    {u v : E} (hu : u ∈ U) (hv : v ∈ U) {m : ℕ} (hm : 1 ≤ m) :
    ∃ w : Fin (m + 1) → E, w 0 = u ∧ w ⟨m, Nat.lt_succ_self m⟩ = v ∧
      (∀ i, w i ∈ U) ∧
      ∀ i : Fin m, ‖w i.succ - w i.castSucc‖ ≤ q₁ * ‖u - v‖ / (m : ℝ) := by
  have hm_ne0 : m ≠ 0 := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq₁_nn : 0 ≤ q₁ := zero_le_one.trans hqc.1
  obtain ⟨γ, hcont, hγ0, hγ1, hmaps, hvar⟩ := hqc.2 u hu v hv
  set L_max : ℝ := q₁ * ‖u - v‖
  have hL_max_nn : 0 ≤ L_max := mul_nonneg hq₁_nn (norm_nonneg _)
  have hvar_le : eVariationOn γ (Icc 0 1) ≤ ENNReal.ofReal L_max := by
    simpa only [L_max, dist_eq_norm] using hvar
  have hvar_lt_top : eVariationOn γ (Icc 0 1) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hvar_le
  let V : ℝ → ℝ := fun s ↦ (eVariationOn γ (Icc 0 s)).toReal
  have hV_fin : ∀ {s : ℝ}, s ≤ 1 → eVariationOn γ (Icc 0 s) ≠ ⊤ := fun hs ↦
    ne_top_of_le_ne_top hvar_lt_top (eVariationOn.mono γ (Icc_subset_Icc_right hs))
  have hV_mono : ∀ {a b : ℝ}, a ≤ b → b ≤ 1 → V a ≤ V b := fun hab hb ↦
    ENNReal.toReal_mono (hV_fin hb) (eVariationOn.mono γ (Icc_subset_Icc_right hab))
  have hV_nn : ∀ s, 0 ≤ V s := fun _ ↦ ENNReal.toReal_nonneg
  have hV1_le : V 1 ≤ L_max := by
    calc V 1 ≤ (ENNReal.ofReal L_max).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hvar_le
      _ = L_max := ENNReal.toReal_ofReal hL_max_nn
  let target : Fin (m + 1) → ℝ := fun i ↦ ((i.val : ℝ) / (m : ℝ)) * V 1
  let S : Fin (m + 1) → Set ℝ := fun i ↦ {s ∈ Icc (0 : ℝ) 1 | target i ≤ V s}
  have h1_mem_S : ∀ i : Fin (m + 1), (1 : ℝ) ∈ S i := fun i ↦ by
    refine ⟨⟨zero_le_one, le_rfl⟩, ?_⟩
    have hfrac : (i.val : ℝ) / (m : ℝ) ≤ 1 := by
      rw [div_le_one hm_pos]; exact_mod_cast Nat.lt_succ_iff.mp i.isLt
    exact (mul_le_mul_of_nonneg_right hfrac (hV_nn 1)).trans_eq (one_mul _)
  have hS_ne : ∀ i : Fin (m + 1), (S i).Nonempty := fun i ↦ ⟨1, h1_mem_S i⟩
  have hS_bdd : ∀ i : Fin (m + 1), BddBelow (S i) := fun _ ↦ ⟨0, fun _ hs ↦ hs.1.1⟩
  let t : Fin (m + 1) → ℝ := fun i ↦
    if i.val = 0 then 0 else if i.val = m then 1 else sInf (S i)
  have ht_mem : ∀ i : Fin (m + 1), t i ∈ Icc (0 : ℝ) 1 := fun i ↦ by
    dsimp only [t]
    split_ifs
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
    · exact ⟨le_csInf (hS_ne i) fun _ hs ↦ hs.1.1, csInf_le (hS_bdd i) (h1_mem_S i)⟩
  have ht_mono : ∀ i : Fin m, t i.castSucc ≤ t i.succ := fun i ↦ by
    have hlt_m : i.val < m := i.isLt
    have hne_m : i.val ≠ m := hlt_m.ne
    dsimp only [t]
    by_cases h0 : i.val = 0
    · simp only [Fin.val_castSucc, Fin.val_succ, h0, ↓reduceIte, Nat.add_eq_zero_iff,
        one_ne_zero, and_false]
      split_ifs
      · exact zero_le_one
      · exact le_csInf (hS_ne i.succ) fun _ hs ↦ hs.1.1
    · by_cases hm1 : i.val + 1 = m
      · simp only [Fin.val_castSucc, Fin.val_succ, h0, hne_m, hm1, hm_ne0, ↓reduceIte]
        exact csInf_le (hS_bdd i.castSucc) (h1_mem_S i.castSucc)
      · simp only [Fin.val_castSucc, Fin.val_succ, h0, hne_m, hm1, ↓reduceIte,
          Nat.add_eq_zero_iff, one_ne_zero, and_false]
        refine csInf_le_csInf (hS_bdd i.castSucc) (hS_ne i.succ) fun s hs ↦ ⟨hs.1, ?_⟩
        have hle : target i.castSucc ≤ target i.succ := by
          dsimp only [target]
          refine mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ i.val) hm_pos.le) (hV_nn 1)
        exact hle.trans hs.2
  have hVa_ge : ∀ (i : Fin m) {a : ℝ}, t i.castSucc < a → a ≤ 1 → target i.castSucc ≤ V a := by
    intro i a ha ha1
    by_cases h0 : i.val = 0
    · dsimp only [target]; simp [h0, hV_nn a]
    · have hne_m : i.val ≠ m := i.isLt.ne
      have ht_eq : t i.castSucc = sInf (S i.castSucc) := by
        dsimp only [t]; simp [h0, hne_m]
      rw [ht_eq] at ha
      obtain ⟨s₀, hs₀, hs₀_lt⟩ := exists_lt_of_csInf_lt (hS_ne i.castSucc) ha
      exact hs₀.2.trans (hV_mono hs₀_lt.le ha1)
  have hVb_le : ∀ (i : Fin m) {b : ℝ}, 0 ≤ b → b < t i.succ → V b ≤ target i.succ := by
    intro i b hb0 hb
    by_cases hm1 : i.val + 1 = m
    · have htar : target i.succ = V 1 := by
        dsimp only [target]; simp [hm1, div_self hm_pos.ne']
      rw [htar]; exact hV_mono (hb.le.trans (ht_mem i.succ).2) le_rfl
    · have ht_eq : t i.succ = sInf (S i.succ) := by
        dsimp only [t]; simp [hm1]
      rw [ht_eq] at hb
      by_contra hlt; push Not at hlt
      have hb_le1 : b ≤ 1 := hb.le.trans (csInf_le (hS_bdd i.succ) (h1_mem_S i.succ))
      exact (not_le_of_gt hb) (csInf_le (hS_bdd i.succ) ⟨⟨hb0, hb_le1⟩, hlt.le⟩)
  refine ⟨fun i ↦ γ (t i), ?_, ?_, fun i ↦ hmaps (ht_mem i), fun i ↦ ?_⟩
  · dsimp only [t]; simp [hγ0]
  · dsimp only [t]; simp [hm_ne0, hγ1]
  · dsimp only
    set t₀ : ℝ := t i.castSucc
    set t₁ : ℝ := t i.succ
    have ht₀1 : t₀ ≤ t₁ := ht_mono i
    rcases eq_or_lt_of_le ht₀1 with heq | hlt
    · rw [heq, sub_self, norm_zero]; positivity
    · have hdist_le : dist (γ t₀) (γ t₁) ≤ V 1 / (m : ℝ) := by
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        obtain ⟨δ₀, hδ₀, hc₀⟩ := Metric.continuousWithinAt_iff.mp (hcont t₀ (ht_mem i.castSucc))
          (ε / 2) (half_pos hε)
        obtain ⟨δ₁, hδ₁, hc₁⟩ := Metric.continuousWithinAt_iff.mp (hcont t₁ (ht_mem i.succ))
          (ε / 2) (half_pos hε)
        set δ : ℝ := min (min (δ₀ / 2) (δ₁ / 2)) ((t₁ - t₀) / 3)
        have hδ_pos : 0 < δ := lt_min (lt_min (half_pos hδ₀) (half_pos hδ₁)) (by linarith)
        set a : ℝ := t₀ + δ
        set b : ℝ := t₁ - δ
        have hab : a < b := by
          have h3 : δ ≤ (t₁ - t₀) / 3 := min_le_right _ _
          dsimp only [a, b]; linarith
        have ha_mem : a ∈ Icc (0 : ℝ) 1 :=
          ⟨by linarith [(ht_mem i.castSucc).1], by linarith [hab, (ht_mem i.succ).2]⟩
        have hb_mem : b ∈ Icc (0 : ℝ) 1 :=
          ⟨by linarith [ha_mem.1, hab], by linarith [(ht_mem i.succ).2]⟩
        have ha_near : dist (γ a) (γ t₀) < ε / 2 := by
          apply hc₀ ha_mem
          rw [Real.dist_eq, show a - t₀ = δ by dsimp only [a]; ring, abs_of_pos hδ_pos]
          exact ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hδ₀)
        have hb_near : dist (γ b) (γ t₁) < ε / 2 := by
          apply hc₁ hb_mem
          rw [Real.dist_eq, show b - t₁ = -δ by dsimp only [b]; ring, abs_neg, abs_of_pos hδ_pos]
          exact ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hδ₁)
        have hadd := eVariationOn.Icc_add_Icc γ (s := Set.univ) ha_mem.1 hab.le (mem_univ a)
        simp only [univ_inter] at hadd
        have hVab_fin : eVariationOn γ (Icc a b) ≠ ⊤ :=
          ne_top_of_le_ne_top hvar_lt_top
            (eVariationOn.mono γ (Icc_subset_Icc ha_mem.1 hb_mem.2))
        have hV_diff : (eVariationOn γ (Icc a b)).toReal = V b - V a := by
          have htoR : V a + (eVariationOn γ (Icc a b)).toReal = V b := by
            dsimp only [V]
            rw [← ENNReal.toReal_add (hV_fin ha_mem.2) hVab_fin, hadd]
          linarith
        have hdist_ab : dist (γ a) (γ b) ≤ V b - V a := by
          rw [← hV_diff, dist_edist]
          exact ENNReal.toReal_mono hVab_fin
            (eVariationOn.edist_le γ ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩)
        have hVa := hVa_ge i (show t₀ < a by dsimp only [a]; linarith) ha_mem.2
        have hVb := hVb_le i hb_mem.1 (show b < t₁ by dsimp only [b]; linarith)
        have htar_diff : target i.succ - target i.castSucc = V 1 / (m : ℝ) := by
          dsimp only [target, Fin.val_succ, Fin.val_castSucc]; push_cast; ring
        have htri := (dist_triangle (γ t₀) (γ a) (γ t₁)).trans
          (add_le_add_right (dist_triangle (γ a) (γ b) (γ t₁)) _)
        rw [dist_comm (γ t₀) (γ a)] at htri
        linarith
      rw [← dist_eq_norm, dist_comm]
      exact hdist_le.trans (div_le_div_of_nonneg_right hV1_le hm_pos.le)

end InwardPushAndQuasiconvexChain

/-! ### 2. Inductive Chapman–Kolmogorov Chaining and Two-Step Boundary Bridge -/

section ChapmanKolmogorovChaining

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
  EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

/-- Inductive $m$-step Chapman–Kolmogorov lower bound along a chain of interior balls:
if $z_0, \dots, z_m$ have intermediate balls $B(z_i, r_{\mathrm{ball}}) \subseteq D$
($0 < i < m$) and every consecutive step across these balls (pinned to $z_0$ at $i = 0$ and to
$z_m$ at $i = m$) satisfies $M_{\mathrm{step}} \le p_D(\tau, q_1, q_2)$, then
$$M_{\mathrm{step}}^m \, \mathrm{vol}(B(0, r_{\mathrm{ball}}))^{m - 1} \le p_D(m \tau, z_0, z_m).$$
-/
theorem chain_kernel_lower {D : Set (EuclideanSpace ℝ (Fin d))}
    (hpD : IsSymmetricSubMarkovDensity D (pD D) volume)
    {m : ℕ} (hm : 1 ≤ m) {z : Fin (m + 1) → EuclideanSpace ℝ (Fin d)}
    {r_ball τ M_step : ℝ} (hr_ball : 0 < r_ball) (hτ : 0 < τ) (hM_nn : 0 ≤ M_step)
    (hballs : ∀ i : Fin (m + 1), 0 < i.val → i.val < m → Metric.ball (z i) r_ball ⊆ D)
    (hstep : ∀ i : Fin m,
      ∀ p₁, (if i.val = 0 then p₁ = z 0 else p₁ ∈ Metric.ball (z i.castSucc) r_ball) →
      ∀ p₂, (if i.val + 1 = m then p₂ = z ⟨m, Nat.lt_succ_self m⟩
        else p₂ ∈ Metric.ball (z i.succ) r_ball) →
      M_step ≤ pD D τ p₁ p₂) :
    M_step ^ m * (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r_ball)) ^ (m - 1) ≤
      pD D ((m : ℝ) * τ) (z 0) (z ⟨m, Nat.lt_succ_self m⟩) := by
  set V : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r_ball)
  have hV_eq : ∀ c : EuclideanSpace ℝ (Fin d), volume.real (Metric.ball c r_ball) = V := fun c ↦ by
    dsimp only [V]; rw [volume_real_ball_eq d c hr_ball, volume_real_ball_eq d 0 hr_ball]
  have hstep_ind : ∀ k : ℕ, 1 ≤ k → (hkm : k ≤ m) →
      ∀ q, (if k = m then q = z ⟨m, Nat.lt_succ_self m⟩
        else q ∈ Metric.ball (z ⟨k, Nat.lt_succ_of_le hkm⟩) r_ball) →
      M_step ^ k * V ^ (k - 1) ≤ pD D ((k : ℝ) * τ) (z 0) q := by
    intro k hk1
    induction k with
    | zero => omega
    | succ k ih =>
      intro hkm q hq
      by_cases hk0 : k = 0
      · subst hk0
        simp only [zero_add, Nat.cast_one, one_mul, pow_one, Nat.sub_self, pow_zero, mul_one]
        exact hstep ⟨0, by omega⟩ (z 0) (by simp) q (by simpa using hq)
      · have hk_ge1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
        have hk_lt_m : k < m := by omega
        set idx_k : Fin (m + 1) := ⟨k, Nat.lt_succ_of_lt hk_lt_m⟩
        set B_k : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball (z idx_k) r_ball
        have hBk_sub : B_k ⊆ D := hballs idx_k hk_ge1 hk_lt_m
        have htime_eq : ((k + 1 : ℕ) : ℝ) * τ = (k : ℝ) * τ + τ := by push_cast; ring
        have hkt_pos : 0 < (k : ℝ) * τ := mul_pos (Nat.cast_pos.mpr hk_ge1) hτ
        rw [htime_eq, hpD.chapmanKolmogorov hkt_pos hτ (z 0) q]
        have hih_w : ∀ w ∈ B_k, M_step ^ k * V ^ (k - 1) ≤ pD D ((k : ℝ) * τ) (z 0) w :=
          fun w hw ↦ ih hk_ge1 hk_lt_m.le w (by simp [hk_lt_m.ne, hw, B_k, idx_k])
        have hlast_w : ∀ w ∈ B_k, M_step ≤ pD D τ w q := fun w hw ↦
          hstep ⟨k, hk_lt_m⟩ w (by simp [hk0, hw, B_k, idx_k]) q (by simpa using hq)
        have hconst_int : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin d) ↦
            (M_step ^ k * V ^ (k - 1)) * M_step) B_k volume :=
          integrableOn_const (measure_ball_lt_top.ne)
        have hprod_int : IntegrableOn (fun w ↦ pD D ((k : ℝ) * τ) (z 0) w * pD D τ w q)
            D volume := hpD.integrableOn_mul hkt_pos hτ (z 0) q
        have h1 : ∫ _w in B_k, (M_step ^ k * V ^ (k - 1)) * M_step ≤
            ∫ w in B_k, pD D ((k : ℝ) * τ) (z 0) w * pD D τ w q := by
          refine setIntegral_mono_on hconst_int (hprod_int.mono_set hBk_sub)
            Metric.isOpen_ball.measurableSet fun w hw ↦ ?_
          exact mul_le_mul (hih_w w hw) (hlast_w w hw) hM_nn (hpD.nonneg hkt_pos (z 0) w)
        have h2 : ∫ w in B_k, pD D ((k : ℝ) * τ) (z 0) w * pD D τ w q ≤
            ∫ w in D, pD D ((k : ℝ) * τ) (z 0) w * pD D τ w q :=
          setIntegral_mono_set hprod_int
            (ae_of_all _ fun w ↦ mul_nonneg (hpD.nonneg hkt_pos (z 0) w) (hpD.nonneg hτ w q))
            hBk_sub.eventuallySubset
        have hconst_eq : ∫ _w in B_k, (M_step ^ k * V ^ (k - 1)) * M_step =
            M_step ^ (k + 1) * V ^ k := by
          rw [setIntegral_const, smul_eq_mul, hV_eq (z idx_k)]
          have hpowV : V * V ^ (k - 1) = V ^ k := by
            conv_rhs => rw [show k = (k - 1) + 1 by omega]
            rw [pow_succ']
          calc V * (M_step ^ k * V ^ (k - 1) * M_step)
              = (M_step ^ k * M_step) * (V * V ^ (k - 1)) := by ring
            _ = M_step ^ (k + 1) * V ^ k := by rw [pow_succ, hpowV]
        have hsub_eq : k + 1 - 1 = k := Nat.add_sub_cancel k 1
        rw [hsub_eq, ← hconst_eq]
        exact h1.trans h2
  exact hstep_ind m hm le_rfl (z ⟨m, Nat.lt_succ_self m⟩) (by simp)

/-- Two-step boundary-mass lifting lemma: given $s \in (0, T]$ with
$t_{\mathrm{mid}} = t - 2 s > 0$, a nonnegative lower bound $M \le p_D(t_{\mathrm{mid}}, u, v)$
valid on the localized interior sets $A_x \times A_y$ from `exists_c1Holder_interior_mass_lower`
lifts directly to $c_{\mathrm{mass}}^2\,\mathrm{bf}(t, x)\,\mathrm{bf}(t, y)\,M \le p_D(t, x, y)$.
-/
theorem twoStep_bridge_of_interior_lower {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD_open : IsOpen D) (hpD : IsSymmetricSubMarkovDensity D (pD D) volume)
    (hα : 0 < α) {K ε c_mass s t M : ℝ}
    (hs_pos : 0 < s) (ht_mid_pos : 0 < t - 2 * s) (hc_mass_nn : 0 ≤ c_mass) (hM_nn : 0 ≤ M)
    {x y : EuclideanSpace ℝ (Fin d)}
    (hmass_x : c_mass * dirichletBoundaryFactor α D s x ≤
      ∫ u in {u ∈ D | u ∈ Metric.ball x (K * s ^ α⁻¹) ∧ ε * s ^ α⁻¹ ≤ boundaryDist D u},
        pD D s x u)
    (hmass_y : c_mass * dirichletBoundaryFactor α D s y ≤
      ∫ v in {v ∈ D | v ∈ Metric.ball y (K * s ^ α⁻¹) ∧ ε * s ^ α⁻¹ ≤ boundaryDist D v},
        pD D s y v)
    (hmid : ∀ u ∈ {u ∈ D | u ∈ Metric.ball x (K * s ^ α⁻¹) ∧ ε * s ^ α⁻¹ ≤ boundaryDist D u},
      ∀ v ∈ {v ∈ D | v ∈ Metric.ball y (K * s ^ α⁻¹) ∧ ε * s ^ α⁻¹ ≤ boundaryDist D v},
        M ≤ pD D (t - 2 * s) u v) :
    c_mass ^ 2 * dirichletBoundaryFactor α D t x * dirichletBoundaryFactor α D t y * M ≤
      pD D t x y := by
  set t_mid : ℝ := t - 2 * s
  set r : ℝ := ε * s ^ α⁻¹
  set A_x : Set (EuclideanSpace ℝ (Fin d)) :=
    {u ∈ D | u ∈ Metric.ball x (K * s ^ α⁻¹) ∧ r ≤ boundaryDist D u}
  set A_y : Set (EuclideanSpace ℝ (Fin d)) :=
    {v ∈ D | v ∈ Metric.ball y (K * s ^ α⁻¹) ∧ r ≤ boundaryDist D v}
  have hAx_sub : A_x ⊆ D := fun _ hu ↦ hu.1
  have hAy_sub : A_y ⊆ D := fun _ hv ↦ hv.1
  have hAx_meas : MeasurableSet A_x := by
    rw [show A_x = D ∩ Metric.ball x (K * s ^ α⁻¹) ∩ {u | r ≤ boundaryDist D u} from
      Set.ext fun _ ↦ ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, h2, h3⟩⟩]
    exact (hD_open.measurableSet.inter Metric.isOpen_ball.measurableSet).inter
      (measurableSet_le measurable_const (continuous_boundaryDist D).measurable)
  have hAy_meas : MeasurableSet A_y := by
    rw [show A_y = D ∩ Metric.ball y (K * s ^ α⁻¹) ∩ {v | r ≤ boundaryDist D v} from
      Set.ext fun _ ↦ ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, h2, h3⟩⟩]
    exact (hD_open.measurableSet.inter Metric.isOpen_ball.measurableSet).inter
      (measurableSet_le measurable_const (continuous_boundaryDist D).measurable)
  have ht_ms : 0 < t_mid + s := add_pos ht_mid_pos hs_pos
  have hstep1 : ∀ u ∈ A_x, M * (∫ v in A_y, pD D s y v) ≤ pD D (t_mid + s) u y := by
    intro u hu
    rw [hpD.chapmanKolmogorov ht_mid_pos hs_pos u y]
    have hint_vy : IntegrableOn (fun v ↦ pD D s v y) A_y volume :=
      ((hpD.integrableOn hs_pos y).mono_set hAy_sub).congr
        (ae_of_all _ fun v ↦ hpD.symm hs_pos y v)
    have h1 : ∫ v in A_y, M * pD D s v y ≤ ∫ v in A_y, pD D t_mid u v * pD D s v y :=
      setIntegral_mono_on (hint_vy.const_mul M)
        ((hpD.integrableOn_mul ht_mid_pos hs_pos u y).mono_set hAy_sub) hAy_meas fun v hv ↦
          mul_le_mul_of_nonneg_right (hmid u hu v hv) (hpD.nonneg hs_pos v y)
    have h2 : ∫ v in A_y, pD D t_mid u v * pD D s v y ≤
        ∫ v in D, pD D t_mid u v * pD D s v y :=
      setIntegral_mono_set (hpD.integrableOn_mul ht_mid_pos hs_pos u y)
        (ae_of_all _ fun v ↦ mul_nonneg (hpD.nonneg ht_mid_pos u v) (hpD.nonneg hs_pos v y))
        hAy_sub.eventuallySubset
    have heq_y : ∫ v in A_y, pD D s v y = ∫ v in A_y, pD D s y v :=
      setIntegral_congr_fun hAy_meas fun v _ ↦ hpD.symm hs_pos v y
    have hpull : ∫ v in A_y, M * pD D s v y = M * ∫ v in A_y, pD D s y v := by
      rw [integral_const_mul, heq_y]
    linarith
  have hIx_nn : 0 ≤ ∫ u in A_x, pD D s x u :=
    setIntegral_nonneg hAx_meas fun u _ ↦ hpD.nonneg hs_pos x u
  have hck_t : pD D t x y = ∫ u in D, pD D s x u * pD D (t_mid + s) u y := by
    have ht_split : s + (t_mid + s) = t := by dsimp only [t_mid]; ring
    simpa only [ht_split] using hpD.chapmanKolmogorov hs_pos ht_ms x y
  have hstep2 : (∫ u in A_x, pD D s x u) * (M * ∫ v in A_y, pD D s y v) ≤ pD D t x y := by
    rw [hck_t]
    have h1 : ∫ u in A_x, pD D s x u * (M * ∫ v in A_y, pD D s y v) ≤
        ∫ u in A_x, pD D s x u * pD D (t_mid + s) u y :=
      setIntegral_mono_on
        (((hpD.integrableOn hs_pos x).mono_set hAx_sub).mul_const _)
        ((hpD.integrableOn_mul hs_pos ht_ms x y).mono_set hAx_sub) hAx_meas fun u hu ↦
          mul_le_mul_of_nonneg_left (hstep1 u hu) (hpD.nonneg hs_pos x u)
    have h2 : ∫ u in A_x, pD D s x u * pD D (t_mid + s) u y ≤
        ∫ u in D, pD D s x u * pD D (t_mid + s) u y :=
      setIntegral_mono_set (hpD.integrableOn_mul hs_pos ht_ms x y)
        (ae_of_all _ fun u ↦ mul_nonneg (hpD.nonneg hs_pos x u) (hpD.nonneg ht_ms u y))
        hAx_sub.eventuallySubset
    have hpull : ∫ u in A_x, pD D s x u * (M * ∫ v in A_y, pD D s y v) =
        (∫ u in A_x, pD D s x u) * (M * ∫ v in A_y, pD D s y v) := integral_mul_const _ _
    linarith
  have hs_le_t : s ≤ t := by linarith
  have hbf_x : dirichletBoundaryFactor α D t x ≤ dirichletBoundaryFactor α D s x :=
    dirichletBoundaryFactor_anti_time hα D hs_pos hs_le_t x
  have hbf_y : dirichletBoundaryFactor α D t y ≤ dirichletBoundaryFactor α D s y :=
    dirichletBoundaryFactor_anti_time hα D hs_pos hs_le_t y
  have hmx : c_mass * dirichletBoundaryFactor α D t x ≤ ∫ u in A_x, pD D s x u :=
    (mul_le_mul_of_nonneg_left hbf_x hc_mass_nn).trans hmass_x
  have hmy : c_mass * dirichletBoundaryFactor α D t y ≤ ∫ v in A_y, pD D s y v :=
    (mul_le_mul_of_nonneg_left hbf_y hc_mass_nn).trans hmass_y
  have hbfy_nn : 0 ≤ c_mass * dirichletBoundaryFactor α D t y :=
    mul_nonneg hc_mass_nn (dirichletBoundaryFactor_nonneg α D t y)
  calc c_mass ^ 2 * dirichletBoundaryFactor α D t x * dirichletBoundaryFactor α D t y * M
      = (c_mass * dirichletBoundaryFactor α D t x) *
          (M * (c_mass * dirichletBoundaryFactor α D t y)) := by ring
    _ ≤ (∫ u in A_x, pD D s x u) * (M * ∫ v in A_y, pD D s y v) :=
        mul_le_mul hmx (mul_le_mul_of_nonneg_left hmy hM_nn) (mul_nonneg hM_nn hbfy_nn) hIx_nn
    _ ≤ pD D t x y := hstep2

end ChapmanKolmogorovChaining

end ProbabilityTheory
