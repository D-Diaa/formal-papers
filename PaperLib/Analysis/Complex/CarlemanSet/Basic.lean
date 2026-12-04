module

public import PaperLib.Analysis.Complex.Mergelyan

import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Algebra.Polynomial

/-!
# Carleman Sets in the Complex Plane

This module introduces Carleman sets in $\mathbb{C}$ — closed planar subsets on which every
continuous function holomorphic on the interior can be approximated by entire functions within an
arbitrary positive continuous error function — together with compact-exhaustion criteria and
classical non-compact examples:

1. **Definition and basic API**:
   `Complex.IsCarlemanSet F` together with `Complex.isCarlemanSet_def`, `Complex.isCarlemanSet_iff`,
   `Complex.IsCarlemanSet.isClosed`, and the uniform constant-error corollary
   `Complex.IsCarlemanSet.exists_entire_norm_sub_lt`.
2. **Compact sets and hole obstructions**:
   `Complex.isCarlemanSet_empty`, `Complex.isCarlemanSet_of_isCompact_of_isConnected_compl` (via
   Mergelyan's polynomial approximation theorem), and the hole obstruction
   `Complex.not_isCarlemanSet_sphere` showing that $\partial B(0, 1)$ is not a Carleman set.
3. **Compact-exhaustion criterion**:
   `Complex.isCarlemanSet_of_compact_exhaustion`, constructing an entire approximant as a locally
   uniform limit of polynomials along a compact exhaustion with connected complements via
   `Complex.mergelyan_polynomial_approx_of_isConnected_compl` and
   `TendstoLocallyUniformlyOn.differentiableOn`, together with radial-collar cutoff gluing
   `Complex.exists_continuousOn_differentiableOn_radialGlue` and outer-shell path-connectivity
   `Complex.isConnected_compl_of_joinedIn_outer`.

## Main declarations

* `Complex.IsCarlemanSet`, `Complex.isCarlemanSet_def`, `Complex.isCarlemanSet_iff`,
  `Complex.IsCarlemanSet.isClosed`, `Complex.IsCarlemanSet.exists_entire_norm_sub_lt`.
* `Complex.isCarlemanSet_empty`, `Complex.isCarlemanSet_of_isCompact_of_isConnected_compl`,
  `Complex.not_isCarlemanSet_sphere`.
* `Complex.isCarlemanSet_of_compact_exhaustion`,
  `Complex.exists_continuousOn_differentiableOn_radialGlue`,
  `Complex.isConnected_compl_of_joinedIn_outer`.
-/

@[expose] public section

open Bornology Complex Filter Metric Polynomial Set Topology

namespace Complex

/-! ### 1. Definition and Basic API of Carleman Sets -/

/-- A subset $F \subseteq \mathbb{C}$ is a **Carleman set** if $F$ is closed and every function
$g : \mathbb{C} \to \mathbb{C}$ continuous on $F$ and complex differentiable on $\mathrm{int}(F)$
can be approximated on $F$ within any continuous positive error bound $\varepsilon : \mathbb{C} \to
\mathbb{R}$ by an entire function $h : \mathbb{C} \to \mathbb{C}$. -/
def IsCarlemanSet (F : Set ℂ) : Prop :=
  IsClosed F ∧
    ∀ (g : ℂ → ℂ), ContinuousOn g F → DifferentiableOn ℂ g (interior F) →
      ∀ (ε : ℂ → ℝ), ContinuousOn ε F → (∀ z ∈ F, 0 < ε z) →
        ∃ h : ℂ → ℂ, Differentiable ℂ h ∧ ∀ z ∈ F, ‖g z - h z‖ < ε z

/-- Definitional unfolding of `Complex.IsCarlemanSet`. -/
theorem isCarlemanSet_def (F : Set ℂ) :
    IsCarlemanSet F ↔
      IsClosed F ∧
        ∀ (g : ℂ → ℂ), ContinuousOn g F → DifferentiableOn ℂ g (interior F) →
          ∀ (ε : ℂ → ℝ), ContinuousOn ε F → (∀ z ∈ F, 0 < ε z) →
            ∃ h : ℂ → ℂ, Differentiable ℂ h ∧ ∀ z ∈ F, ‖g z - h z‖ < ε z :=
  Iff.rfl

/-- Characterization of `Complex.IsCarlemanSet`. -/
@[simp, grind =]
theorem isCarlemanSet_iff (F : Set ℂ) :
    IsCarlemanSet F ↔
      IsClosed F ∧
        ∀ (g : ℂ → ℂ), ContinuousOn g F → DifferentiableOn ℂ g (interior F) →
          ∀ (ε : ℂ → ℝ), ContinuousOn ε F → (∀ z ∈ F, 0 < ε z) →
            ∃ h : ℂ → ℂ, Differentiable ℂ h ∧ ∀ z ∈ F, ‖g z - h z‖ < ε z :=
  Iff.rfl

/-- Every Carleman set in $\mathbb{C}$ is closed. -/
theorem IsCarlemanSet.isClosed {F : Set ℂ} (hF : IsCarlemanSet F) : IsClosed F :=
  hF.1

/-- On a Carleman set $F \subseteq \mathbb{C}$, every function continuous on $F$ and complex
differentiable on $\mathrm{int}(F)$ can be uniformly approximated on $F$ within any constant
$\varepsilon > 0$ by an entire function. -/
theorem IsCarlemanSet.exists_entire_norm_sub_lt {F : Set ℂ} (hF : IsCarlemanSet F)
    {g : ℂ → ℂ} (hgc : ContinuousOn g F) (hgd : DifferentiableOn ℂ g (interior F))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ h : ℂ → ℂ, Differentiable ℂ h ∧ ∀ z ∈ F, ‖g z - h z‖ < ε :=
  hF.2 g hgc hgd (fun _ ↦ ε) continuousOn_const (fun _ _ ↦ hε)

/-! ### 2. Compact Sets, Empty Set, and Hole Obstructions -/

private lemma differentiable_polynomial_eval (P : ℂ[X]) : Differentiable ℂ (fun z : ℂ ↦ P.eval z) :=
  fun z ↦ (AnalyticOnNhd.eval_polynomial P z trivial).differentiableAt

private lemma norm_le_iff_re_im {z : ℂ} {R : ℝ} (hR : 0 ≤ R) :
    ‖z‖ ≤ R ↔ z.re ^ 2 + z.im ^ 2 ≤ R ^ 2 := by
  rw [← sq_le_sq₀ (norm_nonneg z) hR, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring_nf

private lemma norm_gt_iff_re_im {z : ℂ} {R : ℝ} (hR : 0 ≤ R) :
    R < ‖z‖ ↔ R ^ 2 < z.re ^ 2 + z.im ^ 2 := by
  rw [← not_le, norm_le_iff_re_im hR, not_le]

/-- The empty subset of $\mathbb{C}$ is a Carleman set. -/
theorem isCarlemanSet_empty : IsCarlemanSet (∅ : Set ℂ) :=
  ⟨isClosed_empty, fun _ _ _ _ _ _ ↦ ⟨fun _ ↦ 0, differentiable_const 0, fun _ h ↦ h.elim⟩⟩

/-- Every compact subset $K \subseteq \mathbb{C}$ with connected complement $K^c$ is a Carleman
set. -/
theorem isCarlemanSet_of_isCompact_of_isConnected_compl {K : Set ℂ}
    (hK : IsCompact K) (hKc : IsConnected Kᶜ) : IsCarlemanSet K := by
  refine ⟨hK.isClosed, fun g hgc hgd ε hεc hε ↦ ?_⟩
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨fun _ ↦ 0, differentiable_const 0, fun _ h ↦ h.elim⟩
  obtain ⟨z₀, hz₀K, hz₀_min⟩ := hK.exists_isMinOn hKne hεc
  obtain ⟨P, hP⟩ := mergelyan_polynomial_approx_of_isConnected_compl hK hKc hgc hgd (hε z₀ hz₀K)
  exact ⟨fun z ↦ P.eval z, differentiable_polynomial_eval P,
    fun z hz ↦ (hP z hz).trans_le (hz₀_min hz)⟩

/-- The unit circle $\partial B(0, 1) \subseteq \mathbb{C}$ is not a Carleman set:
$z \mapsto z^{-1}$ is continuous on $\partial B(0, 1)$ (whose interior is empty), yet cannot be
uniformly approximated within error $1$ by any entire function. -/
theorem not_isCarlemanSet_sphere : ¬ IsCarlemanSet (Metric.sphere (0 : ℂ) 1) := by
  intro hS
  have hint : interior (Metric.sphere (0 : ℂ) 1) = ∅ := by
    ext z
    simp only [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff, mem_empty_iff_false, iff_false,
      not_exists, not_and]
    intro r hr hsub
    by_cases hz : z ∈ Metric.sphere (0 : ℂ) 1
    · have hz1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz
      let δ : ℝ := min (r / 2) (1 / 2)
      have hδ_pos : 0 < δ := lt_min (half_pos hr) (by norm_num)
      have hδ_lt : δ < r := (min_le_left _ _).trans_lt (half_lt_self hr)
      let w : ℂ := ((1 + δ : ℝ) : ℂ) * z
      have hw_ball : w ∈ ball z r := by
        rw [mem_ball, dist_eq_norm]
        have hsub_eq : w - z = (δ : ℂ) * z := by dsimp [w]; push_cast; ring
        rw [hsub_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ_pos, hz1, mul_one]
        exact hδ_lt
      have hw_sph : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp (hsub hw_ball)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith), hz1, mul_one]
        at hw_sph
      linarith
    · exact hz (hsub (mem_ball_self hr))
  have hgc : ContinuousOn (fun z : ℂ ↦ z⁻¹) (Metric.sphere (0 : ℂ) 1) := by
    intro z hz
    have hzne : z ≠ 0 := by intro h0; simp [h0] at hz
    exact (continuousAt_inv₀ hzne).continuousWithinAt
  have hgd : DifferentiableOn ℂ (fun z : ℂ ↦ z⁻¹) (interior (Metric.sphere (0 : ℂ) 1)) := by
    rw [hint]
    exact differentiableOn_empty (f := fun z : ℂ ↦ z⁻¹)
  obtain ⟨h, hh_diff, hh_approx⟩ := hS.exists_entire_norm_sub_lt hgc hgd zero_lt_one
  let f : ℂ → ℂ := fun z ↦ z * h z - 1
  have hf_diff : Differentiable ℂ f := (differentiable_id.mul hh_diff).sub_const 1
  have hsph : ∀ z ∈ frontier (ball (0 : ℂ) 1), ‖f z‖ < 1 := by
    intro z hz
    rw [frontier_ball (0 : ℂ) one_ne_zero] at hz
    have hz1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz
    have hzne : z ≠ 0 := norm_pos_iff.mp (hz1.symm ▸ one_pos)
    have hfz : f z = -z * (z⁻¹ - h z) := by dsimp [f]; field_simp [hzne]; ring
    rw [hfz, norm_mul, norm_neg, hz1, one_mul]
    exact hh_approx z hz
  obtain ⟨z₀, hz₀_sph, hz₀_max⟩ := (isCompact_sphere (0 : ℂ) 1).exists_isMaxOn
    ⟨1, by simp⟩ hf_diff.continuous.norm.continuousOn
  have h0_le : ‖f 0‖ ≤ ‖f z₀‖ :=
    Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      hf_diff.differentiableOn.diffContOnCl
      (fun z hz ↦ hz₀_max (by rwa [frontier_ball (0 : ℂ) one_ne_zero] at hz))
      (subset_closure (mem_ball_self one_pos))
  have h0_eq : ‖f 0‖ = 1 := by simp [f]
  have hz₀_lt : ‖f z₀‖ < 1 := hsph z₀ (by rwa [frontier_ball (0 : ℂ) one_ne_zero])
  linarith

/-! ### 3. Compact Exhaustion and Radial Gluing -/

/-- **Compact-exhaustion Carleman approximation theorem**: if $F \subseteq \mathbb{C}$ is closed,
$(K_n)_{n \in \mathbb{N}}$ is a sequence of compact sets with connected complements ($K_0 \subseteq
F$), and $(B_n)_{n \in \mathbb{N}}$ is an increasing exhaustion of $\mathbb{C}$ ($B_n \subseteq
K_{n+1}$, $B_n \subseteq B_{n+1}$, $\overline{B}(0, n) \subseteq B_n$) on which single-step
continuous-holomorphic gluing from $B_n$ to $K_{n+1}$ preserves uniform approximation bounds on $F$,
then $F$ is a Carleman set. -/
theorem isCarlemanSet_of_compact_exhaustion {F : Set ℂ} (hF : IsClosed F)
    (K B : ℕ → Set ℂ) (hK_compact : ∀ n : ℕ, IsCompact (K n))
    (hK_conn : ∀ n : ℕ, IsConnected (K n)ᶜ)
    (hK_zero : K 0 ⊆ F)
    (hB_sub : ∀ n : ℕ, B n ⊆ K (n + 1))
    (hB_mono : ∀ n : ℕ, B n ⊆ B (n + 1))
    (hB_ball : ∀ n : ℕ, closedBall (0 : ℂ) (n : ℝ) ⊆ B n)
    (hK_ext : ∀ (g : ℂ → ℂ), ContinuousOn g F → DifferentiableOn ℂ g (interior F) →
      ∀ (ε : ℂ → ℝ), ContinuousOn ε F → (∀ z ∈ F, 0 < ε z) →
        ∀ (n : ℕ) (P : ℂ[X]), (∀ z ∈ F ∩ K n, ‖g z - P.eval z‖ < ε z) →
          ∃ f : ℂ → ℂ, ContinuousOn f (K (n + 1)) ∧
            DifferentiableOn ℂ f (interior (K (n + 1))) ∧
            EqOn f (fun z ↦ P.eval z) (B n) ∧
            ∀ z ∈ F ∩ K (n + 1), ‖g z - f z‖ < ε z) :
    IsCarlemanSet F := by
  refine ⟨hF, fun g hgc hgd ε hεc hε ↦ ?_⟩
  have hε_half_c : ContinuousOn (fun z ↦ ε z / 2) F := hεc.div_const 2
  have hε_half_pos : ∀ z ∈ F, 0 < ε z / 2 := fun z hz ↦ half_pos (hε z hz)
  have hP0_ex : ∃ P₀ : ℂ[X], ∀ z ∈ F ∩ K 0, ‖g z - P₀.eval z‖ < ε z / 2 := by
    rcases (K 0).eq_empty_or_nonempty with hemp | hne
    · exact ⟨0, fun z hz ↦ by simp [hemp] at hz⟩
    obtain ⟨z₀, hz₀, hz₀_min⟩ := (hK_compact 0).exists_isMinOn hne (hε_half_c.mono hK_zero)
    obtain ⟨P₀, hP₀⟩ := mergelyan_polynomial_approx_of_isConnected_compl (hK_compact 0) (hK_conn 0)
      (hgc.mono hK_zero) (hgd.mono (interior_mono hK_zero)) (hε_half_pos z₀ (hK_zero hz₀))
    exact ⟨P₀, fun z hz ↦ (hP₀ z hz.2).trans_le (hz₀_min hz.2)⟩
  have hstep : ∀ (n : ℕ) (P : ℂ[X]), (∀ z ∈ F ∩ K n, ‖g z - P.eval z‖ < ε z / 2) →
      ∃ P' : ℂ[X], (∀ z ∈ F ∩ K (n + 1), ‖g z - P'.eval z‖ < ε z / 2) ∧
        ∀ z ∈ B n, ‖P'.eval z - P.eval z‖ < (1 / 2 : ℝ) ^ (n + 3) := by
    intro n P hP
    obtain ⟨f, hfc, hfd, hfeq, hfapprox⟩ :=
      hK_ext g hgc hgd (fun z ↦ ε z / 2) hε_half_c hε_half_pos n P hP
    have hη_ex : ∃ η > 0, (∀ z ∈ F ∩ K (n + 1), ‖g z - f z‖ + η ≤ ε z / 2) ∧
        η ≤ (1 / 2 : ℝ) ^ (n + 3) := by
      rcases (F ∩ K (n + 1)).eq_empty_or_nonempty with hemp | hne
      · exact ⟨(1 / 2 : ℝ) ^ (n + 3), by positivity, fun z hz ↦ by simp [hemp] at hz, le_rfl⟩
      have hgap_c : ContinuousOn (fun z ↦ ε z / 2 - ‖g z - f z‖) (F ∩ K (n + 1)) :=
        (hε_half_c.mono inter_subset_left).sub
          ((hgc.mono inter_subset_left).sub (hfc.mono inter_subset_right)).norm
      obtain ⟨z₀, hz₀, hz₀_min⟩ :=
        ((hK_compact (n + 1)).inter_left hF).exists_isMinOn hne hgap_c
      have hgap_pos : 0 < ε z₀ / 2 - ‖g z₀ - f z₀‖ := sub_pos.mpr (hfapprox z₀ hz₀)
      refine ⟨min ((ε z₀ / 2 - ‖g z₀ - f z₀‖) / 2) ((1 / 2 : ℝ) ^ (n + 3)),
        lt_min (half_pos hgap_pos) (by positivity), fun z hz ↦ ?_, min_le_right _ _⟩
      have hle : ε z₀ / 2 - ‖g z₀ - f z₀‖ ≤ ε z / 2 - ‖g z - f z‖ := hz₀_min hz
      have hmin : min ((ε z₀ / 2 - ‖g z₀ - f z₀‖) / 2) ((1 / 2 : ℝ) ^ (n + 3)) ≤
          ε z₀ / 2 - ‖g z₀ - f z₀‖ :=
        (min_le_left _ _).trans (half_le_self hgap_pos.le)
      linarith
    obtain ⟨η, hη_pos, hη_gap, hη_pow⟩ := hη_ex
    obtain ⟨P', hP'⟩ :=
      mergelyan_polynomial_approx_of_isConnected_compl (hK_compact (n + 1)) (hK_conn (n + 1))
        hfc hfd hη_pos
    refine ⟨P', fun z hz ↦ ?_, fun z hz ↦ ?_⟩
    · calc ‖g z - P'.eval z‖
          = ‖(g z - f z) + (f z - P'.eval z)‖ := by ring_nf
        _ ≤ ‖g z - f z‖ + ‖f z - P'.eval z‖ := norm_add_le _ _
        _ < ‖g z - f z‖ + η := add_lt_add_right (hP' z hz.2) _
        _ ≤ ε z / 2 := hη_gap z hz
    · have hfz : f z = P.eval z := hfeq hz
      rw [← hfz, norm_sub_rev]
      exact (hP' z (hB_sub n hz)).trans_le hη_pow
  choose P0 hP0 using hP0_ex
  let ApproxPoly : ℕ → Type := fun n ↦
    {Q : ℂ[X] // ∀ z ∈ F ∩ K n, ‖g z - Q.eval z‖ < ε z / 2}
  have hnext : ∀ (n : ℕ) (q : ApproxPoly n),
      {q' : ApproxPoly (n + 1) //
        ∀ z ∈ B n, ‖q'.1.eval z - q.1.eval z‖ < (1 / 2 : ℝ) ^ (n + 3)} := by
    intro n q
    have hex := hstep n q.1 q.2
    exact ⟨⟨Classical.choose hex, (Classical.choose_spec hex).1⟩, (Classical.choose_spec hex).2⟩
  let seq : ∀ n : ℕ, ApproxPoly n := Nat.rec ⟨P0, hP0⟩ fun n q ↦ (hnext n q).1
  let P : ℕ → ℂ[X] := fun n ↦ (seq n).1
  have hP_approx : ∀ n, ∀ z ∈ F ∩ K n, ‖g z - (P n).eval z‖ < ε z / 2 := fun n ↦ (seq n).2
  have hP_step : ∀ n, ∀ z ∈ B n, ‖(P (n + 1)).eval z - (P n).eval z‖ < (1 / 2 : ℝ) ^ (n + 3) :=
    fun n ↦ (hnext n (seq n)).2
  have hB_mono_le : ∀ {m n : ℕ}, m ≤ n → B m ⊆ B n := by
    intro m n hmn
    induction hmn with
    | refl => exact Subset.rfl
    | @step k _ ih => exact ih.trans (hB_mono k)
  have hP_cauchy_bound : ∀ {N m k : ℕ}, N ≤ m → m ≤ k → ∀ z ∈ closedBall (0 : ℂ) (N : ℝ),
      ‖(P k).eval z - (P m).eval z‖ ≤ (1 / 2 : ℝ) ^ (m + 2) - (1 / 2 : ℝ) ^ (k + 2) := by
    intro N m k hNm hmk z hz
    induction hmk with
    | refl => simp
    | @step j hmj ih =>
      have hzBj : z ∈ B j := hB_mono_le (hNm.trans hmj) (hB_ball N hz)
      have hstep_j : ‖(P (j + 1)).eval z - (P j).eval z‖ ≤ (1 / 2 : ℝ) ^ (j + 3) :=
        (hP_step j z hzBj).le
      have hpow : (1 / 2 : ℝ) ^ (j + 2) = 2 * ((1 / 2 : ℝ) ^ (j + 3)) := by
        rw [show j + 3 = (j + 2) + 1 by omega, pow_succ]; ring
      calc ‖(P (j + 1)).eval z - (P m).eval z‖
          = ‖((P (j + 1)).eval z - (P j).eval z) + ((P j).eval z - (P m).eval z)‖ := by ring_nf
        _ ≤ ‖(P (j + 1)).eval z - (P j).eval z‖ + ‖(P j).eval z - (P m).eval z‖ := norm_add_le _ _
        _ ≤ (1 / 2 : ℝ) ^ (j + 3) + ((1 / 2 : ℝ) ^ (m + 2) - (1 / 2 : ℝ) ^ (j + 2)) :=
            add_le_add hstep_j ih
        _ = (1 / 2 : ℝ) ^ (m + 2) - (1 / 2 : ℝ) ^ (j + 3) := by linarith
  have hP_cauchy_tail : ∀ {N m k : ℕ}, N ≤ m → m ≤ k → ∀ z ∈ closedBall (0 : ℂ) (N : ℝ),
      ‖(P k).eval z - (P m).eval z‖ ≤ (1 / 2 : ℝ) ^ (m + 2) := fun hNm hmk z hz ↦
    (hP_cauchy_bound hNm hmk z hz).trans (sub_le_self _ (by positivity))
  have hP_cauchy_pt : ∀ z : ℂ, CauchySeq (fun n ↦ (P n).eval z) := by
    intro z
    rw [Metric.cauchySeq_iff]
    intro δ hδ
    let N : ℕ := ⌈‖z‖⌉₊
    have hzN : z ∈ closedBall (0 : ℂ) (N : ℝ) := mem_closedBall_zero_iff.mpr (Nat.le_ceil _)
    obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨max N M, fun k hk m hm ↦ ?_⟩
    wlog hmk : m ≤ k generalizing m k
    · rw [dist_comm]; exact this m hm k hk (le_of_not_ge hmk)
    rw [dist_eq_norm]
    refine (hP_cauchy_tail (le_trans (le_max_left N M) hm) hmk z hzN).trans_lt ?_
    exact (pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)).trans_lt hM
  let h : ℂ → ℂ := fun z ↦ limUnder atTop (fun n ↦ (P n).eval z)
  have hh_tendsto : ∀ z : ℂ, Tendsto (fun n ↦ (P n).eval z) atTop (𝓝 (h z)) :=
    fun z ↦ (hP_cauchy_pt z).tendsto_limUnder
  have hh_tail : ∀ {N m : ℕ}, N ≤ m → ∀ z ∈ closedBall (0 : ℂ) (N : ℝ),
      ‖h z - (P m).eval z‖ ≤ (1 / 2 : ℝ) ^ (m + 2) := by
    intro N m hNm z hz
    have hlim : Tendsto (fun k ↦ ‖(P k).eval z - (P m).eval z‖) atTop
        (𝓝 ‖h z - (P m).eval z‖) :=
      ((hh_tendsto z).sub tendsto_const_nhds).norm
    exact le_of_tendsto hlim (eventually_atTop.mpr ⟨m, fun k hk ↦ hP_cauchy_tail hNm hk z hz⟩)
  have hh_unif : TendstoLocallyUniformlyOn (fun n z ↦ (P n).eval z) h atTop univ := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ]
    intro K _ hK
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
    let N : ℕ := ⌈max R 0⌉₊
    have hKN : K ⊆ closedBall (0 : ℂ) (N : ℝ) := fun z hz ↦
      mem_closedBall_zero_iff.mpr ((mem_closedBall_zero_iff.mp (hR hz)).trans
        ((le_max_left R 0).trans (Nat.le_ceil _)))
    rw [Metric.tendstoUniformlyOn_iff]
    intro δ hδ
    obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 / 2 : ℝ) < 1)
    refine eventually_atTop.mpr ⟨max N M, fun n hn z hz ↦ ?_⟩
    rw [dist_eq_norm]
    refine (hh_tail (le_trans (le_max_left N M) hn) z (hKN hz)).trans_lt ?_
    exact (pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)).trans_lt hM
  have hh_diff : Differentiable ℂ h := by
    rw [← differentiableOn_univ]
    exact hh_unif.differentiableOn
      (Eventually.of_forall fun n ↦ (differentiable_polynomial_eval (P n)).differentiableOn)
      isOpen_univ
  refine ⟨h, hh_diff, fun z hzF ↦ ?_⟩
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (hε_half_pos z hzF) (by norm_num : (1 / 2 : ℝ) < 1)
  let N : ℕ := max ⌈‖z‖⌉₊ M
  have hzN : z ∈ closedBall (0 : ℂ) (N : ℝ) :=
    mem_closedBall_zero_iff.mpr ((Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_left _ _)))
  have hzKN1 : z ∈ F ∩ K (N + 1) := ⟨hzF, hB_sub N (hB_ball N hzN)⟩
  calc ‖g z - h z‖
      = ‖(g z - (P (N + 1)).eval z) + ((P (N + 1)).eval z - h z)‖ := by ring_nf
    _ ≤ ‖g z - (P (N + 1)).eval z‖ + ‖(P (N + 1)).eval z - h z‖ := norm_add_le _ _
    _ = ‖g z - (P (N + 1)).eval z‖ + ‖h z - (P (N + 1)).eval z‖ := by rw [norm_sub_rev (h z)]
    _ < ε z / 2 + (1 / 2 : ℝ) ^ (N + 1 + 2) :=
        add_lt_add_of_lt_of_le (hP_approx (N + 1) z hzKN1) (hh_tail (Nat.le_succ N) z hzN)
    _ < ε z / 2 + ε z / 2 := by
        gcongr
        exact (pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)).trans_lt hM
    _ = ε z := add_halves _

private noncomputable def radialCutoff (R r : ℝ) (z : ℂ) : ℝ :=
  max 0 (min 1 ((‖z‖ - R) / r))

private lemma continuous_radialCutoff (R r : ℝ) : Continuous (radialCutoff R r) :=
  continuous_const.max (continuous_const.min ((continuous_norm.sub continuous_const).div_const r))

private lemma radialCutoff_nonneg (R r : ℝ) (z : ℂ) : 0 ≤ radialCutoff R r z :=
  le_max_left _ _

private lemma radialCutoff_le_one (R r : ℝ) (z : ℂ) : radialCutoff R r z ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

private lemma radialCutoff_eq_zero {R r : ℝ} (hr : 0 < r) {z : ℂ} (hz : ‖z‖ ≤ R) :
    radialCutoff R r z = 0 := by
  dsimp [radialCutoff]
  rw [max_eq_left_iff]
  exact (min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hz) hr.le)

private lemma radialCutoff_eq_one {R r : ℝ} (hr : 0 < r) {z : ℂ} (hz : R + r ≤ ‖z‖) :
    radialCutoff R r z = 1 := by
  dsimp [radialCutoff]
  have h1 : 1 ≤ (‖z‖ - R) / r := by rw [le_div_iff₀ hr]; linarith
  rw [min_eq_left h1, max_eq_right zero_le_one]

private lemma exists_radius_norm_sub_lt {F : Set ℂ} (hF : IsClosed F)
    {R R₁ : ℝ} (hRR₁ : R < R₁)
    {g : ℂ → ℂ} (hgc : ContinuousOn g F)
    {ε : ℂ → ℝ} (hεc : ContinuousOn ε F)
    (P : ℂ[X]) (hP : ∀ z ∈ F ∩ closedBall (0 : ℂ) R, ‖g z - P.eval z‖ < ε z) :
    ∃ r > 0, R + r ≤ R₁ ∧ ∀ z ∈ F ∩ closedBall (0 : ℂ) (R + r), ‖g z - P.eval z‖ < ε z := by
  let S : Set ℂ := F ∩ closedBall (0 : ℂ) R₁
  have hS_compact : IsCompact S := (isCompact_closedBall 0 R₁).inter_left hF
  let ψ : ℂ → ℝ := fun z ↦ ε z - ‖g z - P.eval z‖
  have hψc : ContinuousOn ψ S :=
    (hεc.mono inter_subset_left).sub
      ((hgc.mono inter_subset_left).sub
        (differentiable_polynomial_eval P).continuous.continuousOn).norm
  let B : Set ℂ := {z ∈ S | ψ z ≤ 0}
  have hB_closed : IsClosed B := by
    have hcont : Continuous (S.domRestrict ψ) := continuousOn_iff_continuous_domRestrict.mp hψc
    have h1 : IsClosed (S.domRestrict ψ ⁻¹' Iic 0) := isClosed_Iic.preimage hcont
    rw [isClosed_induced_iff] at h1
    rcases h1 with ⟨U, hU, hUeq⟩
    convert hS_compact.isClosed.inter hU using 1
    ext z
    simp only [B, mem_inter_iff, mem_ofPred_eq]
    refine ⟨fun ⟨hzS, hzψ⟩ ↦ ⟨hzS, ?_⟩, fun ⟨hzS, hzU⟩ ↦ ⟨hzS, ?_⟩⟩
    · have hmem : (⟨z, hzS⟩ : S) ∈ S.domRestrict ψ ⁻¹' Iic 0 := hzψ
      rwa [← hUeq] at hmem
    · have hmem : (⟨z, hzS⟩ : S) ∈ S.domRestrict ψ ⁻¹' Iic 0 := by rw [← hUeq]; exact hzU
      exact hmem
  have hB_compact : IsCompact B := hS_compact.of_isClosed_subset hB_closed (fun _ hz ↦ hz.1)
  rcases B.eq_empty_or_nonempty with hemp | hne
  · refine ⟨(R₁ - R) / 2, half_pos (sub_pos.mpr hRR₁), by linarith, fun z ⟨hzF, hzBall⟩ ↦ ?_⟩
    have hzR₁ : z ∈ closedBall (0 : ℂ) R₁ := closedBall_subset_closedBall (by linarith) hzBall
    have hgt : 0 < ψ z := by
      by_contra hle; push Not at hle
      have : z ∈ B := ⟨⟨hzF, hzR₁⟩, hle⟩; simp [hemp] at this
    exact sub_pos.mp hgt
  · obtain ⟨z₀, hz₀B, hz₀_min⟩ := hB_compact.exists_isMinOn hne continuous_norm.continuousOn
    have hz₀_gt_R : R < ‖z₀‖ := by
      by_contra hle; push Not at hle
      have hlt := hP z₀ ⟨hz₀B.1.1, mem_closedBall_zero_iff.mpr hle⟩
      have hψ_le : ψ z₀ ≤ 0 := hz₀B.2
      dsimp [ψ] at hψ_le; linarith
    let r : ℝ := min ((R₁ - R) / 2) ((‖z₀‖ - R) / 2)
    have hr_pos : 0 < r := lt_min (half_pos (sub_pos.mpr hRR₁)) (half_pos (sub_pos.mpr hz₀_gt_R))
    have hRr_le : R + r ≤ R₁ := by have : r ≤ (R₁ - R) / 2 := min_le_left _ _; linarith
    refine ⟨r, hr_pos, hRr_le, fun z ⟨hzF, hzBall⟩ ↦ ?_⟩
    have hz_lt_z₀ : ‖z‖ < ‖z₀‖ := by
      have h1 : ‖z‖ ≤ R + r := mem_closedBall_zero_iff.mp hzBall
      have h2 : r ≤ (‖z₀‖ - R) / 2 := min_le_right _ _
      linarith
    have hz_notB : z ∉ B := fun hzB ↦ not_lt.mpr (hz₀_min hzB) hz_lt_z₀
    have hgt : 0 < ψ z := by
      by_contra hle; push Not at hle
      exact hz_notB ⟨⟨hzF, closedBall_subset_closedBall hRr_le hzBall⟩, hle⟩
    exact sub_pos.mp hgt

/-- **Radial-collar continuous-holomorphic cutoff gluing**: if $F \subseteq \mathbb{C}$ is
closed, $0 < R < R_1$, $0 \le R'$, $\mathrm{int}(F)$ is disjoint from the annulus
$\{z : R \le \lVert z \rVert \le R_1\}$, $g$ is continuous on $F$ and holomorphic on
$\mathrm{int}(F)$, and $P \in \mathbb{C}[X]$ satisfies $\lVert g(z) - P(z) \rVert < \varepsilon(z)$
on
$F \cap \overline{B}(0, R)$, then $P$ extends across $K = \overline{B}(0, R) \cup
(F \cap \overline{B}(0, R'))$ to a function $f$ continuous on $K$, holomorphic on
$\mathrm{int}(K)$, equal to $P$ on $\overline{B}(0, R)$, and satisfying
$\lVert g(z) - f(z) \rVert < \varepsilon(z)$ on $F \cap K$. -/
theorem exists_continuousOn_differentiableOn_radialGlue {F : Set ℂ} (hF : IsClosed F)
    {R R₁ R' : ℝ} (hR : 0 < R) (hRR₁ : R < R₁)
    (hcollar : Disjoint (interior F) {z : ℂ | R ≤ ‖z‖ ∧ ‖z‖ ≤ R₁})
    {g : ℂ → ℂ} (hgc : ContinuousOn g F) (hgd : DifferentiableOn ℂ g (interior F))
    {ε : ℂ → ℝ} (hεc : ContinuousOn ε F) (hε : ∀ z ∈ F, 0 < ε z)
    (P : ℂ[X]) (hP : ∀ z ∈ F ∩ closedBall (0 : ℂ) R, ‖g z - P.eval z‖ < ε z) :
    ∃ f : ℂ → ℂ, ContinuousOn f (closedBall (0 : ℂ) R ∪ (F ∩ closedBall (0 : ℂ) R')) ∧
      DifferentiableOn ℂ f (interior (closedBall (0 : ℂ) R ∪ (F ∩ closedBall (0 : ℂ) R'))) ∧
      EqOn f (fun z ↦ P.eval z) (closedBall (0 : ℂ) R) ∧
      ∀ z ∈ F ∩ (closedBall (0 : ℂ) R ∪ (F ∩ closedBall (0 : ℂ) R')), ‖g z - f z‖ < ε z := by
  set K := closedBall (0 : ℂ) R ∪ (F ∩ closedBall (0 : ℂ) R')
  obtain ⟨r, hr, hRr_R₁, hP_ext⟩ := exists_radius_norm_sub_lt hF hRR₁ hgc hεc P hP
  have hcollar_r : Disjoint (interior F) {z : ℂ | R ≤ ‖z‖ ∧ ‖z‖ ≤ R + r} :=
    hcollar.mono_right fun z hz ↦ And.intro hz.1 (hz.2.trans hRr_R₁)
  let χ : ℂ → ℝ := radialCutoff R r
  let f : ℂ → ℂ := fun z ↦ ((1 - χ z : ℝ) : ℂ) * P.eval z + (χ z : ℂ) * g z
  have hfc1 : ContinuousOn f (closedBall (0 : ℂ) R) := by
    have heq : EqOn f (fun z ↦ P.eval z) (closedBall (0 : ℂ) R) := by
      intro z hz
      simp [f, χ, radialCutoff_eq_zero hr (mem_closedBall_zero_iff.mp hz)]
    exact (differentiable_polynomial_eval P).continuous.continuousOn.congr heq
  have hfc2 : ContinuousOn f (F ∩ closedBall (0 : ℂ) R') := by
    have hχc : ContinuousOn (fun z ↦ (χ z : ℂ)) (F ∩ closedBall (0 : ℂ) R') :=
      (Complex.continuous_ofReal.comp (continuous_radialCutoff R r)).continuousOn
    have h1χc : ContinuousOn (fun z ↦ ((1 - χ z : ℝ) : ℂ)) (F ∩ closedBall (0 : ℂ) R') :=
      (Complex.continuous_ofReal.comp
        (continuous_const.sub (continuous_radialCutoff R r))).continuousOn
    exact (h1χc.mul (differentiable_polynomial_eval P).continuous.continuousOn).add
      (hχc.mul (hgc.mono inter_subset_left))
  have hfc : ContinuousOn f K :=
    hfc1.union_of_isClosed hfc2 isClosed_closedBall (hF.inter isClosed_closedBall)
  have hfd : DifferentiableOn ℂ f (interior K) := by
    intro z hz
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hz
    obtain ⟨ρ, hρ_pos, hρ_ball⟩ := hz
    by_cases hltR : ‖z‖ < R
    · let δ : ℝ := min ρ (R - ‖z‖)
      have hδ_pos : 0 < δ := lt_min hρ_pos (sub_pos.mpr hltR)
      have heq_nhds : f =ᶠ[𝓝 z] fun w ↦ P.eval w := by
        rw [Filter.eventuallyEq_iff_exists_mem]
        refine ⟨ball z δ, ball_mem_nhds z hδ_pos, fun w hw ↦ ?_⟩
        have hw_dist : ‖w - z‖ < R - ‖z‖ := (mem_ball_iff_norm.mp hw).trans_le (min_le_right _ _)
        have hwR : ‖w‖ ≤ R := by have := norm_sub_norm_le w z; linarith
        simp [f, χ, radialCutoff_eq_zero hr hwR]
      exact ((differentiable_polynomial_eval P z).congr_of_eventuallyEq
        heq_nhds).differentiableWithinAt
    · push Not at hltR
      by_cases hgtRr : R + r < ‖z‖
      · let δ : ℝ := min ρ (‖z‖ - (R + r))
        have hδ_pos : 0 < δ := lt_min hρ_pos (sub_pos.mpr hgtRr)
        have hball_F : ball z δ ⊆ F := by
          intro w hw
          have hwK : w ∈ K := hρ_ball (ball_subset_ball (min_le_left _ _) hw)
          have hw_dist : ‖w - z‖ < ‖z‖ - (R + r) :=
            (mem_ball_iff_norm.mp hw).trans_le (min_le_right _ _)
          have hwR : R < ‖w‖ := by
            have : ‖z‖ - ‖w‖ ≤ ‖w - z‖ := by rw [norm_sub_rev]; exact norm_sub_norm_le z w
            linarith
          rcases hwK with hwB | hwF
          · exact False.elim (not_lt.mpr (mem_closedBall_zero_iff.mp hwB) hwR)
          · exact hwF.1
        have hz_intF : z ∈ interior F := mem_interior_iff_mem_nhds.mpr
          (Filter.mem_of_superset (ball_mem_nhds z hδ_pos) hball_F)
        have heq_nhds : f =ᶠ[𝓝 z] g := by
          rw [Filter.eventuallyEq_iff_exists_mem]
          refine ⟨ball z δ, ball_mem_nhds z hδ_pos, fun w hw ↦ ?_⟩
          have hw_dist : ‖w - z‖ < ‖z‖ - (R + r) :=
            (mem_ball_iff_norm.mp hw).trans_le (min_le_right _ _)
          have hwRr : R + r ≤ ‖w‖ := by
            have : ‖z‖ - ‖w‖ ≤ ‖w - z‖ := by rw [norm_sub_rev]; exact norm_sub_norm_le z w
            linarith
          simp [f, χ, radialCutoff_eq_one hr hwRr]
        exact ((hgd.differentiableAt (isOpen_interior.mem_nhds hz_intF)).congr_of_eventuallyEq
          heq_nhds).differentiableWithinAt
      · push Not at hgtRr
        exfalso
        let δ : ℝ := min (ρ / 2) (min (r / 2) (R / 2))
        have hδ_pos : 0 < δ := lt_min (half_pos hρ_pos) (lt_min (half_pos hr) (half_pos hR))
        have hδ_lt_ρ : δ < ρ := (min_le_left _ _).trans_lt (half_lt_self hρ_pos)
        have hδ_lt_r : δ < r :=
          ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hr)
        have hδ_lt_R : δ < R :=
          ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hR)
        have hz_pos : 0 < ‖z‖ := hR.trans_le hltR
        let u : ℂ := (‖z‖⁻¹ : ℝ) * z
        have hu1 : ‖u‖ = 1 := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hz_pos),
            inv_mul_cancel₀ hz_pos.ne']
        let w₀ : ℂ := if ‖z‖ < R + r / 2 then z + (δ / 2 : ℝ) * u else z - (δ / 2 : ℝ) * u
        have hw₀_dist : ‖w₀ - z‖ = δ / 2 := by
          dsimp [w₀]
          split_ifs
          · rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_pos (half_pos hδ_pos), hu1, mul_one]
          · rw [sub_sub_cancel_left, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_pos (half_pos hδ_pos), hu1, mul_one]
        have hw₀_norm : ‖w₀‖ = if ‖z‖ < R + r / 2 then ‖z‖ + δ / 2 else ‖z‖ - δ / 2 := by
          dsimp [w₀, u]
          split_ifs
          · have hrew : z + (δ / 2 : ℝ) * ((‖z‖⁻¹ : ℝ) * z) =
                ((1 + (δ / 2) * ‖z‖⁻¹ : ℝ) : ℂ) * z := by push_cast; ring
            rw [hrew, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
            field_simp [hz_pos.ne']
          · have hrew : z - (δ / 2 : ℝ) * ((‖z‖⁻¹ : ℝ) * z) =
                ((1 - (δ / 2) * ‖z‖⁻¹ : ℝ) : ℂ) * z := by push_cast; ring
            rw [hrew, norm_mul, Complex.norm_real]
            have hpos : 0 < 1 - (δ / 2) * ‖z‖⁻¹ := by
              rw [sub_pos, mul_inv_lt_iff₀ hz_pos, one_mul]; linarith
            rw [Real.norm_eq_abs, abs_of_pos hpos]
            field_simp [hz_pos.ne']
        have hw₀_gt_R : R < ‖w₀‖ := by
          rw [hw₀_norm]; split_ifs with hlt <;> linarith
        have hw₀_lt_Rr : ‖w₀‖ < R + r := by
          rw [hw₀_norm]; split_ifs with hlt <;> linarith
        let η : ℝ := min (ρ - ‖w₀ - z‖) (min (‖w₀‖ - R) ((R + r) - ‖w₀‖))
        have hη_pos : 0 < η := lt_min (by linarith) (lt_min (sub_pos.mpr hw₀_gt_R)
          (sub_pos.mpr hw₀_lt_Rr))
        have hball_w₀ : ball w₀ η ⊆ F := by
          intro y hy
          have hy_dist : ‖y - w₀‖ < η := mem_ball_iff_norm.mp hy
          have hy_z : ‖y - z‖ < ρ := by
            have hη_le : η ≤ ρ - ‖w₀ - z‖ := min_le_left _ _
            have htri : ‖y - z‖ ≤ ‖y - w₀‖ + ‖w₀ - z‖ := by
              calc ‖y - z‖ = ‖(y - w₀) + (w₀ - z)‖ := by ring_nf
                _ ≤ _ := norm_add_le _ _
            linarith
          have hyK : y ∈ K := hρ_ball (mem_ball_iff_norm.mpr hy_z)
          have hy_gt_R : R < ‖y‖ := by
            have h1 := norm_sub_norm_le w₀ y
            rw [norm_sub_rev w₀ y] at h1
            have hη_le : η ≤ ‖w₀‖ - R := (min_le_right _ _).trans (min_le_left _ _)
            linarith
          rcases hyK with hyB | hyF
          · exact False.elim (not_lt.mpr (mem_closedBall_zero_iff.mp hyB) hy_gt_R)
          · exact hyF.1
        have hw₀_int : w₀ ∈ interior F := mem_interior_iff_mem_nhds.mpr
          (Filter.mem_of_superset (ball_mem_nhds w₀ hη_pos) hball_w₀)
        exact Set.disjoint_left.mp hcollar_r hw₀_int ⟨hw₀_gt_R.le, hw₀_lt_Rr.le⟩
  refine ⟨f, hfc, hfd, ?_, ?_⟩
  · intro z hz
    simp [f, χ, radialCutoff_eq_zero hr (mem_closedBall_zero_iff.mp hz)]
  · rintro z ⟨hzF, _⟩
    have hsub_eq : g z - f z = ((1 - χ z : ℝ) : ℂ) * (g z - P.eval z) := by
      dsimp [f]; push_cast; ring
    have h1χ_nonneg : 0 ≤ 1 - χ z := sub_nonneg.mpr (radialCutoff_le_one R r z)
    have h1χ_le_one : 1 - χ z ≤ 1 := sub_le_self 1 (radialCutoff_nonneg R r z)
    rw [hsub_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h1χ_nonneg]
    by_cases hzRr : ‖z‖ ≤ R + r
    · calc (1 - χ z) * ‖g z - P.eval z‖
          ≤ 1 * ‖g z - P.eval z‖ := mul_le_mul_of_nonneg_right h1χ_le_one (norm_nonneg _)
        _ = ‖g z - P.eval z‖ := one_mul _
        _ < ε z := hP_ext z ⟨hzF, mem_closedBall_zero_iff.mpr hzRr⟩
    · push Not at hzRr
      have h1 : χ z = 1 := radialCutoff_eq_one hr hzRr.le
      rw [h1, sub_self, zero_mul]
      exact hε z hzF

private lemma joinedIn_of_segment_subset {S : Set ℂ} {a b : ℂ} (h : segment ℝ a b ⊆ S) :
    JoinedIn S a b :=
  ((convex_segment a b).isPathConnected ⟨a, left_mem_segment ℝ a b⟩).joinedIn
    a (left_mem_segment ℝ a b) b (right_mem_segment ℝ a b) |>.mono h

private lemma mem_segment_complex_iff {a b z : ℂ} :
    z ∈ segment ℝ a b ↔ ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
      z.re = (1 - t) * a.re + t * b.re ∧ z.im = (1 - t) * a.im + t * b.im := by
  rw [segment_eq_image]
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    refine ⟨t, ht0, ht1, ?_, ?_⟩ <;> simp [Complex.real_smul]
  · rintro ⟨t, ht0, ht1, hre, him⟩
    refine ⟨t, ⟨ht0, ht1⟩, Complex.ext ?_ ?_⟩ <;> simp [Complex.real_smul, hre, him]

/-- **Outer-shell path-connectivity criterion**: if $K \subseteq \overline{B}(0, R')$ ($R' \ge 0$)
and every point $z \in K^c \cap \overline{B}(0, R')$ can be joined in $K^c$ to some point $w$ with
$R' < \lVert w \rVert$, then $K^c$ is connected. -/
theorem isConnected_compl_of_joinedIn_outer {K : Set ℂ} {R' : ℝ} (hR' : 0 ≤ R')
    (hK_sub : K ⊆ closedBall (0 : ℂ) R')
    (hjoin : ∀ z ∈ Kᶜ ∩ closedBall (0 : ℂ) R', ∃ w : ℂ, R' < ‖w‖ ∧ JoinedIn Kᶜ z w) :
    IsConnected Kᶜ := by
  let B : ℝ := R' + 1
  have hB_pos : 0 < B := by dsimp [B]; linarith
  have hBox_compl : ∀ {a b : ℂ}, segment ℝ a b ⊆ {w : ℂ | R' < ‖w‖} →
      segment ℝ a b ⊆ Kᶜ := fun hseg w hw hK ↦
    not_lt.mpr (mem_closedBall_zero_iff.mp (hK_sub hK)) (hseg hw)
  let p_tr : ℂ := ⟨B, B⟩
  let p_tl : ℂ := ⟨-B, B⟩
  have h_tr_tl : JoinedIn Kᶜ p_tr p_tl := by
    refine joinedIn_of_segment_subset (hBox_compl fun w hw ↦ ?_)
    rw [mem_segment_complex_iff] at hw
    rcases hw with ⟨t, _, _, _, him⟩
    dsimp [p_tr, p_tl, B] at him
    have hwim : w.im = R' + 1 := by linarith
    have habs : |w.im| ≤ ‖w‖ := Complex.abs_im_le_norm w
    rw [hwim, abs_of_pos (by linarith)] at habs
    exact lt_of_lt_of_le (by linarith) habs
  have houter : ∀ w : ℂ, R' < ‖w‖ → JoinedIn Kᶜ w p_tl := by
    intro w hwR'
    by_cases hre0 : 0 ≤ w.re
    · have h1 : JoinedIn Kᶜ w ⟨B, w.im⟩ := by
        refine joinedIn_of_segment_subset (hBox_compl fun u hu ↦ ?_)
        rw [mem_segment_complex_iff] at hu
        rcases hu with ⟨t, ht0, ht1, hre, him⟩
        dsimp [B] at hre him
        by_cases hwB : w.re ≤ R' + 1
        · have hure : w.re ≤ u.re := by nlinarith
          change R' < ‖u‖
          rw [norm_gt_iff_re_im hR'] at hwR' ⊢
          have hu_im : u.im = w.im := by linarith
          have hsq : w.re ^ 2 ≤ u.re ^ 2 :=
            sq_le_sq.mpr (by rw [abs_of_nonneg hre0, abs_of_nonneg (by linarith)]; exact hure)
          rw [hu_im]; linarith
        · push Not at hwB
          have hure : R' + 1 ≤ u.re := by nlinarith
          have habs : |u.re| ≤ ‖u‖ := Complex.abs_re_le_norm u
          rw [abs_of_pos (by linarith)] at habs
          exact lt_of_lt_of_le (by linarith) habs
      have h2 : JoinedIn Kᶜ ⟨B, w.im⟩ p_tr := by
        refine joinedIn_of_segment_subset (hBox_compl fun u hu ↦ ?_)
        rw [mem_segment_complex_iff] at hu
        rcases hu with ⟨t, _, _, hre, _⟩
        dsimp [p_tr, B] at hre
        have hure : u.re = R' + 1 := by linarith
        have habs : |u.re| ≤ ‖u‖ := Complex.abs_re_le_norm u
        rw [hure, abs_of_pos (by linarith)] at habs
        exact lt_of_lt_of_le (by linarith) habs
      exact (h1.trans h2).trans h_tr_tl
    · push Not at hre0
      have h1 : JoinedIn Kᶜ w ⟨-B, w.im⟩ := by
        refine joinedIn_of_segment_subset (hBox_compl fun u hu ↦ ?_)
        rw [mem_segment_complex_iff] at hu
        rcases hu with ⟨t, ht0, ht1, hre, him⟩
        dsimp [B] at hre him
        by_cases hwB : -(R' + 1) ≤ w.re
        · have hure : u.re ≤ w.re := by nlinarith
          change R' < ‖u‖
          rw [norm_gt_iff_re_im hR'] at hwR' ⊢
          have hu_im : u.im = w.im := by linarith
          have hsq : w.re ^ 2 ≤ u.re ^ 2 :=
            sq_le_sq.mpr (by rw [abs_of_neg hre0, abs_of_nonpos (by linarith)]; linarith)
          rw [hu_im]; linarith
        · push Not at hwB
          have hure : u.re ≤ -(R' + 1) := by nlinarith
          have habs : |u.re| ≤ ‖u‖ := Complex.abs_re_le_norm u
          rw [abs_of_neg (by linarith)] at habs
          exact lt_of_lt_of_le (by linarith) habs
      have h2 : JoinedIn Kᶜ ⟨-B, w.im⟩ p_tl := by
        refine joinedIn_of_segment_subset (hBox_compl fun u hu ↦ ?_)
        rw [mem_segment_complex_iff] at hu
        rcases hu with ⟨t, _, _, hre, _⟩
        dsimp [p_tl, B] at hre
        have hure : u.re = -(R' + 1) := by linarith
        have habs : |u.re| ≤ ‖u‖ := Complex.abs_re_le_norm u
        rw [hure, abs_neg, abs_of_pos (by linarith)] at habs
        exact lt_of_lt_of_le (by linarith) habs
      exact h1.trans h2
  have hp_tl_mem : p_tl ∈ Kᶜ := fun hmem ↦ by
    have h1 := mem_closedBall_zero_iff.mp (hK_sub hmem)
    have h2 : |p_tl.re| ≤ ‖p_tl‖ := Complex.abs_re_le_norm p_tl
    dsimp [p_tl, B] at h1 h2
    rw [abs_neg, abs_of_pos (by linarith)] at h2
    linarith
  refine IsPathConnected.isConnected ⟨p_tl, hp_tl_mem, fun z hz ↦ ?_⟩
  by_cases hgt : R' < ‖z‖
  · exact (houter z hgt).symm
  · push Not at hgt
    obtain ⟨w, hwR', hzw⟩ := hjoin z ⟨hz, mem_closedBall_zero_iff.mpr hgt⟩
    exact (hzw.trans (houter w hwR')).symm


end Complex
