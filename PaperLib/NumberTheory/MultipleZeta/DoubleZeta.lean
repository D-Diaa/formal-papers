module

public import PaperLib.NumberTheory.MordellTornheim.Continuation
public import PaperLib.NumberTheory.MordellTornheim.BetaSeries
public import PaperLib.NumberTheory.MordellTornheim.KanekoZagier

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.PSeriesComplex
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Euler--Zagier Double Zeta Meromorphic Continuation and Harmonic Stuffle

Establishes the global meromorphic continuation of the Euler--Zagier double zeta function
$\zeta_2(s_1, s_2)$ to $\mathbb{C}^2 \setminus \mathcal{S}_{\mathrm{EZ}}$ via desingularized
Mellin--Barnes integrals, identifies $\zeta_2(s_1, s_2)$ with the specialization
$\zeta_{\mathrm{MT}}(s_1, 0; s_2)$ away from the Mordell--Tornheim singular locus, proves the
Dirichlet series and integer MZV evaluations in the region of absolute convergence, and establishes
the analytic harmonic stuffle identity
$\zeta_2(s_1, s_2) + \zeta_2(s_2, s_1) = \zeta(s_1)\zeta(s_2) - \zeta(s_1 + s_2)$.

## Main declarations

* `MultipleZeta.eulerZagierSingularSet`, `MultipleZeta.eulerZagierSingularSet_def`,
  `MultipleZeta.mem_eulerZagierSingularSet_iff`,
  `MultipleZeta.isOpen_compl_eulerZagierSingularSet`: singular hyperplane locus
  $\mathcal{S}_{\mathrm{EZ}} \subseteq \mathbb{C}^2$ and openness of its complement.
* `MultipleZeta.eulerZagierMBDomain`, `MultipleZeta.eulerZagierMBDomain_def`,
  `MultipleZeta.mem_eulerZagierMBDomain_iff`, `MultipleZeta.isOpen_eulerZagierMBDomain`,
  `MultipleZeta.convex_eulerZagierMBDomain`, `MultipleZeta.eulerZagierMB`,
  `MultipleZeta.eulerZagierMB_def`: Mellin--Barnes continuation piece on vertical strips
  $\mathrm{Re}(s_2) > -M + \eta$, $\mathrm{Re}(s_1 + s_2) > 1 - M + \eta$.
* `MultipleZeta.eulerZagierDoubleZeta`, `MultipleZeta.eulerZagierDoubleZeta_def`,
  `MultipleZeta.eulerZagierDoubleZeta_of_mem_singularSet`,
  `MultipleZeta.eulerZagierDoubleZeta_eq_mb`,
  `MultipleZeta.differentiableOn_eulerZagierDoubleZeta`: global meromorphic continuation
  $\zeta_2 : \mathbb{C}^2 \to \mathbb{C}$ (totalized to $0$ on $\mathcal{S}_{\mathrm{EZ}}$) and
  joint holomorphy on $\mathbb{C}^2 \setminus \mathcal{S}_{\mathrm{EZ}}$.
* `MultipleZeta.eulerZagierDoubleZeta_eq_mordellTornheimZeta`,
  `MultipleZeta.eulerZagierDoubleZeta_eq_tsum`, `MultipleZeta.eulerZagierDoubleZeta_nat`,
  `MultipleZeta.eulerZagierDoubleZeta_stuffle`: specialization to
  $\zeta_{\mathrm{MT}}(s_1, 0; s_2)$, Dirichlet series expansion, integer MZV evaluation, and
  analytic stuffle relation.
-/

public section

open Complex Filter MeasureTheory Metric Set Topology
open scoped Real

namespace MultipleZeta

/-! ### Singular Locus and Topology Helpers -/

section SingularLocus

/-- The singular hyperplane locus $\mathcal{S}_{\mathrm{EZ}} \subseteq \mathbb{C}^2$ of the
Euler--Zagier double zeta function, consisting of $s_2 = 1$ and $s_1 + s_2 = 2 - l$ for
$l \in \mathbb{N}$. -/
@[expose] def eulerZagierSingularSet : Set (ℂ × ℂ) :=
  {s | s.2 = 1 ∨ ∃ l : ℕ, s.1 + s.2 = 2 - (l : ℂ)}

/-- Definitional unfolding of `MultipleZeta.eulerZagierSingularSet`. -/
theorem eulerZagierSingularSet_def :
    eulerZagierSingularSet =
      {s : ℂ × ℂ | s.2 = 1 ∨ ∃ l : ℕ, s.1 + s.2 = 2 - (l : ℂ)} := rfl

/-- Membership characterization for `MultipleZeta.eulerZagierSingularSet`. -/
@[simp]
theorem mem_eulerZagierSingularSet_iff {s : ℂ × ℂ} :
    s ∈ eulerZagierSingularSet ↔ s.2 = 1 ∨ ∃ l : ℕ, s.1 + s.2 = 2 - (l : ℂ) := Iff.rfl

/-- The complement of `MultipleZeta.eulerZagierSingularSet` in $\mathbb{C}^2$ is open. -/
theorem isOpen_compl_eulerZagierSingularSet : IsOpen eulerZagierSingularSetᶜ := by
  rw [Metric.isOpen_iff]
  intro s hs
  let N : ℕ := Nat.ceil ‖s.1 + s.2‖ + 5
  let K : Set (ℂ × ℂ) :=
    {w | w.2 = 1} ∪ ⋃ l ∈ Finset.range N, {w | w.1 + w.2 = 2 - (l : ℂ)}
  have hK_closed : IsClosed K :=
    (isClosed_eq continuous_snd continuous_const).union
      (isClosed_biUnion_finset fun _ _ ↦
        isClosed_eq (continuous_fst.add continuous_snd) continuous_const)
  have hs_notK : s ∉ K := by
    simp only [K, mem_union, mem_iUnion, exists_prop, mem_ofPred_eq]
    simp only [mem_compl_iff, mem_eulerZagierSingularSet_iff] at hs
    push Not at hs ⊢
    exact ⟨hs.1, fun l _ ↦ hs.2 l⟩
  obtain ⟨r, hr0, hrK⟩ := Metric.isOpen_iff.mp hK_closed.isOpen_compl s hs_notK
  refine ⟨min r 1, lt_min hr0 one_pos, fun w hw ↦ ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hw
  have hwK : w ∉ K := hrK (by
    rw [Metric.mem_ball, dist_eq_norm]
    exact lt_of_lt_of_le hw (min_le_left _ _))
  have hw1 : ‖w - s‖ < 1 := lt_of_lt_of_le hw (min_le_right _ _)
  simp only [K, mem_union, mem_iUnion, exists_prop, mem_ofPred_eq] at hwK
  push Not at hwK
  simp only [mem_compl_iff, mem_eulerZagierSingularSet_iff]
  push Not
  refine ⟨hwK.1, fun l hl ↦ ?_⟩
  have h11 : ‖w.1 - s.1‖ < 1 := lt_of_le_of_lt (norm_fst_le (w - s)) hw1
  have h12 : ‖w.2 - s.2‖ < 1 := lt_of_le_of_lt (norm_snd_le (w - s)) hw1
  have hbd : ‖w.1 + w.2‖ ≤ ‖s.1 + s.2‖ + 2 := by
    rw [show w.1 + w.2 = (s.1 + s.2) + ((w.1 - s.1) + (w.2 - s.2)) by ring]
    linarith [norm_add_le (s.1 + s.2) ((w.1 - s.1) + (w.2 - s.2)),
      norm_add_le (w.1 - s.1) (w.2 - s.2)]
  have hre : w.1.re + w.2.re = 2 - (l : ℝ) := by
    have h := congrArg Complex.re hl
    simpa [Complex.add_re, Complex.sub_re] using h
  have hneg : -‖w.1 + w.2‖ ≤ w.1.re + w.2.re := by
    rw [← Complex.add_re]
    exact neg_le_of_abs_le (Complex.abs_re_le_norm (w.1 + w.2))
  have hceil := Nat.le_ceil ‖s.1 + s.2‖
  have hlN : l < N := by
    exact_mod_cast (by
      dsimp [N]; push_cast
      linarith : (l : ℝ) < N)
  exact hwK.2 l (Finset.mem_range.mpr hlN) hl

/-- An affine complex line avoiding a hyperplane hits it in at most one parameter value. -/
theorem countable_affine_line_hits {p q : ℂ × ℂ} (a b c : ℂ)
    (hp : a * p.1 + b * p.2 ≠ c) :
    Set.Countable {lam : ℂ |
      a * (p.1 + lam * (q.1 - p.1)) + b * (p.2 + lam * (q.2 - p.2)) = c} := by
  refine Set.Subsingleton.countable fun lam₁ h₁ lam₂ h₂ ↦ ?_
  simp only [mem_ofPred_eq] at h₁ h₂
  set d : ℂ := a * (q.1 - p.1) + b * (q.2 - p.2)
  have h1' : (a * p.1 + b * p.2) + lam₁ * d = c := by linear_combination h₁
  have h2' : (a * p.1 + b * p.2) + lam₂ * d = c := by linear_combination h₂
  by_cases hd : d = 0
  · exact absurd (by simpa [hd] using h1') hp
  · exact sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination h1' - h2')).resolve_right hd)

/-- Removing a subset that meets every complex line through two points in at most countably many
points preserves preconnectedness of an open convex set in $\mathbb{C}^2$. -/
theorem isPreconnected_open_convex_diff {U S : Set (ℂ × ℂ)}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    (hS_line : ∀ p ∈ U \ S, ∀ q ∈ U \ S,
      Set.Countable {lam : ℂ | p + lam • (q - p) ∈ S}) :
    IsPreconnected (U \ S) := by
  by_cases hne : (U \ S).Nonempty
  · obtain ⟨p, hp⟩ := hne
    refine (IsPathConnected.isConnected ⟨p, hp, fun q hq ↦ ?_⟩).isPreconnected
    let Φ : ℝ × ℝ → ℂ × ℂ := fun tθ ↦
      p + ((tθ.1 : ℂ) + Complex.I * (tθ.2 : ℂ) *
        ((tθ.1 : ℂ) * (1 - (tθ.1 : ℂ)))) • (q - p)
    have hΦ_cont : Continuous Φ := by fun_prop
    have hΦ_zero : ∀ t ∈ Icc (0 : ℝ) 1, Φ (t, 0) ∈ U := fun t ht ↦ by
      have hseg : Φ (t, 0) = (1 - t) • p + t • q := by
        ext <;> simp [Φ] <;> ring
      rw [hseg]
      exact hU_conv hp.1 hq.1 (sub_nonneg.mpr ht.2) ht.1 (by ring)
    have hcover : ∀ t : Icc (0 : ℝ) 1, ∃ r > (0 : ℝ),
        ball t.1 r ×ˢ ball (0 : ℝ) r ⊆ Φ ⁻¹' U := fun t ↦ by
      obtain ⟨r, hr0, hr⟩ := Metric.isOpen_iff.mp (hU_open.preimage hΦ_cont)
        (t.1, 0) (hΦ_zero t.1 t.2)
      refine ⟨r, hr0, fun x hx ↦ hr ?_⟩
      rw [Metric.mem_ball, Prod.dist_eq]
      exact max_lt (mem_ball.mp hx.1) (mem_ball.mp hx.2)
    choose r hr0 hr_sub using hcover
    obtain ⟨t_fin, ht_cover⟩ := isCompact_Icc.elim_finite_subcover
      (fun t : Icc (0 : ℝ) 1 ↦ ball t.1 (r t)) (fun _ ↦ isOpen_ball)
      fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (hr0 ⟨x, hx⟩)⟩
    let δ : ℝ := 1 / (1 + ∑ i ∈ t_fin, (r i)⁻¹)
    have hδ_pos : 0 < δ := by
      have hsum_nn : 0 ≤ ∑ i ∈ t_fin, (r i)⁻¹ :=
        Finset.sum_nonneg fun i _ ↦ inv_nonneg.mpr (hr0 i).le
      positivity
    have hδ_lt : ∀ i ∈ t_fin, δ < r i := fun i hi ↦ by
      have hsum_nn : 0 ≤ ∑ j ∈ t_fin, (r j)⁻¹ :=
        Finset.sum_nonneg fun j _ ↦ inv_nonneg.mpr (hr0 j).le
      have hden_pos : 0 < 1 + ∑ j ∈ t_fin, (r j)⁻¹ := by linarith
      have hle : (r i)⁻¹ ≤ ∑ j ∈ t_fin, (r j)⁻¹ :=
        Finset.single_le_sum (fun j _ ↦ inv_nonneg.mpr (hr0 j).le) hi
      have hlt : (r i)⁻¹ < 1 + ∑ j ∈ t_fin, (r j)⁻¹ := by linarith
      dsimp [δ]
      rw [one_div]
      exact (inv_lt_comm₀ (hr0 i) hden_pos).mp hlt
    have htube : ∀ t ∈ Icc (0 : ℝ) 1, ∀ θ ∈ Ioo (-δ) δ, Φ (t, θ) ∈ U := fun t ht θ hθ ↦ by
      obtain ⟨i, hi_mem, hi_ball⟩ := mem_iUnion₂.mp (ht_cover ht)
      have hθ_ball : θ ∈ ball (0 : ℝ) (r i) := by
        rw [mem_ball, dist_zero_right, Real.norm_eq_abs]
        exact (abs_lt.mpr hθ).trans (hδ_lt i hi_mem)
      exact hr_sub i ⟨hi_ball, hθ_ball⟩
    let B : Set ℂ := {lam : ℂ | p + lam • (q - p) ∈ S}
    let proj : ℂ → ℝ := fun lam ↦ lam.im / (lam.re * (1 - lam.re))
    have hnot_sub : ¬ Ioo (-δ) δ ⊆ proj '' B := by
      intro hsub
      have hcnt_ioo : (Ioo (-δ) δ).Countable :=
        ((hS_line p hp q hq).image proj).mono hsub
      let g : ℝ → ℝ := fun x ↦ (δ / Real.pi) * Real.arctan x
      have hdpi : 0 < δ / Real.pi := div_pos hδ_pos Real.pi_pos
      have hg_inj : Function.Injective g := fun x y hxy ↦
        Real.arctan_injective (mul_left_cancel₀ hdpi.ne' hxy)
      have hg_maps : MapsTo g univ (Ioo (-δ) δ) := fun x _ ↦ by
        have h1 := mul_lt_mul_of_pos_left (Real.neg_pi_div_two_lt_arctan x) hdpi
        have h2 := mul_lt_mul_of_pos_left (Real.arctan_lt_pi_div_two x) hdpi
        have heq1 : (δ / Real.pi) * -(Real.pi / 2) = -(δ / 2) := by field_simp
        have heq2 : (δ / Real.pi) * (Real.pi / 2) = δ / 2 := by field_simp
        dsimp [g]
        exact ⟨by linarith, by linarith⟩
      have huniv : (univ : Set ℝ).Countable :=
        (hcnt_ioo.preimage_of_injOn hg_inj.injOn).mono fun x _ ↦ hg_maps (mem_univ x)
      exact Cardinal.not_countable_real (by simpa using huniv)
    obtain ⟨θ, hθ_ioo, hθ_not⟩ := not_subset.mp hnot_sub
    let arc : ℝ → ℂ := fun t ↦ (t : ℂ) + Complex.I * (θ : ℂ) * ((t : ℂ) * (1 - (t : ℂ)))
    refine ⟨⟨⟨fun t : unitInterval ↦ p + arc (t : ℝ) • (q - p),
      (by fun_prop : Continuous fun x : ℝ ↦ p + arc x • (q - p)).comp continuous_subtype_val⟩,
      by simp [arc], by simp [arc]⟩, fun t ↦ ?_⟩
    simp only [Path.coe_mk_mk]
    refine ⟨htube (t : ℝ) t.2 θ hθ_ioo, fun hmem ↦ ?_⟩
    rcases eq_or_lt_of_le t.2.1 with ht0 | ht0
    · rw [show arc (t : ℝ) = 0 by simp [arc, ← ht0], zero_smul, add_zero] at hmem
      exact hp.2 hmem
    · rcases eq_or_lt_of_le t.2.2 with ht1 | ht1
      · rw [show arc (t : ℝ) = 1 by simp [arc, ht1], one_smul, add_sub_cancel] at hmem
        exact hq.2 hmem
      · have hre : (arc (t : ℝ)).re = (t : ℝ) := by simp [arc]
        have him : (arc (t : ℝ)).im = θ * ((t : ℝ) * (1 - (t : ℝ))) := by simp [arc]
        exact hθ_not ⟨arc (t : ℝ), hmem, by
          dsimp [proj]
          rw [hre, him, mul_div_cancel_right₀ _ (mul_ne_zero ht0.ne' (sub_pos.mpr ht1).ne')]⟩
  · rw [not_nonempty_iff_eq_empty] at hne
    rw [hne]
    exact isPreconnected_empty

end SingularLocus

/-! ### Mellin--Barnes Pieces and Gluing -/

section MellinBarnesContinuation

/-- Mellin--Barnes continuation formula for the Euler--Zagier double zeta function on the strip
`-(M : ℝ) + η < s₂.re`, `1 - (M : ℝ) + η < (s₁ + s₂).re`. -/
@[expose] noncomputable def eulerZagierMB (M : ℕ) (η : ℝ) (s₁ s₂ : ℂ) : ℂ :=
  (1 / (s₂ - 1)) * riemannZeta (s₁ + s₂ - 1) +
    (∑ k ∈ Finset.range M,
      Ring.choose (-s₂) k * riemannZeta (s₁ + s₂ + k) * riemannZeta (-k)) +
    (Complex.Gamma s₂)⁻¹ * mordellTornheimMBIntegral s₁ 0 s₂ ((M : ℝ) - η)

/-- Definitional unfolding of `MultipleZeta.eulerZagierMB`. -/
theorem eulerZagierMB_def (M : ℕ) (η : ℝ) (s₁ s₂ : ℂ) :
    eulerZagierMB M η s₁ s₂ =
      (1 / (s₂ - 1)) * riemannZeta (s₁ + s₂ - 1) +
        (∑ k ∈ Finset.range M,
          Ring.choose (-s₂) k * riemannZeta (s₁ + s₂ + k) * riemannZeta (-k)) +
        (Complex.Gamma s₂)⁻¹ * mordellTornheimMBIntegral s₁ 0 s₂ ((M : ℝ) - η) := rfl

/-- Open vertical strip domain for the `M`-th Mellin--Barnes piece of `eulerZagierDoubleZeta`. -/
@[expose] def eulerZagierMBDomain (M : ℕ) (η : ℝ) : Set (ℂ × ℂ) :=
  {s | -(M : ℝ) + η < s.2.re ∧ 1 - (M : ℝ) + η < (s.1 + s.2).re}

/-- Definitional unfolding of `MultipleZeta.eulerZagierMBDomain`. -/
theorem eulerZagierMBDomain_def (M : ℕ) (η : ℝ) :
    eulerZagierMBDomain M η =
      {s : ℂ × ℂ | -(M : ℝ) + η < s.2.re ∧ 1 - (M : ℝ) + η < (s.1 + s.2).re} := rfl

/-- Membership characterization for `MultipleZeta.eulerZagierMBDomain`. -/
@[simp]
theorem mem_eulerZagierMBDomain_iff {M : ℕ} {η : ℝ} {s : ℂ × ℂ} :
    s ∈ eulerZagierMBDomain M η ↔
      -(M : ℝ) + η < s.2.re ∧ 1 - (M : ℝ) + η < (s.1 + s.2).re := Iff.rfl

/-- Openness of `MultipleZeta.eulerZagierMBDomain M η`. -/
theorem isOpen_eulerZagierMBDomain (M : ℕ) (η : ℝ) :
    IsOpen (eulerZagierMBDomain M η) :=
  (isOpen_lt continuous_const (Complex.continuous_re.comp continuous_snd)).inter
    (isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_fst.add continuous_snd)))

private lemma convex_comb_lt_two {c x y a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hx : c < x) (hy : c < y) : c < a * x + b * y := by
  calc c = a * c + b * c := by rw [← add_mul, hab, one_mul]
    _ < a * x + b * y := by
      rcases eq_or_lt_of_le ha with rfl | ha'
      · simp only [zero_mul, zero_add] at hab ⊢
        rw [hab, one_mul, one_mul]
        exact hy
      · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx ha')
          (mul_le_mul_of_nonneg_left hy.le hb)

/-- Convexity of `MultipleZeta.eulerZagierMBDomain M η`. -/
theorem convex_eulerZagierMBDomain (M : ℕ) (η : ℝ) :
    Convex ℝ (eulerZagierMBDomain M η) := fun x hx y hy a b ha hb hab ↦ by
  simp only [eulerZagierMBDomain, mem_ofPred_eq] at hx hy ⊢
  refine ⟨by simpa using convex_comb_lt_two ha hb hab hx.1 hy.1, ?_⟩
  have h2 : ((a • x + b • y).1 + (a • x + b • y).2).re =
      a * (x.1 + x.2).re + b * (y.1 + y.2).re := by simp; ring
  exact h2 ▸ convex_comb_lt_two ha hb hab hx.2 hy.2

private lemma mem_mtMBDomain_zero_mid {M : ℕ} (hM : 1 ≤ M) {η : ℝ} (hη1 : η < 1)
    {s : ℂ × ℂ} (hs : s ∈ eulerZagierMBDomain M η) :
    (s.1, (0 : ℂ), s.2) ∈ mordellTornheimMBDomain M η := by
  simp only [eulerZagierMBDomain, mem_ofPred_eq] at hs
  rw [mem_mordellTornheimMBDomain_iff]
  have hM_ge : (1 : ℝ) ≤ M := by exact_mod_cast hM
  refine ⟨hs.1, hs.2, ?_⟩
  simp only [zero_re]
  linarith

private lemma differentiable_ringChoose_neg_ez (k : ℕ) :
    Differentiable ℂ (fun s : ℂ ↦ Ring.choose (-s) k) := by
  have heq : (fun s : ℂ ↦ Ring.choose (-s) k) =
      fun s ↦ (k.factorial : ℂ)⁻¹ * ((-1 : ℂ) ^ k * ∏ j ∈ Finset.range k, (s + (j : ℂ))) := by
    ext s
    have hdesc : ∀ m : ℕ, (descPochhammer ℤ m).smeval (-s) =
        (-1 : ℂ) ^ m * ∏ j ∈ Finset.range m, (s + (j : ℂ)) := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [descPochhammer_succ_right, Polynomial.smeval_mul, ih, Finset.prod_range_succ, pow_succ,
          Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_natCast]
        simp only [npow_one, npow_zero, nsmul_one]
        ring
    rw [Ring.choose_eq_smul, hdesc k, smul_eq_mul]
  rw [heq]
  have hprod_diff : ∀ t : Finset ℕ, Differentiable ℂ (fun s : ℂ ↦ ∏ j ∈ t, (s + (j : ℂ))) := by
    intro t
    induction t using Finset.induction with
    | empty => simp [differentiable_const]
    | @insert a t ha ih =>
      simp_rw [Finset.prod_insert ha]
      exact (differentiable_id.add (differentiable_const _)).mul ih
  exact ((hprod_diff (Finset.range k)).const_mul _).const_mul _

private lemma differentiableOn_eulerZagierMB {M : ℕ} (hM : 1 ≤ M) {η : ℝ} (hη0 : 0 < η)
    (hη1 : η < 1) :
    DifferentiableOn ℂ (fun s : ℂ × ℂ ↦ eulerZagierMB M η s.1 s.2)
      (eulerZagierMBDomain M η \ eulerZagierSingularSet) := by
  intro s₀ hs₀
  have hsing := hs₀.2
  simp only [mem_eulerZagierSingularSet_iff] at hsing
  push Not at hsing
  have hsub1 : DifferentiableAt ℂ (fun s : ℂ × ℂ ↦ s.2 - 1) s₀ :=
    differentiableAt_snd.fun_sub (differentiableAt_const (1 : ℂ))
  have h1 : DifferentiableAt ℂ (fun s : ℂ × ℂ ↦ (1 : ℂ) / (s.2 - 1)) s₀ := by
    simpa only [one_div] using hsub1.fun_inv (sub_ne_zero.mpr hsing.1)
  have hz0 : DifferentiableAt ℂ (fun s : ℂ × ℂ ↦ riemannZeta (s.1 + s.2 - 1)) s₀ :=
    (differentiableAt_riemannZeta fun h ↦
      hsing.2 0 (by simpa using (by linear_combination h : s₀.1 + s₀.2 = 2))).comp s₀
      (by fun_prop)
  have hsum : DifferentiableAt ℂ (fun s : ℂ × ℂ ↦ ∑ k ∈ Finset.range M,
      Ring.choose (-s.2) k * riemannZeta (s.1 + s.2 + k) * riemannZeta (-k)) s₀ :=
    DifferentiableAt.fun_sum fun k _ ↦ by
      have hzk : DifferentiableAt ℂ (fun s : ℂ × ℂ ↦ riemannZeta (s.1 + s.2 + k)) s₀ :=
        (differentiableAt_riemannZeta fun h ↦
          hsing.2 (k + 1) (by push_cast; linear_combination h)).comp s₀ (by fun_prop)
      exact (((differentiable_ringChoose_neg_ez k).differentiableAt.comp s₀
        differentiableAt_snd).fun_mul hzk).fun_mul (differentiableAt_const _)
  have hg : DifferentiableAt ℂ (fun s : ℂ × ℂ ↦ (Complex.Gamma s.2)⁻¹) s₀ :=
    (Complex.differentiable_one_div_Gamma s₀.2).comp s₀ differentiableAt_snd
  have hI_dom : (s₀.1, (0 : ℂ), s₀.2) ∈ mordellTornheimMBDomain M η :=
    mem_mtMBDomain_zero_mid hM hη1 hs₀.1
  have hI_at : DifferentiableAt ℂ
      (fun u : ℂ × ℂ × ℂ ↦ mordellTornheimMBIntegral u.1 u.2.1 u.2.2 ((M : ℝ) - η))
      (s₀.1, 0, s₀.2) :=
    (differentiableOn_mordellTornheimMBIntegral hM hη0 hη1 _ hI_dom).differentiableAt
      ((isOpen_mordellTornheimMBDomain M η).mem_nhds hI_dom)
  have hI : DifferentiableAt ℂ
      (fun s : ℂ × ℂ ↦ mordellTornheimMBIntegral s.1 0 s.2 ((M : ℝ) - η)) s₀ := by
    change DifferentiableAt ℂ
      ((fun u : ℂ × ℂ × ℂ ↦ mordellTornheimMBIntegral u.1 u.2.1 u.2.2 ((M : ℝ) - η)) ∘
        (fun s : ℂ × ℂ ↦ (s.1, (0 : ℂ), s.2))) s₀
    exact hI_at.comp s₀ (by fun_prop)
  have htot : DifferentiableAt ℂ (fun s : ℂ × ℂ ↦ eulerZagierMB M η s.1 s.2) s₀ := by
    simpa only [eulerZagierMB_def] using ((h1.fun_mul hz0).fun_add hsum).fun_add (hg.fun_mul hI)
  exact htot.differentiableWithinAt

private lemma eulerZagierMB_eq_mordellTornheimMBRaw (M : ℕ) (η : ℝ) {s₁ s₂ : ℂ}
    (hs : (s₁, 0, s₂) ∉ mordellTornheimSingularSet) :
    eulerZagierMB M η s₁ s₂ = mordellTornheimMBRaw M η s₁ 0 s₂ := by
  rw [mem_mordellTornheimSingularSet_iff] at hs
  push Not at hs
  have hs₂_ne_1 : s₂ ≠ 1 := fun h ↦ hs.2.2 0 (by simpa using h)
  have hs₂_sub_ne : s₂ - 1 ≠ 0 := sub_ne_zero.mpr hs₂_ne_1
  have hgamma_ne : Complex.Gamma (s₂ - 1) ≠ 0 := Complex.Gamma_ne_zero fun l hl ↦
    hs.2.2 l (by linear_combination hl)
  have hgamma_rec : Complex.Gamma s₂ = (s₂ - 1) * Complex.Gamma (s₂ - 1) := by
    simpa [sub_add_cancel] using Complex.Gamma_add_one (s₂ - 1) hs₂_sub_ne
  rw [eulerZagierMB_def, mordellTornheimMBRaw_def]
  simp only [zero_add, zero_sub, sub_zero, add_zero]
  congr 1
  congr 1
  rw [Complex.Gamma_one, mul_one, hgamma_rec]
  field_simp [hs₂_sub_ne, hgamma_ne]

private lemma ball_mem_eulerZagierMBDomain {M : ℕ} (hM : 1 ≤ M) {s : ℂ × ℂ}
    (hs : s ∈ Metric.ball ((0 : ℂ), 3 + Complex.I) (1 / 4)) :
    s ∈ eulerZagierMBDomain M (1 / 2) ∧ (s.1, (0 : ℂ), s.2) ∉ mordellTornheimSingularSet ∧
      s ∉ eulerZagierSingularSet := by
  rw [Metric.mem_ball, Prod.dist_eq, dist_eq_norm, dist_eq_norm] at hs
  have h1 : ‖s.1 - 0‖ < 1 / 4 := lt_of_le_of_lt (le_max_left _ _) hs
  have h2 : ‖s.2 - (3 + Complex.I)‖ < 1 / 4 := lt_of_le_of_lt (le_max_right _ _) hs
  have h1_re : |s.1.re| < 1 / 4 := by
    simpa using (Complex.abs_re_le_norm (s.1 - 0)).trans_lt h1
  have h2_re : |s.2.re - 3| < 1 / 4 := by
    simpa using (Complex.abs_re_le_norm (s.2 - (3 + Complex.I))).trans_lt h2
  have hs1_lo : -1 / 4 < s.1.re := by linarith [(abs_lt.mp h1_re).1]
  have hs2_lo : 11 / 4 < s.2.re := by linarith [(abs_lt.mp h2_re).1]
  have hs12_lo : 5 / 2 < (s.1 + s.2).re := by rw [Complex.add_re]; linarith
  have hM_ge : (1 : ℝ) ≤ M := by exact_mod_cast hM
  refine ⟨?_, ?_, ?_⟩
  · simp only [eulerZagierMBDomain, mem_ofPred_eq]
    exact ⟨by linarith, by linarith⟩
  · rw [mem_mordellTornheimSingularSet_iff]
    push Not
    refine ⟨fun h ↦ ?_, fun l hl ↦ ?_, fun l hl ↦ ?_⟩
    · have hre := congrArg Complex.re h
      have h2re : ((2 : ℂ)).re = 2 := rfl
      simp only [add_re, zero_re] at hre
      linarith
    · have hre := congrArg Complex.re hl
      simp only [add_re, sub_re, one_re, natCast_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) l]
    · have hre := congrArg Complex.re hl
      simp only [add_re, zero_re, sub_re, one_re, natCast_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) l]
  · rw [mem_eulerZagierSingularSet_iff]
    push Not
    refine ⟨fun h ↦ ?_, fun l hl ↦ ?_⟩
    · have hre := congrArg Complex.re h
      rw [one_re] at hre
      linarith
    · have hre := congrArg Complex.re hl
      simp only [add_re, sub_re, natCast_re] at hre
      have h2re : ((2 : ℂ)).re = 2 := rfl
      linarith [Nat.cast_nonneg (α := ℝ) l]

private lemma eulerZagierMB_eq_mordellTornheimZeta_on_ball {M : ℕ} (hM : 1 ≤ M)
    {s : ℂ × ℂ} (hs : s ∈ Metric.ball ((0 : ℂ), 3 + Complex.I) (1 / 4)) :
    eulerZagierMB M (1 / 2) s.1 s.2 = mordellTornheimZeta s.1 0 s.2 := by
  obtain ⟨hdom, hmt_ns, _⟩ := ball_mem_eulerZagierMBDomain hM hs
  rw [eulerZagierMB_eq_mordellTornheimMBRaw M (1 / 2) hmt_ns,
    ← mordellTornheimZeta_eq_mellinBarnes hM (by norm_num) (by norm_num)
      (mem_mtMBDomain_zero_mid hM (by norm_num) hdom) hmt_ns
      fun k _ h ↦ Nat.cast_add_one_ne_zero k h.symm]

private lemma isPreconnected_eulerZagierMBDomain_diff (M : ℕ) :
    IsPreconnected (eulerZagierMBDomain M (1 / 2) \ eulerZagierSingularSet) := by
  refine isPreconnected_open_convex_diff (isOpen_eulerZagierMBDomain M (1 / 2))
    (convex_eulerZagierMBDomain M (1 / 2)) fun p hp q hq ↦ ?_
  have hp_ns := hp.2
  simp only [mem_eulerZagierSingularSet_iff] at hp_ns
  push Not at hp_ns
  refine Set.Countable.mono (fun lam hlam ↦ ?_)
    ((countable_affine_line_hits (p := p) (q := q) 0 1 1 (by simpa using hp_ns.1)).union
      (Set.countable_iUnion fun l : ℕ ↦
        countable_affine_line_hits (p := p) (q := q) 1 1 (2 - (l : ℂ))
          (by simpa using hp_ns.2 l)))
  simp only [mem_ofPred_eq, mem_eulerZagierSingularSet_iff, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul] at hlam
  rcases hlam with h0 | ⟨l, hl⟩
  · exact Or.inl (by change (0 : ℂ) * _ + 1 * _ = 1; linear_combination h0)
  · exact Or.inr (mem_iUnion.mpr ⟨l, by
      change (1 : ℂ) * _ + 1 * _ = 2 - (l : ℂ); linear_combination hl⟩)

private lemma eulerZagierMB_congr {M₁ M₂ : ℕ} (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂)
    {s₁ s₂ : ℂ} (hs₁ : (s₁, s₂) ∈ eulerZagierMBDomain M₁ (1 / 2))
    (hs₂ : (s₁, s₂) ∈ eulerZagierMBDomain M₂ (1 / 2))
    (hs_ns : (s₁, s₂) ∉ eulerZagierSingularSet) :
    eulerZagierMB M₁ (1 / 2) s₁ s₂ = eulerZagierMB M₂ (1 / 2) s₁ s₂ := by
  let M : ℕ := min M₁ M₂
  have hM : 1 ≤ M := le_min hM₁ hM₂
  have hsub₁ : eulerZagierMBDomain M (1 / 2) ⊆ eulerZagierMBDomain M₁ (1 / 2) := fun s hs ↦ by
    simp only [eulerZagierMBDomain, mem_ofPred_eq] at hs ⊢
    have hle : (M : ℝ) ≤ M₁ := by exact_mod_cast min_le_left M₁ M₂
    exact ⟨by linarith, by linarith⟩
  have hsub₂ : eulerZagierMBDomain M (1 / 2) ⊆ eulerZagierMBDomain M₂ (1 / 2) := fun s hs ↦ by
    simp only [eulerZagierMBDomain, mem_ofPred_eq] at hs ⊢
    have hle : (M : ℝ) ≤ M₂ := by exact_mod_cast min_le_right M₁ M₂
    exact ⟨by linarith, by linarith⟩
  let W : Set (ℂ × ℂ) := eulerZagierMBDomain M (1 / 2) \ eulerZagierSingularSet
  have hW_open : IsOpen W :=
    (isOpen_eulerZagierMBDomain M (1 / 2)).inter isOpen_compl_eulerZagierSingularSet
  have hf₁ : AnalyticOnNhd ℂ (fun s : ℂ × ℂ ↦ eulerZagierMB M₁ (1 / 2) s.1 s.2) W :=
    ((differentiableOn_eulerZagierMB hM₁ (by norm_num) (by norm_num)).mono
      (Set.sdiff_subset_sdiff_left hsub₁)).analyticOnNhd_of_finiteDimensional hW_open
  have hf₂ : AnalyticOnNhd ℂ (fun s : ℂ × ℂ ↦ eulerZagierMB M₂ (1 / 2) s.1 s.2) W :=
    ((differentiableOn_eulerZagierMB hM₂ (by norm_num) (by norm_num)).mono
      (Set.sdiff_subset_sdiff_left hsub₂)).analyticOnNhd_of_finiteDimensional hW_open
  let z₀ : ℂ × ℂ := (0, 3 + Complex.I)
  obtain ⟨hz₀_dom, _, hz₀_ns⟩ := ball_mem_eulerZagierMBDomain hM (mem_ball_self (by norm_num))
  have hz₀W : z₀ ∈ W := ⟨hz₀_dom, hz₀_ns⟩
  have hev : (fun s : ℂ × ℂ ↦ eulerZagierMB M₁ (1 / 2) s.1 s.2) =ᶠ[𝓝 z₀]
      fun s ↦ eulerZagierMB M₂ (1 / 2) s.1 s.2 := by
    filter_upwards [Metric.ball_mem_nhds z₀ (by norm_num : (0 : ℝ) < 1 / 4)] with s hs
    rw [eulerZagierMB_eq_mordellTornheimZeta_on_ball hM₁ hs,
      eulerZagierMB_eq_mordellTornheimZeta_on_ball hM₂ hs]
  have hsW : (s₁, s₂) ∈ W := by
    simp only [W, eulerZagierMBDomain, Set.mem_sdiff, mem_ofPred_eq]
    simp only [eulerZagierMBDomain, mem_ofPred_eq] at hs₁ hs₂
    rcases le_total M₁ M₂ with hle | hle
    · have hMeq : (M : ℝ) = M₁ := by exact_mod_cast min_eq_left hle
      exact ⟨⟨by linarith, by linarith⟩, hs_ns⟩
    · have hMeq : (M : ℝ) = M₂ := by exact_mod_cast min_eq_right hle
      exact ⟨⟨by linarith, by linarith⟩, hs_ns⟩
  exact hf₁.eqOn_of_preconnected_of_eventuallyEq hf₂
    (isPreconnected_eulerZagierMBDomain_diff M) hz₀W hev hsW

end MellinBarnesContinuation

/-! ### Global Continuation and Specialization to Mordell--Tornheim Zeta -/

section GlobalContinuation

/-- Canonical strip index choice `M` placing `s` inside `eulerZagierMBDomain M (1 / 2)`. -/
theorem mem_eulerZagierMBDomain_half (s : ℂ × ℂ) :
    let M : ℕ := max 1 (Nat.ceil (max (-s.2.re) (1 - (s.1 + s.2).re)) + 2)
    1 ≤ M ∧ s ∈ eulerZagierMBDomain M (1 / 2) := by
  intro M
  have hM : 1 ≤ M := le_max_left _ _
  have hc := Nat.le_ceil (max (-s.2.re) (1 - (s.1 + s.2).re))
  have hM_ge : max (-s.2.re) (1 - (s.1 + s.2).re) + 2 ≤ (M : ℝ) := by
    have : (Nat.ceil (max (-s.2.re) (1 - (s.1 + s.2).re)) + 2 : ℝ) ≤ (M : ℝ) := by
      exact_mod_cast le_max_right 1 _
    linarith
  have h1 : -s.2.re + 2 ≤ (M : ℝ) := by
    linarith [le_max_left (-s.2.re) (1 - (s.1 + s.2).re)]
  have h2 : 1 - (s.1 + s.2).re + 2 ≤ (M : ℝ) := by
    linarith [le_max_right (-s.2.re) (1 - (s.1 + s.2).re)]
  refine ⟨hM, ?_⟩
  simp only [eulerZagierMBDomain, mem_ofPred_eq]
  exact ⟨by linarith, by linarith⟩

/-- Global meromorphic continuation $\zeta_2(s_1, s_2)$ of the Euler--Zagier double zeta function
to $\mathbb{C}^2 \setminus \mathcal{S}_{\mathrm{EZ}}$, totalized to $0$ on
$\mathcal{S}_{\mathrm{EZ}}$. -/
@[expose] noncomputable def eulerZagierDoubleZeta (s₁ s₂ : ℂ) : ℂ := by
  classical
  exact if (s₁, s₂) ∈ eulerZagierSingularSet then 0
  else
    let M : ℕ := max 1 (Nat.ceil (max (-s₂.re) (1 - (s₁ + s₂).re)) + 2)
    eulerZagierMB M (1 / 2) s₁ s₂

/-- Definitional unfolding of `MultipleZeta.eulerZagierDoubleZeta`. -/
theorem eulerZagierDoubleZeta_def (s₁ s₂ : ℂ) :
    eulerZagierDoubleZeta s₁ s₂ = by
      classical
      exact if (s₁, s₂) ∈ eulerZagierSingularSet then 0
      else
        let M : ℕ := max 1 (Nat.ceil (max (-s₂.re) (1 - (s₁ + s₂).re)) + 2)
        eulerZagierMB M (1 / 2) s₁ s₂ := rfl

/-- Default vanishing of `MultipleZeta.eulerZagierDoubleZeta` on
`MultipleZeta.eulerZagierSingularSet`. -/
@[simp]
theorem eulerZagierDoubleZeta_of_mem_singularSet {s₁ s₂ : ℂ}
    (hs : (s₁, s₂) ∈ eulerZagierSingularSet) :
    eulerZagierDoubleZeta s₁ s₂ = 0 := by
  classical
  rw [eulerZagierDoubleZeta_def]
  split_ifs
  rfl

/-- Agreement of `MultipleZeta.eulerZagierDoubleZeta` with `eulerZagierMB M (1 / 2)` on
`eulerZagierMBDomain M (1 / 2) \ eulerZagierSingularSet`. -/
theorem eulerZagierDoubleZeta_eq_mb {M : ℕ} (hM : 1 ≤ M) {s₁ s₂ : ℂ}
    (hs : (s₁, s₂) ∈ eulerZagierMBDomain M (1 / 2))
    (hs_ns : (s₁, s₂) ∉ eulerZagierSingularSet) :
    eulerZagierDoubleZeta s₁ s₂ = eulerZagierMB M (1 / 2) s₁ s₂ := by
  obtain ⟨hM₀, hs₀⟩ := mem_eulerZagierMBDomain_half (s₁, s₂)
  have hzeta : eulerZagierDoubleZeta s₁ s₂ =
      eulerZagierMB (max 1 (Nat.ceil (max (-s₂.re) (1 - (s₁ + s₂).re)) + 2))
        (1 / 2) s₁ s₂ := by
    classical
    rw [eulerZagierDoubleZeta_def]
    split_ifs
    rfl
  rw [hzeta]
  exact eulerZagierMB_congr hM₀ hM hs₀ hs hs_ns

/-- Joint complex differentiability (holomorphy) of `MultipleZeta.eulerZagierDoubleZeta` on
$\mathbb{C}^2 \setminus \mathcal{S}_{\mathrm{EZ}}$. -/
theorem differentiableOn_eulerZagierDoubleZeta :
    DifferentiableOn ℂ (fun s : ℂ × ℂ ↦ eulerZagierDoubleZeta s.1 s.2)
      eulerZagierSingularSetᶜ := by
  intro s₀ hs₀
  let M : ℕ := max 1 (Nat.ceil (max (-s₀.2.re) (1 - (s₀.1 + s₀.2).re)) + 2)
  obtain ⟨hM, hs₀_dom⟩ := mem_eulerZagierMBDomain_half s₀
  let U : Set (ℂ × ℂ) := eulerZagierMBDomain M (1 / 2) \ eulerZagierSingularSet
  have hU_open : IsOpen U :=
    (isOpen_eulerZagierMBDomain M (1 / 2)).inter isOpen_compl_eulerZagierSingularSet
  have hdiff := (differentiableOn_eulerZagierMB hM (by norm_num) (by norm_num) s₀
    ⟨hs₀_dom, hs₀⟩).differentiableAt (hU_open.mem_nhds ⟨hs₀_dom, hs₀⟩)
  have heq : (fun s : ℂ × ℂ ↦ eulerZagierMB M (1 / 2) s.1 s.2) =ᶠ[𝓝 s₀]
      fun s ↦ eulerZagierDoubleZeta s.1 s.2 := by
    filter_upwards [hU_open.mem_nhds ⟨hs₀_dom, hs₀⟩] with s hs
    exact (eulerZagierDoubleZeta_eq_mb hM hs.1 hs.2).symm
  exact (hdiff.congr_of_eventuallyEq heq.symm).differentiableWithinAt

private lemma notMem_eulerZagierSingularSet_of_mt {s₁ s₂ : ℂ}
    (hs : (s₁, 0, s₂) ∉ mordellTornheimSingularSet) :
    (s₁, s₂) ∉ eulerZagierSingularSet := by
  rw [mem_mordellTornheimSingularSet_iff] at hs
  rw [mem_eulerZagierSingularSet_iff]
  push Not at hs ⊢
  refine ⟨fun h ↦ hs.2.2 0 (by simpa using h), fun l hl ↦ ?_⟩
  rcases Nat.eq_zero_or_pos l with rfl | hl_pos
  · exact hs.1 (by simpa using hl)
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl_pos.ne'
    exact hs.2.1 m (by push_cast at hl ⊢; linear_combination hl)

/-- Agreement of the Euler--Zagier double zeta continuation with the specialization
$\zeta_{\mathrm{MT}}(s_1, 0; s_2)$ away from the Mordell--Tornheim singular locus. -/
theorem eulerZagierDoubleZeta_eq_mordellTornheimZeta {s₁ s₂ : ℂ}
    (hs : (s₁, 0, s₂) ∉ mordellTornheimSingularSet) :
    eulerZagierDoubleZeta s₁ s₂ = mordellTornheimZeta s₁ 0 s₂ := by
  let S_mt2 : Set (ℂ × ℂ) := {s | (s.1, (0 : ℂ), s.2) ∈ mordellTornheimSingularSet}
  let V : Set (ℂ × ℂ) := univ \ S_mt2
  have hV_eq : V = (fun s : ℂ × ℂ ↦ (s.1, (0 : ℂ), s.2)) ⁻¹' mordellTornheimSingularSetᶜ := by
    ext s
    simp [V, S_mt2]
  have hV_open : IsOpen V :=
    hV_eq ▸ isOpen_compl_mordellTornheimSingularSet.preimage (by fun_prop)
  have hV_pre : IsPreconnected V := by
    refine isPreconnected_open_convex_diff isOpen_univ convex_univ fun p hp q hq ↦ ?_
    have hp_mt : (p.1, (0 : ℂ), p.2) ∉ mordellTornheimSingularSet := hp.2
    rw [mem_mordellTornheimSingularSet_iff] at hp_mt
    push Not at hp_mt
    refine Set.Countable.mono (fun lam hlam ↦ ?_)
      (((countable_affine_line_hits (p := p) (q := q) 1 1 2
        (by simpa using hp_mt.1)).union
        (Set.countable_iUnion fun l : ℕ ↦
          countable_affine_line_hits (p := p) (q := q) 1 1 (1 - (l : ℂ))
            (by simpa using hp_mt.2.1 l))).union
        (Set.countable_iUnion fun l : ℕ ↦
          countable_affine_line_hits (p := p) (q := q) 0 1 (1 - (l : ℂ))
            (by simpa using hp_mt.2.2 l)))
    simp only [S_mt2, mem_ofPred_eq, mem_mordellTornheimSingularSet_iff, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul] at hlam
    rcases hlam with h0 | ⟨l, hl⟩ | ⟨l, hl⟩
    · exact Or.inl (Or.inl (by change (1 : ℂ) * _ + 1 * _ = 2; linear_combination h0))
    · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨l, by
        change (1 : ℂ) * _ + 1 * _ = 1 - (l : ℂ); linear_combination hl⟩))
    · exact Or.inr (mem_iUnion.mpr ⟨l, by
        change (0 : ℂ) * _ + 1 * _ = 1 - (l : ℂ); linear_combination hl⟩)
  have hsub_ez : V ⊆ eulerZagierSingularSetᶜ := fun s hsV ↦
    notMem_eulerZagierSingularSet_of_mt hsV.2
  have hf_an : AnalyticOnNhd ℂ (fun s : ℂ × ℂ ↦ eulerZagierDoubleZeta s.1 s.2) V :=
    (differentiableOn_eulerZagierDoubleZeta.mono hsub_ez).analyticOnNhd_of_finiteDimensional hV_open
  have hg_diff : DifferentiableOn ℂ (fun s : ℂ × ℂ ↦ mordellTornheimZeta s.1 0 s.2) V :=
    differentiableOn_mordellTornheimZeta.comp
      (by fun_prop : Differentiable ℂ (fun s : ℂ × ℂ ↦ (s.1, (0 : ℂ), s.2))).differentiableOn
      (fun (s : ℂ × ℂ) (hsV : s ∈ V) ↦ hsV.2)
  have hg_an : AnalyticOnNhd ℂ (fun s : ℂ × ℂ ↦ mordellTornheimZeta s.1 0 s.2) V :=
    hg_diff.analyticOnNhd_of_finiteDimensional hV_open
  let z₀ : ℂ × ℂ := (0, 3 + Complex.I)
  obtain ⟨_, hz₀_mt, _⟩ := ball_mem_eulerZagierMBDomain (M := 1) le_rfl
    (mem_ball_self (by norm_num))
  have hz₀V : z₀ ∈ V := ⟨mem_univ _, hz₀_mt⟩
  have hev : (fun s : ℂ × ℂ ↦ eulerZagierDoubleZeta s.1 s.2) =ᶠ[𝓝 z₀]
      fun s ↦ mordellTornheimZeta s.1 0 s.2 := by
    filter_upwards [Metric.ball_mem_nhds z₀ (by norm_num : (0 : ℝ) < 1 / 4)] with s hs_ball
    obtain ⟨hdom, _, hns⟩ := ball_mem_eulerZagierMBDomain (M := 1) le_rfl hs_ball
    rw [eulerZagierDoubleZeta_eq_mb (M := 1) le_rfl hdom hns,
      eulerZagierMB_eq_mordellTornheimZeta_on_ball (M := 1) le_rfl hs_ball]
  have hsV : (s₁, s₂) ∈ V := ⟨mem_univ _, hs⟩
  exact hf_an.eqOn_of_preconnected_of_eventuallyEq hg_an hV_pre hz₀V hev hsV

end GlobalContinuation

/-! ### Dirichlet Series, Integer Evaluations, and Stuffle Identity -/

section SeriesAndStuffle

/-- Series expansion of `MultipleZeta.eulerZagierDoubleZeta` on the domain of absolute convergence
$\mathrm{Re}(s_2) > 1$, $\mathrm{Re}(s_1 + s_2) > 2$. -/
theorem eulerZagierDoubleZeta_eq_tsum {s₁ s₂ : ℂ} (hs₂ : 1 < s₂.re)
    (hs₁₂ : 2 < (s₁ + s₂).re) :
    eulerZagierDoubleZeta s₁ s₂ =
      ∑' u : {u : Fin 2 → ℕ // StrictAnti u},
        ((u.1 1 + 1 : ℂ) ^ (-s₁)) * ((u.1 0 + 1 : ℂ) ^ (-s₂)) := by
  have hconv : (s₁, (0 : ℂ), s₂) ∈ mordellTornheimConvDomain := by
    rw [mem_mordellTornheimConvDomain_iff]
    simp only [zero_add, add_zero]
    exact ⟨by linarith, hs₂, hs₁₂⟩
  rw [eulerZagierDoubleZeta_eq_mordellTornheimZeta
      (notMem_mordellTornheimSingularSet_of_mem_convDomain hconv),
    mordellTornheimZeta_eq_mordellTornheimSeries hconv,
    mordellTornheimSeries_swap,
    mordellTornheimSeries_zero_left hs₂ hs₁₂]

/-- Evaluation of `MultipleZeta.eulerZagierDoubleZeta` at admissible positive integers
$k_1 \ge 1$, $k_2 \ge 2$ in terms of `MultipleZeta.mzv`. -/
theorem eulerZagierDoubleZeta_nat {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 2 ≤ k₂) :
    eulerZagierDoubleZeta k₁ k₂ = (mzv [k₁, k₂] : ℂ) := by
  have hconv : ((k₁ : ℂ), (0 : ℂ), (k₂ : ℂ)) ∈ mordellTornheimConvDomain := by
    rw [mem_mordellTornheimConvDomain_iff]
    simp only [add_re, natCast_re, zero_add, add_zero]
    have hk₁_r : (1 : ℝ) ≤ k₁ := by exact_mod_cast hk₁
    have hk₂_r : (2 : ℝ) ≤ k₂ := by exact_mod_cast hk₂
    exact ⟨by linarith, by linarith, by linarith⟩
  rw [eulerZagierDoubleZeta_eq_mordellTornheimZeta
      (notMem_mordellTornheimSingularSet_of_mem_convDomain hconv),
    mordellTornheimZeta_eq_mordellTornheimSeries hconv,
    mordellTornheimSeries_nat_zero hk₁ hk₂]

private lemma strictAnti_pair_ez {a b : ℕ} (h : b < a) : StrictAnti ![a, b] := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact (lt_irrefl _ hij).elim
  · exact h
  · exact (not_lt_of_ge (Fin.zero_le 1) hij).elim
  · exact (lt_irrefl _ hij).elim

private def strictAntiPairEquivNatProd :
    {u : Fin 2 → ℕ // StrictAnti u} ⊕ {u : Fin 2 → ℕ // StrictAnti u} ⊕ ℕ ≃ ℕ × ℕ where
  toFun x :=
    match x with
    | Sum.inl u => (u.1 1, u.1 0)
    | Sum.inr (Sum.inl u) => (u.1 0, u.1 1)
    | Sum.inr (Sum.inr n) => (n, n)
  invFun mn :=
    if h1 : mn.1 < mn.2 then
      Sum.inl ⟨![mn.2, mn.1], strictAnti_pair_ez h1⟩
    else if h2 : mn.2 < mn.1 then
      Sum.inr (Sum.inl ⟨![mn.1, mn.2], strictAnti_pair_ez h2⟩)
    else
      Sum.inr (Sum.inr mn.1)
  left_inv x := by
    rcases x with u | u | n
    · have h : u.1 1 < u.1 0 := u.2 Fin.zero_lt_one
      simp only [h, ↓reduceDIte]
      refine Sum.inl.inj_iff.mpr (Subtype.ext (funext fun i ↦ ?_))
      fin_cases i <;> rfl
    · have h1 : ¬ u.1 0 < u.1 1 := not_lt.mpr (u.2 Fin.zero_lt_one).le
      have h2 : u.1 1 < u.1 0 := u.2 Fin.zero_lt_one
      simp only [h1, ↓reduceDIte, h2]
      refine Sum.inr.inj_iff.mpr (Sum.inl.inj_iff.mpr (Subtype.ext (funext fun i ↦ ?_)))
      fin_cases i <;> rfl
    · simp only [lt_self_iff_false, ↓reduceDIte]
  right_inv mn := by
    by_cases h1 : mn.1 < mn.2
    · simp only [h1, ↓reduceDIte]
      rfl
    · by_cases h2 : mn.2 < mn.1
      · simp only [h1, ↓reduceDIte, h2]
        rfl
      · have heq : mn.1 = mn.2 := le_antisymm (not_lt.mp h2) (not_lt.mp h1)
        simp only [h1, ↓reduceDIte, h2]
        exact Prod.ext rfl heq

private lemma summable_cpow_neg_ez {w : ℂ} (hw : 1 < w.re) :
    Summable (fun n : ℕ ↦ ((n + 1 : ℂ) ^ (-w))) := by
  have hs := (Complex.summable_one_div_nat_cpow (p := w)).mpr hw
  rw [← summable_nat_add_iff 1] at hs
  refine hs.congr fun n ↦ ?_
  rw [Nat.cast_add, Nat.cast_one, one_div, cpow_neg]

private lemma riemannZeta_eq_tsum_cpow_neg_ez {w : ℂ} (hw : 1 < w.re) :
    riemannZeta w = ∑' n : ℕ, ((n + 1 : ℂ) ^ (-w)) := by
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hw]
  refine tsum_congr fun n ↦ ?_
  rw [one_div, cpow_neg]

private lemma eulerZagierDoubleZeta_stuffle_of_re_gt_two {s₁ s₂ : ℂ}
    (hs₁ : 2 < s₁.re) (hs₂ : 2 < s₂.re) :
    eulerZagierDoubleZeta s₁ s₂ + eulerZagierDoubleZeta s₂ s₁ =
      riemannZeta s₁ * riemannZeta s₂ - riemannZeta (s₁ + s₂) := by
  have hs₁' : 1 < s₁.re := by linarith
  have hs₂' : 1 < s₂.re := by linarith
  have hs₁₂ : 2 < (s₁ + s₂).re := by rw [Complex.add_re]; linarith
  have hs₂₁ : 2 < (s₂ + s₁).re := by rw [Complex.add_re]; linarith
  have hs₁₂' : 1 < (s₁ + s₂).re := by linarith
  let f : ℕ × ℕ → ℂ := fun mn ↦ ((mn.1 + 1 : ℂ) ^ (-s₁)) * ((mn.2 + 1 : ℂ) ^ (-s₂))
  have hsm1 := summable_cpow_neg_ez hs₁'
  have hsm2 := summable_cpow_neg_ez hs₂'
  have hprod_sum : Summable f := by
    have hnorm : Summable (fun mn : ℕ × ℕ ↦ ‖f mn‖) := by
      simpa [f, norm_mul] using
        (hsm1.norm.mul_of_nonneg hsm2.norm (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _))
    exact hnorm.of_norm
  have hsum_comp : Summable (fun x ↦ f (strictAntiPairEquivNatProd x)) :=
    strictAntiPairEquivNatProd.summable_iff.mpr hprod_sum
  have hsum_r : Summable (fun y ↦ f (strictAntiPairEquivNatProd (Sum.inr y))) :=
    hsum_comp.comp_injective Sum.inr_injective
  have hsplit1 : (∑' x, f (strictAntiPairEquivNatProd x)) =
      (∑' u : {u : Fin 2 → ℕ // StrictAnti u}, f (u.1 1, u.1 0)) +
        ∑' y, f (strictAntiPairEquivNatProd (Sum.inr y)) :=
    Summable.tsum_sum (hsum_comp.comp_injective Sum.inl_injective) hsum_r
  have hsplit2 : (∑' y, f (strictAntiPairEquivNatProd (Sum.inr y))) =
      (∑' u : {u : Fin 2 → ℕ // StrictAnti u}, f (u.1 0, u.1 1)) +
        ∑' n : ℕ, f (n, n) :=
    Summable.tsum_sum (hsum_r.comp_injective Sum.inl_injective)
      (hsum_r.comp_injective Sum.inr_injective)
  have hsplit : (∑' mn : ℕ × ℕ, f mn) =
      (∑' u : {u : Fin 2 → ℕ // StrictAnti u}, f (u.1 1, u.1 0)) +
        ((∑' u : {u : Fin 2 → ℕ // StrictAnti u}, f (u.1 0, u.1 1)) +
          ∑' n : ℕ, f (n, n)) := by
    rw [← strictAntiPairEquivNatProd.tsum_eq, hsplit1, hsplit2]
  have htot : (∑' mn : ℕ × ℕ, f mn) = riemannZeta s₁ * riemannZeta s₂ := by
    rw [riemannZeta_eq_tsum_cpow_neg_ez hs₁', riemannZeta_eq_tsum_cpow_neg_ez hs₂',
      tsum_mul_tsum_of_summable_norm hsm1.norm hsm2.norm]
  have h1 : (∑' u : {u : Fin 2 → ℕ // StrictAnti u}, f (u.1 1, u.1 0)) =
      eulerZagierDoubleZeta s₁ s₂ := (eulerZagierDoubleZeta_eq_tsum hs₂' hs₁₂).symm
  have h2 : (∑' u : {u : Fin 2 → ℕ // StrictAnti u}, f (u.1 0, u.1 1)) =
      eulerZagierDoubleZeta s₂ s₁ := by
    rw [eulerZagierDoubleZeta_eq_tsum hs₁' hs₂₁]
    refine tsum_congr fun u ↦ mul_comm _ _
  have hdiag : (∑' n : ℕ, f (n, n)) = riemannZeta (s₁ + s₂) := by
    rw [riemannZeta_eq_tsum_cpow_neg_ez hs₁₂']
    refine tsum_congr fun n ↦ ?_
    have hn : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    dsimp [f]
    rw [← cpow_add _ _ hn]
    congr 1
    ring
  rw [htot, h1, h2, hdiag] at hsplit
  linear_combination -hsplit

/-- Analytic harmonic stuffle identity for `MultipleZeta.eulerZagierDoubleZeta`:
$\zeta_2(s_1, s_2) + \zeta_2(s_2, s_1) = \zeta(s_1)\zeta(s_2) - \zeta(s_1 + s_2)$
for all $(s_1, s_2)$ outside the combined singular locus. -/
theorem eulerZagierDoubleZeta_stuffle {s₁ s₂ : ℂ}
    (h₁ : (s₁, s₂) ∉ eulerZagierSingularSet)
    (h₂ : (s₂, s₁) ∉ eulerZagierSingularSet)
    (hsum : s₁ + s₂ ≠ 1) :
    eulerZagierDoubleZeta s₁ s₂ + eulerZagierDoubleZeta s₂ s₁ =
      riemannZeta s₁ * riemannZeta s₂ - riemannZeta (s₁ + s₂) := by
  let S_st : Set (ℂ × ℂ) :=
    {s | s.2 = 1 ∨ s.1 = 1 ∨ s.1 + s.2 = 1 ∨ ∃ l : ℕ, s.1 + s.2 = 2 - (l : ℂ)}
  let U : Set (ℂ × ℂ) := univ \ S_st
  have hU_eq : U = eulerZagierSingularSetᶜ ∩ (Prod.swap ⁻¹' eulerZagierSingularSetᶜ) ∩
      {s : ℂ × ℂ | s.1 + s.2 ≠ 1} := by
    ext s
    simp only [U, S_st, Set.mem_sdiff, mem_univ, true_and, mem_inter_iff, mem_compl_iff,
      mem_preimage, Prod.fst_swap, Prod.snd_swap, mem_eulerZagierSingularSet_iff,
      mem_ofPred_eq, add_comm s.2 s.1]
    tauto
  have hU_open : IsOpen U :=
    hU_eq ▸ (isOpen_compl_eulerZagierSingularSet.inter
      (isOpen_compl_eulerZagierSingularSet.preimage continuous_swap)).inter
      (isOpen_ne.preimage (continuous_fst.add continuous_snd))
  have hU_pre : IsPreconnected U := by
    refine isPreconnected_open_convex_diff isOpen_univ convex_univ fun p hp q hq ↦ ?_
    have hp_st : p ∉ S_st := by simpa [U] using hp
    simp only [S_st, mem_ofPred_eq] at hp_st
    push Not at hp_st
    refine Set.Countable.mono (fun lam hlam ↦ ?_)
      (((countable_affine_line_hits (p := p) (q := q) 0 1 1
        (by simpa using hp_st.1)).union
        (countable_affine_line_hits (p := p) (q := q) 1 0 1
          (by simpa using hp_st.2.1))).union
        ((countable_affine_line_hits (p := p) (q := q) 1 1 1
          (by simpa using hp_st.2.2.1)).union
        (Set.countable_iUnion fun l : ℕ ↦
          countable_affine_line_hits (p := p) (q := q) 1 1 (2 - (l : ℂ))
            (by simpa using hp_st.2.2.2 l))))
    simp only [S_st, mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      Prod.fst_sub, Prod.snd_sub, smul_eq_mul] at hlam
    rcases hlam with h0 | h1' | h2' | ⟨l, hl⟩
    · exact Or.inl (Or.inl (by change (0 : ℂ) * _ + 1 * _ = 1; linear_combination h0))
    · exact Or.inl (Or.inr (by change (1 : ℂ) * _ + 0 * _ = 1; linear_combination h1'))
    · exact Or.inr (Or.inl (by change (1 : ℂ) * _ + 1 * _ = 1; linear_combination h2'))
    · exact Or.inr (Or.inr (mem_iUnion.mpr ⟨l, by
        change (1 : ℂ) * _ + 1 * _ = 2 - (l : ℂ); linear_combination hl⟩))
  have hlhs_diff : DifferentiableOn ℂ
      (fun s : ℂ × ℂ ↦ eulerZagierDoubleZeta s.1 s.2 + eulerZagierDoubleZeta s.2 s.1) U := by
    have hd1 : DifferentiableOn ℂ (fun s : ℂ × ℂ ↦ eulerZagierDoubleZeta s.1 s.2) U :=
      differentiableOn_eulerZagierDoubleZeta.mono (fun s hs ↦ by
        rw [hU_eq] at hs; exact hs.1.1)
    have hd2 : DifferentiableOn ℂ (fun s : ℂ × ℂ ↦ eulerZagierDoubleZeta s.2 s.1) U :=
      differentiableOn_eulerZagierDoubleZeta.comp
        (differentiable_snd.prodMk differentiable_fst).differentiableOn
        (fun s hs ↦ by rw [hU_eq] at hs; exact hs.1.2)
    exact fun s hs ↦ (hd1 s hs).add (hd2 s hs)
  have hrhs_diff : DifferentiableOn ℂ
      (fun s : ℂ × ℂ ↦ riemannZeta s.1 * riemannZeta s.2 - riemannZeta (s.1 + s.2)) U := by
    intro s hs
    have hs_not : s ∉ S_st := by simpa [U] using hs
    simp only [S_st, mem_ofPred_eq] at hs_not
    push Not at hs_not
    have hz1 : DifferentiableAt ℂ (fun w : ℂ × ℂ ↦ riemannZeta w.1) s :=
      (differentiableAt_riemannZeta hs_not.2.1).comp s differentiableAt_fst
    have hz2 : DifferentiableAt ℂ (fun w : ℂ × ℂ ↦ riemannZeta w.2) s :=
      (differentiableAt_riemannZeta hs_not.1).comp s differentiableAt_snd
    have hz12 : DifferentiableAt ℂ (fun w : ℂ × ℂ ↦ riemannZeta (w.1 + w.2)) s :=
      (differentiableAt_riemannZeta hs_not.2.2.1).comp s
        (differentiableAt_fst.add differentiableAt_snd)
    exact ((hz1.mul hz2).sub hz12).differentiableWithinAt
  have hlhs_an : AnalyticOnNhd ℂ
      (fun s : ℂ × ℂ ↦ eulerZagierDoubleZeta s.1 s.2 + eulerZagierDoubleZeta s.2 s.1) U :=
    hlhs_diff.analyticOnNhd_of_finiteDimensional hU_open
  have hrhs_an : AnalyticOnNhd ℂ
      (fun s : ℂ × ℂ ↦ riemannZeta s.1 * riemannZeta s.2 - riemannZeta (s.1 + s.2)) U :=
    hrhs_diff.analyticOnNhd_of_finiteDimensional hU_open
  let B : Set (ℂ × ℂ) := {s | 2 < s.1.re ∧ 2 < s.2.re}
  have hB_open : IsOpen B :=
    (isOpen_lt continuous_const (Complex.continuous_re.comp continuous_fst)).inter
      (isOpen_lt continuous_const (Complex.continuous_re.comp continuous_snd))
  let z₀ : ℂ × ℂ := (3, 3)
  have hz₀B : z₀ ∈ B := by
    simp only [B, z₀, mem_ofPred_eq]
    norm_num
  have hz₀U : z₀ ∈ U := by
    simp only [U, S_st, z₀, Set.mem_sdiff, mem_univ, true_and, mem_ofPred_eq]
    push Not
    refine ⟨by norm_num, by norm_num, by norm_num, fun l hl ↦ ?_⟩
    have hre := congrArg Complex.re hl
    have h3re : ((3 : ℂ)).re = 3 := rfl
    have h2re : ((2 : ℂ)).re = 2 := rfl
    simp only [add_re, sub_re, natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) l]
  have hev :
      (fun s : ℂ × ℂ ↦ eulerZagierDoubleZeta s.1 s.2 + eulerZagierDoubleZeta s.2 s.1) =ᶠ[𝓝 z₀]
      fun s ↦ riemannZeta s.1 * riemannZeta s.2 - riemannZeta (s.1 + s.2) := by
    filter_upwards [hB_open.mem_nhds hz₀B] with s hsB
    exact eulerZagierDoubleZeta_stuffle_of_re_gt_two hsB.1 hsB.2
  have hsU : (s₁, s₂) ∈ U := by
    rw [hU_eq]
    exact ⟨⟨h₁, h₂⟩, hsum⟩
  exact hlhs_an.eqOn_of_preconnected_of_eventuallyEq hrhs_an hU_pre hz₀U hev hsU

end SeriesAndStuffle

end MultipleZeta
